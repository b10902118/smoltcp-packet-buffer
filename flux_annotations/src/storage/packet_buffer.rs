use managed::ManagedSlice;

use crate::storage::{Full, RingBuffer};

use super::Empty;

flux_rs::defs! {
    fn rb_wrap(x: int, cap: int) -> int {
        if x < cap { x } else { x - cap }
    }

    fn rb_idx(cap: int, read_at: int, idx: int) -> int {
        if cap > 0 { rb_wrap(read_at + idx, cap) } else { 0 }
    }

    fn rb_contig(cap: int, read_at: int, len: int) -> int {
        if cap - len < cap - rb_idx(cap, read_at, len) {
            cap - len
        } else {
            cap - rb_idx(cap, read_at, len)
        }
    }

    fn rb_write_read_at(read_at: int, len: int) -> int {
        if len == 0 { 0 } else { read_at }
    }

    // Padding is inserted only when the payload ring is non-empty and the
    // next packet does not fit in the current contiguous window.
    fn pb_needs_pad(pcap: int, pread: int, plen: int, size: int) -> bool {
        plen > 0 && rb_contig(pcap, pread, plen) < size
    }

    fn pb_pad_bytes(pcap: int, pread: int, plen: int, size: int) -> int {
        if pb_needs_pad(pcap, pread, plen, size) {
            rb_contig(pcap, pread, plen)
        } else {
            0
        }
    }

    fn pb_pad_meta(pcap: int, pread: int, plen: int, size: int) -> int {
        if pb_needs_pad(pcap, pread, plen, size) { 1 } else { 0 }
    }

    // True iff enqueue returns Ok. padding consumes one slot, so a full-minus-one metadata ring still
    // fails after inserting padding.
    fn pb_enqueue_ok(mcap: int, mlen: int, pcap: int, pread: int, plen: int, size: int) -> bool {
        pcap >= size && mlen < mcap &&
        if plen == 0 {
            true
        } else {
            if pcap - plen < size {
                false
            } else {
                if rb_contig(pcap, pread, plen) >= size {
                    true
                } else {
                    pcap - plen - rb_contig(pcap, pread, plen) >= size && mlen + 1 < mcap
                }
            }
        }
    }

    // Full without mutating either ring (excludes "padding then packet-slot Full").
    fn pb_fail_unchanged(mcap: int, mlen: int, pcap: int, pread: int, plen: int, size: int) -> bool {
        !pb_enqueue_ok(mcap, mlen, pcap, pread, plen, size) &&
        !(pcap >= size && mlen + 1 == mcap && plen > 0 &&
            pcap - plen >= size &&
            rb_contig(pcap, pread, plen) < size &&
            pcap - plen - rb_contig(pcap, pread, plen) >= size)
    }
}

/// Size and header of a packet.
#[derive(Debug, Clone, Copy)]
#[cfg_attr(feature = "defmt", derive(defmt::Format))]
pub struct PacketMetadata<H> {
    size: usize,
    header: Option<H>,
}

impl<H> PacketMetadata<H> {
    /// Empty packet description.
    pub const EMPTY: PacketMetadata<H> = PacketMetadata {
        size: 0,
        header: None,
    };

    fn padding(size: usize) -> PacketMetadata<H> {
        PacketMetadata {
            size: size,
            header: None,
        }
    }

    fn packet(size: usize, header: H) -> PacketMetadata<H> {
        PacketMetadata {
            size: size,
            header: Some(header),
        }
    }

    fn is_padding(&self) -> bool {
        self.header.is_none()
    }
}

/// An UDP packet ring buffer.
#[derive(Debug)]
#[flux_rs::refined_by(
    mcap: int, mread: int, mlen: int, melems: Map<int, PacketMetadata>,
    pcap: int, pread: int, plen: int, pelems: Map<int, int>
)]
#[flux_rs::invariant(mlen <= mcap)]
#[flux_rs::invariant(plen <= pcap)]
pub struct PacketBuffer<'a, H: 'a> {
    #[flux_rs::field(RingBuffer<PacketMetadata<H>>[mcap, mread, mlen, melems])]
    metadata_ring: RingBuffer<'a, PacketMetadata<H>>,
    #[flux_rs::field(RingBuffer<u8>[pcap, pread, plen, pelems])]
    payload_ring: RingBuffer<'a, u8>,
}

impl<'a, H> PacketBuffer<'a, H> {
    /// Create a new packet buffer with the provided metadata and payload storage.
    ///
    /// Metadata storage limits the maximum _number_ of packets in the buffer and payload
    /// storage limits the maximum _total size_ of packets.
    #[flux_rs::spec(fn(MS, PS) -> PacketBuffer<H>{v: v.mlen == 0 && v.plen == 0})]
    pub fn new<MS, PS>(metadata_storage: MS, payload_storage: PS) -> PacketBuffer<'a, H>
    where
        MS: Into<ManagedSlice<'a, PacketMetadata<H>>>,
        PS: Into<ManagedSlice<'a, u8>>,
    {
        PacketBuffer {
            metadata_ring: RingBuffer::new(metadata_storage),
            payload_ring: RingBuffer::new(payload_storage),
        }
    }

    /// Query whether the buffer is empty.
    #[flux_rs::spec(fn(&PacketBuffer<H>[@b]) -> bool[b.mlen == 0])]
    pub fn is_empty(&self) -> bool {
        self.metadata_ring.is_empty()
    }

    /// Query whether the buffer is full.
    #[flux_rs::spec(fn(&PacketBuffer<H>[@b]) -> bool[b.mlen == b.mcap])]
    pub fn is_full(&self) -> bool {
        self.metadata_ring.is_full()
    }

    // There is currently no enqueue_with() because of the complexity of managing padding
    // in case of failure.

    /// Enqueue a single packet with the given header into the buffer, and
    /// return a reference to its payload, or return `Err(Full)`
    /// if the buffer is full.
    #[flux_rs::spec(fn(self: &mut PacketBuffer<H>[@b], size: usize, header: H)
        -> Result<&mut [u8][size], Full>[pb_enqueue_ok(b.mcap, b.mlen, b.pcap, b.pread, b.plen, size)]
        ensures self: PacketBuffer<H>{v: v.mcap == b.mcap && v.pcap == b.pcap && v.mread == b.mread &&
            (pb_enqueue_ok(b.mcap, b.mlen, b.pcap, b.pread, b.plen, size) =>
                v.mlen == b.mlen + 1 + pb_pad_meta(b.pcap, b.pread, b.plen, size) &&
                v.plen == b.plen + size + pb_pad_bytes(b.pcap, b.pread, b.plen, size) &&
                v.pread == rb_write_read_at(b.pread, b.plen)) &&
            (pb_fail_unchanged(b.mcap, b.mlen, b.pcap, b.pread, b.plen, size) =>
                v.mlen == b.mlen && v.plen == b.plen && v.pread == b.pread &&
                v.melems == b.melems && v.pelems == b.pelems)})]
    pub fn enqueue(&mut self, size: usize, header: H) -> Result<&mut [u8], Full> {
        if self.payload_ring.capacity() < size || self.metadata_ring.is_full() {
            return Err(Full);
        }

        // Ring is currently empty.  Clear it (resetting `read_at`) to maximize
        // for contiguous space.
        if self.payload_ring.is_empty() {
            self.payload_ring.clear();
        }

        let window = self.payload_ring.window();
        let contig_window = self.payload_ring.contiguous_window();

        if window < size {
            return Err(Full);
        } else if contig_window < size {
            if window - contig_window < size {
                // The buffer length is larger than the current contiguous window
                // and is larger than the contiguous window will be after adding
                // the padding necessary to circle around to the beginning of the
                // ring buffer.
                return Err(Full);
            } else {
                // Add padding to the end of the ring buffer so that the
                // contiguous window is at the beginning of the ring buffer.
                self.metadata_ring.enqueue_one_value(PacketMetadata::padding(contig_window))?;
                // note(discard): function does not write to the result
                // enqueued padding buffer location
                let _buf_enqueued = self.payload_ring.enqueue_many(contig_window);
            }
        }

        self.metadata_ring.enqueue_one_value(PacketMetadata::packet(size, header))?;

        let payload_buf = self.payload_ring.enqueue_many(size);
        debug_assert!(payload_buf.len() == size);
        Ok(payload_buf)
    }

    /// Call `f` with a packet from the buffer large enough to fit `max_size` bytes. The packet
    /// is shrunk to the size returned from `f` and enqueued into the buffer.
    // Trusted: proving `data[..max_size]` in bounds needs a closure bound on
    // `RingBuffer::enqueue_many_with` that mentions `'b`, which Flux can't express.
    #[flux_rs::trusted]
    #[flux_rs::spec(fn(self: &mut PacketBuffer<H>[@b], max_size: usize, header: H, f: F) -> Result<usize, Full>
        ensures self: PacketBuffer<H>{v: v.mcap == b.mcap && v.pcap == b.pcap})]
    pub fn enqueue_with_infallible<'b, F>(
        &'b mut self,
        max_size: usize,
        header: H,
        f: F,
    ) -> Result<usize, Full>
    where
        F: FnOnce(&'b mut [u8]) -> usize,
    {
        if self.payload_ring.capacity() < max_size || self.metadata_ring.is_full() {
            return Err(Full);
        }

        let window = self.payload_ring.window();
        let contig_window = self.payload_ring.contiguous_window();

        if window < max_size {
            return Err(Full);
        } else if contig_window < max_size {
            if window - contig_window < max_size {
                // The buffer length is larger than the current contiguous window
                // and is larger than the contiguous window will be after adding
                // the padding necessary to circle around to the beginning of the
                // ring buffer.
                return Err(Full);
            } else {
                // Add padding to the end of the ring buffer so that the
                // contiguous window is at the beginning of the ring buffer.
                *self.metadata_ring.enqueue_one()? = PacketMetadata::padding(contig_window);
                // note(discard): function does not write to the result
                // enqueued padding buffer location
                let _buf_enqueued = self.payload_ring.enqueue_many(contig_window);
            }
        }

        let metadata_slot = self.metadata_ring.enqueue_one()?;

        // Only call f once we know that we will succeed
        let (size, _) = self
            .payload_ring
            .enqueue_many_with(|data| (f(&mut data[..max_size]), ()));

        *metadata_slot = PacketMetadata::packet(size, header);

        Ok(size)
    }

    #[flux_rs::spec(fn(self: &mut PacketBuffer<H>[@b])
        ensures self: PacketBuffer<H>{v: v.mcap == b.mcap && v.pcap == b.pcap})]
    fn dequeue_padding(&mut self) {
        let _ = self.metadata_ring.dequeue_one_with(|metadata| {
            if metadata.is_padding() {
                // note(discard): function does not use value of dequeued padding bytes
                let _buf_dequeued = self.payload_ring.dequeue_many(metadata.size);
                Ok(()) // dequeue metadata
            } else {
                Err(()) // don't dequeue metadata
            }
        });
    }

    /// Call `f` with a single packet from the buffer, and dequeue the packet if `f`
    /// returns successfully, or return `Err(EmptyError)` if the buffer is empty.
    // Trusted: Flux ICEs on closures that capture a `&'c mut` borrow of `self`.
    #[flux_rs::trusted]
    #[flux_rs::spec(fn(self: &mut PacketBuffer<H>[@b], f: F) -> Result<Result<R, E>, Empty>
        ensures self: PacketBuffer<H>{v: v.mcap == b.mcap && v.pcap == b.pcap})]
    pub fn dequeue_with<'c, R, E, F>(&'c mut self, f: F) -> Result<Result<R, E>, Empty>
    where
        F: FnOnce(&mut H, &'c mut [u8]) -> Result<R, E>,
    {
        self.dequeue_padding();

        self.metadata_ring.dequeue_one_with(|metadata| {
            self.payload_ring
                .dequeue_many_with(|payload_buf| {
                    debug_assert!(payload_buf.len() >= metadata.size);

                    match f(
                        metadata.header.as_mut().unwrap(),
                        &mut payload_buf[..metadata.size],
                    ) {
                        Ok(val) => (metadata.size, Ok(val)),
                        Err(err) => (0, Err(err)),
                    }
                })
                .1
        })
    }

    /// Dequeue a single packet from the buffer, and return a reference to its payload
    /// as well as its header, or return `Err(Error::Exhausted)` if the buffer is empty.
    // Trusted: `unwrap()` relies on the head entry not being padding after
    // `dequeue_padding`, which these refinements don't track.
    #[flux_rs::trusted]
    #[flux_rs::spec(fn(self: &mut PacketBuffer<H>[@b]) -> Result<(H, &mut [u8]), Empty>
        ensures self: PacketBuffer<H>{v: v.mcap == b.mcap && v.pcap == b.pcap})]
    pub fn dequeue(&mut self) -> Result<(H, &mut [u8]), Empty> {
        self.dequeue_padding();

        let meta = self.metadata_ring.dequeue_one()?;

        let payload_buf = self.payload_ring.dequeue_many(meta.size);
        debug_assert!(payload_buf.len() == meta.size);
        Ok((meta.header.take().unwrap(), payload_buf))
    }

    /// Peek at a single packet from the buffer without removing it, and return a reference to
    /// its payload as well as its header, or return `Err(Error:Exhausted)` if the buffer is empty.
    ///
    /// This function otherwise behaves identically to [dequeue](#method.dequeue).
    // Trusted: same `unwrap()` assumption as `dequeue`.
    #[flux_rs::trusted]
    #[flux_rs::spec(fn(self: &mut PacketBuffer<H>[@b]) -> Result<(&H, &[u8]), Empty>
        ensures self: PacketBuffer<H>{v: v.mcap == b.mcap && v.pcap == b.pcap})]
    pub fn peek(&mut self) -> Result<(&H, &[u8]), Empty> {
        self.dequeue_padding();

        if let Some(metadata) = self.metadata_ring.get_allocated(0, 1).first() {
            Ok((
                metadata.header.as_ref().unwrap(),
                self.payload_ring.get_allocated(0, metadata.size),
            ))
        } else {
            Err(Empty)
        }
    }

    /// Return the maximum number packets that can be stored.
    #[flux_rs::spec(fn(&PacketBuffer<H>[@b]) -> usize[b.mcap])]
    pub fn packet_capacity(&self) -> usize {
        self.metadata_ring.capacity()
    }

    /// Return the maximum number of bytes in the payload ring buffer.
    #[flux_rs::spec(fn(&PacketBuffer<H>[@b]) -> usize[b.pcap])]
    pub fn payload_capacity(&self) -> usize {
        self.payload_ring.capacity()
    }

    /// Return the current number of bytes in the payload ring buffer.
    #[flux_rs::spec(fn(&PacketBuffer<H>[@b]) -> usize{v: v == b.plen && v <= b.pcap})]
    pub fn payload_bytes_count(&self) -> usize {
        self.payload_ring.len()
    }

    /// Reset the packet buffer and clear any staged.
    #[allow(unused)]
    #[flux_rs::spec(fn(self: &mut PacketBuffer<H>[@b]) ensures self: PacketBuffer<H>{v: v.mcap == b.mcap && v.mlen == 0 && v.pcap == b.pcap && v.plen == 0})]
    pub(crate) fn reset(&mut self) {
        self.payload_ring.clear();
        self.metadata_ring.clear();
    }
}

/// Length accounting checks for enqueue. Compiled only under cfg(flux).
#[cfg(flux)]
#[allow(dead_code)]
mod enqueue_len_checks {
    use super::PacketBuffer;

    // Empty buffer: one packet of 6 bytes makes mlen=1 and plen=6.
    #[flux_rs::spec(fn(PacketBuffer<()>{v: v.plen == 0 && v.mlen == 0 && v.pcap >= 6 && v.mcap >= 1})
        -> (usize[1], usize[6]))]
    fn empty_grows(mut buf: PacketBuffer<()>) -> (usize, usize) {
        let _ = buf.enqueue(6, ()).unwrap();
        (buf.metadata_ring.len(), buf.payload_bytes_count())
    }

    // Packet larger than the payload ring: enqueue fails and lengths are unchanged.
    #[flux_rs::spec(fn(PacketBuffer<()>[@b]) -> (bool[true], usize[b.mlen], usize[b.plen])
        requires b.pcap < 32)]
    fn too_big_unchanged(mut buf: PacketBuffer<()>) -> (bool, usize, usize) {
        let rejected = buf.enqueue(32, ()).is_err();
        (rejected, buf.metadata_ring.len(), buf.payload_bytes_count())
    }

    // Metadata ring already full: enqueue fails and lengths are unchanged.
    #[flux_rs::spec(fn(PacketBuffer<()>[@b]) -> (bool[true], usize[b.mlen], usize[b.plen])
        requires b.mlen == b.mcap && b.mcap > 0 && b.pcap >= 1)]
    fn metadata_full_unchanged(mut buf: PacketBuffer<()>) -> (bool, usize, usize) {
        let rejected = buf.enqueue(1, ()).is_err();
        (rejected, buf.metadata_ring.len(), buf.payload_bytes_count())
    }

    // Packet fits in the current contiguous window: mlen += 1, plen += size.
    #[flux_rs::spec(fn(PacketBuffer<()>{v: v.pcap >= 16 && v.pread == 0 && v.plen == 4 && v.mlen == 1 && v.mcap >= 2})
        -> (usize[2], usize[10]))]
    fn no_wrap_grows(mut buf: PacketBuffer<()>) -> (usize, usize) {
        let _ = buf.enqueue(6, ()).unwrap();
        (buf.metadata_ring.len(), buf.payload_bytes_count())
    }

    // Free space wraps: contig_window=2, size=8 needs padding of 2.
    // mlen += 2, plen += 2 + 8.
    #[flux_rs::spec(fn(PacketBuffer<()>{v: v.pcap == 16 && v.pread == 10 && v.plen == 4 && v.mlen == 1 && v.mcap >= 3})
        -> (usize[3], usize[14]))]
    fn wrap_grows_with_padding(mut buf: PacketBuffer<()>) -> (usize, usize) {
        let _ = buf.enqueue(8, ()).unwrap();
        (buf.metadata_ring.len(), buf.payload_bytes_count())
    }

    // smoltcp issue #713: empty payload ring with read_at near the end used to
    // return Full, because contiguous_window looked tiny. One metadata slot, so
    // padding would take it and the packet enqueue would fail. After clear(),
    // enqueue(15) must succeed.
    #[flux_rs::spec(fn(PacketBuffer<()>{v: v.pcap == 16 && v.pread == 15 && v.plen == 0 && v.mlen == 0 && v.mcap == 1})
        -> (usize[1], usize[15]))]
    fn empty_high_read_at_enqueues(mut buf: PacketBuffer<()>) -> (usize, usize) {
        let _ = buf.enqueue(15, ()).unwrap();
        (buf.metadata_ring.len(), buf.payload_bytes_count())
    }
}

#[cfg(test)]
mod test {
    use super::*;

    fn buffer() -> PacketBuffer<'static, ()> {
        PacketBuffer::new(vec![PacketMetadata::EMPTY; 4], vec![0u8; 16])
    }

    #[test]
    fn test_simple() {
        let mut buffer = buffer();
        buffer.enqueue(6, ()).unwrap().copy_from_slice(b"abcdef");
        assert_eq!(buffer.enqueue(16, ()), Err(Full));
        assert_eq!(buffer.metadata_ring.len(), 1);
        assert_eq!(buffer.dequeue().unwrap().1, &b"abcdef"[..]);
        assert_eq!(buffer.dequeue(), Err(Empty));
    }

    #[test]
    fn test_peek() {
        let mut buffer = buffer();
        assert_eq!(buffer.peek(), Err(Empty));
        buffer.enqueue(6, ()).unwrap().copy_from_slice(b"abcdef");
        assert_eq!(buffer.metadata_ring.len(), 1);
        assert_eq!(buffer.peek().unwrap().1, &b"abcdef"[..]);
        assert_eq!(buffer.dequeue().unwrap().1, &b"abcdef"[..]);
        assert_eq!(buffer.peek(), Err(Empty));
    }

    #[test]
    fn test_padding() {
        let mut buffer = buffer();
        assert!(buffer.enqueue(6, ()).is_ok());
        assert!(buffer.enqueue(8, ()).is_ok());
        assert!(buffer.dequeue().is_ok());
        buffer.enqueue(4, ()).unwrap().copy_from_slice(b"abcd");
        assert_eq!(buffer.metadata_ring.len(), 3);
        assert!(buffer.dequeue().is_ok());

        assert_eq!(buffer.dequeue().unwrap().1, &b"abcd"[..]);
        assert_eq!(buffer.metadata_ring.len(), 0);
    }

    #[test]
    fn test_padding_with_large_payload() {
        let mut buffer = buffer();
        assert!(buffer.enqueue(12, ()).is_ok());
        assert!(buffer.dequeue().is_ok());
        buffer
            .enqueue(12, ())
            .unwrap()
            .copy_from_slice(b"abcdefghijkl");
    }

    #[test]
    fn test_dequeue_with() {
        let mut buffer = buffer();
        assert!(buffer.enqueue(6, ()).is_ok());
        assert!(buffer.enqueue(8, ()).is_ok());
        assert!(buffer.dequeue().is_ok());
        buffer.enqueue(4, ()).unwrap().copy_from_slice(b"abcd");
        assert_eq!(buffer.metadata_ring.len(), 3);
        assert!(buffer.dequeue().is_ok());

        assert!(matches!(
            buffer.dequeue_with(|_, _| Result::<(), u32>::Err(123)),
            Ok(Err(_))
        ));
        assert_eq!(buffer.metadata_ring.len(), 1);

        assert!(
            buffer
                .dequeue_with(|&mut (), payload| {
                    assert_eq!(payload, &b"abcd"[..]);
                    Result::<(), ()>::Ok(())
                })
                .is_ok()
        );
        assert_eq!(buffer.metadata_ring.len(), 0);
    }

    #[test]
    fn test_metadata_full_empty() {
        let mut buffer = buffer();
        assert!(buffer.is_empty());
        assert!(!buffer.is_full());
        assert!(buffer.enqueue(1, ()).is_ok());
        assert!(!buffer.is_empty());
        assert!(buffer.enqueue(1, ()).is_ok());
        assert!(buffer.enqueue(1, ()).is_ok());
        assert!(!buffer.is_full());
        assert!(!buffer.is_empty());
        assert!(buffer.enqueue(1, ()).is_ok());
        assert!(buffer.is_full());
        assert!(!buffer.is_empty());
        assert_eq!(buffer.metadata_ring.len(), 4);
        assert_eq!(buffer.enqueue(1, ()), Err(Full));
    }

    #[test]
    fn test_window_too_small() {
        let mut buffer = buffer();
        assert!(buffer.enqueue(4, ()).is_ok());
        assert!(buffer.enqueue(8, ()).is_ok());
        assert!(buffer.dequeue().is_ok());
        assert_eq!(buffer.enqueue(16, ()), Err(Full));
        assert_eq!(buffer.metadata_ring.len(), 1);
    }

    #[test]
    fn test_contiguous_window_too_small() {
        let mut buffer = buffer();
        assert!(buffer.enqueue(4, ()).is_ok());
        assert!(buffer.enqueue(8, ()).is_ok());
        assert!(buffer.dequeue().is_ok());
        assert_eq!(buffer.enqueue(8, ()), Err(Full));
        assert_eq!(buffer.metadata_ring.len(), 1);
    }

    #[test]
    fn test_contiguous_window_wrap() {
        let mut buffer = buffer();
        assert!(buffer.enqueue(15, ()).is_ok());
        assert!(buffer.dequeue().is_ok());
        assert!(buffer.enqueue(16, ()).is_ok());
    }

    #[test]
    fn test_capacity_too_small() {
        let mut buffer = buffer();
        assert_eq!(buffer.enqueue(32, ()), Err(Full));
    }

    #[test]
    fn test_contig_window_prioritized() {
        let mut buffer = buffer();
        assert!(buffer.enqueue(4, ()).is_ok());
        assert!(buffer.dequeue().is_ok());
        assert!(buffer.enqueue(5, ()).is_ok());
    }

    #[test]
    fn test_enqueue_fallible_full_metadata_fn_not_called() {
        // Fill the metadata buffer except 1 byte and then make room at the start
        let mut buffer = PacketBuffer::new(vec![PacketMetadata::EMPTY; 4], vec![0u8; 16]);

        assert!(buffer.enqueue(12, ()).is_ok());
        assert!(buffer.enqueue(1, ()).is_ok());
        assert!(buffer.enqueue(1, ()).is_ok());
        assert!(buffer.enqueue(1, ()).is_ok());
        let dequeued_buf = buffer.dequeue().unwrap();
        assert_eq!(dequeued_buf.1.len(), 12);

        // At this point there is room at the start of the payload storage
        // and 1 byte at the end of the payload storage
        // but only one metadata slot.
        assert!(
            buffer
                .enqueue_with_infallible(5, (), |_| {
                    panic!("This enqueue should fail and this closure should not be called")
                })
                .is_err()
        );
    }

    #[test]
    fn clear() {
        let mut buffer = buffer();

        // Ensure enqueuing data in the buffer fills it somewhat.
        assert!(buffer.is_empty());
        assert!(buffer.enqueue(6, ()).is_ok());

        // Ensure that resetting the buffer causes it to be empty.
        assert!(!buffer.is_empty());
        buffer.reset();
        assert!(buffer.is_empty());
    }
}
