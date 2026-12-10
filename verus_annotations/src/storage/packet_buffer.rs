use crate::managed::ManagedSlice;

use crate::storage::{Full, RingBuffer};

use super::Empty;
use vstd::prelude::*;

verus! {
/// Size and header of a packet.
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Debug, Clone, Copy)]
#[cfg_attr(feature = "defmt", derive(defmt::Format))]
pub struct PacketMetadata<H> {
    size: usize,
    header: Option<H>,
}

impl<H> PacketMetadata<H> {
    /// Spec-level padding entry (what `padding(size)` returns).
    pub closed spec fn spec_padding(size: usize) -> Self {
        PacketMetadata { size: size, header: None }
    }

    /// Spec-level packet entry (what `packet(size, header)` returns).
    pub closed spec fn spec_packet(size: usize, header: H) -> Self {
        PacketMetadata { size: size, header: Some(header) }
    }

    /// Empty packet description.
    #[verifier::external_body]
    pub const EMPTY: PacketMetadata<H> = PacketMetadata {
        size: 0,
        header: None,
    };

    fn padding(size: usize) -> (r: PacketMetadata<H>) 
    ensures r.size == size, r.header is None
    { 
        PacketMetadata {
            size: size,
            header: None,
        }
    }

    fn packet(size: usize, header: H) -> (r: PacketMetadata<H>) 
    ensures r.size == size, r.header == Some(header)
    {
        PacketMetadata {
            size: size,
            header: Some(header),
        }
    }

    fn is_padding(&self) -> (r: bool) 
    ensures r == (self.header is None),
    {
        self.header.is_none()
    }
}

/// An UDP packet ring buffer.
#[derive(Debug)]
pub struct PacketBuffer<'a, H: 'a> {
    metadata_ring: RingBuffer<'a, PacketMetadata<H>>,
    payload_ring: RingBuffer<'a, u8>,
}

impl<'a, H> PacketBuffer<'a, H> {

    //TODO: metadata ring always reflects payload ring
    pub closed spec fn wf(&self) -> bool {
        &&& self.metadata_ring.wf()
        &&& self.payload_ring.wf()
    }

    /// The queued metadata entries (packets and padding), oldest first.
    pub closed spec fn metadata(&self) -> Seq<PacketMetadata<H>> {
        self.metadata_ring.view()
    }

    /// The queued payload bytes, oldest first.
    pub closed spec fn payload(&self) -> Seq<u8> {
        self.payload_ring.view()
    }

    /// Maximum number of metadata entries.
    pub closed spec fn metadata_cap(&self) -> nat {
        self.metadata_ring.cap()
    }

    /// Maximum number of payload bytes.
    pub closed spec fn payload_cap(&self) -> nat {
        self.payload_ring.cap()
    }

    pub closed spec fn p_contig_free(&self) -> nat {
        self.payload_ring.contig_free()
    }

    pub closed spec fn m_contig_free(&self) -> nat {
        self.metadata_ring.contig_free()
    }

    /// Largest packet `enqueue` can place without padding: the payload ring's
    /// contiguous free space, counting the reset `enqueue` does when the
    /// payload ring is empty.
    pub closed spec fn p_enqueue_window(&self) -> nat {
        self.payload_ring.enqueue_window()
    }


    /// Create a new packet buffer with the provided metadata and payload storage.
    ///
    /// Metadata storage limits the maximum _number_ of packets in the buffer and payload
    /// storage limits the maximum _total size_ of packets.
    pub fn new<MS, PS>(metadata_storage: MS, payload_storage: PS) -> (r: PacketBuffer<'a, H>)
    where
        MS: Into<ManagedSlice<'a, PacketMetadata<H>>>,
        PS: Into<ManagedSlice<'a, u8>>,
    ensures
        r.wf(),
        r.metadata() == Seq::<PacketMetadata<H>>::empty(),
        r.payload() == Seq::<u8>::empty(),
    {
        PacketBuffer {
            metadata_ring: RingBuffer::new(metadata_storage),
            payload_ring: RingBuffer::new(payload_storage),
        }
    }

    /// Query whether the buffer is empty.
    pub fn is_empty(&self) -> (r: bool) 
    requires self.wf(),
    ensures r == (self.metadata().len() == 0)
    {
        self.metadata_ring.is_empty()
    }

    /// Query whether the buffer is full.
    pub fn is_full(&self) -> (r: bool) 
    requires self.wf(),
    ensures r == (self.metadata().len() == self.metadata_cap())
    {
        self.metadata_ring.is_full()
    }

    // There is currently no enqueue_with() because of the complexity of managing padding
    // in case of failure.

    /// Enqueue a single packet with the given header into the buffer, and
    /// return a reference to its payload, or return `Err(Full)`
    /// if the buffer is full.
    /// 
    /// verus: 
    /// 1. verify that if payload_ring.cap or metadata_ring.is_full < size ==> Err(full)
    /// 2. if payload_ring 
    pub fn enqueue(&mut self, size: usize, header: H) -> (r: Result<&mut [u8], Full>) 
    requires
        old(self).wf()
    ensures
        //when theres no space:
        old(self).payload_cap() < size ==> {
            &&& r is Err
            &&& final(self).payload() == old(self).payload()
            &&& final(self).metadata() == old(self).metadata()
            &&& final(self).payload_cap() == old(self).payload_cap()
            &&& final(self).metadata_cap() == old(self).metadata_cap()
        },
        (old(self).metadata().len() == old(self).metadata_cap()) ==> {
            &&& r is Err
            &&& final(self).payload() == old(self).payload()
            &&& final(self).metadata() == old(self).metadata()
            &&& final(self).payload_cap() == old(self).payload_cap()
            &&& final(self).metadata_cap() == old(self).metadata_cap()
        },
        //if payload is empty, it gets cleared
        //TODO: cross ring invariant: if payload is empty that means metadata is empty
        //if payload total free is less than size:
        {
            let w = old(self).payload_cap() - old(self).payload().len();
            let c = old(self).p_contig_free();
            // not enough free space at all
            &&& w < size ==> {
                &&& r is Err
                &&& final(self).payload() == old(self).payload()
                &&& final(self).metadata() == old(self).metadata()
                &&& final(self).payload_cap() == old(self).payload_cap()
                &&& final(self).metadata_cap() == old(self).metadata_cap()
            }
            // enough space in total, but not contiguously, even after padding
            &&& (old(self).payload().len() > 0 && w >= size && c < size && w - c < size) ==> {
                &&& r is Err
                &&& final(self).payload() == old(self).payload()
                &&& final(self).metadata() == old(self).metadata()
                &&& final(self).payload_cap() == old(self).payload_cap()
                &&& final(self).metadata_cap() == old(self).metadata_cap()
            }
        },
        // ----- success paths -----
        final(self).wf(),
        final(self).payload_cap() == old(self).payload_cap(),
        final(self).metadata_cap() == old(self).metadata_cap(),
        {
            let w = old(self).payload_cap() - old(self).payload().len();
            // largest packet that fits without padding
            let c = old(self).p_enqueue_window();
            let fits = old(self).payload_cap() >= size
                && old(self).metadata().len() < old(self).metadata_cap()
                && w >= size;
            // fits contiguously: one packet entry, `size` new payload bytes
            &&& (fits && c >= size) ==> {
                &&& r is Ok
                &&& (*(r->Ok_0))@.len() == size
                &&& final(self).metadata()
                    == old(self).metadata().push(PacketMetadata::spec_packet(size, header))
                &&& final(self).payload() == old(self).payload() + (*final(r->Ok_0))@
            }
            // needs padding (`c` junk bytes to the end of storage), and there
            // is room for both metadata entries
            &&& (fits && c < size && w - c >= size
                && old(self).metadata().len() + 2 <= old(self).metadata_cap()) ==> {
                &&& r is Ok
                &&& (*(r->Ok_0))@.len() == size
                &&& final(self).metadata() == old(self).metadata()
                    .push(PacketMetadata::spec_padding(c as usize))
                    .push(PacketMetadata::spec_packet(size, header))
                &&& exists|pad: Seq<u8>| #![auto]
                    pad.len() == c
                    && final(self).payload() == old(self).payload() + pad + (*final(r->Ok_0))@
            }
            // needs padding, but only one metadata slot is free: the padding
            // entry and bytes are added, then the packet's `enqueue_one()?`
            // fails, so `Err(Full)` with the padding left in place
            &&& (fits && c < size && w - c >= size
                && old(self).metadata().len() + 1 == old(self).metadata_cap()) ==> {
                &&& r is Err
                &&& final(self).metadata()
                    == old(self).metadata().push(PacketMetadata::spec_padding(c as usize))
                &&& exists|pad: Seq<u8>| #![auto]
                    pad.len() == c && final(self).payload() == old(self).payload() + pad
            }
        },
    {
        let ghost old_self = *self;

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
        proof {
            // `contig_window` is the old `enqueue_window()`: after a reset it's
            // the whole capacity, otherwise it's the old `contig_free()`.
            old_self.payload_ring.lemma_wf();
            self.payload_ring.lemma_wf();
            assert(self.payload_ring.view() == old_self.payload_ring.view());
            assert(contig_window == old_self.p_enqueue_window());
        }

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
                *self.metadata_ring.enqueue_one()? = PacketMetadata::padding(contig_window);
                // note(discard): function does not write to the result
                // enqueued padding buffer location
                let _buf_enqueued = self.payload_ring.enqueue_many(contig_window);
                proof {
                    // The padding took the whole contiguous window, so the
                    // next window is all the remaining free space.
                    self.payload_ring.lemma_wf();
                    let pad = (*final(_buf_enqueued))@;
                    assert(pad.len() == contig_window);
                    assert(self.payload_ring.view() == old_self.payload_ring.view() + pad);
                }
            }
        }

        *self.metadata_ring.enqueue_one()? = PacketMetadata::packet(size, header);

        let payload_buf = self.payload_ring.enqueue_many(size);
        debug_assert!(payload_buf.len() == size);
        Ok(payload_buf)
    }

    /// Call `f` with a packet from the buffer large enough to fit `max_size` bytes. The packet
    /// is shrunk to the size returned from `f` and enqueued into the buffer.
    #[verifier::external_body]
    pub fn enqueue_with_infallible<'b, F>(
        &'b mut self,
        max_size: usize,
        header: H,
        f: F,
    ) -> (r: Result<usize, Full>)
    where
        F: FnOnce(&'b mut [u8]) -> usize,
    // requires
    //     old(self).wf()
    // ensures
    //     //when theres no space, all possible failure paths:
    //     old(self).payload_cap() < max_size ==> {
    //         &&& r is Err
    //         &&& final(self).payload() == old(self).payload()
    //         &&& final(self).metadata() == old(self).metadata()
    //         &&& final(self).payload_cap() == old(self).payload_cap()
    //         &&& final(self).metadata_cap() == old(self).metadata_cap()
    //     },
    {
        if self.payload_ring.capacity() < max_size || self.metadata_ring.is_full() {
            return Err(Full);
        }

        //why don't they clear here???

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

    /// Verifies: both rings stay well-formed.
    /// (Port note: upstream passes a closure to `metadata_ring.dequeue_one_with`
    /// that calls `self.payload_ring.dequeue_many`, i.e. it captures `self`
    /// mutably, which Verus doesn't support. This does the same thing step by
    /// step: look at the head entry, and if it's padding, pop it and its payload
    /// bytes. If the buffer is empty or the head is a real packet, nothing
    /// changes, as upstream.)
    /// TODO: verify that the amount that is dequeued from payload_ring is the size of the metadata packet that got dequeued
    /// ensure that no 2 paddings are never queued in a row in metadata
    fn dequeue_padding(&mut self)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),

    {
        proof {
            // exposes `cap() <= isize::MAX`, needed for `get_allocated(0, 1)`
            self.metadata_ring.lemma_wf();
        }
        let head = self.metadata_ring.get_allocated(0, 1);
        if head.len() > 0 && head[0].is_padding() {
            let size = head[0].size;
            let _ = self.metadata_ring.dequeue_one();
            // note(discard): function does not use value of dequeued padding bytes
            let _buf_dequeued = self.payload_ring.dequeue_many(size);
        }
    }

    /// Call `f` with a single packet from the buffer, and dequeue the packet if `f`
    /// returns successfully, or return `Err(EmptyError)` if the buffer is empty.
    /// 
    /// Needs re-write
    #[verifier::external_body]
    pub fn dequeue_with<'c, R, E, F>(&'c mut self, f: F) -> Result<Result<R, E>, Empty>
    where
        F: FnOnce(&mut H, &'c mut [u8]) -> Result<R, E>,
    {
        self.dequeue_padding();

        self.metadata_ring.dequeue_one_with(|metadata| {
            self.payload_ring //capture here needs re-write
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
    /// 
    #[verifier::external_body]
    pub fn dequeue(&mut self) -> (r: Result<(H, &mut [u8]), Empty>) 
    requires
        self.wf()
    ensures
        // old(self).metadata().len() == 0 ==> {
        //     &&& r is Err
        // }
    {
        self.dequeue_padding(); // remove any padding at head

        let meta = self.metadata_ring.dequeue_one()?; //dequeue and return the next meta data packet, if metadata_ring is empty should return err(empty)

        let payload_buf = self.payload_ring.dequeue_many(meta.size); //what happens when meta is Err(empty)?
        //if meta is not Err(empty), dequeue the respective amt of bytes from payload_ring
        debug_assert!(payload_buf.len() == meta.size);//need to prove that the buffer length returned is the same we asked for
        Ok((meta.header.take().unwrap(), payload_buf))//
    }

    /// Peek at a single packet from the buffer without removing it, and return a reference to
    /// its payload as well as its header, or return `Err(Error:Exhausted)` if the buffer is empty.
    ///
    /// This function otherwise behaves identically to [dequeue](#method.dequeue).
    #[verifier::external_body]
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
    pub fn packet_capacity(&self) -> (r: usize) 
    requires self.wf(),
    ensures r == self.metadata_cap()
    {
        self.metadata_ring.capacity()
    }

    /// Return the maximum number of bytes in the payload ring buffer.
    pub fn payload_capacity(&self) -> (r: usize) 
    requires self.wf(),
    ensures r == self.payload_cap()
    {
        self.payload_ring.capacity()
    }

    /// Return the current number of bytes in the payload ring buffer.
    pub fn payload_bytes_count(&self) -> (r: usize)
    requires self.wf(),
    ensures r == self.payload().len()
    {
        self.payload_ring.len()
    }

    /// Reset the packet buffer and clear any staged.
    #[allow(unused)]
    pub(crate) fn reset(&mut self) 
    requires self.wf(),
    ensures 
        final(self).wf(),
        final(self).payload().len() == 0,
        final(self).metadata().len() == 0,
        final(self).metadata_cap() == old(self).metadata_cap(),
        final(self).payload_cap() == old(self).payload_cap()
    {
        self.payload_ring.clear();
        self.metadata_ring.clear();
    }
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
