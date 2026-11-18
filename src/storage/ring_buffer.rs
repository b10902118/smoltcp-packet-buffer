#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// Some of the functions in ring buffer is marked as #[must_use]. It notes that
// these functions may have side effects, and it's implemented by [RFC 1940].
// [RFC 1940]: https://github.com/rust-lang/rust/issues/43302

use managed::ManagedSlice;

use crate::storage::Resettable;

use super::{Empty, Full};

verus! {
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExFull(Full);
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExEmpty(Empty);

/// A ring buffer.
///
/// This ring buffer implementation provides many ways to interact with it:
///
///   * Enqueueing or dequeueing one element from corresponding side of the buffer;
///   * Enqueueing or dequeueing a slice of elements from corresponding side of the buffer;
///   * Accessing allocated and unallocated areas directly.
///
/// It is also zero-copy; all methods provide references into the buffer's storage.
/// Note that all references are mutable; it is considered more important to allow
/// in-place processing than to protect from accidental mutation.
///
/// This implementation is suitable for both simple uses such as a FIFO queue
/// of UDP packets, and advanced ones such as a TCP reassembly buffer.
#[derive(Debug)]
pub struct RingBuffer<'a, T: 'a> {
    storage: ManagedSlice<'a, T>,
    read_at: usize,
    length: usize,
}

#[cfg(verus_keep_ghost)]
impl<'a, T: 'a> RingBuffer<'a, T> {
    pub closed spec fn storage_view(&self) -> Seq<T> { self.storage@ }
    pub closed spec fn head_spec(&self) -> int { self.read_at as int }
    pub closed spec fn enqueue_count(&self, size: int) -> int {
        let cap = self.storage@.len() as int;
        let free = cap - self.length;
        let start = if self.length == 0 { 0 }
            else if self.read_at + self.length < cap { self.read_at + self.length }
            else { self.read_at + self.length - cap };
        let contiguous = if free < cap - start { free } else { cap - start };
        if size < contiguous { size } else { contiguous }
    }
    pub closed spec fn dequeue_count(&self, size: int) -> int {
        let cap = self.storage@.len() as int;
        let contiguous = if self.length < cap - self.read_at { self.length as int } else { cap - self.read_at };
        if size < contiguous { size } else { contiguous }
    }
    pub closed spec fn window_spec(&self) -> int { self.storage@.len() - self.length }
    pub closed spec fn whole_view(&self) -> Seq<T> {
        Seq::new(self.storage@.len(), |i: int| self.storage@[
            if self.read_at + i < self.storage@.len() { self.read_at + i }
            else { self.read_at + i - self.storage@.len() }])
    }
    pub closed spec fn allocated_count(&self, offset: int, size: int) -> int {
        if offset > self.length { 0 } else {
            let available = self.length - offset;
            let until_end = self.storage@.len() - self.physical_index(offset);
            let contiguous = if available < until_end { available } else { until_end };
            if size < contiguous { size } else { contiguous }
        }
    }
    pub closed spec fn unallocated_count(&self, offset: int, size: int) -> int {
        if offset > self.window_spec() { 0 } else {
            let available = self.window_spec() - offset;
            let until_end = self.storage@.len() - self.physical_index(self.length + offset);
            let contiguous = if available < until_end { available } else { until_end };
            if size < contiguous { size } else { contiguous }
        }
    }
    pub closed spec fn valid(&self) -> bool {
        self.length <= self.storage@.len() &&
        (if self.storage@.len() == 0 { self.read_at == 0 } else { self.read_at < self.storage@.len() })
    }
    pub closed spec fn view(&self) -> Seq<T> {
        Seq::new(self.length as nat, |i: int| self.storage@[if self.read_at + i < self.storage@.len() { self.read_at + i } else { self.read_at + i - self.storage@.len() }])
    }
    pub closed spec fn physical_index(&self, idx: int) -> int {
        if self.storage@.len() == 0 { 0 }
        else {
            let offset = if 0 <= idx < self.storage@.len() { idx }
                else if idx == self.storage@.len() { 0 }
                else { idx % (self.storage@.len() as int) };
            let until_end = self.storage@.len() - self.read_at;
            if offset < until_end { self.read_at + offset } else { offset - until_end }
        }
    }
}

impl<'a, T: 'a> RingBuffer<'a, T> {
    /// Create a ring buffer with the given storage.
    ///
    /// During creation, every element in `storage` is reset.
    pub fn new<S>(storage: S) -> (result: RingBuffer<'a, T>)
    where
        S: Into<ManagedSlice<'a, T>>,
        ensures
            result.valid(),
            result.view() == Seq::<T>::empty(),
            result.head_spec() == 0,
            exists|converted: ManagedSlice<'a, T>|
                call_ensures(S::into, (storage,), converted) && result.storage_view() == #[trigger] converted@,
    {
        RingBuffer {
            storage: storage.into(),
            read_at: 0,
            length: 0,
        }
    }

    /// Clear the ring buffer.
    pub fn clear(&mut self)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).view() == Seq::<T>::empty(),
            final(self).storage_view() == old(self).storage_view(),
    {
        self.read_at = 0;
        self.length = 0;
    }

    /// Return the maximum number of elements in the ring buffer.
    pub fn capacity(&self) -> (result: usize)
        requires self.valid(),
        ensures result == (self.storage_view().len()),
    {
        self.storage.len()
    }

    /// Return the current number of elements in the ring buffer.
    pub fn len(&self) -> (result: usize)
        requires self.valid(),
        ensures result == (self.view().len()),
    {
        self.length
    }

    /// Return the number of elements that can be added to the ring buffer.
    pub fn window(&self) -> (result: usize)
        requires self.valid(),
        ensures result == (self.storage_view().len() - self.view().len()),
    {
        self.capacity() - self.len()
    }

    /// Return the largest number of elements that can be added to the buffer
    /// without wrapping around (i.e. in a single `enqueue_many` call).
    pub fn contiguous_window(&self) -> (result: usize)
        requires self.valid(),
        ensures result <= self.storage_view().len() - self.view().len(),
            result == self.enqueue_count(usize::MAX as int) || self.view().len() == 0,
            result == if self.window_spec() < self.storage_view().len() - self.physical_index(self.view().len() as int) {
                self.window_spec()
            } else { self.storage_view().len() - self.physical_index(self.view().len() as int) },
    {
        { let a = self.window(); let b = self.capacity() - self.get_idx(self.length); if a < b { a } else { b } }
    }

    /// Query whether the buffer is empty.
    pub fn is_empty(&self) -> (result: bool)
        requires self.valid(),
        ensures result == (self.view().len() == 0),
    {
        self.len() == 0
    }

    /// Query whether the buffer is full.
    pub fn is_full(&self) -> (result: bool)
        requires self.valid(),
        ensures result == (self.view().len() == self.storage_view().len()),
    {
        self.window() == 0
    }

    /// Shorthand for `(self.read + idx) % self.capacity()` with an
    /// additional check to ensure that the capacity is not zero.
    fn get_idx(&self, idx: usize) -> (result: usize)
        requires self.valid(),
        ensures result == self.physical_index(idx as int),
            self.storage_view().len() == 0 ==> result == 0,
            self.storage_view().len() > 0 ==> result < self.storage_view().len(),
            self.storage_view().len() > 0 && idx <= self.storage_view().len() ==>
                result == if self.read_at + idx < self.storage_view().len() {
                    self.read_at + idx
                } else { self.read_at + idx - self.storage_view().len() },
    {
        let len = self.capacity();
        proof {
            if len > 0 && idx < len {
                vstd::arithmetic::div_mod::lemma_small_mod(idx as nat, len as nat);
            }
            if len > 0 { vstd::arithmetic::div_mod::lemma_mod_self_0(len as int); }
        }
        if len > 0 {
            {
                let offset = idx % len;
                let until_end = len - self.read_at;
                if offset < until_end { self.read_at + offset } else { offset - until_end }
            }
        } else {
            0
        }
    }

    /// Shorthand for `(self.read + idx) % self.capacity()` with no
    /// additional checks to ensure the capacity is not zero.
    fn get_idx_unchecked(&self, idx: usize) -> (result: usize)
        requires self.valid(), self.storage_view().len() > 0,
        ensures result == self.physical_index(idx as int), result < self.storage_view().len(),
    {
        self.get_idx(idx)
    }
}

impl<'a, T: 'a> RingBuffer<'a, T> {
    /// Return the largest contiguous slice of allocated buffer elements starting
    /// at the given offset past the first allocated element, and up to the given size.
    #[must_use]
    pub fn get_allocated(&self, offset: usize, mut size: usize) -> (result: &[T])
        requires self.valid(),
        ensures result@.len() == self.allocated_count(offset as int, size as int),
            result@.len() <= size,
            offset > self.view().len() ==> result@.len() == 0,
            offset <= self.view().len() ==> result@.len() <= self.view().len() - offset,
            forall|i: int| 0 <= i < result@.len() ==> result@[i] == self.view()[offset + i],
    {
        let start_at = self.get_idx(offset);
        // We can't read past the end of the allocated data.
        if offset > self.length {
            return &[];
        }
        // We can't read more than we have allocated.
        let clamped_length = self.length - offset;
        if size > clamped_length {
            size = clamped_length
        }
        // We can't contiguously dequeue past the end of the storage.
        let until_end = self.capacity() - start_at;
        if size > until_end {
            size = until_end
        }

        proof {
            assert forall|i: int| 0 <= i < size implies
                self.storage@[start_at + i] == #[trigger] self.view()[offset + i] by {}
        }
        &self.storage[start_at..start_at + size]
    }

    /// Enqueue the given number of unallocated buffer elements.
    ///
    /// # Panics
    /// Panics if the number of elements given exceeds the number of unallocated elements.
    pub fn enqueue_unallocated(&mut self, count: usize)
        requires old(self).valid(), count <= old(self).storage_view().len() - old(self).view().len(),
        ensures final(self).valid(), final(self).storage_view() == old(self).storage_view(),
            final(self).view().len() == old(self).view().len() + count,
            final(self).view().subrange(0, old(self).view().len() as int) == old(self).view(),
    {
        assert!(count <= self.window());
        let _capacity = self.capacity();
        assert(self.length + count <= _capacity);
        self.length += count;
    }
}
impl<'a, T: 'a> RingBuffer<'a, T> {
    /// Return the largest contiguous slice of unallocated buffer elements starting
    /// at the given offset past the last allocated element, and up to the given size.
    #[must_use]
    #[verifier::rlimit(40)]
    pub fn get_unallocated(&mut self, offset: usize, mut size: usize) -> (result: &mut [T])
        requires old(self).valid(),
        ensures final(self).valid(), result@.len() <= size,
            result@.len() == old(self).unallocated_count(offset as int, size as int),
            offset <= old(self).window_spec() ==> result@ == old(self).whole_view().subrange(
                (old(self).view().len() + offset) as int, (old(self).view().len() + offset + result@.len()) as int),
            final(self).head_spec() == old(self).head_spec(),
            final(self).view() == old(self).view(),
            final(self).whole_view() == if offset > old(self).window_spec() { old(self).whole_view() }
                else { old(self).whole_view().subrange(0, (old(self).view().len() + offset) as int)
                    + final(result)@
                    + old(self).whole_view().subrange((old(self).view().len() + offset + result@.len()) as int, old(self).whole_view().len() as int) },
            final(self).storage_view().len() == old(self).storage_view().len(),
    {
        // We can't access past the end of unallocated data.
        if offset > self.window() {
            return &mut [];
        }
        let _capacity = self.capacity();
        assert(self.length + offset <= _capacity);
        let start_at = self.get_idx(self.length + offset);
        // We can't enqueue more than there is free space.
        let clamped_window = self.window() - offset;
        if size > clamped_window {
            size = clamped_window
        }
        // We can't contiguously enqueue past the end of the storage.
        let until_end = self.capacity() - start_at;
        if size > until_end {
            size = until_end
        }

        &mut self.storage[start_at..start_at + size]
    }

    /// Dequeue the given number of allocated buffer elements.
    ///
    /// # Panics
    /// Panics if the number of elements given exceeds the number of allocated elements.
    pub fn dequeue_allocated(&mut self, count: usize)
        requires old(self).valid(), count <= old(self).view().len(),
        ensures final(self).valid(), final(self).storage_view() == old(self).storage_view(),
            final(self).view() == old(self).view().subrange(count as int, old(self).view().len() as int),
    {
        assert!(count <= self.len());
        let ghost before = self.view();
        self.length -= count;
        self.read_at = self.get_idx(count);
        proof {
            assert forall|i: int| 0 <= i < self.length implies
                #[trigger] self.view()[i] == before[i + count] by {}
            assert(self.view() =~= before.subrange(count as int, before.len() as int));
        }
    }
}
impl<'a, T: 'a> RingBuffer<'a, T> {
    #[must_use]
    pub fn enqueue_many(&mut self, size: usize) -> (result: &mut [T])
        requires old(self).valid(),
        ensures final(self).valid(),
            result@.len() == old(self).enqueue_count(size as int),
            final(self).head_spec() == if old(self).view().len() == 0 { 0 } else { old(self).head_spec() },
            final(self).storage_view().len() == old(self).storage_view().len(),
            final(self).view() == old(self).view() + final(result)@,
    {
        if self.length == 0 { self.read_at = 0; }
        let start = self.get_idx(self.length);
        let free = self.contiguous_window();
        let size = if size < free { size } else { free };
        let _capacity = self.capacity();
        self.length += size;
        &mut self.storage[start..start + size]
    }

    #[must_use]
    pub fn dequeue_many(&mut self, size: usize) -> (result: &mut [T])
        requires old(self).valid(),
        ensures final(self).valid(),
            result@.len() == old(self).dequeue_count(size as int),
            final(self).head_spec() == old(self).physical_index(result@.len() as int),
            result@ == old(self).view().subrange(0, result@.len() as int),
            final(self).storage_view().len() == old(self).storage_view().len(),
            final(self).view() == old(self).view().subrange(result@.len() as int, old(self).view().len() as int),
    {
        let _capacity = self.capacity();
        let remaining = _capacity - self.read_at;
        let available = if self.length < remaining { self.length } else { remaining };
        let size = if size < available { size } else { available };
        let start = self.read_at;
        self.read_at = self.get_idx(size);
        self.length -= size;
        &mut self.storage[start..start + size]
    }
}
impl<'a, T: 'a> RingBuffer<'a, T> {
    pub fn enqueue_one(&mut self) -> (result: Result<&mut T, Full>)
        requires old(self).valid(),
        ensures final(self).valid(),
            final(self).storage_view().len() == old(self).storage_view().len(),
            match result {
                Ok(slot) => old(self).view().len() < old(self).storage_view().len()
                    && final(self).view() == old(self).view().push(*final(slot)),
                Err(_) => old(self).view().len() == old(self).storage_view().len()
                    && final(self).view() == old(self).view(),
            },
    {
        if self.is_full() { return Err(Full); }
        let _capacity = self.capacity();
        let index = self.get_idx_unchecked(self.length);
        self.length += 1;
        Ok(&mut self.storage[index])
    }

    pub fn dequeue_one(&mut self) -> (result: Result<&mut T, Empty>)
        requires old(self).valid(),
        ensures final(self).valid(),
            final(self).storage_view().len() == old(self).storage_view().len(),
            match result {
                Ok(slot) => old(self).view().len() > 0 && *slot == old(self).view()[0]
                    && final(self).view() == old(self).view().subrange(1, old(self).view().len() as int),
                Err(_) => old(self).view().len() == 0 && final(self).view() == old(self).view(),
            },
    {
        if self.is_empty() { return Err(Empty); }
        let slice = self.dequeue_many(1);
        Ok(&mut slice[0])
    }

    #[must_use]
    pub fn enqueue_slice(&mut self, data: &[T]) -> (result: usize)
    where T: Copy,
        requires old(self).valid(),
        ensures final(self).valid(),
            result == if data@.len() < old(self).window_spec() { data@.len() as int } else { old(self).window_spec() },
            final(self).storage_view().len() == old(self).storage_view().len(),
            final(self).view() == old(self).view() + data@.subrange(0, result as int),
    {
        let first = {
            let slice = self.enqueue_many(data.len());
            let size = slice.len();
            slice.copy_from_slice(&data[..size]);
            size
        };
        let second = {
            let slice = self.enqueue_many(data.len() - first);
            let size = slice.len();
            slice.copy_from_slice(&data[first..first + size]);
            size
        };
        first + second
    }

    #[must_use]
    pub fn dequeue_slice(&mut self, data: &mut [T]) -> (result: usize)
    where T: Copy,
        requires old(self).valid(),
        ensures final(self).valid(),
            result == if old(data)@.len() < old(self).view().len() { old(data)@.len() } else { old(self).view().len() },
            final(self).storage_view().len() == old(self).storage_view().len(),
            final(data)@ == old(self).view().subrange(0, result as int)
                + old(data)@.subrange(result as int, old(data)@.len() as int),
            final(self).view() == old(self).view().subrange(result as int, old(self).view().len() as int),
    {
        let first = {
            let slice = self.dequeue_many(data.len());
            let size = slice.len();
            data[..size].copy_from_slice(slice);
            size
        };
        let second = {
            let slice = self.dequeue_many(data.len() - first);
            let size = slice.len();
            data[first..first + size].copy_from_slice(slice);
            size
        };
        first + second
    }
}
impl<'a, T: 'a> RingBuffer<'a, T> {
    #[must_use]
    pub fn read_allocated(&mut self, offset: usize, data: &mut [T]) -> (result: usize)
    where T: Copy,
        requires old(self).valid(),
        ensures final(self).valid(), final(self).whole_view() == old(self).whole_view(),
            final(self).view() == old(self).view(),
            result == if offset > old(self).view().len() { 0 }
                else if old(data)@.len() < old(self).view().len() - offset { old(data)@.len() as int }
                else { old(self).view().len() - offset },
            final(data)@ == if offset > old(self).view().len() { old(data)@ }
                else { old(self).view().subrange(offset as int, (offset + result) as int)
                    + old(data)@.subrange(result as int, old(data)@.len() as int) },
    {
        if offset > self.length { return 0; }
        let first = {
            let slice = self.get_allocated(offset, data.len());
            let size = slice.len();
            data[..size].copy_from_slice(slice);
            size
        };
        let second = {
            let slice = self.get_allocated(offset + first, data.len() - first);
            let size = slice.len();
            data[first..first + size].copy_from_slice(slice);
            size
        };
        first + second
    }

    #[must_use]
    pub fn write_unallocated(&mut self, offset: usize, data: &[T]) -> (result: usize)
    where T: Copy,
        requires old(self).valid(),
        ensures final(self).valid(), final(self).view() == old(self).view(),
            final(self).storage_view().len() == old(self).storage_view().len(),
            result == if offset > old(self).window_spec() { 0 }
                else if data@.len() < old(self).window_spec() - offset { data@.len() as int }
                else { old(self).window_spec() - offset },
            final(self).whole_view() == if offset > old(self).window_spec() { old(self).whole_view() }
                else { old(self).whole_view().subrange(0, (old(self).view().len() + offset) as int)
                    + data@.subrange(0, result as int)
                    + old(self).whole_view().subrange((old(self).view().len() + offset + result) as int, old(self).whole_view().len() as int) },
    {
        if offset > self.window() { return 0; }
        let _capacity = self.capacity();
        let first = {
            let slice = self.get_unallocated(offset, data.len());
            let size = slice.len();
            slice.copy_from_slice(&data[..size]);
            size
        };
        let second = {
            let slice = self.get_unallocated(offset + first, data.len() - first);
            let size = slice.len();
            slice.copy_from_slice(&data[first..first + size]);
            size
        };
        first + second
    }
}
impl<'a, T: 'a> RingBuffer<'a, T> {
    /// Call `f` with a single buffer element, and enqueue the element if `f`
    /// returns successfully, or return `Err(Full)` if the buffer is full.
    pub fn enqueue_one_with<'b, R, E, F>(&'b mut self, f: F) -> (result: Result<Result<R, E>, Full>)
    where
        F: FnOnce(&'b mut T) -> Result<R, E>,
        requires old(self).valid(),
            forall|element: &'b mut T| f.requires((element,)),
        ensures final(self).valid(),
            final(self).storage_view().len() == old(self).storage_view().len(),
            final(self).head_spec() == old(self).head_spec(),
            match result {
                Err(_) => old(self).window_spec() == 0 && final(self).view() == old(self).view(),
                Ok(out) => old(self).window_spec() > 0 && match out {
                    Ok(_) => final(self).view().len() == old(self).view().len() + 1
                        && final(self).view().subrange(0, old(self).view().len() as int) == old(self).view(),
                    Err(_) => final(self).view() == old(self).view(),
                },
            },
    {
        if self.is_full() {
            return Err(Full);
        }

        let _capacity = self.capacity();
        let index = self.get_idx_unchecked(self.length);
        let res = f(&mut self.storage[index]);
        if res.is_ok() {
            self.length += 1;
        }
        Ok(res)
    }

    /// Call `f` with a single buffer element, and dequeue the element if `f`
    /// returns successfully, or return `Err(Empty)` if the buffer is empty.
    pub fn dequeue_one_with<'b, R, E, F>(&'b mut self, f: F) -> (result: Result<Result<R, E>, Empty>)
    where
        F: FnOnce(&'b mut T) -> Result<R, E>,
        requires old(self).valid(),
            forall|element: &'b mut T| f.requires((element,)),
        ensures final(self).valid(),
            final(self).storage_view().len() == old(self).storage_view().len(),
            match result {
                Err(_) => old(self).view().len() == 0 && final(self).view() == old(self).view(),
                Ok(out) => old(self).view().len() > 0 && match out {
                    Ok(_) => final(self).view() == old(self).view().subrange(1, old(self).view().len() as int),
                    Err(_) => final(self).view().len() == old(self).view().len()
                        && final(self).view().subrange(1, final(self).view().len() as int) == old(self).view().subrange(1, old(self).view().len() as int),
                },
            },
    {
        if self.is_empty() {
            return Err(Empty);
        }

        let next_at = self.get_idx_unchecked(1);
        let res = f(&mut self.storage[self.read_at]);

        if res.is_ok() {
            self.length -= 1;
            self.read_at = next_at;
        }
        Ok(res)
    }

    /// Call `f` with the largest contiguous slice of unallocated buffer elements,
    /// and enqueue the amount of elements returned by `f`.
    ///
    /// # Panics
    /// This function panics if the amount of elements returned by `f` is larger
    /// than the size of the slice passed into it.
    pub fn enqueue_many_with<'b, R, F>(&'b mut self, f: F) -> (result: (usize, R))
    where
        F: FnOnce(&'b mut [T]) -> (usize, R),
        requires old(self).valid(),
            forall|slice: &'b mut [T]| f.requires((slice,)),
            forall|slice: &'b mut [T], output: (usize, R)| f.ensures((slice,), output) ==> output.0 <= slice@.len(),
        ensures final(self).valid(),
            final(self).storage_view().len() == old(self).storage_view().len(),
            result.0 <= old(self).enqueue_count(usize::MAX as int),
            final(self).view().len() == old(self).view().len() + result.0,
            final(self).view().subrange(0, old(self).view().len() as int) == old(self).view(),
    {
        if self.length == 0 {
            // Ring is currently empty. Reset `read_at` to optimize
            // for contiguous space.
            self.read_at = 0;
        }

        let _capacity = self.capacity();
        let write_at = self.get_idx(self.length);
        let max_size = self.contiguous_window();
        let (size, result) = f(&mut self.storage[write_at..write_at + max_size]);
        assert!(size <= max_size);
        self.length += size;
        (size, result)
    }

    /// Call `f` with the largest contiguous slice of allocated buffer elements,
    /// and dequeue the amount of elements returned by `f`.
    ///
    /// # Panics
    /// This function panics if the amount of elements returned by `f` is larger
    /// than the size of the slice passed into it.
    pub fn dequeue_many_with<'b, R, F>(&'b mut self, f: F) -> (result: (usize, R))
    where
        F: FnOnce(&'b mut [T]) -> (usize, R),
        requires old(self).valid(),
            forall|slice: &'b mut [T]| f.requires((slice,)),
            forall|slice: &'b mut [T], output: (usize, R)| f.ensures((slice,), output) ==> output.0 <= slice@.len(),
        ensures final(self).valid(),
            final(self).storage_view().len() == old(self).storage_view().len(),
            result.0 <= old(self).dequeue_count(usize::MAX as int),
            final(self).view().len() == old(self).view().len() - result.0,
            final(self).view().subrange(old(self).dequeue_count(usize::MAX as int) - result.0, final(self).view().len() as int)
                == old(self).view().subrange(old(self).dequeue_count(usize::MAX as int), old(self).view().len() as int),
    {
        let _capacity = self.capacity();
        let max_size = { let a = self.len(); let b = _capacity - self.read_at; if a < b { a } else { b } };
        let (size, result) = f(&mut self.storage[self.read_at..self.read_at + max_size]);
        assert!(size <= max_size);
        self.read_at = if _capacity > 0 {
            let until_end = _capacity - self.read_at;
            if size < until_end { self.read_at + size } else { size - until_end }
        } else {
            0
        };
        self.length -= size;
        (size, result)
    }
}
impl<'a, T: 'a> RingBuffer<'a, T> {
    /// Clear the ring buffer and invoke Resettable::reset on every storage element.
    /// Resettable currently has no value-level reset predicate; this contract
    /// guarantees the empty queue and stable capacity, not a particular reset value.
    pub fn reset(&mut self)
    where T: Resettable,
        requires old(self).valid(),
        ensures final(self).valid(), final(self).view() == Seq::<T>::empty(),
            final(self).storage_view().len() == old(self).storage_view().len(),
    {
        let _capacity = self.capacity();
        self.clear();
        assert(self.view().len() == 0);
        assert(self.view().len() == self.length);
        assert(self.length == 0);
        let mut i = 0;
        while i < _capacity
            invariant self.valid(), self.length == 0,
                self.storage@.len() == _capacity, i <= _capacity,
            decreases _capacity - i,
        {
            self.storage[i].reset();
            i += 1;
        }
    }
}

#[cfg(verus_keep_ghost)]
impl<'a, T: 'a> vstd::std_specs::convert::FromSpecImpl<ManagedSlice<'a, T>> for RingBuffer<'a, T> {
    open spec fn obeys_from_spec() -> bool { true }
    closed spec fn from_spec(storage: ManagedSlice<'a, T>) -> Self {
        Self { storage, read_at: 0, length: 0 }
    }
}
impl<'a, T: 'a> From<ManagedSlice<'a, T>> for RingBuffer<'a, T> {
    fn from(storage: ManagedSlice<'a, T>) -> (result: Self)
        ensures result.valid(), result.view() == Seq::<T>::empty(), result.storage_view() == storage@,
    {
        Self { storage, read_at: 0, length: 0 }
    }
}
#[cfg(verus_keep_ghost)]
fn check_fifo_wraparound() {
    let mut storage = [0u8; 4];
    let mut queue = RingBuffer::new(&mut storage[..]);
    let capacity = queue.capacity();
    assert(capacity == 4);
    let count = queue.enqueue_slice(&[10u8, 20, 30]);
    assert(count == 3);
    let mut first = [0u8; 2];
    let count = queue.dequeue_slice(&mut first);
    assert(count == 2);
    assert(first@ == seq![10u8, 20]);
    let count = queue.enqueue_slice(&[40u8, 50, 60]);
    assert(count == 3);
    let mut rest = [0u8; 4];
    let count = queue.dequeue_slice(&mut rest);
    assert(count == 4);
    assert(rest@ == seq![30u8, 40, 50, 60]);
    let empty = queue.is_empty();
    assert(empty);
}
} // verus!
