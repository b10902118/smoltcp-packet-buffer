// Some of the functions in ring buffer is marked as #[must_use]. It notes that
// these functions may have side effects, and it's implemented by [RFC 1940].
// [RFC 1940]: https://github.com/rust-lang/rust/issues/43302

use core::cmp;
use crate::managed::ManagedSlice;

use crate::storage::Resettable;

use super::{Empty, Full};

use vstd::prelude::*;

verus! {

/// `x % m` for `0 <= x < 2m`, without nonlinear arithmetic.
proof fn lemma_mod_2m(x: int, m: int)
    requires
        0 < m,
        0 <= x < 2 * m,
    ensures
        x % m == if x < m { x } else { x - m },
{
    if x < m {
        vstd::arithmetic::div_mod::lemma_small_mod(x as nat, m as nat);
    } else {
        vstd::arithmetic::div_mod::lemma_small_mod((x - m) as nat, m as nat);
        vstd::arithmetic::div_mod::lemma_mod_sub_multiples_vanish(x, m);
    }
}

/// Rotate `s` left by `k`: the first `k` elements move to the back.
pub open spec fn rotate<A>(s: Seq<A>, k: int) -> Seq<A> {
    s.skip(k) + s.take(k)
}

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

// ---------------------------------------------------------------------------
// Specification
// ---------------------------------------------------------------------------
impl<'a, T: 'a> RingBuffer<'a, T> {
    /// Number of slots in the backing storage.
    pub closed spec fn cap(&self) -> nat {
        self.storage@.len()
    }

    /// Physical storage index of ring position `i` (for `0 <= i <= cap`).
    /// This is `(read_at + i) % cap`, written without `%`.
    pub closed spec fn phys(&self, i: int) -> int {
        if self.read_at + i < self.cap() {
            self.read_at + i
        } else {
            self.read_at + i - self.cap() //what if read_at is two times of self.cap()
        }
    }

    /// Every slot, starting at the read pointer: positions `[0, len)` are the
    /// queued elements, positions `[len, cap)` are the free (unallocated) slots.
    pub closed spec fn ring(&self) -> Seq<T> {
        Seq::new(self.cap(), |i: int| self.storage@[self.phys(i)])
    }

    /// The queue contents, oldest first.
    pub closed spec fn view(&self) -> Seq<T> {
        Seq::new(self.length as nat, |i: int| self.storage@[self.phys(i)])
    }

    /// Well-formedness invariant.
    pub closed spec fn wf(&self) -> bool {
        &&& self.length <= self.cap()
        &&& if self.cap() == 0 { self.read_at == 0 } else { self.read_at < self.cap() }
        // Rust guarantees this for every non-zero-sized `T`; see `new`.
        &&& self.cap() <= isize::MAX
    }

    /// What `contiguous_window` returns: free slots after the tail before the
    /// storage wraps around.
    pub closed spec fn contig_free(&self) -> nat {
        if self.cap() == 0 {
            0
        } else {
            let a = (self.cap() - self.length) as nat; //data has wrapped
            let b = (self.cap() - self.phys(self.length as int)) as nat; //data doesn't wrap
            if a < b { a } else { b }
        }
    }

    /// How many slots `enqueue_many_with` hands to its closure. When the buffer
    /// is empty it first resets `read_at` to 0, so it offers every slot;
    /// otherwise it offers `contig_free()`.
    pub closed spec fn enqueue_window(&self) -> nat {
        if self.length == 0 {
            self.cap()
        } else {
            self.contig_free()
        }
    }

    /// How many slots `dequeue_many_with` hands to its closure: queued
    /// elements from the head up to the physical end of storage.
    pub closed spec fn dequeue_window(&self) -> nat {
        let a = self.length as nat;
        let b = (self.cap() - self.read_at) as nat;
        if a < b { a } else { b }
    }

    /// How many queued elements `get_allocated` can return starting at queue
    /// position `offset` (`offset <= len`): up to the end of the queue or the
    /// physical end of storage, whichever comes first.
    pub closed spec fn alloc_contig(&self, offset: int) -> nat {
        if self.cap() == 0 {
            0
        } else {
            let a = (self.length - offset) as nat;
            let b = (self.cap() - self.phys(offset)) as nat;
            if a < b { a } else { b }
        }
    }

    /// Facts about the specification that clients can use.
    pub proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            self.view().len() <= self.cap(),
            self.ring().len() == self.cap(),
            self.view() == self.ring().take(self.view().len() as int),
            self.contig_free() <= self.cap() - self.view().len(),
            self.cap() <= isize::MAX,
            // what `enqueue_many_with` offers, in terms clients can see
            self.view().len() > 0 ==> self.enqueue_window() == self.contig_free(),
            self.view().len() == 0 ==> self.enqueue_window() == self.cap(),
            self.enqueue_window() <= self.cap() - self.view().len(),
    {
        assert(self.view() =~= self.ring().take(self.view().len() as int));
    }
}

// ---------------------------------------------------------------------------
// Core state
// ---------------------------------------------------------------------------
impl<'a, T: 'a> RingBuffer<'a, T> {
    /// Create a ring buffer with the given storage.
    ///
    /// During creation, every element in `storage` is reset.
    ///
    /// Verifies: the new buffer is well-formed and empty.
    pub fn new<S>(storage: S) -> (r: RingBuffer<'a, T>)
    where
        S: Into<ManagedSlice<'a, T>>,
        ensures
            r.wf(),
            r.view() == Seq::<T>::empty(),
    {
        let r = RingBuffer {
            storage: storage.into(),
            read_at: 0,
            length: 0,
        };
        proof {
            // TRUSTED (the only assumption in this file): a slice of a
            // non-zero-sized `T` has at most `isize::MAX` elements. Verus has no
            // axiom for this. It is false only for zero-sized `T` with more than
            // `isize::MAX` slots, where `read_at + length` can overflow.
            assume(r.storage@.len() <= isize::MAX);
        }
        assert(r.view() =~= Seq::<T>::empty());
        r
    }

    /// Clear the ring buffer.
    ///
    /// Verifies: the buffer becomes empty, capacity is unchanged.
    pub fn clear(&mut self)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).cap() == old(self).cap(),
            final(self).view() == Seq::<T>::empty(),
            // `read_at` is reset, so the whole storage is one contiguous run
            final(self).contig_free() == final(self).cap(),
    {
        self.read_at = 0;
        self.length = 0;
        assert(self.view() =~= Seq::<T>::empty());
    }

    /// Return the maximum number of elements in the ring buffer.
    ///
    /// Verifies: returns the number of slots.
    pub fn capacity(&self) -> (r: usize)
        ensures
            r == self.cap(),
    {
        self.storage.as_slice().len()
    }

    /// Clear the ring buffer, and reset every element.
    ///
    /// Verifies: the buffer becomes empty, capacity is unchanged, and every
    /// slot satisfies `T::is_reset()` (the spec of `Resettable::reset`).
    /// (Port note: upstream uses `iter_mut()`; this is the same loop by index.)
    pub fn reset(&mut self)
    where
        T: Resettable,
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).cap() == old(self).cap(),
            final(self).view() == Seq::<T>::empty(),
            forall|i: int| 0 <= i < final(self).cap() ==> #[trigger] final(self).ring()[i].is_reset(),
    {
        self.clear();
        let storage = self.storage.as_mut_slice();
        let n = storage.len();
        let mut i: usize = 0;
        while i < n
            invariant
                n == storage@.len(),
                i <= n,
                // every slot before `i` has been reset, and stays reset
                forall|j: int| 0 <= j < i ==> #[trigger] storage@[j].is_reset(),
            decreases n - i,
        {
            storage[i].reset();
            i += 1;
        }
    }

    /// Return the current number of elements in the ring buffer.
    ///
    /// Verifies: returns the queue length.
    pub fn len(&self) -> (r: usize)
        ensures
            r == self.view().len(),
    {
        self.length
    }

    /// Return the number of elements that can be added to the ring buffer.
    ///
    /// Verifies: returns the number of free slots (no underflow).
    pub fn window(&self) -> (r: usize)
        requires
            self.wf(),
        ensures
            r == self.cap() - self.view().len(),
    {
        self.capacity() - self.len()
    }

    /// Return the largest number of elements that can be added to the buffer
    /// without wrapping around (i.e. in a single `enqueue_many` call).
    ///
    /// Verifies: returns `contig_free()`, which is at most `window()`.
    pub fn contiguous_window(&self) -> (r: usize)
        requires
            self.wf(),
        ensures
            r == self.contig_free(),
            r <= self.cap() - self.view().len(),
    {
        cmp::min(self.window(), self.capacity() - self.get_idx(self.length))
    }

    /// Query whether the buffer is empty.
    ///
    /// Verifies: true iff the queue is empty.
    pub fn is_empty(&self) -> (r: bool)
        ensures
            r == (self.view().len() == 0),
    {
        self.len() == 0
    }

    /// Query whether the buffer is full.
    ///
    /// Verifies: true iff every slot is in use.
    pub fn is_full(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == (self.view().len() == self.cap()),
    {
        self.window() == 0
    }

    /// Shorthand for `(self.read + idx) % self.capacity()` with an
    /// additional check to ensure that the capacity is not zero.
    ///
    /// Verifies: no overflow or division by zero; for `idx <= cap` the result
    /// is the physical index of ring position `idx`.
    fn get_idx(&self, idx: usize) -> (r: usize)
        requires
            self.wf(),
            self.read_at + idx <= usize::MAX,
        ensures
            self.cap() == 0 ==> r == 0,
            self.cap() > 0 ==> r == (self.read_at + idx) % (self.cap() as int),
            self.cap() > 0 ==> r < self.cap(),
            self.cap() > 0 && idx <= self.cap() ==> r == self.phys(idx as int),
    {
        let len = self.capacity();
        if len > 0 {
            proof {
                if idx <= len {
                    lemma_mod_2m(self.read_at + idx, len as int);
                }
            }
            (self.read_at + idx) % len
        } else {
            0
        }
    }

    /// Shorthand for `(self.read + idx) % self.capacity()` with no
    /// additional checks to ensure that the capacity is not zero.
    ///
    /// Verifies: the caller guarantees capacity > 0, so there is no division by
    /// zero; the result is the physical index of ring position `idx`.
    fn get_idx_unchecked(&self, idx: usize) -> (r: usize)
        requires
            self.wf(),
            self.cap() > 0, //move the check to requires
            idx <= self.cap(),
        ensures
            r == self.phys(idx as int),
            r < self.cap(),
    {
        proof {
            lemma_mod_2m(self.read_at + idx, self.cap() as int);
        }
        (self.read_at + idx) % self.capacity()
    }
}

// ---------------------------------------------------------------------------
// Discrete interface
// ---------------------------------------------------------------------------

/// This is the "discrete" ring buffer interface: it operates with single elements,
/// and boundary conditions (empty/full) are errors.
impl<'a, T: 'a> RingBuffer<'a, T> {
    /// Call `f` with a single buffer element, and enqueue the element if `f`
    /// returns successfully, or return `Err(Full)` if the buffer is full.
    ///
    /// Verifies: no overflow, out-of-bounds index, or division by zero.
    /// If full: returns `Err(Full)` and nothing changes.
    /// Otherwise: returns `Ok`; `f` may only change the first free slot (queue
    /// position `len`), every other slot keeps its value, and if `f` returned
    /// `Ok` the queue becomes the old queue with that slot's final value pushed
    /// on the end (otherwise the queue is unchanged).
    /// It also links the result to the closure: `f` was called with a reference
    /// to that slot, `f`'s own postcondition held for that call, and the
    /// reference's final value is the slot's final value. Callers use this to
    /// combine what their closure promises with what the buffer did.
    /// Capacity never changes and the buffer stays well-formed.
    pub fn enqueue_one_with<'b, R, E, F>(&'b mut self, f: F) -> (r: Result<Result<R, E>, Full>)
    where
        F: FnOnce(&'b mut T) -> Result<R, E>,
        requires
            old(self).wf(),
            forall|e: &'b mut T| #[trigger] f.requires((e,)),
        ensures
            final(self).wf(),
            final(self).cap() == old(self).cap(),
            old(self).view().len() == old(self).cap() ==> {
                &&& r is Err
                &&& final(self).ring() == old(self).ring()
                &&& final(self).view() == old(self).view()
            },
            old(self).view().len() < old(self).cap() ==> {
                let len = old(self).view().len() as int;
                let v = final(self).ring()[len];  // what ends up in the slot
                &&& r is Ok
                // only the slot at queue position `len` changed
                &&& final(self).ring() == old(self).ring().update(len, v)
                // the slot's value is enqueued iff `f` returned `Ok`
                &&& final(self).view() == if r->Ok_0 is Ok {
                    old(self).view().push(v)
                } else {
                    old(self).view()
                }
                // link to the closure: `f` got a reference to this slot, its
                // postcondition held, and its final value is the slot's
                &&& exists|e: &'b mut T| {
                    &&& *e == old(self).ring()[len]
                    &&& #[trigger] f.ensures((e,), r->Ok_0)
                    &&& *final(e) == v
                }
            },
    {
        if self.is_full() {
            return Err(Full);
        }

        let ghost old_self = *self;
        let ghost fin = *final(self);
        let index = self.get_idx_unchecked(self.length);
        // Pass the borrow inline: naming it (`let e = ...; f(e)`) makes the
        // call reborrow it, and then `f.ensures` isn't known for `e` itself.
        // Verus can't use the `DerefMut` impl, so go through `as_mut_slice`.
        let res = f(&mut self.storage.as_mut_slice()[index]);
        if res.is_ok() {
            self.length += 1;
        }
        proof {
            let len = old_self.length as int;
            // The reference passed to `f` is unnamed; name it with `choose`.
            assert(exists|e: &'b mut T| #[trigger] f.ensures((e,), res)
                && *e == old_self.storage@[index as int]
                && fin.storage@ == old_self.storage@.update(index as int, *final(e))); 
            let e = choose|e: &'b mut T| #[trigger] f.ensures((e,), res)
                && *e == old_self.storage@[index as int]
                && fin.storage@ == old_self.storage@.update(index as int, *final(e));
            let v = *final(e); //v = what is enqueued
            // `index` is the physical slot of queue position `len`, so `e`
            // pointed at ring position `len`, and only that position changes.
            assert(*e == old_self.ring()[len]);
            assert(fin.ring() =~= old_self.ring().update(len, v));
            if res is Ok {
                assert(fin.view() =~= old_self.view().push(v));
            } else {
                assert(fin.view() =~= old_self.view());
            }
        }
        Ok(res)
    }

    /// Enqueue a single element into the buffer, and return a reference to it,
    /// or return `Err(Full)` if the buffer is full.
    ///
    /// This function is a shortcut for `ring_buf.enqueue_one_with(Ok)`.
    /// (Port note: Verus can't use the `Ok` constructor as a function value,
    /// so it is written as the equivalent closure. The lifetime is written out
    /// so the closure can name it; the signature is the same as upstream's.)
    ///
    /// Verifies: if full, returns `Err(Full)` and nothing changes. Otherwise
    /// returns `Ok` with a reference to the first free slot (it starts out
    /// holding that slot's old contents); only that slot can change, and
    /// whatever the caller has written through the reference when done with it
    /// becomes the new last element of the queue.
    pub fn enqueue_one<'b>(&'b mut self) -> (r: Result<&'b mut T, Full>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).cap() == old(self).cap(),
            old(self).view().len() == old(self).cap() ==> {
                &&& r is Err
                &&& final(self).ring() == old(self).ring()
                &&& final(self).view() == old(self).view()
            },//when the buffer is not full:
            old(self).view().len() < old(self).cap() ==> {
                let len = old(self).view().len() as int;
                &&& r is Ok
                &&& *(r->Ok_0) == old(self).ring()[len]
                &&& final(self).ring() == old(self).ring().update(len, *final(r->Ok_0))
                &&& final(self).view() == old(self).view().push(*final(r->Ok_0))
            },
    {
        self.enqueue_one_with(
            // Same as `Ok`: always succeeds and hands back the slot reference.
            |e: &'b mut T| -> (ret: Result<&'b mut T, Full>)//e is the mut ref given to this f
                ensures
                    ret is Ok, //always returns ok
                    *(ret->Ok_0) == *old(e), //returned reference currenty points to same value e
                    *final(ret->Ok_0) == *final(e), //after returned reference is updated, it has same value as e.
                { Ok(e) },
        )?
    }

    /// Call `f` with a single buffer element, and dequeue the element if `f`
    /// returns successfully, or return `Err(Empty)` if the buffer is empty.
    ///
    /// Verifies: if empty, nothing changes and `Err(Empty)` is returned.
    /// Otherwise `f` gets the oldest element; it is popped iff `f` returned
    /// `Ok`, and otherwise stays at the front with whatever `f` wrote to it.
    pub fn dequeue_one_with<'b, R, E, F>(&'b mut self, f: F) -> (r: Result<Result<R, E>, Empty>)
    where
        F: FnOnce(&'b mut T) -> Result<R, E>,
        requires
            // No `cap != 0` needed: `wf()` gives `length <= cap`, so `cap == 0`
            // means empty, and we return before `get_idx_unchecked`.
            old(self).wf(),
            forall|e: &'b mut T| #[trigger] f.requires((e,)),
        ensures
            final(self).wf(),
            final(self).cap() == old(self).cap(),
            old(self).view().len() == 0 ==> {
                &&& r is Err
                &&& final(self).ring() == old(self).ring()
                &&& final(self).view() == old(self).view()
            },
            old(self).view().len() > 0 ==> {
                let cap = old(self).cap() as int;
                &&& r is Ok
                &&& if r->Ok_0 is Ok {
                    // popped: the head slot moves to the back of the ring
                    // (read_at advanced), and only that slot can have changed
                    &&& final(self).view() == old(self).view().skip(1)
                    &&& final(self).ring() == rotate(old(self).ring(), 1).update(cap - 1, final(self).ring()[cap - 1])
                } else {
                    // not popped: the head stays, holding whatever `f` wrote
                    &&& final(self).view() == old(self).view().update(0, final(self).view()[0])
                    &&& final(self).ring() == old(self).ring().update(0, final(self).ring()[0])
                }
                // link to the closure: `f` got a reference to the head
                // element, its postcondition held, and its final value is
                // what that slot ends up holding
                &&& exists|e: &'b mut T| {
                    &&& *e == old(self).view()[0]
                    &&& #[trigger] f.ensures((e,), r->Ok_0)
                    &&& *final(e) == if r->Ok_0 is Ok {
                        final(self).ring()[cap - 1]//head wrapped around and is now the last slot
                    } else {
                        final(self).ring()[0]
                    }
                }
            },
    {
        if self.is_empty() {
            return Err(Empty);
        }

        let ghost old_self = *self;
        let ghost fin = *final(self);
        let next_at = self.get_idx_unchecked(1);
        // Passed inline so `f.ensures` is known for the reference (see
        // `enqueue_one_with`); `as_mut_slice` because Verus can't use `DerefMut`.
        let res = f(&mut self.storage.as_mut_slice()[self.read_at]);

        if res.is_ok() {
            self.length -= 1;
            self.read_at = next_at;
        }
        proof {
            let ra = old_self.read_at as int;
            let cap = old_self.cap() as int;
            // Name the reference passed to `f`.
            assert(exists|e: &'b mut T| #[trigger] f.ensures((e,), res)
                && *e == old_self.storage@[ra]
                && fin.storage@ == old_self.storage@.update(ra, *final(e)));
            let e = choose|e: &'b mut T| #[trigger] f.ensures((e,), res)
                && *e == old_self.storage@[ra]
                && fin.storage@ == old_self.storage@.update(ra, *final(e));
            let v = *final(e);
            // The head of the queue is physical slot `read_at`.
            assert(old_self.phys(0) == ra);
            assert(*e == old_self.view()[0]);
            if res is Ok {
                assert(fin.ring() =~= rotate(old_self.ring(), 1).update(cap - 1, v));
                assert(fin.view() =~= old_self.view().skip(1));
            } else {
                assert(fin.ring() =~= old_self.ring().update(0, v));
                assert(fin.view() =~= old_self.view().update(0, v));
            }
        }
        Ok(res)
    }

    /// Dequeue an element from the buffer, and return a reference to it,
    /// or return `Err(Empty)` if the buffer is empty.
    ///
    /// This function is a shortcut for `ring_buf.dequeue_one_with(Ok)`.
    pub fn dequeue_one<'b>(&'b mut self) -> (r: Result<&'b mut T, Empty>)
    requires
        old(self).wf(),
    ensures
        final(self).wf(),
        final(self).cap() == old(self).cap(),
        old(self).view().len() == 0 ==> {
            &&& r is Err
            &&& final(self).ring() == old(self).ring()
            &&& final(self).view() == old(self).view()
        },
        old(self).view().len() > 0 ==>{
            let cap = old(self).cap() as int;
            &&& r is Ok
            &&& *(r->Ok_0) == old(self).ring()[0]
            &&& final(self).ring() == rotate(old(self).ring(), 1).update(cap - 1, *final(r->Ok_0))
            &&& final(self).view() == old(self).view().skip(1)
        }
    {
        self.dequeue_one_with(
            |e: &'b mut T| -> (ret: Result<&'b mut T, Empty>)//e is the mut ref given to this f
                ensures
                    ret is Ok, //always returns ok
                    *(ret->Ok_0) == *old(e), //returned reference currenty points to same value e
                    *final(ret->Ok_0) == *final(e), //after returned reference is updated, it has same value as e.
                { Ok(e) },
        )?
    }
}

// ---------------------------------------------------------------------------
// Continuous interface (verified part)
// ---------------------------------------------------------------------------

/// This is the "continuous" ring buffer interface: it operates with element slices,
/// and boundary conditions (empty/full) simply result in empty slices.
impl<'a, T: 'a> RingBuffer<'a, T> {
    /// Call `f` with the largest contiguous slice of unallocated buffer elements,
    /// and enqueue the amount of elements returned by `f`.
    ///
    /// # Panics
    /// This function panics if the amount of elements returned by `f` is larger
    /// than the size of the slice passed into it.
    ///
    /// Verifies: no overflow, out-of-bounds slice, or panic (the documented
    /// panic becomes a requirement on `f`). `f` gets a slice of
    /// `enqueue_window()` free slots, all contiguous in storage. If `f` returns
    /// `size`, the queue grows by `size`: the already-queued elements are
    /// unchanged, and the new ones are the first `size` elements `f` (and anyone
    /// holding a borrow from its result) left in the slice.
    /// Capacity never changes and the buffer stays well-formed.
    /// (Not specified: what the free slots hold afterwards.)
    pub fn enqueue_many_with<'b, R, F>(&'b mut self, f: F) -> (r: (usize, R))
    where
        F: FnOnce(&'b mut [T]) -> (usize, R),
        requires
            old(self).wf(),
            forall|buf: &'b mut [T]| #[trigger] f.requires((buf,)),
            // The documented panic: `f` must not claim more than it was given.
            forall|buf: &'b mut [T], ret: (usize, R)|
                #[trigger] f.ensures((buf,), ret) ==> ret.0 <= (*buf)@.len(),
        ensures
            final(self).wf(),
            final(self).cap() == old(self).cap(),
            r.0 <= old(self).enqueue_window(),
            old(self).enqueue_window() <= old(self).cap() - old(self).view().len(),
            final(self).view().len() == old(self).view().len() + r.0,
            // if `f` used the whole window, the next window is all the
            // remaining free space (the write position wrapped to slot 0, or
            // the buffer is full)
            r.0 == old(self).enqueue_window() ==>
                final(self).enqueue_window() == final(self).cap() - final(self).view().len(),
            // already-queued elements are untouched
            final(self).view().take(old(self).view().len() as int) == old(self).view(),
            // link to the closure: `f` got a slice of `enqueue_window()` slots,
            // its postcondition held, and the new elements are the first
            // `r.0` it left in that slice
            exists|buf: &'b mut [T]| {
                &&& (*buf)@.len() == old(self).enqueue_window()
                &&& #[trigger] f.ensures((buf,), r)
                &&& final(self).view().skip(old(self).view().len() as int)
                    == (*final(buf))@.take(r.0 as int)
            },
    {
        let ghost old_self = *self;
        let ghost fin = *final(self);

        if self.length == 0 {
            // Ring is currently empty. Reset `read_at` to optimize
            // for contiguous space.
            self.read_at = 0;
        }
        let ghost mid = *self;

        let write_at = self.get_idx(self.length);
        let max_size = self.contiguous_window();
        proof {
            // The slice `write_at..write_at + max_size` stays inside storage.
            assert(max_size == old_self.enqueue_window());
            assert(write_at + max_size <= mid.cap());
        }
        // Passed inline so `f.ensures` is known for the slice (see
        // `enqueue_one_with`); `as_mut_slice` because Verus can't use `DerefMut`.
        let (size, result) = f(&mut self.storage.as_mut_slice()[write_at..write_at + max_size]);
        assert!(size <= max_size);
        self.length += size;
        proof {
            let len = old_self.length as int;
            let cap = mid.cap() as int;
            let w = write_at as int;
            let m = max_size as int;
            // Name the slice passed to `f`.
            assert(exists|buf: &'b mut [T]| #[trigger] f.ensures((buf,), (size, result))
                && (*buf)@ == mid.storage@.subrange(w, w + m)
                && fin.storage@ == mid.storage@.subrange(0, w) + (*final(buf))@
                    + mid.storage@.subrange(w + m, cap));
            let buf = choose|buf: &'b mut [T]| #[trigger] f.ensures((buf,), (size, result))
                && (*buf)@ == mid.storage@.subrange(w, w + m)
                && fin.storage@ == mid.storage@.subrange(0, w) + (*final(buf))@
                    + mid.storage@.subrange(w + m, cap);
            let nb = (*final(buf))@;
            assert(mid.view() =~= old_self.view());
            // Queued elements sit outside the written range, so they're unchanged.
            assert(fin.view().take(len) =~= old_self.view());
            // Position `len + j` is physical slot `w + j`, i.e. `nb[j]`.
            assert(fin.view().skip(len) =~= nb.take(size as int));
        }
        (size, result)
    }

    /// Enqueue a slice of elements up to the given size into the buffer,
    /// and return a reference to them.
    ///
    /// This function may return a slice smaller than the given size
    /// if the free space in the buffer is not contiguous.
    ///
    /// Verifies: returns `min(size, enqueue_window())` free slots, and
    /// whatever the caller has written into them when done becomes the new
    /// end of the queue. Capacity never changes and the buffer stays
    /// well-formed.
    #[must_use]
    pub fn enqueue_many<'b>(&'b mut self, size: usize) -> (r: &'b mut [T])
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).cap() == old(self).cap(),
            r@.len() == if size < old(self).enqueue_window() {
                size as nat
            } else {
                old(self).enqueue_window()
            },
            r@.len() <= old(self).cap() - old(self).view().len(),
            final(self).view() == old(self).view() + (*final(r))@,
            // if the whole window was taken, the next window is all the
            // remaining free space
            r@.len() == old(self).enqueue_window() ==>
                final(self).enqueue_window() == final(self).cap() - final(self).view().len(),
    {
        let ghost old_self = *self;
        let ghost fin = *final(self);
        // (Port note: upstream returns `self.enqueue_many_with(..).1`
        // directly; it's bound to `res` here so the proof can use it.)
        let f = |buf: &'b mut [T]| -> (ret: (usize, &'b mut [T]))
            ensures
                ret.0 == if size < (*old(buf))@.len() { size as nat } else { (*old(buf))@.len() },
                (*ret.1)@.len() == ret.0,
                (*final(ret.1))@.len() == ret.0,
                // the rest of `buf` is unchanged; its first `ret.0`
                // elements are whatever is written through `ret.1`
                (*final(buf))@ == (*final(ret.1))@ + (*old(buf))@.skip(ret.0 as int),
            {
                let size = cmp::min(size, buf.len());
                (size, &mut buf[..size])
            };
        let res = self.enqueue_many_with(f);
        proof {
            let len = old_self.view().len() as int;
            // Name the slice `enqueue_many_with` gave to `f`.
            let buf = choose|buf: &'b mut [T]| {
                &&& (*buf)@.len() == old_self.enqueue_window()
                &&& #[trigger] f.ensures((buf,), res)
                &&& fin.view().skip(len) == (*final(buf))@.take(res.0 as int)
            };
            let nr = (*final(res.1))@;
            // The new part of the queue is exactly what's written through `res.1`.
            assert(fin.view().skip(len) =~= nr);
            assert(fin.view() =~= fin.view().take(len) + fin.view().skip(len));
        }
        res.1
    }

    /// Call `f` with the largest contiguous slice of allocated buffer elements,
    /// and dequeue the amount of elements returned by `f`.
    ///
    /// # Panics
    /// This function panics if the amount of elements returned by `f` is larger
    /// than the size of the slice passed into it.
    ///
    /// Verifies: no overflow, out-of-bounds slice, division by zero, or panic
    /// (the documented panic becomes a requirement on `f`). `f` gets the first
    /// `dequeue_window()` queued elements (contiguous in storage). If `f`
    /// returns `size`, the first `size` elements are dequeued; the rest stay
    /// queued, including any changes `f` made to the ones it was given.
    /// Capacity never changes and the buffer stays well-formed.
    pub fn dequeue_many_with<'b, R, F>(&'b mut self, f: F) -> (r: (usize, R))
    where
        F: FnOnce(&'b mut [T]) -> (usize, R),
        requires
            old(self).wf(),
            forall|buf: &'b mut [T]| #[trigger] f.requires((buf,)),
            // The documented panic: `f` must not claim more than it was given.
            forall|buf: &'b mut [T], ret: (usize, R)|
                #[trigger] f.ensures((buf,), ret) ==> ret.0 <= (*buf)@.len(),
        ensures
            final(self).wf(),
            final(self).cap() == old(self).cap(),
            r.0 <= old(self).dequeue_window(),
            old(self).dequeue_window() <= old(self).view().len(),
            final(self).view().len() == old(self).view().len() - r.0,
            // link to the closure: `f` got the first `dequeue_window()`
            // queued elements, its postcondition held, and the queue is now
            // what `f` left in that slice plus the rest, minus the first `r.0`
            exists|buf: &'b mut [T]| {
                let m = old(self).dequeue_window() as int;
                &&& (*buf)@ == old(self).view().take(m)
                &&& #[trigger] f.ensures((buf,), r)
                &&& final(self).view()
                    == ((*final(buf))@ + old(self).view().skip(m)).skip(r.0 as int)
            },
    {
        let ghost old_self = *self;
        let ghost fin = *final(self);

        let capacity = self.capacity();
        let max_size = cmp::min(self.len(), capacity - self.read_at);
        // Passed inline so `f.ensures` is known for the slice (see
        // `enqueue_one_with`); `as_mut_slice` because Verus can't use `DerefMut`.
        let (size, result) = f(&mut self.storage.as_mut_slice()[self.read_at..self.read_at + max_size]);
        assert!(size <= max_size);
        proof {
            if capacity > 0 {
                lemma_mod_2m(old_self.read_at + size, capacity as int);
            }
        }
        self.read_at = if capacity > 0 {
            (self.read_at + size) % capacity
        } else {
            0
        };
        self.length -= size;
        proof {
            let ra = old_self.read_at as int;
            let cap = old_self.cap() as int;
            let m = max_size as int;
            // Name the slice passed to `f`.
            assert(exists|buf: &'b mut [T]| #[trigger] f.ensures((buf,), (size, result))
                && (*buf)@ == old_self.storage@.subrange(ra, ra + m)
                && fin.storage@ == old_self.storage@.subrange(0, ra) + (*final(buf))@
                    + old_self.storage@.subrange(ra + m, cap));
            let buf = choose|buf: &'b mut [T]| #[trigger] f.ensures((buf,), (size, result))
                && (*buf)@ == old_self.storage@.subrange(ra, ra + m)
                && fin.storage@ == old_self.storage@.subrange(0, ra) + (*final(buf))@
                    + old_self.storage@.subrange(ra + m, cap);
            let nb = (*final(buf))@;
            // The first `m` queued elements are physical slots `ra..ra + m`.
            assert((*buf)@ =~= old_self.view().take(m));
            assert(fin.view() =~= (nb + old_self.view().skip(m)).skip(size as int));
        }
        (size, result)
    }

    /// Dequeue a slice of elements up to the given size from the buffer,
    /// and return a reference to them.
    ///
    /// This function may return a slice smaller than the given size
    /// if the allocated space in the buffer is not contiguous.
    ///
    /// Verifies: returns the first `min(size, dequeue_window())` queued
    /// elements and dequeues exactly those; the rest of the queue is
    /// unchanged. Capacity never changes and the buffer stays well-formed.
    #[must_use]
    pub fn dequeue_many<'b>(&'b mut self, size: usize) -> (r: &'b mut [T])
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).cap() == old(self).cap(),
            r@.len() == if size < old(self).dequeue_window() {
                size as nat
            } else {
                old(self).dequeue_window()
            },
            r@.len() <= old(self).view().len(),
            r@ == old(self).view().take(r@.len() as int),
            final(self).view() == old(self).view().skip(r@.len() as int),
    {
        let ghost old_self = *self;
        let ghost fin = *final(self);
        // (Port note: upstream returns `self.dequeue_many_with(..).1`
        // directly; it's bound to `res` here so the proof can use it.)
        let f = |buf: &'b mut [T]| -> (ret: (usize, &'b mut [T]))
            ensures
                ret.0 == if size < (*old(buf))@.len() { size as nat } else { (*old(buf))@.len() },
                (*ret.1)@ == (*old(buf))@.take(ret.0 as int),
                (*final(ret.1))@.len() == ret.0,
                // the rest of `buf` is unchanged; its first `ret.0`
                // elements are whatever is written through `ret.1`
                (*final(buf))@ == (*final(ret.1))@ + (*old(buf))@.skip(ret.0 as int),
            {
                let size = cmp::min(size, buf.len());
                (size, &mut buf[..size])
            };
        let res = self.dequeue_many_with(f);
        proof {
            let n = res.0 as int;
            let m = old_self.dequeue_window() as int;
            // Name the slice `dequeue_many_with` gave to `f`.
            let buf = choose|buf: &'b mut [T]| {
                &&& (*buf)@ == old_self.view().take(m)
                &&& #[trigger] f.ensures((buf,), res)
                &&& fin.view() == ((*final(buf))@ + old_self.view().skip(m)).skip(n)
            };
            // What `f` left in its slice was the returned part (length `n`)
            // followed by the unchanged rest, so skipping `n` leaves the old
            // queue minus its first `n` elements.
            assert(fin.view() =~= old_self.view().skip(n));
        }
        res.1
    }
}

// ---------------------------------------------------------------------------
// Random-access interface (verified part)
// ---------------------------------------------------------------------------

/// This is the "random access" ring buffer interface: it operates with element slices,
/// and allows to access elements of the buffer that are not adjacent to its head or tail.
impl<'a, T: 'a> RingBuffer<'a, T> {
    /// Return the largest contiguous slice of allocated buffer elements starting
    /// at the given offset past the first allocated element, and up to the given size.
    ///
    /// Verifies: no overflow or out-of-bounds slice. If `offset` is past the
    /// end of the queue, returns an empty slice. Otherwise returns queued
    /// elements `offset..offset + n`, where `n = min(size, alloc_contig(offset))`.
    /// Requires `offset` small enough that `read_at + offset` can't overflow
    /// (upstream computes it before checking `offset`).
    #[must_use]
    pub fn get_allocated(&self, offset: usize, mut size: usize) -> (r: &[T])
        requires
            self.wf(),
            offset <= usize::MAX - self.cap(),
        ensures
            offset > self.view().len() ==> r@.len() == 0,
            offset <= self.view().len() ==> {
                &&& r@.len() == if size < self.alloc_contig(offset as int) {
                    size as nat
                } else {
                    self.alloc_contig(offset as int)
                }
                &&& r@ == self.view().subrange(offset as int, offset + r@.len())
            },
    {
        let start_at = self.get_idx(offset);
        // We can't read past the end of the allocated data.
        if offset > self.length {
            return &mut [];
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

        let r = &self.storage.as_slice()[start_at..start_at + size];
        proof {
            // Queued positions `offset..offset + size` are physical slots
            // `start_at..start_at + size` (no wrap).
            assert(r@ =~= self.view().subrange(offset as int, offset + size));
        }
        r
    }
}

} // verus!

// ---------------------------------------------------------------------------
// Not yet verified (stage 2): plain Rust.
// ---------------------------------------------------------------------------

/// This is the "continuous" ring buffer interface: it operates with element slices,
/// and boundary conditions (empty/full) simply result in empty slices.
impl<'a, T: 'a> RingBuffer<'a, T> {
    /// Enqueue as many elements from the given slice into the buffer as possible,
    /// and return the amount of elements that could fit.
    #[must_use]
    pub fn enqueue_slice(&mut self, data: &[T]) -> usize
    where
        T: Copy,
    {
        let (size_1, data) = self.enqueue_many_with(|buf| {
            let size = cmp::min(buf.len(), data.len());
            buf[..size].copy_from_slice(&data[..size]);
            (size, &data[size..])
        });
        let (size_2, ()) = self.enqueue_many_with(|buf| {
            let size = cmp::min(buf.len(), data.len());
            buf[..size].copy_from_slice(&data[..size]);
            (size, ())
        });
        size_1 + size_2
    }

    /// Dequeue as many elements from the buffer into the given slice as possible,
    /// and return the amount of elements that could fit.
    #[must_use]
    pub fn dequeue_slice(&mut self, data: &mut [T]) -> usize
    where
        T: Copy,
    {
        let (size_1, data) = self.dequeue_many_with(|buf| {
            let size = cmp::min(buf.len(), data.len());
            data[..size].copy_from_slice(&buf[..size]);
            (size, &mut data[size..])
        });
        let (size_2, ()) = self.dequeue_many_with(|buf| {
            let size = cmp::min(buf.len(), data.len());
            data[..size].copy_from_slice(&buf[..size]);
            (size, ())
        });
        size_1 + size_2
    }
}

/// This is the "random access" ring buffer interface: it operates with element slices,
/// and allows to access elements of the buffer that are not adjacent to its head or tail.
impl<'a, T: 'a> RingBuffer<'a, T> {
    /// Return the largest contiguous slice of unallocated buffer elements starting
    /// at the given offset past the last allocated element, and up to the given size.
    #[must_use]
    pub fn get_unallocated(&mut self, offset: usize, mut size: usize) -> &mut [T] {
        let start_at = self.get_idx(self.length + offset);
        // We can't access past the end of unallocated data.
        if offset > self.window() {
            return &mut [];
        }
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

    /// Write as many elements from the given slice into unallocated buffer elements
    /// starting at the given offset past the last allocated element, and return
    /// the amount written.
    #[must_use]
    pub fn write_unallocated(&mut self, offset: usize, data: &[T]) -> usize
    where
        T: Copy,
    {
        let (size_1, offset, data) = {
            let slice = self.get_unallocated(offset, data.len());
            let slice_len = slice.len();
            slice.copy_from_slice(&data[..slice_len]);
            (slice_len, offset + slice_len, &data[slice_len..])
        };
        let size_2 = {
            let slice = self.get_unallocated(offset, data.len());
            let slice_len = slice.len();
            slice.copy_from_slice(&data[..slice_len]);
            slice_len
        };
        size_1 + size_2
    }

    /// Enqueue the given number of unallocated buffer elements.
    ///
    /// # Panics
    /// Panics if the number of elements given exceeds the number of unallocated elements.
    pub fn enqueue_unallocated(&mut self, count: usize) {
        assert!(count <= self.window());
        self.length += count;
    }

    /// Read as many elements from allocated buffer elements into the given slice
    /// starting at the given offset past the first allocated element, and return
    /// the amount read.
    #[must_use]
    pub fn read_allocated(&mut self, offset: usize, data: &mut [T]) -> usize
    where
        T: Copy,
    {
        let (size_1, offset, data) = {
            let slice = self.get_allocated(offset, data.len());
            data[..slice.len()].copy_from_slice(slice);
            (slice.len(), offset + slice.len(), &mut data[slice.len()..])
        };
        let size_2 = {
            let slice = self.get_allocated(offset, data.len());
            data[..slice.len()].copy_from_slice(slice);
            slice.len()
        };
        size_1 + size_2
    }

    /// Dequeue the given number of allocated buffer elements.
    ///
    /// # Panics
    /// Panics if the number of elements given exceeds the number of allocated elements.
    pub fn dequeue_allocated(&mut self, count: usize) {
        assert!(count <= self.len());
        self.length -= count;
        self.read_at = self.get_idx(count);
    }
}

impl<'a, T: 'a> From<ManagedSlice<'a, T>> for RingBuffer<'a, T> {
    fn from(slice: ManagedSlice<'a, T>) -> RingBuffer<'a, T> {
        RingBuffer::new(slice)
    }
}

#[cfg(test)]
mod test {
    use super::*;

    #[test]
    fn test_buffer_length_changes() {
        let mut ring = RingBuffer::new(vec![0; 2]);
        assert!(ring.is_empty());
        assert!(!ring.is_full());
        assert_eq!(ring.len(), 0);
        assert_eq!(ring.capacity(), 2);
        assert_eq!(ring.window(), 2);

        ring.length = 1;
        assert!(!ring.is_empty());
        assert!(!ring.is_full());
        assert_eq!(ring.len(), 1);
        assert_eq!(ring.capacity(), 2);
        assert_eq!(ring.window(), 1);

        ring.length = 2;
        assert!(!ring.is_empty());
        assert!(ring.is_full());
        assert_eq!(ring.len(), 2);
        assert_eq!(ring.capacity(), 2);
        assert_eq!(ring.window(), 0);
    }

    #[test]
    fn test_buffer_enqueue_dequeue_one_with() {
        let mut ring = RingBuffer::new(vec![0; 5]);
        assert_eq!(
            ring.dequeue_one_with(|_| -> Result::<(), ()> { unreachable!() }),
            Err(Empty)
        );

        ring.enqueue_one_with(Ok::<_, ()>).unwrap().unwrap();
        assert!(!ring.is_empty());
        assert!(!ring.is_full());

        for i in 1..5 {
            ring.enqueue_one_with(|e| Ok::<_, ()>(*e = i))
                .unwrap()
                .unwrap();
            assert!(!ring.is_empty());
        }
        assert!(ring.is_full());
        assert_eq!(
            ring.enqueue_one_with(|_| -> Result::<(), ()> { unreachable!() }),
            Err(Full)
        );

        for i in 0..5 {
            assert_eq!(
                ring.dequeue_one_with(|e| Ok::<_, ()>(*e)).unwrap().unwrap(),
                i
            );
            assert!(!ring.is_full());
        }
        assert_eq!(
            ring.dequeue_one_with(|_| -> Result::<(), ()> { unreachable!() }),
            Err(Empty)
        );
        assert!(ring.is_empty());
    }

    #[test]
    fn test_buffer_enqueue_dequeue_one() {
        let mut ring = RingBuffer::new(vec![0; 5]);
        assert_eq!(ring.dequeue_one(), Err(Empty));

        ring.enqueue_one().unwrap();
        assert!(!ring.is_empty());
        assert!(!ring.is_full());

        for i in 1..5 {
            *ring.enqueue_one().unwrap() = i;
            assert!(!ring.is_empty());
        }
        assert!(ring.is_full());
        assert_eq!(ring.enqueue_one(), Err(Full));

        for i in 0..5 {
            assert_eq!(*ring.dequeue_one().unwrap(), i);
            assert!(!ring.is_full());
        }
        assert_eq!(ring.dequeue_one(), Err(Empty));
        assert!(ring.is_empty());
    }

    #[test]
    fn test_buffer_enqueue_many_with() {
        let mut ring = RingBuffer::new(vec![b'.'; 12]);

        assert_eq!(
            ring.enqueue_many_with(|buf| {
                assert_eq!(buf.len(), 12);
                buf[0..2].copy_from_slice(b"ab");
                (2, true)
            }),
            (2, true)
        );
        assert_eq!(ring.len(), 2);
        assert_eq!(&ring.storage[..], b"ab..........");

        ring.enqueue_many_with(|buf| {
            assert_eq!(buf.len(), 12 - 2);
            buf[0..4].copy_from_slice(b"cdXX");
            (2, ())
        });
        assert_eq!(ring.len(), 4);
        assert_eq!(&ring.storage[..], b"abcdXX......");

        ring.enqueue_many_with(|buf| {
            assert_eq!(buf.len(), 12 - 4);
            buf[0..4].copy_from_slice(b"efgh");
            (4, ())
        });
        assert_eq!(ring.len(), 8);
        assert_eq!(&ring.storage[..], b"abcdefgh....");

        for _ in 0..4 {
            *ring.dequeue_one().unwrap() = b'.';
        }
        assert_eq!(ring.len(), 4);
        assert_eq!(&ring.storage[..], b"....efgh....");

        ring.enqueue_many_with(|buf| {
            assert_eq!(buf.len(), 12 - 8);
            buf[0..4].copy_from_slice(b"ijkl");
            (4, ())
        });
        assert_eq!(ring.len(), 8);
        assert_eq!(&ring.storage[..], b"....efghijkl");

        ring.enqueue_many_with(|buf| {
            assert_eq!(buf.len(), 4);
            buf[0..4].copy_from_slice(b"abcd");
            (4, ())
        });
        assert_eq!(ring.len(), 12);
        assert_eq!(&ring.storage[..], b"abcdefghijkl");

        for _ in 0..4 {
            *ring.dequeue_one().unwrap() = b'.';
        }
        assert_eq!(ring.len(), 8);
        assert_eq!(&ring.storage[..], b"abcd....ijkl");
    }

    #[test]
    fn test_buffer_enqueue_many() {
        let mut ring = RingBuffer::new(vec![b'.'; 12]);

        ring.enqueue_many(8).copy_from_slice(b"abcdefgh");
        assert_eq!(ring.len(), 8);
        assert_eq!(&ring.storage[..], b"abcdefgh....");

        ring.enqueue_many(8).copy_from_slice(b"ijkl");
        assert_eq!(ring.len(), 12);
        assert_eq!(&ring.storage[..], b"abcdefghijkl");
    }

    #[test]
    fn test_buffer_enqueue_slice() {
        let mut ring = RingBuffer::new(vec![b'.'; 12]);

        assert_eq!(ring.enqueue_slice(b"abcdefgh"), 8);
        assert_eq!(ring.len(), 8);
        assert_eq!(&ring.storage[..], b"abcdefgh....");

        for _ in 0..4 {
            *ring.dequeue_one().unwrap() = b'.';
        }
        assert_eq!(ring.len(), 4);
        assert_eq!(&ring.storage[..], b"....efgh....");

        assert_eq!(ring.enqueue_slice(b"ijklabcd"), 8);
        assert_eq!(ring.len(), 12);
        assert_eq!(&ring.storage[..], b"abcdefghijkl");
    }

    #[test]
    fn test_buffer_dequeue_many_with() {
        let mut ring = RingBuffer::new(vec![b'.'; 12]);

        assert_eq!(ring.enqueue_slice(b"abcdefghijkl"), 12);

        assert_eq!(
            ring.dequeue_many_with(|buf| {
                assert_eq!(buf.len(), 12);
                assert_eq!(buf, b"abcdefghijkl");
                buf[..4].copy_from_slice(b"....");
                (4, true)
            }),
            (4, true)
        );
        assert_eq!(ring.len(), 8);
        assert_eq!(&ring.storage[..], b"....efghijkl");

        ring.dequeue_many_with(|buf| {
            assert_eq!(buf, b"efghijkl");
            buf[..4].copy_from_slice(b"....");
            (4, ())
        });
        assert_eq!(ring.len(), 4);
        assert_eq!(&ring.storage[..], b"........ijkl");

        assert_eq!(ring.enqueue_slice(b"abcd"), 4);
        assert_eq!(ring.len(), 8);

        ring.dequeue_many_with(|buf| {
            assert_eq!(buf, b"ijkl");
            buf[..4].copy_from_slice(b"....");
            (4, ())
        });
        ring.dequeue_many_with(|buf| {
            assert_eq!(buf, b"abcd");
            buf[..4].copy_from_slice(b"....");
            (4, ())
        });
        assert_eq!(ring.len(), 0);
        assert_eq!(&ring.storage[..], b"............");
    }

    #[test]
    fn test_buffer_dequeue_many() {
        let mut ring = RingBuffer::new(vec![b'.'; 12]);

        assert_eq!(ring.enqueue_slice(b"abcdefghijkl"), 12);

        {
            let buf = ring.dequeue_many(8);
            assert_eq!(buf, b"abcdefgh");
            buf.copy_from_slice(b"........");
        }
        assert_eq!(ring.len(), 4);
        assert_eq!(&ring.storage[..], b"........ijkl");

        {
            let buf = ring.dequeue_many(8);
            assert_eq!(buf, b"ijkl");
            buf.copy_from_slice(b"....");
        }
        assert_eq!(ring.len(), 0);
        assert_eq!(&ring.storage[..], b"............");
    }

    #[test]
    fn test_buffer_dequeue_slice() {
        let mut ring = RingBuffer::new(vec![b'.'; 12]);

        assert_eq!(ring.enqueue_slice(b"abcdefghijkl"), 12);

        {
            let mut buf = [0; 8];
            assert_eq!(ring.dequeue_slice(&mut buf[..]), 8);
            assert_eq!(&buf[..], b"abcdefgh");
            assert_eq!(ring.len(), 4);
        }

        assert_eq!(ring.enqueue_slice(b"abcd"), 4);

        {
            let mut buf = [0; 8];
            assert_eq!(ring.dequeue_slice(&mut buf[..]), 8);
            assert_eq!(&buf[..], b"ijklabcd");
            assert_eq!(ring.len(), 0);
        }
    }

    #[test]
    fn test_buffer_get_unallocated() {
        let mut ring = RingBuffer::new(vec![b'.'; 12]);

        assert_eq!(ring.get_unallocated(16, 4), b"");

        {
            let buf = ring.get_unallocated(0, 4);
            buf.copy_from_slice(b"abcd");
        }
        assert_eq!(&ring.storage[..], b"abcd........");

        let buf_enqueued = ring.enqueue_many(4);
        assert_eq!(buf_enqueued.len(), 4);
        assert_eq!(ring.len(), 4);

        {
            let buf = ring.get_unallocated(4, 8);
            buf.copy_from_slice(b"ijkl");
        }
        assert_eq!(&ring.storage[..], b"abcd....ijkl");

        ring.enqueue_many(8).copy_from_slice(b"EFGHIJKL");
        ring.dequeue_many(4).copy_from_slice(b"abcd");
        assert_eq!(ring.len(), 8);
        assert_eq!(&ring.storage[..], b"abcdEFGHIJKL");

        {
            let buf = ring.get_unallocated(0, 8);
            buf.copy_from_slice(b"ABCD");
        }
        assert_eq!(&ring.storage[..], b"ABCDEFGHIJKL");
    }

    #[test]
    fn test_buffer_write_unallocated() {
        let mut ring = RingBuffer::new(vec![b'.'; 12]);
        ring.enqueue_many(6).copy_from_slice(b"abcdef");
        ring.dequeue_many(6).copy_from_slice(b"ABCDEF");

        assert_eq!(ring.write_unallocated(0, b"ghi"), 3);
        assert_eq!(ring.get_unallocated(0, 3), b"ghi");

        assert_eq!(ring.write_unallocated(3, b"jklmno"), 6);
        assert_eq!(ring.get_unallocated(3, 3), b"jkl");

        assert_eq!(ring.write_unallocated(9, b"pqrstu"), 3);
        assert_eq!(ring.get_unallocated(9, 3), b"pqr");
    }

    #[test]
    fn test_buffer_get_allocated() {
        let mut ring = RingBuffer::new(vec![b'.'; 12]);

        assert_eq!(ring.get_allocated(16, 4), b"");
        assert_eq!(ring.get_allocated(0, 4), b"");

        let len_enqueued = ring.enqueue_slice(b"abcd");
        assert_eq!(ring.get_allocated(0, 8), b"abcd");
        assert_eq!(len_enqueued, 4);

        let len_enqueued = ring.enqueue_slice(b"efghijkl");
        ring.dequeue_many(4).copy_from_slice(b"....");
        assert_eq!(ring.get_allocated(4, 8), b"ijkl");
        assert_eq!(len_enqueued, 8);

        let len_enqueued = ring.enqueue_slice(b"abcd");
        assert_eq!(ring.get_allocated(4, 8), b"ijkl");
        assert_eq!(len_enqueued, 4);
    }

    #[test]
    fn test_buffer_read_allocated() {
        let mut ring = RingBuffer::new(vec![b'.'; 12]);
        ring.enqueue_many(12).copy_from_slice(b"abcdefghijkl");

        let mut data = [0; 6];
        assert_eq!(ring.read_allocated(0, &mut data[..]), 6);
        assert_eq!(&data[..], b"abcdef");

        ring.dequeue_many(6).copy_from_slice(b"ABCDEF");
        ring.enqueue_many(3).copy_from_slice(b"mno");

        let mut data = [0; 6];
        assert_eq!(ring.read_allocated(3, &mut data[..]), 6);
        assert_eq!(&data[..], b"jklmno");

        let mut data = [0; 6];
        assert_eq!(ring.read_allocated(6, &mut data[..]), 3);
        assert_eq!(&data[..], b"mno\x00\x00\x00");
    }

    #[test]
    fn test_buffer_with_no_capacity() {
        let mut no_capacity: RingBuffer<u8> = RingBuffer::new(vec![]);

        // Call all functions that calculate the remainder against rx_buffer.capacity()
        // with a backing storage with a length of 0.
        assert_eq!(no_capacity.get_unallocated(0, 0), &[]);
        assert_eq!(no_capacity.get_allocated(0, 0), &[]);
        no_capacity.dequeue_allocated(0);
        assert_eq!(no_capacity.enqueue_many(0), &[]);
        assert_eq!(no_capacity.enqueue_one(), Err(Full));
        assert_eq!(no_capacity.contiguous_window(), 0);
    }

    /// Use the buffer a bit. Then empty it and put in an item of
    /// maximum size. By detecting a length of 0, the implementation
    /// can reset the current buffer position.
    #[test]
    fn test_buffer_write_wholly() {
        let mut ring = RingBuffer::new(vec![b'.'; 8]);
        ring.enqueue_many(2).copy_from_slice(b"ab");
        ring.enqueue_many(2).copy_from_slice(b"cd");
        assert_eq!(ring.len(), 4);
        let buf_dequeued = ring.dequeue_many(4);
        assert_eq!(buf_dequeued, b"abcd");
        assert_eq!(ring.len(), 0);

        let large = ring.enqueue_many(8);
        assert_eq!(large.len(), 8);
    }
}
