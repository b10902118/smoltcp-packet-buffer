#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use core::ops::{Deref, DerefMut};
use core::fmt;

#[cfg(feature = "std")]
use std::boxed::Box;
#[cfg(all(feature = "alloc", not(feature = "std")))]
use alloc::boxed::Box;
#[cfg(feature = "std")]
use std::vec::Vec;
#[cfg(all(feature = "alloc", not(feature = "std")))]
use alloc::vec::Vec;

verus! {
/// A managed slice.
///
/// This enum can be used to represent exclusive access to slices of objects.
/// In Rust, exclusive access to an object is obtained by either owning the object,
/// or owning a mutable pointer to the object; hence, "managed".
///
/// The purpose of this enum is providing good ergonomics with `std` present while making
/// it possible to avoid having a heap at all (which of course means that `std` is not present).
/// To achieve this, the variants other than `Borrowed` are only available when the corresponding
/// feature is opted in.
///
/// A function that requires a managed object should be generic over an `Into<ManagedSlice<'a, T>>`
/// argument; then, it will be possible to pass either a `Vec<T>`, or a `&'a mut [T]`
/// without any conversion at the call site.
///
/// See also [Managed](enum.Managed.html).
pub enum ManagedSlice<'a, T: 'a> {
    /// Borrowed variant.
    Borrowed(&'a mut [T]),
    /// Owned variant, only available with the `std` or `alloc` feature enabled.
    #[cfg(any(feature = "std", feature = "alloc"))]
    Owned(Vec<T>)
}

#[cfg(verus_keep_ghost)]
impl<'a, T: 'a> View for ManagedSlice<'a, T> {
    type V = Seq<T>;
    open spec fn view(&self) -> Seq<T> {
        match self {
            ManagedSlice::Borrowed(slice) => slice@,
            #[cfg(any(feature = "std", feature = "alloc"))]
            ManagedSlice::Owned(vec) => vec@,
        }
    }
}
}

impl<'a, T: 'a> fmt::Debug for ManagedSlice<'a, T>
        where T: fmt::Debug {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            &ManagedSlice::Borrowed(ref x) => write!(f, "Borrowed({:?})", x),
            #[cfg(any(feature = "std", feature = "alloc"))]
            &ManagedSlice::Owned(ref x)    => write!(f, "Owned({:?})", x)
        }
    }
}

verus! {
// Specify the initial slice contents in From::from's postcondition.
// Equality of the entire returned ManagedSlice is stronger than we need.
#[cfg(verus_keep_ghost)]
impl<'a, T: 'a> vstd::std_specs::convert::FromSpecImpl<&'a mut [T]> for ManagedSlice<'a, T> {
    open spec fn obeys_from_spec() -> bool { false }
    closed spec fn from_spec(value: &'a mut [T]) -> Self { ManagedSlice::Borrowed(value) }
}

impl<'a, T: 'a> From<&'a mut [T]> for ManagedSlice<'a, T> {
    fn from(value: &'a mut [T]) -> (result: Self)
        ensures result@ == old(value)@,
    {
        ManagedSlice::Borrowed(value)
    }
}
}

macro_rules! from_unboxed_slice {
    ($n:expr) => (
        impl<'a, T> From<[T; $n]> for ManagedSlice<'a, T> {
            #[inline]
            fn from(value: [T; $n]) -> Self {
                ManagedSlice::Owned((Box::new(value) as Box<[T]>).into_vec())
            }
        }
    );
    ($n:expr, $( $r:expr ),*) => (
        from_unboxed_slice!($n);
        from_unboxed_slice!($( $r ),*);
    )
}

#[cfg(any(feature = "std", feature = "alloc"))]
from_unboxed_slice!(0,  1,   2,  3,  4,  5,  6,  7,  8,  9, 10, 11, 12, 13, 14, 15,
                    16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31);

verus! {
#[cfg(any(feature = "std", feature = "alloc"))]
#[cfg(verus_keep_ghost)]
impl<'a, T: 'a> vstd::std_specs::convert::FromSpecImpl<Vec<T>> for ManagedSlice<'a, T> {
    open spec fn obeys_from_spec() -> bool { true }
    open spec fn from_spec(value: Vec<T>) -> Self { ManagedSlice::Owned(value) }
}
#[cfg(any(feature = "std", feature = "alloc"))]
impl<'a, T: 'a> From<Vec<T>> for ManagedSlice<'a, T> {
    fn from(value: Vec<T>) -> (result: Self)
        ensures result@ == value@,
    {
        ManagedSlice::Owned(value)
    }
}

}

verus! {
impl<'a, T: 'a> Deref for ManagedSlice<'a, T> {
    type Target = [T];

    fn deref(&self) -> (result: &Self::Target)
        ensures result@ == self@,
    {
        match self {
            &ManagedSlice::Borrowed(ref value) => value,
            #[cfg(any(feature = "std", feature = "alloc"))]
            &ManagedSlice::Owned(ref value) => value
        }
    }
}

impl<'a, T: 'a> DerefMut for ManagedSlice<'a, T> {
    fn deref_mut(&mut self) -> (result: &mut Self::Target)
        ensures result@ == old(self)@, final(self)@ == final(result)@,
    {
        match self {
            &mut ManagedSlice::Borrowed(ref mut value) => value,
            #[cfg(any(feature = "std", feature = "alloc"))]
            &mut ManagedSlice::Owned(ref mut value) => value
        }
    }
}

} // verus!

#[cfg(verus_keep_ghost)]
verus! {
    // Checked clients exercise both read and write connections to the sequence.
    fn check_borrowed_view(slice: &mut [u8])
        requires old(slice)@.len() > 0,
    {
        let mut storage = ManagedSlice::Borrowed(slice);
        assert(storage@ == old(slice)@);
        {
            let elements = storage.deref_mut();
            elements[0] = 7;
        }
        assert(storage@[0] == 7);
        assert(storage@.len() == old(slice)@.len());
    }
}
