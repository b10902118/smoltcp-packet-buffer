/*! Specialized containers.

The `storage` module provides containers for use in other modules.
The containers support both pre-allocated memory, without the `std`
or `alloc` crates being available, and heap-allocated memory.
*/

mod packet_buffer;
mod ring_buffer;

pub use self::packet_buffer::{PacketBuffer, PacketMetadata};
pub use self::ring_buffer::RingBuffer;

use vstd::prelude::*;

verus! {

/// A trait for setting a value to a known state.
///
/// In-place analog of Default.
pub trait Resettable {
    /// What "in its known state" means for this type. Each implementation
    /// defines it and must prove that `reset` establishes it.
    spec fn is_reset(&self) -> bool;

    fn reset(&mut self)
        ensures
            final(self).is_reset(),
    ;
}

/// Error returned when enqueuing into a full buffer.
#[derive(Debug, PartialEq, Eq, Clone, Copy)]
#[cfg_attr(feature = "defmt", derive(defmt::Format))]
pub struct Full;

/// Error returned when dequeuing from an empty buffer.
#[derive(Debug, PartialEq, Eq, Clone, Copy)]
#[cfg_attr(feature = "defmt", derive(defmt::Format))]
pub struct Empty;

} // verus!
