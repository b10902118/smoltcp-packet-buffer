#![cfg_attr(not(feature = "std"), no_std)]

#[cfg(verus_keep_ghost)]
extern crate vstd;

pub mod storage;
