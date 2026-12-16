//! CPU-specific fast paths for the portable code of the other `ark-*` crates.
//!
//! Each module mirrors one portable crate and returns the same bytes. All
//! `unsafe` code of the workspace lives here. See the README.
#![no_std]

#[cfg(feature = "std")]
extern crate std;

pub mod ark_hashers;
pub mod ark_transforms;
