//! Minimal field-shaped alphabets for tests. They carry only the encoding
//! surface the fixtures need; no arithmetic is exercised by this crate.

/// A 128-bit symbol with a big-endian byte encoding.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) struct BinaryField128(u128);

impl BinaryField128 {
    pub(crate) const fn new(value: u128) -> Self {
        Self(value)
    }
    pub(crate) fn from_bytes(bytes: &[u8; 16]) -> Option<Self> {
        Some(Self(u128::from_be_bytes(*bytes)))
    }
    pub(crate) fn to_bytes(self) -> [u8; 16] {
        self.0.to_be_bytes()
    }
}
