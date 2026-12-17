#![no_std]
#![forbid(unsafe_code)]
#![doc = include_str!("../README.md")]

extern crate alloc;

use alloc::vec::Vec;

#[cfg(feature = "reed-solomon")]
pub mod reed_solomon;

#[cfg(feature = "reed-solomon")]
pub use reed_solomon::ReedSolomon;

/// The shape of a code: messages of [`dimension`](Code::dimension) symbols,
/// codewords of [`length`](Code::length) symbols.
///
/// A code is a value. Its shape is chosen when it is built, not by its type.
pub trait Code {
    /// One symbol of a message or of a codeword.
    type Symbol: Copy + Eq + Send + Sync;

    /// The number of symbols in a message, `k`.
    fn dimension(&self) -> usize;

    /// The number of symbols in a codeword, `n`.
    fn length(&self) -> usize;
}

/// Encoding, as the committing side calls it.
///
/// # Layout
///
/// A buffer holds `rows` words at once, entry-major: symbol `i` of row `r` is
/// at `i * rows + r`. The `rows` symbols at one codeword position are
/// contiguous: they are one symbol of the interleaved code, and one leaf of a
/// Merkle commitment to it.
pub trait Encoder: Code {
    /// Encodes `rows` messages in place.
    ///
    /// On entry the first `dimension() * rows` entries of `buf` are the
    /// messages and the rest may hold anything. On return `buf` is the
    /// `rows` codewords.
    ///
    /// # Errors
    ///
    /// [`Error::Rows`] if `rows` is zero, [`Error::Length`] unless
    /// `buf.len() == length() * rows`.
    fn encode_rows_in_place(&self, rows: usize, buf: &mut [Self::Symbol]) -> Result<(), Error>;
}

/// A code whose codeword symbols are fixed linear combinations of the message
/// symbols.
///
/// # Law
///
/// For a type that is also an [`Encoder`], symbol `i` of the codeword of a
/// message `m` is `∑_j m_j · g_j` for the row `g` that
/// [`generator_row`](LinearCode::generator_row) writes for position `i`.
/// [`encoding_agrees_with_generator`] checks it for one message.
///
/// A verifier that holds a claimed message and one opened position calls
/// `generator_row` and never encodes.
pub trait LinearCode: Code {
    /// Writes row `position` of the generator matrix: the `dimension()`
    /// weights that combine a message into codeword symbol `position`.
    ///
    /// # Errors
    ///
    /// [`Error::Position`] if `position >= length()`, [`Error::Length`]
    /// unless `out.len() == dimension()`.
    fn generator_row(&self, position: usize, out: &mut [Self::Symbol]) -> Result<(), Error>;
}

/// A code with a known lower bound on its minimum distance.
pub trait Distance: Code {
    /// A number `d` such that two distinct codewords differ in at least `d`
    /// positions.
    fn min_distance(&self) -> usize;

    /// The largest number of wrong positions that still determines the
    /// codeword: `(d - 1) / 2`, rounded down.
    fn unique_decoding_radius(&self) -> usize {
        self.min_distance().saturating_sub(1) / 2
    }
}

/// Decoding up to a stated number of errors.
pub trait Decoder: Code {
    /// The number of wrong positions [`decode`](Decoder::decode) corrects.
    fn radius(&self) -> usize;

    /// The message whose codeword differs from `word` in at most
    /// [`radius`](Decoder::radius) positions, or `None` if there is none.
    ///
    /// # Errors
    ///
    /// [`Error::Length`] unless `word.len() == length()`.
    fn decode(&self, word: &[Self::Symbol]) -> Result<Option<Vec<Self::Symbol>>, Error>;
}

/// Why a code could not be built or a call was refused.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum Error {
    /// A buffer does not have the length the call requires.
    Length,
    /// A codeword position is not below the length of the code.
    Position,
    /// The number of rows is zero.
    Rows,
    /// The dimension is zero or exceeds the length.
    Dimension,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::Length => "a buffer has the wrong length",
            Self::Position => "a codeword position is out of range",
            Self::Rows => "the number of rows is zero",
            Self::Dimension => "the dimension is zero or exceeds the length",
        })
    }
}

impl core::error::Error for Error {}

/// Whether encoding `rows` messages gives, at every position and in every
/// row, the combination that [`LinearCode::generator_row`] prescribes.
///
/// `messages` is entry-major, `dimension() * rows` symbols. `dot` is the sum
/// of products of two equally long slices of symbols; the code traits do not
/// know how to add or multiply, so the caller supplies it.
///
/// Use it in the tests of a new code or a new encoder.
///
/// # Errors
///
/// Whatever the code returns, and [`Error::Length`] unless
/// `messages.len() == dimension() * rows` and is not zero.
pub fn encoding_agrees_with_generator<C>(
    code: &C,
    rows: usize,
    messages: &[C::Symbol],
    dot: impl Fn(&[C::Symbol], &[C::Symbol]) -> C::Symbol,
) -> Result<bool, Error>
where
    C: Encoder + LinearCode,
{
    if rows == 0 {
        return Err(Error::Rows);
    }
    let (dimension, length) = (code.dimension(), code.length());
    let Some(&filler) = messages.first() else {
        return Err(Error::Length);
    };
    if dimension.checked_mul(rows) != Some(messages.len()) || length < dimension {
        return Err(Error::Length);
    }
    let total = length.checked_mul(rows).ok_or(Error::Length)?;

    let mut words = Vec::with_capacity(total);
    words.extend_from_slice(messages);
    words.resize(total, filler);
    code.encode_rows_in_place(rows, &mut words)?;

    let mut generator = Vec::new();
    generator.resize(dimension, filler);
    let mut message = Vec::with_capacity(dimension);
    for (position, symbols) in words.chunks_exact(rows).enumerate() {
        code.generator_row(position, &mut generator)?;
        for (r, symbol) in symbols.iter().enumerate() {
            message.clear();
            message.extend(messages.chunks_exact(rows).map(|entry| entry[r]));
            if dot(&message, &generator) != *symbol {
                return Ok(false);
            }
        }
    }
    Ok(true)
}
