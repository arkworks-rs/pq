#![no_std]
#![forbid(unsafe_code)]
#![doc = include_str!("../README.md")]

extern crate alloc;

use ark_interop::{FieldElement, RingElement};

mod affine;
mod blendy;
mod composition;
mod core_fns;
mod eq_factored;
mod round;
mod small_value;
mod vsbw;

pub use affine::Affine;
pub use blendy::Blendy;
pub use composition::Product;
pub use core_fns::{mask, prove_step, verify_step, verify_step_masked, verify_step_outputs};
pub use eq_factored::{EqFactored, EqFactoredOutput};
pub use round::Round;
pub use small_value::{Small, SmallValue};
pub use vsbw::Vsbw;

/// The Fiat–Shamir transcript, supplied by the caller.
///
/// The core absorbs each prover message, in order, before it samples that
/// step's challenge, and absorbs nothing else. Everything the statement
/// depends on (the circuit or instance, public inputs, commitment roots) is
/// the caller's to absorb before the first step.
pub trait Transcript<F> {
    /// Absorbs field elements.
    fn absorb(&mut self, elements: &[F]);

    /// Squeezes one field element.
    fn squeeze(&mut self) -> F;
}

/// A place at which a polynomial of one variable is given: a field element,
/// or infinity, where "the value" means the leading coefficient.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Point<F> {
    /// The value at this field element.
    Finite(F),
    /// The coefficient of the highest power.
    Infinity,
}

/// Which variable of a table a strategy binds first.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Order {
    /// The variable of weight 1 (pairs `2i`, `2i + 1`).
    LowFirst,
    /// The variable of weight `2^(n-1)` (pairs `i`, `i + 2^(n-1)`).
    HighFirst,
}

/// The verifier's side of one reduction step: prover message, challenge,
/// next claim.
///
/// Every rule in this crate is linear: the next claims are fixed linear
/// combinations of the incoming claim and the message elements, with
/// coefficients that depend on the challenge only. That one fact is what
/// lets the same rule check numbers ([`RingElement`] claims) and build the
/// linear rows of a masked proof (symbolic [`Claim`]s) with no change.
///
/// The message is `message_len()` field elements. Its layout (which values
/// or coefficients, which one is left out) is the rule's.
pub trait StepRule<F: FieldElement> {
    /// What the verifier samples: usually `F`, sometimes a point of a curve
    /// or several elements.
    type Challenge;

    /// The number of field elements the prover sends.
    fn message_len(&self) -> usize;

    /// The number of claims the step produces. One for every rule here.
    fn outputs(&self) -> usize {
        1
    }

    /// `e` such that two different honest messages lead to the same next
    /// claim for at most `e` challenges. The step's soundness error is `e`
    /// over the number of possible challenges (z-lean `Separates`,
    /// `step_prob`).
    fn agreement_bound(&self) -> u64;

    /// Samples the challenge after the message has been absorbed.
    ///
    /// # Errors
    ///
    /// [`Error::Sample`] if the rule's sampler gives up (rejection sampling).
    fn sample<T: Transcript<F> + ?Sized>(
        &self,
        transcript: &mut T,
    ) -> Result<Self::Challenge, Error>;

    /// The consistency row, if the rule has one: the message must satisfy
    /// `∑_j row[j] · m[j] = claim`. Writes `row` (length `message_len()`)
    /// and returns `true`; returns `false` if the rule leaves a value out
    /// and derives it from the claim instead, so there is nothing to check.
    ///
    /// # Errors
    ///
    /// [`Error::Length`] if `row.len() != message_len()`.
    fn check_row(&self, row: &mut [F]) -> Result<bool, Error>;

    /// The next claims: output `k` is
    /// `claim_coefs[k] · claim + ∑_j rows[k · message_len() + j] · m[j]`.
    ///
    /// # Errors
    ///
    /// [`Error::Length`] if the buffers do not have lengths `outputs()` and
    /// `outputs() · message_len()`; [`Error::Zero`] if the challenge makes a
    /// needed inverse fail.
    fn next_rows(
        &self,
        challenge: &Self::Challenge,
        claim_coefs: &mut [F],
        rows: &mut [F],
    ) -> Result<(), Error>;
}

/// The value a claim holds: a field element, or something linear in hidden
/// values (pads, masks, committed cells) for a zero-knowledge verifier that
/// checks nothing itself and hands linear rows to a commitment backend.
///
/// The verifier only ever forms linear combinations, so this is all it
/// needs.
pub trait Claim<F: RingElement>: Clone {
    /// The claim equal to a public value.
    fn constant(value: F) -> Self;

    /// `self += coef · other`.
    fn add_scaled(&mut self, coef: F, other: &Self);
}

impl<F: RingElement> Claim<F> for F {
    fn constant(value: F) -> Self {
        value
    }

    fn add_scaled(&mut self, coef: F, other: &Self) {
        *self = self.add(coef.mul(*other));
    }
}

/// The prover's side of a run of steps that share one rule type.
///
/// All state is private. The caller alternates [`message`](Self::message)
/// and [`bind`](Self::bind), and owns everything between them: absorbing,
/// sampling, subtracting pads, committing, switching strategy. A strategy may
/// do its work in either call (lookahead, lazy binding, changing how it
/// stores its tables); the caller cannot tell.
pub trait Strategy<F: FieldElement> {
    /// The rule every step of this strategy follows.
    type Rule: StepRule<F>;
    /// What the strategy leaves at the end: final evaluations, folded
    /// tables for a following stage, several claims.
    type Output;

    /// The number of steps the strategy runs.
    fn steps(&self) -> usize;

    /// The rule of the next step.
    fn rule(&self) -> &Self::Rule;

    /// Writes the next message (length `rule().message_len()`).
    ///
    /// # Errors
    ///
    /// [`Error::Length`] for a wrong buffer, [`Error::Sequence`] if called
    /// twice without a `bind` or after the last step.
    fn message(&mut self, out: &mut [F]) -> Result<(), Error>;

    /// Takes the challenge of the step whose message was just written.
    ///
    /// # Errors
    ///
    /// [`Error::Sequence`] if no message is pending.
    fn bind(&mut self, challenge: &<Self::Rule as StepRule<F>>::Challenge) -> Result<(), Error>;

    /// Ends the run.
    ///
    /// # Errors
    ///
    /// [`Error::Sequence`] if steps remain.
    fn finish(self) -> Result<Self::Output, Error>;
}

/// The function `g` a generic strategy sums: `∑_x g(f_1(x), …, f_a(x))` for
/// tables `f_i`.
///
/// A strategy hands it, for one pair of table rows, the value of every table
/// at `X = 0` (`lo`) and at `X = 1` (`hi`). Each table is linear in `X`, so
/// `g` restricted to the pair is a polynomial in `X` of degree at most
/// [`degree`](Self::degree); the composition adds its coefficients.
pub trait Composition<F> {
    /// The number of tables `a`.
    fn arity(&self) -> usize;

    /// The total degree of `g`.
    fn degree(&self) -> usize;

    /// Adds `scale · c_j` to `acc[j]` for every coefficient `c_j` of
    /// `X ↦ g(lo + X · (hi − lo))`. `lo` and `hi` have length `arity()`,
    /// `acc` has length `degree() + 1`.
    fn accumulate(&self, lo: &[F], hi: &[F], scale: F, acc: &mut [F]);
}

/// Tables read in passes rather than held in memory, for the streaming
/// strategies (Blendy and the window provers).
pub trait Source<F> {
    /// The number of variables `n`; a pass yields `2^n` entries.
    fn num_vars(&self) -> u32;

    /// The number of tables read together; each entry is that many values.
    fn width(&self) -> usize;

    /// The order in which a pass yields entries. [`Order::LowFirst`]: entry
    /// `p` of a pass is table index `p` (bit 0 changes fastest).
    /// [`Order::HighFirst`]: entry `p` is the table index whose `n` bits are
    /// those of `p` reversed (bit `n − 1` changes fastest). Either way the
    /// variable a strategy of that order binds first changes fastest.
    fn order(&self) -> Order;

    /// Starts a new pass.
    ///
    /// # Errors
    ///
    /// Whatever the underlying reader reports, as [`Error::Source`].
    fn reset(&mut self) -> Result<(), Error>;

    /// Writes the next entry (`width()` values). Returns `false` at the end
    /// of the pass.
    ///
    /// # Errors
    ///
    /// [`Error::Length`] for a wrong buffer, [`Error::Source`] from the
    /// reader.
    fn next(&mut self, out: &mut [F]) -> Result<bool, Error>;
}

/// A sum of products kept unreduced, for strategies that multiply and add
/// many times before they need a field element. Every field has the trivial
/// one (itself); a field can supply a wider type.
pub trait Unreduced<F>: Copy {
    /// The empty sum.
    fn zero() -> Self;

    /// `self + a · b`.
    #[must_use]
    fn mul_add(self, a: F, b: F) -> Self;

    /// `self + other`.
    #[must_use]
    fn add(self, other: Self) -> Self;

    /// The field element this sum stands for.
    fn reduce(self) -> F;
}

impl<F: RingElement> Unreduced<F> for F {
    fn zero() -> Self {
        F::ZERO
    }

    fn mul_add(self, a: F, b: F) -> Self {
        RingElement::add(self, a.mul(b))
    }

    fn add(self, other: Self) -> Self {
        RingElement::add(self, other)
    }

    fn reduce(self) -> F {
        self
    }
}

/// Why a step was refused.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum Error {
    /// A buffer or message does not have the length the call requires.
    Length,
    /// The message does not satisfy the rule's consistency row.
    Rejected,
    /// An inverse the rule needs does not exist (equal points, a zero eq
    /// coordinate, a left-out value whose weight is zero).
    Zero,
    /// Calls out of order: `message` twice, `bind` with nothing pending,
    /// `finish` early, a step after the last.
    Sequence,
    /// The rule's sampler gave up.
    Sample,
    /// A degree, arity or number of variables the rule or strategy does not
    /// support.
    Shape,
    /// A [`Source`] failed to read.
    Source,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::Length => "a buffer or message has the wrong length",
            Self::Rejected => "the message fails the step's check",
            Self::Zero => "a needed inverse does not exist",
            Self::Sequence => "calls out of order",
            Self::Sample => "the challenge sampler gave up",
            Self::Shape => "unsupported degree, arity or number of variables",
            Self::Source => "the source failed to read",
        })
    }
}

impl core::error::Error for Error {}

// The zero-check modules. Declared after the items above, whose source lines
// the Lean extraction records (`hax.toml`): adding lines before them would
// change the extraction.
mod eq_point;
mod gruen;
#[cfg(feature = "hardware")]
mod hw;
mod kernels;
mod mul_sub;
mod par;
mod skip;
mod table;
mod window;
mod zero_check;

pub use eq_point::EqPoint;
pub use gruen::eq_round;
#[cfg(feature = "hardware")]
pub use hw::Hw;
pub use kernels::{Kernels, Portable};
pub use mul_sub::MulSub;
pub use skip::{NoSkip, RsSkip, SkipKernel};
pub use table::{fold_high, Bits, Smalls, Table, Values};
pub use window::{memory_round, window_round, WindowPass, MAX_WINDOW};
pub use zero_check::{
    ZeroCheck, ZeroCheckBuffers, ZeroCheckConfig, ZeroCheckOutput, ZeroCheckRule,
};
