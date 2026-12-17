//! The core functions: one step of the verifier, one step of the prover.

use alloc::vec;

use ark_interop::FieldElement;

use crate::{Claim, Error, StepRule, Strategy, Transcript};

fn dot<F: FieldElement>(a: &[F], b: &[F]) -> F {
    let mut s = F::ZERO;
    let mut i = 0;
    while i < a.len() {
        s = s.add(a[i].mul(b[i]));
        i += 1;
    }
    s
}

/// One verifier step with a numeric claim and a rule with one output.
///
/// Checks the rule's consistency row if it has one, absorbs `msg`, samples
/// the challenge and returns the next claim with it.
///
/// # Errors
///
/// [`Error::Length`] if `msg` is not `message_len()` long; [`Error::Shape`]
/// if the rule has more than one output (use [`verify_step_outputs`]);
/// [`Error::Rejected`] if the check fails; the rule's own errors.
pub fn verify_step<F, R, T>(
    rule: &R,
    transcript: &mut T,
    claim: F,
    msg: &[F],
) -> Result<(F, R::Challenge), Error>
where
    F: FieldElement,
    R: StepRule<F>,
    T: Transcript<F> + ?Sized,
{
    if rule.outputs() != 1 {
        return Err(Error::Shape);
    }
    let mut next = [F::ZERO];
    let c = verify_step_outputs(rule, transcript, claim, msg, &mut next)?;
    Ok((next[0], c))
}

/// [`verify_step`] for a rule with any number of outputs: writes the next
/// claims to `next` (length `outputs()`).
///
/// # Errors
///
/// As for [`verify_step`], and [`Error::Length`] for a wrong `next`.
pub fn verify_step_outputs<F, R, T>(
    rule: &R,
    transcript: &mut T,
    claim: F,
    msg: &[F],
    next: &mut [F],
) -> Result<R::Challenge, Error>
where
    F: FieldElement,
    R: StepRule<F>,
    T: Transcript<F> + ?Sized,
{
    let len = rule.message_len();
    let outs = rule.outputs();
    if msg.len() != len || next.len() != outs {
        return Err(Error::Length);
    }
    let mut row = vec![F::ZERO; len];
    if rule.check_row(&mut row)? && dot(&row, msg) != claim {
        return Err(Error::Rejected);
    }
    transcript.absorb(msg);
    let c = rule.sample(transcript)?;
    let mut coefs = vec![F::ZERO; outs];
    let mut rows = vec![F::ZERO; outs * len];
    rule.next_rows(&c, &mut coefs, &mut rows)?;
    let mut k = 0;
    while k < outs {
        next[k] = coefs[k]
            .mul(claim)
            .add(dot(&rows[k * len..(k + 1) * len], msg));
        k += 1;
    }
    Ok(c)
}

/// One verifier step that checks nothing itself, for a zero-knowledge proof
/// whose message elements are hidden behind pads.
///
/// Message element `j` stands for `msg[j] + pads[j]`: `msg` is what was
/// sent and absorbed, `pads[j]` the hidden pad as a symbolic [`Claim`]. The
/// result is the next claim, the challenge, and, if the rule has a
/// consistency row, the residual that must be zero; hand it to the backend
/// that proves statements about the pads.
///
/// # Errors
///
/// [`Error::Length`] for wrong lengths, [`Error::Shape`] for a rule with
/// more than one output, the rule's own errors.
pub fn verify_step_masked<F, R, T, C>(
    rule: &R,
    transcript: &mut T,
    claim: &C,
    msg: &[F],
    pads: &[C],
) -> Result<(C, R::Challenge, Option<C>), Error>
where
    F: FieldElement,
    R: StepRule<F>,
    T: Transcript<F> + ?Sized,
    C: Claim<F>,
{
    let len = rule.message_len();
    if rule.outputs() != 1 {
        return Err(Error::Shape);
    }
    if msg.len() != len || pads.len() != len {
        return Err(Error::Length);
    }
    let mut row = vec![F::ZERO; len];
    let residual = if rule.check_row(&mut row)? {
        let mut s = C::constant(F::ZERO);
        s.add_scaled(F::ZERO.sub(F::ONE), claim);
        add_row(&mut s, &row, msg, pads);
        Some(s)
    } else {
        None
    };
    transcript.absorb(msg);
    let c = rule.sample(transcript)?;
    let mut coef = [F::ZERO];
    rule.next_rows(&c, &mut coef, &mut row)?;
    let mut next = C::constant(F::ZERO);
    next.add_scaled(coef[0], claim);
    add_row(&mut next, &row, msg, pads);
    Ok((next, c, residual))
}

/// `acc += ∑_j row[j] · (msg[j] + pads[j])`.
fn add_row<F: FieldElement, C: Claim<F>>(acc: &mut C, row: &[F], msg: &[F], pads: &[C]) {
    let mut j = 0;
    while j < row.len() {
        acc.add_scaled(row[j], &C::constant(msg[j]));
        acc.add_scaled(row[j], &pads[j]);
        j += 1;
    }
}

/// Subtracts the pads from a message in place: what a masked prover sends
/// is `value − pad`.
///
/// # Errors
///
/// [`Error::Length`] if the lengths differ.
pub fn mask<F: FieldElement>(msg: &mut [F], pads: &[F]) -> Result<(), Error> {
    if msg.len() != pads.len() {
        return Err(Error::Length);
    }
    let mut j = 0;
    while j < msg.len() {
        msg[j] = msg[j].sub(pads[j]);
        j += 1;
    }
    Ok(())
}

/// One prover step: writes the message into `buf`, absorbs it, samples the
/// challenge, binds it, and returns it. `buf` must be
/// `strategy.rule().message_len()` long.
///
/// A masked prover does the same by hand, calling [`mask`] between
/// [`Strategy::message`] and absorbing.
///
/// # Errors
///
/// The strategy's and the rule's errors.
pub fn prove_step<F, S, T>(
    strategy: &mut S,
    transcript: &mut T,
    buf: &mut [F],
) -> Result<<S::Rule as StepRule<F>>::Challenge, Error>
where
    F: FieldElement,
    S: Strategy<F>,
    T: Transcript<F> + ?Sized,
{
    strategy.message(buf)?;
    transcript.absorb(buf);
    let c = strategy.rule().sample(transcript)?;
    strategy.bind(&c)?;
    Ok(c)
}
