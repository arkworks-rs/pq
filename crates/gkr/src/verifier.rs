//! The verifier: plain (checks numbers) and masked (returns linear rows and
//! product triples over the pads).

use alloc::vec::Vec;

use ark_interop::FieldElement;
use ark_sc::{verify_step, verify_step_masked, Affine, Claim, Transcript};

use crate::{eq_at, round_rule, Circuit, Error, Proof};

/// Two claims about the circuit's input `W`: `W(right_point) = at_right`
/// and `W(left_point) = at_left`, points over the input's variables, low
/// bit first. Checking them is the caller's (evaluate the input, or open a
/// commitment to it).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InputClaims<C> {
    /// The point of the first claim.
    pub right_point: Vec<C>,
    /// The point of the second claim.
    pub left_point: Vec<C>,
    /// The claimed value at `right_point`.
    pub at_right: C,
    /// The claimed value at `left_point`.
    pub at_left: C,
}

/// Indices of three pads with `pads[z] = pads[x] · pads[y]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Triple {
    /// First factor.
    pub x: usize,
    /// Second factor.
    pub y: usize,
    /// Product.
    pub z: usize,
}

/// What the masked verifier leaves for the backend that knows the pads.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MaskedOutput<F> {
    /// The point of the first input claim.
    pub right_point: Vec<F>,
    /// The point of the second input claim.
    pub left_point: Vec<F>,
    /// The input at `right_point`, linear in the pads.
    pub at_right: Affine<F>,
    /// The input at `left_point`, linear in the pads.
    pub at_left: Affine<F>,
    /// One row per layer, each of which must be zero.
    pub rows: Vec<Affine<F>>,
    /// One product relation per layer.
    pub triples: Vec<Triple>,
}

/// Where a layer's pads start: `(first round pad, first end pad)`. A layer
/// with `v` input variables has `2` pads per round (`2v` rounds) and `3`
/// end pads (right value, left value, their product).
pub(crate) fn layer_pads(vars: usize, base: usize) -> (usize, usize) {
    (base, base + 4 * vars)
}

/// The number of pads a masked proof of `circuit` uses: for each layer
/// with `v` input variables, `4v + 3`. Layer by layer, output first: the
/// round pads in order (two per round), then the right value's, the left
/// value's and their product's.
pub fn pad_count<F: FieldElement>(circuit: &Circuit<F>) -> usize {
    let mut n = 0;
    for l in &circuit.layers {
        n += 4 * l.in_vars() + 3;
    }
    n
}

/// `∑_terms coef · (eq(g0, out) + α eq(g1, out)) · eq(right, r) · eq(left, l)`:
/// the layer's wiring at the bound point.
fn wiring<F: FieldElement>(
    layer: &crate::Layer<F>,
    g0: &[F],
    g1: &[F],
    alpha: F,
    right: &[F],
    left: &[F],
) -> F {
    let mut s = F::ZERO;
    for t in &layer.terms {
        let e = eq_at(g0, t.out).add(alpha.mul(eq_at(g1, t.out)));
        s = s.add(
            t.coef
                .mul(e)
                .mul(eq_at(right, t.right))
                .mul(eq_at(left, t.left)),
        );
    }
    s
}

fn check_shape<F: FieldElement>(
    circuit: &Circuit<F>,
    proof: &Proof<F>,
    out_point: &[F],
) -> Result<(), Error> {
    circuit.check()?;
    if circuit.layers.is_empty()
        || proof.layers.len() != circuit.layers.len()
        || out_point.len() != circuit.layers[0].out_vars()
    {
        return Err(Error::Length);
    }
    let mut i = 0;
    while i < circuit.layers.len() {
        if proof.layers[i].rounds.len() != 2 * circuit.layers[i].in_vars() {
            return Err(Error::Length);
        }
        i += 1;
    }
    Ok(())
}

/// Verifies a plain proof that the circuit's output at `out_point` equals
/// `output_value`, and returns the two claims about the input that remain.
///
/// # Errors
///
/// [`Error::Rejected`] if a round or a layer's final check fails;
/// [`Error::Length`], [`Error::Circuit`] for shapes.
pub fn verify<F, T>(
    circuit: &Circuit<F>,
    proof: &Proof<F>,
    out_point: &[F],
    output_value: F,
    second: F,
    transcript: &mut T,
) -> Result<InputClaims<F>, Error>
where
    F: FieldElement,
    T: Transcript<F> + ?Sized,
{
    check_shape(circuit, proof, out_point)?;
    let rule = round_rule(second)?;
    let (mut g0, mut g1) = (out_point.to_vec(), out_point.to_vec());
    let (mut c0, mut c1) = (output_value, output_value);
    let mut i = 0;
    while i < circuit.layers.len() {
        let layer = &circuit.layers[i];
        let lp = &proof.layers[i];
        let alpha = transcript.squeeze();
        let mut claim = c0.add(alpha.mul(c1));
        let vars = layer.in_vars();
        let (mut right, mut left) = (Vec::with_capacity(vars), Vec::with_capacity(vars));
        let mut j = 0;
        while j < 2 * vars {
            let (next, x) = verify_step(&rule, transcript, claim, &lp.rounds[j])?;
            claim = next;
            if j % 2 == 0 {
                right.push(x);
            } else {
                left.push(x);
            }
            j += 1;
        }
        transcript.absorb(&lp.wc);
        let q = wiring(layer, &g0, &g1, alpha, &right, &left);
        if claim != q.mul(lp.wc[0]).mul(lp.wc[1]) {
            return Err(Error::Rejected);
        }
        g0 = right;
        g1 = left;
        c0 = lp.wc[0];
        c1 = lp.wc[1];
        i += 1;
    }
    Ok(InputClaims {
        right_point: g0,
        left_point: g1,
        at_right: c0,
        at_left: c1,
    })
}

/// Verifies a masked proof. Checks nothing numerically: returns, in terms
/// of the pads (pad `k` is `Affine::hidden(k)`, laid out as
/// [`pad_count`] says), one row per layer that must be zero, one product
/// triple per layer, and the input claims.
///
/// # Errors
///
/// [`Error::Length`], [`Error::Circuit`] for shapes.
pub fn verify_masked<F, T>(
    circuit: &Circuit<F>,
    proof: &Proof<F>,
    out_point: &[F],
    output_value: F,
    second: F,
    transcript: &mut T,
) -> Result<MaskedOutput<F>, Error>
where
    F: FieldElement,
    T: Transcript<F> + ?Sized,
{
    check_shape(circuit, proof, out_point)?;
    let rule = round_rule(second)?;
    let (mut g0, mut g1) = (out_point.to_vec(), out_point.to_vec());
    let mut c0 = Affine::constant(output_value);
    let mut c1 = Affine::constant(output_value);
    let mut rows = Vec::with_capacity(circuit.layers.len());
    let mut triples = Vec::with_capacity(circuit.layers.len());
    let mut base = 0;
    let mut i = 0;
    while i < circuit.layers.len() {
        let layer = &circuit.layers[i];
        let lp = &proof.layers[i];
        let vars = layer.in_vars();
        let (round_pads, end) = layer_pads(vars, base);
        let alpha = transcript.squeeze();
        let mut claim = c0.clone();
        claim.add_scaled(alpha, &c1);
        let (mut right, mut left) = (Vec::with_capacity(vars), Vec::with_capacity(vars));
        let mut j = 0;
        while j < 2 * vars {
            let pads = [
                Affine::hidden(round_pads + 2 * j),
                Affine::hidden(round_pads + 2 * j + 1),
            ];
            let (next, x, _) = verify_step_masked(&rule, transcript, &claim, &lp.rounds[j], &pads)?;
            claim = next;
            if j % 2 == 0 {
                right.push(x);
            } else {
                left.push(x);
            }
            j += 1;
        }
        transcript.absorb(&lp.wc);
        let q = wiring(layer, &g0, &g1, alpha, &right, &left);
        let (s0, s1) = (lp.wc[0], lp.wc[1]);
        let (px, py, pz) = (end, end + 1, end + 2);
        // claim = q (s0 + px)(s1 + py) = q (s0 s1 + s0 py + s1 px + pz)
        let mut row = claim;
        let minus_q = F::ZERO.sub(q);
        row.add_scaled(minus_q.mul(s0.mul(s1)), &Affine::constant(F::ONE));
        row.add_scaled(minus_q.mul(s0), &Affine::hidden(py));
        row.add_scaled(minus_q.mul(s1), &Affine::hidden(px));
        row.add_scaled(minus_q, &Affine::hidden(pz));
        rows.push(row);
        triples.push(Triple {
            x: px,
            y: py,
            z: pz,
        });
        let mut n0 = Affine::constant(s0);
        n0.add_scaled(F::ONE, &Affine::hidden(px));
        let mut n1 = Affine::constant(s1);
        n1.add_scaled(F::ONE, &Affine::hidden(py));
        c0 = n0;
        c1 = n1;
        g0 = right;
        g1 = left;
        base = end + 3;
        i += 1;
    }
    Ok(MaskedOutput {
        right_point: g0,
        left_point: g1,
        at_right: c0,
        at_left: c1,
        rows,
        triples,
    })
}
