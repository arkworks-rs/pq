//! The prover: one sumcheck per layer, run as an `ark-sc` strategy.

use alloc::vec::Vec;

use ark_interop::FieldElement;
use ark_sc::{mask, Round, StepRule, Strategy, Transcript};

use crate::verifier::{layer_pads, InputClaims};
use crate::{eq_table, round_rule, Circuit, Error};

/// What the prover sends for one layer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LayerProof<F> {
    /// Per round, the round polynomial at 0 and at the second point (minus
    /// the round's pads in a masked proof). Rounds go variable by variable,
    /// low bit first; for each variable the right input, then the left.
    pub rounds: Vec<[F; 2]>,
    /// The layer's input at the right point and at the left point (minus
    /// their pads in a masked proof).
    pub wc: [F; 2],
}

/// A proof: one entry per layer, output first.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proof<F> {
    /// The layers.
    pub layers: Vec<LayerProof<F>>,
}

#[inline(always)]
fn at<F: FieldElement>(t: &[F], i: usize) -> F {
    if i < t.len() {
        t[i]
    } else {
        F::ZERO
    }
}

/// The sumcheck of one layer over `(left, right)`:
/// `∑ Q(left, right) · W(left) · W(right)` with `Q` the layer's terms
/// weighted by the merged output point.
struct LayerRounds<F> {
    /// `(left, right, weight)`; indices shrink as their bits are bound.
    terms: Vec<(usize, usize, F)>,
    wl: Vec<F>,
    wr: Vec<F>,
    vars: usize,
    step: usize,
    pending: bool,
    rule: Round<F>,
    right_point: Vec<F>,
    left_point: Vec<F>,
}

impl<F: FieldElement> LayerRounds<F> {
    /// The hand of the current step: `true` for the right input.
    fn right_hand(&self) -> bool {
        self.step.is_multiple_of(2)
    }
}

fn fold<F: FieldElement>(t: &mut Vec<F>, x: F) {
    let n = t.len().div_ceil(2);
    let mut s = 0;
    while s < n {
        let a = at(t, 2 * s);
        let b = at(t, 2 * s + 1);
        t[s] = a.add(x.mul(b.sub(a)));
        s += 1;
    }
    t.truncate(n);
}

impl<F: FieldElement> Strategy<F> for LayerRounds<F> {
    type Rule = Round<F>;
    type Output = ();

    fn steps(&self) -> usize {
        2 * self.vars
    }

    fn rule(&self) -> &Round<F> {
        &self.rule
    }

    fn message(&mut self, out: &mut [F]) -> Result<(), ark_sc::Error> {
        if self.pending || self.step >= 2 * self.vars {
            return Err(ark_sc::Error::Sequence);
        }
        let right = self.right_hand();
        let mut c = [F::ZERO; 3];
        for &(l, r, w) in &self.terms {
            let (idx, other) = if right {
                (r, at(&self.wl, l))
            } else {
                (l, at(&self.wr, r))
            };
            let table = if right { &self.wr } else { &self.wl };
            let s = idx >> 1;
            let a = at(table, 2 * s);
            let slope = at(table, 2 * s + 1).sub(a);
            let f = w.mul(other);
            if idx & 1 == 0 {
                // (1 − X)(a + slope X)
                c[0] = c[0].add(f.mul(a));
                c[1] = c[1].add(f.mul(slope.sub(a)));
                c[2] = c[2].sub(f.mul(slope));
            } else {
                // X (a + slope X)
                c[1] = c[1].add(f.mul(a));
                c[2] = c[2].add(f.mul(slope));
            }
        }
        self.rule.encode_coefficients(&c, out)?;
        self.pending = true;
        Ok(())
    }

    fn bind(&mut self, x: &F) -> Result<(), ark_sc::Error> {
        if !self.pending {
            return Err(ark_sc::Error::Sequence);
        }
        let x = *x;
        let right = self.right_hand();
        let one_minus = F::ONE.sub(x);
        for t in &mut self.terms {
            let idx = if right { &mut t.1 } else { &mut t.0 };
            t.2 = t.2.mul(if *idx & 1 == 1 { x } else { one_minus });
            *idx >>= 1;
        }
        if right {
            fold(&mut self.wr, x);
            self.right_point.push(x);
        } else {
            fold(&mut self.wl, x);
            self.left_point.push(x);
        }
        self.step += 1;
        self.pending = false;
        Ok(())
    }

    fn finish(self) -> Result<(), ark_sc::Error> {
        Ok(())
    }
}

/// Proves the value of the circuit's output at `out_point`, reducing it to
/// two claims about the input.
///
/// - `out_point` has one coordinate per output variable of `layers[0]`.
/// - `second` is the round messages' second point (not 0 or 1).
/// - `pads`: `None` for a plain proof; for a masked proof, exactly
///   [`pad_count`](crate::pad_count) values laid out as `verify_masked`
///   reads them, each layer's third end pad equal to the product of the
///   first two.
///
/// Returns the proof, the output's value at `out_point` (the verifier's
/// starting claim), and the true claims about the input (`W(right_point)`,
/// `W(left_point)`).
///
/// # Errors
///
/// [`Error::Circuit`], [`Error::Length`], [`Error::Pads`], and the
/// sumcheck's errors.
pub fn prove<F, T>(
    circuit: &Circuit<F>,
    input: &[F],
    out_point: &[F],
    second: F,
    transcript: &mut T,
    pads: Option<&[F]>,
) -> Result<(Proof<F>, F, InputClaims<F>), Error>
where
    F: FieldElement,
    T: Transcript<F> + ?Sized,
{
    let values = circuit.eval_all(input)?;
    let n = circuit.layers.len();
    if n == 0 || out_point.len() != circuit.layers[0].out_vars() {
        return Err(Error::Length);
    }
    if let Some(p) = pads {
        if p.len() != crate::pad_count(circuit) {
            return Err(Error::Length);
        }
    }
    let rule = round_rule(second)?;
    let output = &values[n];
    let eo = eq_table(out_point);
    let mut out_value = F::ZERO;
    let mut k = 0;
    while k < output.len() {
        out_value = out_value.add(eo[k].mul(output[k]));
        k += 1;
    }

    let mut g0 = out_point.to_vec();
    let mut g1 = out_point.to_vec();
    let mut layers = Vec::with_capacity(n);
    let mut pad_base = 0;
    let mut claims = InputClaims {
        right_point: Vec::new(),
        left_point: Vec::new(),
        at_right: F::ZERO,
        at_left: F::ZERO,
    };
    let mut i = 0;
    while i < n {
        let layer = &circuit.layers[i];
        let alpha = transcript.squeeze();
        let e0 = eq_table(&g0);
        let e1 = eq_table(&g1);
        let mut terms = Vec::with_capacity(layer.terms.len());
        for t in &layer.terms {
            let e = at(&e0, t.out).add(alpha.mul(at(&e1, t.out)));
            terms.push((t.left, t.right, t.coef.mul(e)));
        }
        let vars = layer.in_vars();
        let mut st = LayerRounds {
            terms,
            wl: values[i].clone(),
            wr: values[i].clone(),
            vars,
            step: 0,
            pending: false,
            rule: rule.clone(),
            right_point: Vec::with_capacity(vars),
            left_point: Vec::with_capacity(vars),
        };
        let (round_pads, end) = layer_pads(vars, pad_base);
        let mut rounds = Vec::with_capacity(2 * vars);
        let mut buf = [F::ZERO; 2];
        let mut j = 0;
        while j < 2 * vars {
            st.message(&mut buf)?;
            if let Some(p) = pads {
                mask(&mut buf, &p[round_pads + 2 * j..round_pads + 2 * j + 2])?;
            }
            transcript.absorb(&buf);
            let x = st.rule().sample(transcript)?;
            st.bind(&x)?;
            rounds.push(buf);
            j += 1;
        }
        let (w_right, w_left) = (at(&st.wr, 0), at(&st.wl, 0));
        let mut wc = [w_right, w_left];
        if let Some(p) = pads {
            let (px, py, pz) = (p[end], p[end + 1], p[end + 2]);
            if pz != px.mul(py) {
                return Err(Error::Pads);
            }
            wc = [w_right.sub(px), w_left.sub(py)];
        }
        transcript.absorb(&wc);
        layers.push(LayerProof { rounds, wc });
        g0 = st.right_point;
        g1 = st.left_point;
        claims = InputClaims {
            right_point: g0.clone(),
            left_point: g1.clone(),
            at_right: w_right,
            at_left: w_left,
        };
        pad_base = end + 3;
        i += 1;
    }
    Ok((Proof { layers }, out_value, claims))
}

#[cfg(test)]
mod tests {
    #[test]
    fn fold_halves_with_zero_tail() {
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        struct F7(u8);
        impl ark_interop::RingElement for F7 {
            const ZERO: Self = F7(0);
            const ONE: Self = F7(1);
            fn add(self, r: Self) -> Self {
                F7((self.0 + r.0) % 7)
            }
            fn sub(self, r: Self) -> Self {
                F7((self.0 + 7 - r.0) % 7)
            }
            fn mul(self, r: Self) -> Self {
                F7(self.0 * r.0 % 7)
            }
        }
        impl ark_interop::FieldElement for F7 {
            fn inverse(self) -> Option<Self> {
                (1..7)
                    .map(F7)
                    .find(|x| ark_interop::RingElement::mul(self, *x) == F7(1))
            }
        }
        let mut t = alloc::vec![F7(1), F7(2), F7(3)];
        super::fold(&mut t, F7(2));
        // 1 + 2 (2 − 1) = 3; 3 + 2 (0 − 3) = −3 = 4
        assert_eq!(t, alloc::vec![F7(3), F7(4)]);
    }
}
