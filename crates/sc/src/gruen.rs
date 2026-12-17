//! The round message of an eq-factored round of degree 2 (Gruen), from
//! `G(1)` and `G(∞)`.

use ark_interop::FieldElement;

use crate::Error;

/// The coefficients `(c0, c1, c2, c3)` of the round polynomial
/// `h(Y) = scale · eq(r_j, Y) · G(Y)`, `eq(r, Y) = (1 − r)(1 − Y) + r Y`,
/// for an inner polynomial `G` of degree 2 (a product of two multilinear
/// tables, or `a · b − c`), given the claim `h(0) + h(1)`, `G(1)` and
/// `G(∞)` (the leading coefficient of `G`).
///
/// `G(0) = (claim / scale − r_j G(1)) / (1 − r_j)`; then
/// `G(Y) = G(0) + (G(1) − G(0) − G(∞)) Y + G(∞) Y²`, multiplied by
/// `scale · ((1 − r_j) + (r_j − (1 − r_j)) Y)`. No 2 appears, so
/// characteristic 2 works.
///
/// # Errors
///
/// [`Error::Zero`] if `1 − r_j` or `scale` is not invertible.
pub fn eq_round<F: FieldElement>(
    claim: F,
    scale: F,
    r_j: F,
    g1: F,
    ginf: F,
) -> Result<[F; 4], Error> {
    let inv_scale = scale.inverse().ok_or(Error::Zero)?;
    let inv_one_minus = F::ONE.sub(r_j).inverse().ok_or(Error::Zero)?;
    let g = inner_poly(claim.mul(inv_scale), r_j, inv_one_minus, g1, ginf);
    Ok(times_eq(scale, r_j, g))
}

/// The coefficients of `G` from `inner = (1 − r) G(0) + r G(1)` (the
/// claim divided by the scale), `1 / (1 − r)`, `G(1)` and `G(∞)`.
pub(crate) fn inner_poly<F: FieldElement>(
    inner: F,
    r_j: F,
    inv_one_minus: F,
    g1: F,
    ginf: F,
) -> [F; 3] {
    let g0 = inner.sub(r_j.mul(g1)).mul(inv_one_minus);
    [g0, g1.sub(g0).sub(ginf), ginf]
}

/// `scale · eq(r_j, Y) · G(Y)` from the coefficients of `G`.
pub(crate) fn times_eq<F: FieldElement>(scale: F, r_j: F, g: [F; 3]) -> [F; 4] {
    let e0 = F::ONE.sub(r_j);
    let e1 = r_j.sub(e0);
    [
        scale.mul(e0.mul(g[0])),
        scale.mul(e0.mul(g[1]).add(e1.mul(g[0]))),
        scale.mul(e0.mul(g[2]).add(e1.mul(g[1]))),
        scale.mul(e1.mul(g[2])),
    ]
}

/// `G(x)` from its coefficients.
pub(crate) fn eval2<F: FieldElement>(g: [F; 3], x: F) -> F {
    g[0].add(x.mul(g[1].add(x.mul(g[2]))))
}

/// `eq(r, x) = (1 − r)(1 − x) + r x`.
pub(crate) fn eq1<F: FieldElement>(r: F, x: F) -> F {
    F::ONE.sub(r).mul(F::ONE.sub(x)).add(r.mul(x))
}
