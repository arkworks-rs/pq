//! The composition `a · b − c`.

use ark_interop::RingElement;

use crate::Composition;

/// `g(a, b, c) = a · b − c`: arity 3, degree 2. In characteristic 2 this is
/// `a · b + c`. The constraint of an R1CS row (`a`, `b`, `c` the row's
/// three inner products); with [`EqFactored`](crate::EqFactored) it is a
/// zero-check in memory.
#[derive(Clone, Copy, Debug, Default)]
pub struct MulSub;

impl<F: RingElement> Composition<F> for MulSub {
    fn arity(&self) -> usize {
        3
    }

    fn degree(&self) -> usize {
        2
    }

    fn accumulate(&self, lo: &[F], hi: &[F], scale: F, acc: &mut [F]) {
        // (a0 + X da)(b0 + X db) − (c0 + X dc).
        let (a0, b0, c0) = (lo[0], lo[1], lo[2]);
        let da = hi[0].sub(a0);
        let db = hi[1].sub(b0);
        let dc = hi[2].sub(c0);
        let k0 = a0.mul(b0).sub(c0);
        let k1 = a0.mul(db).add(da.mul(b0)).sub(dc);
        let k2 = da.mul(db);
        acc[0] = acc[0].add(scale.mul(k0));
        acc[1] = acc[1].add(scale.mul(k1));
        acc[2] = acc[2].add(scale.mul(k2));
    }
}
