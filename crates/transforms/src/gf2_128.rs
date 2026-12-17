//! The subspace domain over GF(2^128), on CPU-specific kernels.
//!
//! [`Gf2_128Subspace`] is [`Subspace`] for one field: polynomials over GF(2)
//! modulo x^128 + x^7 + x^2 + x + 1, with [`Element`] as the element. It
//! returns what `Subspace<Element>` returns. Where the CPU has AVX-512F and
//! VPCLMULQDQ the two transforms run on the kernels of `ark-hardware`;
//! elsewhere, and for everything but the transforms, it is the portable
//! code.

use ark_hardware::ark_transforms::gf2_128::{FourLayers, Gf2_128, Multiplier};

pub use ark_hardware::ark_transforms::gf2_128::Element;

use crate::{check_shape, Domain, Error, FieldElement, RingElement, Subspace};

impl RingElement for Element {
    const ZERO: Self = Element(0);
    const ONE: Self = Element(1);

    #[inline]
    fn add(self, rhs: Self) -> Self {
        Element::add(self, rhs)
    }

    #[inline]
    fn sub(self, rhs: Self) -> Self {
        Element::add(self, rhs)
    }

    #[inline]
    fn mul(self, rhs: Self) -> Self {
        Element::mul(self, rhs)
    }
}

impl FieldElement for Element {
    #[inline]
    fn inverse(self) -> Option<Self> {
        Element::inverse(self)
    }
}

/// An affine subspace of GF(2^128) whose transforms use the CPU's carry-less
/// multiplication where there is one.
#[derive(Clone, Debug)]
pub struct Gf2_128Subspace {
    portable: Subspace<Element>,
    kernels: Option<Gf2_128>,
}

impl Gf2_128Subspace {
    /// The span of `basis`. Errors as [`Subspace::new`].
    pub fn new(basis: &[Element]) -> Result<Self, Error> {
        Self::affine(basis, Element(0))
    }

    /// The span of `basis` moved by `offset`. Errors as
    /// [`Subspace::affine`].
    pub fn affine(basis: &[Element], offset: Element) -> Result<Self, Error> {
        Ok(Self {
            portable: Subspace::affine(basis, offset)?,
            kernels: Gf2_128::detect(),
        })
    }

    /// The same domain as portable code.
    pub fn portable(&self) -> &Subspace<Element> {
        &self.portable
    }

    /// Whether the transforms run on the kernels on this CPU.
    pub fn is_accelerated(&self) -> bool {
        self.kernels.is_some()
    }

    /// The multiplier of block `block` at depth `depth`, where depth 0 is
    /// the layer with one block.
    fn multiplier(&self, depth: usize, block: usize) -> Result<u128, Error> {
        let layer = (self.portable.log_size() as usize)
            .checked_sub(depth + 1)
            .ok_or(Error::Index)?;
        self.portable
            .twiddle(layer, block)
            .map(|t| t.0)
            .ok_or(Error::Index)
    }

    /// The forward transform, four layers at a time while four remain and
    /// then one at a time.
    fn forward_on(&self, cpu: Gf2_128, rows: usize, data: &mut [u128]) -> Result<(), Error> {
        let dimension = self.portable.log_size() as usize;
        let mut depth = 0;
        while depth + 4 <= dimension {
            let cells = rows << (dimension - depth);
            for (b, block) in data.chunks_exact_mut(cells).enumerate() {
                // The block's own multiplier, then its halves', its
                // quarters' and its eighths'.
                let mut multipliers = [0u128; 15];
                let mut next = 0;
                for sub in 0..4 {
                    for k in 0..1usize << sub {
                        multipliers[next] = self.multiplier(depth + sub, (b << sub) + k)?;
                        next += 1;
                    }
                }
                let sixteenth = cells / rows / 16;
                cpu.four_layers(block, rows, &FourLayers::new(&multipliers), 0..sixteenth);
            }
            depth += 4;
        }
        while depth < dimension {
            let cells = rows << (dimension - depth);
            for (b, block) in data.chunks_exact_mut(cells).enumerate() {
                let (top, bottom) = block.split_at_mut(cells / 2);
                cpu.butterfly(top, bottom, Multiplier::new(self.multiplier(depth, b)?));
            }
            depth += 1;
        }
        Ok(())
    }

    /// The inverse transform: the layers in the opposite order, each
    /// butterfly undone (`v <- u + v`, then `u <- u + t * v`).
    fn inverse_on(&self, cpu: Gf2_128, rows: usize, data: &mut [u128]) -> Result<(), Error> {
        let dimension = self.portable.log_size() as usize;
        let mut depth = dimension;
        while depth > 0 {
            depth -= 1;
            let cells = rows << (dimension - depth);
            for (b, block) in data.chunks_exact_mut(cells).enumerate() {
                let (top, bottom) = block.split_at_mut(cells / 2);
                for (v, u) in bottom.iter_mut().zip(top.iter()) {
                    *v ^= *u;
                }
                cpu.add_scaled(top, bottom, Multiplier::new(self.multiplier(depth, b)?));
            }
        }
        Ok(())
    }
}

impl Domain for Gf2_128Subspace {
    type Elt = Element;

    fn log_size(&self) -> u32 {
        self.portable.log_size()
    }

    fn point(&self, index: usize) -> Option<Element> {
        self.portable.point(index)
    }

    fn basis_row(&self, index: usize, out: &mut [Element]) -> Result<(), Error> {
        self.portable.basis_row(index, out)
    }

    fn forward_rows(&self, rows: usize, data: &mut [Element]) -> Result<(), Error> {
        let Some(cpu) = self.kernels else {
            return self.portable.forward_rows(rows, data);
        };
        check_shape(self.size(), rows, data.len())?;
        self.forward_on(cpu, rows, Element::as_words_mut(data))
    }

    fn inverse_rows(&self, rows: usize, data: &mut [Element]) -> Result<(), Error> {
        let Some(cpu) = self.kernels else {
            return self.portable.inverse_rows(rows, data);
        };
        check_shape(self.size(), rows, data.len())?;
        self.inverse_on(cpu, rows, Element::as_words_mut(data))
    }
}
