//! An affine subspace of a field of characteristic 2 over the two-element
//! field, with the additive transform of Lin, Chung and Han.

use alloc::vec::Vec;

use ark_interop::FieldElement;

use crate::{check_shape, Domain, Error};

/// The points `offset + ∑ a_s · β_s` for bits `a_s`, in a field of
/// characteristic 2. The point with index `a` takes its bits from `a`, the
/// lowest bit choosing `β_0`.
///
/// # Basis
///
/// Let `W_i` be the polynomial vanishing exactly on the span of
/// `β_0, …, β_{i-1}`, scaled so that `W_i(β_i) = 1`. The basis polynomial
/// `b_j` is the product of the `W_i` over the set bits `i` of `j`. `W_i` has
/// degree `2^i`, so `b_j` has degree `j`.
///
/// # Transform
///
/// `W_i` is additive and is constant on each block of `2^i` consecutive
/// points, so one layer is `u ← u + t·v`, `v ← u + v` with one `t` per block
/// of `2^(i+1)` points. Layers run from the largest block to the smallest.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Subspace<E> {
    basis: Vec<E>,
    offset: E,
    /// `W_i(β_s)` at `i * dimension + s`; zero for `s < i`.
    normalized: Vec<E>,
    /// `W_i(offset)` at `i`.
    normalized_offset: Vec<E>,
}

impl<E: FieldElement> Subspace<E> {
    /// The span of `basis`.
    ///
    /// # Errors
    ///
    /// [`Error::Characteristic`] if the field does not have characteristic 2,
    /// [`Error::Basis`] if the vectors are linearly dependent,
    /// [`Error::TooLarge`] if there are `usize::BITS` of them or more.
    pub fn new(basis: &[E]) -> Result<Self, Error> {
        Self::affine(basis, E::ZERO)
    }

    /// The span of `basis` moved by `offset`.
    ///
    /// # Errors
    ///
    /// As for [`new`](Self::new).
    pub fn affine(basis: &[E], offset: E) -> Result<Self, Error> {
        let dimension = basis.len();
        if dimension >= usize::BITS as usize {
            return Err(Error::TooLarge);
        }
        if E::ONE.add(E::ONE) != E::ZERO {
            return Err(Error::Characteristic);
        }
        // `values[s]` is the unscaled vanishing polynomial of the span of the
        // first `i` vectors at `β_s`. The next one is `V(x) · (V(x) + V(β_i))`.
        let mut values = copied(basis);
        let mut at_offset = offset;
        let mut normalized = Vec::with_capacity(dimension * dimension);
        let mut normalized_offset = Vec::with_capacity(dimension);
        let mut i = 0usize;
        while i < dimension {
            let pivot = values[i];
            // Zero exactly when `β_i` is in the span of the earlier vectors.
            let scale = match pivot.inverse() {
                Some(scale) => scale,
                None => return Err(Error::Basis),
            };
            let mut s = 0usize;
            while s < dimension {
                normalized.push(values[s].mul(scale));
                s += 1;
            }
            normalized_offset.push(at_offset.mul(scale));
            let mut s = 0usize;
            while s < dimension {
                values[s] = values[s].mul(values[s].add(pivot));
                s += 1;
            }
            at_offset = at_offset.mul(at_offset.add(pivot));
            i += 1;
        }
        Ok(Self {
            basis: copied(basis),
            offset,
            normalized,
            normalized_offset,
        })
    }

    /// The vectors spanning the subspace.
    pub fn basis(&self) -> &[E] {
        &self.basis
    }

    /// The offset; `ZERO` for a linear subspace.
    pub fn offset(&self) -> E {
        self.offset
    }

    /// The number of points, `2^dimension`.
    fn points(&self) -> usize {
        // The dimension is below `usize::BITS`, checked at construction.
        1usize << self.basis.len()
    }

    /// `W_layer(point(index))`. It ignores the bits of `index` below `layer`.
    fn normalized_at(&self, layer: usize, index: usize) -> E {
        let dimension = self.basis.len();
        let mut value = self.normalized_offset[layer];
        let mut s = layer;
        while s < dimension {
            if (index >> s) & 1 == 1 {
                value = value.add(self.normalized[layer * dimension + s]);
            }
            s += 1;
        }
        value
    }

    /// One layer of the forward transform: in every block of `2^(layer+1)`
    /// entries, `u ← u + t·v` and `v ← u + v` for the block's `t`.
    fn forward_layer(&self, layer: usize, rows: usize, data: &mut [E]) {
        let half = (1usize << layer) * rows;
        let blocks = self.points() >> (layer + 1);
        let mut block = 0usize;
        while block < blocks {
            let twiddle = self.normalized_at(layer, block << (layer + 1));
            let base = block * 2 * half;
            let mut j = 0usize;
            while j < half {
                let v = data[base + half + j];
                let u = data[base + j].add(v.mul(twiddle));
                data[base + j] = u;
                data[base + half + j] = u.add(v);
                j += 1;
            }
            block += 1;
        }
    }

    /// The inverse of [`forward_layer`](Self::forward_layer).
    fn inverse_layer(&self, layer: usize, rows: usize, data: &mut [E]) {
        let half = (1usize << layer) * rows;
        let blocks = self.points() >> (layer + 1);
        let mut block = 0usize;
        while block < blocks {
            let twiddle = self.normalized_at(layer, block << (layer + 1));
            let base = block * 2 * half;
            let mut j = 0usize;
            while j < half {
                let u = data[base + j];
                let v = u.add(data[base + half + j]);
                data[base + half + j] = v;
                data[base + j] = u.add(v.mul(twiddle));
                j += 1;
            }
            block += 1;
        }
    }
}

impl<E: FieldElement> Domain for Subspace<E> {
    type Elt = E;

    fn log_size(&self) -> u32 {
        // Below `usize::BITS`, checked at construction.
        self.basis.len() as u32
    }

    fn point(&self, index: usize) -> Option<E> {
        if index >= self.points() {
            return None;
        }
        let mut point = self.offset;
        let mut s = 0usize;
        while s < self.basis.len() {
            if (index >> s) & 1 == 1 {
                point = point.add(self.basis[s]);
            }
            s += 1;
        }
        Some(point)
    }

    fn basis_row(&self, index: usize, out: &mut [E]) -> Result<(), Error> {
        if index >= self.points() {
            return Err(Error::Index);
        }
        if out.len() > self.points() {
            return Err(Error::Length);
        }
        if out.is_empty() {
            return Ok(());
        }
        out[0] = E::ONE;
        // Entries below `filled` are final; the next `filled` are those times
        // the next factor.
        let mut filled = 1usize;
        let mut layer = 0usize;
        while filled < out.len() {
            let factor = self.normalized_at(layer, index);
            let mut j = 0usize;
            while j < filled && filled + j < out.len() {
                out[filled + j] = out[j].mul(factor);
                j += 1;
            }
            filled *= 2;
            layer += 1;
        }
        Ok(())
    }

    fn forward_rows(&self, rows: usize, data: &mut [E]) -> Result<(), Error> {
        check_shape(self.points(), rows, data.len())?;
        let mut layer = self.basis.len();
        while layer > 0 {
            layer -= 1;
            self.forward_layer(layer, rows, data);
        }
        Ok(())
    }

    fn inverse_rows(&self, rows: usize, data: &mut [E]) -> Result<(), Error> {
        check_shape(self.points(), rows, data.len())?;
        let mut layer = 0usize;
        while layer < self.basis.len() {
            self.inverse_layer(layer, rows, data);
            layer += 1;
        }
        Ok(())
    }
}

/// A copy of `slice`.
fn copied<E: Copy>(slice: &[E]) -> Vec<E> {
    let mut out = Vec::with_capacity(slice.len());
    let mut i = 0usize;
    while i < slice.len() {
        out.push(slice[i]);
        i += 1;
    }
    out
}

impl<E: FieldElement> Subspace<E> {
    /// The multiplier of one butterfly block, for callers that run the
    /// butterflies with their own code.
    ///
    /// Layer `layer` pairs entries `2^layer` apart, inside blocks of
    /// `2^(layer + 1)` consecutive entries; block `block` starts at entry
    /// `block * 2^(layer + 1)`. With `t = twiddle(layer, block)`, the forward
    /// step on a pair `(u, v)` of that block is `u ← u + t·v` and then
    /// `v ← u + v`. [`forward_rows`](Domain::forward_rows) runs the layers
    /// from `log_size() - 1` down to `0`.
    ///
    /// `None` if `layer >= log_size()` or the layer has no such block.
    pub fn twiddle(&self, layer: usize, block: usize) -> Option<E> {
        let dimension = self.basis.len();
        if layer >= dimension || block >> (dimension - layer - 1) != 0 {
            return None;
        }
        Some(self.normalized_at(layer, block << (layer + 1)))
    }
}
