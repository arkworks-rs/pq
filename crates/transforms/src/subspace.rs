//! An affine subspace of a field of characteristic 2 over the two-element
//! field, with the additive transform of Lin, Chung and Han.

use alloc::vec;
use alloc::vec::Vec;

use crate::{check_shape, Domain, Error, FieldElement};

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
        let mut values = basis.to_vec();
        let mut at_offset = offset;
        let mut normalized = vec![E::ZERO; dimension * dimension];
        let mut normalized_offset = Vec::with_capacity(dimension);
        for (i, row) in normalized.chunks_exact_mut(dimension.max(1)).enumerate() {
            let pivot = values[i];
            // Zero exactly when `β_i` is in the span of the earlier vectors.
            let scale = pivot.inverse().ok_or(Error::Basis)?;
            for (slot, value) in row.iter_mut().zip(&values) {
                *slot = value.mul(scale);
            }
            normalized_offset.push(at_offset.mul(scale));
            for value in &mut values {
                *value = value.mul(value.add(pivot));
            }
            at_offset = at_offset.mul(at_offset.add(pivot));
        }
        Ok(Self {
            basis: basis.to_vec(),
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

    /// `W_layer(point(index))`. It ignores the bits of `index` below `layer`.
    fn normalized_at(&self, layer: usize, index: usize) -> E {
        let dimension = self.basis.len();
        let row = &self.normalized[layer * dimension..(layer + 1) * dimension];
        let mut value = self.normalized_offset[layer];
        for (s, term) in row.iter().enumerate().skip(layer) {
            if (index >> s) & 1 == 1 {
                value = value.add(*term);
            }
        }
        value
    }
}

impl<E: FieldElement> Domain for Subspace<E> {
    type Elt = E;

    fn log_size(&self) -> u32 {
        // Below `usize::BITS`, checked at construction.
        self.basis.len() as u32
    }

    fn point(&self, index: usize) -> Option<E> {
        if index >= self.size() {
            return None;
        }
        let mut point = self.offset;
        for (s, vector) in self.basis.iter().enumerate() {
            if (index >> s) & 1 == 1 {
                point = point.add(*vector);
            }
        }
        Some(point)
    }

    fn basis_row(&self, index: usize, out: &mut [E]) -> Result<(), Error> {
        if index >= self.size() {
            return Err(Error::Index);
        }
        if out.len() > self.size() {
            return Err(Error::Length);
        }
        let Some(first) = out.first_mut() else {
            return Ok(());
        };
        *first = E::ONE;
        let mut filled = 1usize;
        let mut layer = 0usize;
        while filled < out.len() {
            let factor = self.normalized_at(layer, index);
            let (low, high) = out.split_at_mut(filled);
            for (slot, value) in high.iter_mut().zip(low.iter()) {
                *slot = value.mul(factor);
            }
            filled *= 2;
            layer += 1;
        }
        Ok(())
    }

    fn forward_rows(&self, rows: usize, data: &mut [E]) -> Result<(), Error> {
        check_shape(self.size(), rows, data.len())?;
        for layer in (0..self.basis.len()).rev() {
            let half = 1usize << layer;
            for (block, values) in data.chunks_exact_mut(2 * half * rows).enumerate() {
                let twiddle = self.normalized_at(layer, block << (layer + 1));
                let (low, high) = values.split_at_mut(half * rows);
                for (u, v) in low.iter_mut().zip(high.iter_mut()) {
                    *u = u.add(v.mul(twiddle));
                    *v = u.add(*v);
                }
            }
        }
        Ok(())
    }

    fn inverse_rows(&self, rows: usize, data: &mut [E]) -> Result<(), Error> {
        check_shape(self.size(), rows, data.len())?;
        for layer in 0..self.basis.len() {
            let half = 1usize << layer;
            for (block, values) in data.chunks_exact_mut(2 * half * rows).enumerate() {
                let twiddle = self.normalized_at(layer, block << (layer + 1));
                let (low, high) = values.split_at_mut(half * rows);
                for (u, v) in low.iter_mut().zip(high.iter_mut()) {
                    *v = u.add(*v);
                    *u = u.add(v.mul(twiddle));
                }
            }
        }
        Ok(())
    }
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
