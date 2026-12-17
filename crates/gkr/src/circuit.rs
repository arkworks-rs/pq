//! Layered circuits with one sparse quadratic form per layer.

use alloc::vec;
use alloc::vec::Vec;

use crate::Error;
use ark_interop::FieldElement;

/// One term of a layer: output `out` receives `coef · W[left] · W[right]`,
/// where `W` is the layer's input.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Term<F> {
    /// The output wire.
    pub out: usize,
    /// The first input wire.
    pub left: usize,
    /// The second input wire.
    pub right: usize,
    /// The coefficient.
    pub coef: F,
}

/// `V[g] = ∑_{terms with out = g} coef · W[left] · W[right]`.
///
/// Linear gates, constants and copies are quadratic terms with a constant
/// wire: keep the value 1 on some input wire `one` and write `k · x` as
/// `(out, one, x, k)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Layer<F> {
    /// The number of input wires (need not be a power of two).
    pub in_width: usize,
    /// The number of output wires (need not be a power of two).
    pub out_width: usize,
    /// The terms.
    pub terms: Vec<Term<F>>,
}

/// Layers from the output down: `layers[0]` produces the circuit's output
/// from the output of `layers[1]`, and the last layer reads the circuit's
/// input.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Circuit<F> {
    /// The layers, output first.
    pub layers: Vec<Layer<F>>,
}

/// `⌈log2 n⌉`, with `log(0) = log(1) = 0`.
pub(crate) fn log2_ceil(n: usize) -> usize {
    let mut k = 0;
    while (1usize << k) < n {
        k += 1;
    }
    k
}

impl<F: FieldElement> Layer<F> {
    /// The number of variables of the input side.
    pub fn in_vars(&self) -> usize {
        log2_ceil(self.in_width)
    }

    /// The number of variables of the output side.
    pub fn out_vars(&self) -> usize {
        log2_ceil(self.out_width)
    }

    /// The layer's output on `input`.
    ///
    /// # Errors
    ///
    /// [`Error::Length`] if `input.len() != in_width`.
    pub fn eval(&self, input: &[F]) -> Result<Vec<F>, Error> {
        if input.len() != self.in_width {
            return Err(Error::Length);
        }
        let mut out = vec![F::ZERO; self.out_width];
        for t in &self.terms {
            let v = t.coef.mul(input[t.left]).mul(input[t.right]);
            out[t.out] = out[t.out].add(v);
        }
        Ok(out)
    }

    fn check(&self) -> Result<(), Error> {
        for t in &self.terms {
            if t.out >= self.out_width || t.left >= self.in_width || t.right >= self.in_width {
                return Err(Error::Circuit);
            }
        }
        Ok(())
    }
}

impl<F: FieldElement> Circuit<F> {
    /// Checks every term and that adjacent widths agree.
    ///
    /// # Errors
    ///
    /// [`Error::Circuit`] otherwise.
    pub fn check(&self) -> Result<(), Error> {
        let mut i = 0;
        while i < self.layers.len() {
            self.layers[i].check()?;
            if i + 1 < self.layers.len() && self.layers[i].in_width != self.layers[i + 1].out_width
            {
                return Err(Error::Circuit);
            }
            i += 1;
        }
        Ok(())
    }

    /// The input width (that of the last layer).
    pub fn input_width(&self) -> usize {
        self.layers.last().map_or(0, |l| l.in_width)
    }

    /// The values of every layer's input, from the circuit's input up:
    /// `values[i]` is the input of `layers[i]`, and the last entry is the
    /// circuit's output.
    ///
    /// # Errors
    ///
    /// [`Error::Circuit`] for a bad circuit, [`Error::Length`] for a wrong
    /// input.
    pub fn eval_all(&self, input: &[F]) -> Result<Vec<Vec<F>>, Error> {
        self.check()?;
        let n = self.layers.len();
        let mut values: Vec<Vec<F>> = vec![Vec::new(); n + 1];
        let mut cur = input.to_vec();
        let mut i = n;
        while i > 0 {
            i -= 1;
            let next = self.layers[i].eval(&cur)?;
            values[i] = cur;
            cur = next;
        }
        values[n] = cur;
        Ok(values)
    }

    /// A binary product tree: input of width `2^k`, output of width one,
    /// the product of all inputs. Layer `i` multiplies adjacent pairs.
    pub fn grand_product(k: usize) -> Self {
        let mut layers = Vec::with_capacity(k);
        let mut i = 0;
        while i < k {
            // layers[0] is the root: out width 1, in width 2.
            let out_width = 1usize << i;
            let mut terms = Vec::with_capacity(out_width);
            let mut g = 0;
            while g < out_width {
                terms.push(Term {
                    out: g,
                    left: 2 * g,
                    right: 2 * g + 1,
                    coef: F::ONE,
                });
                g += 1;
            }
            layers.push(Layer {
                in_width: 2 * out_width,
                out_width,
                terms,
            });
            i += 1;
        }
        Self { layers }
    }
}
