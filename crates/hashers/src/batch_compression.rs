/// A function from exactly `INPUT_BYTES` bytes to `OUTPUT_BYTES` bytes,
/// applied to many inputs at once.
///
/// A value of the implementing type is the function: it holds whatever every
/// input shares (a key, the state after a common first block, or nothing).
/// The portable constructions in this crate and the CPU-specific ones in
/// `ark-hardware` implement the same trait and return the same bytes, so a
/// caller stages inputs once and is generic over which one runs.
pub trait BatchCompression<const INPUT_BYTES: usize, const OUTPUT_BYTES: usize> {
    /// Calls to the underlying compression function per input.
    const PRIMITIVE_CALLS: usize;

    /// The function on one input.
    fn compress(&self, input: &[u8; INPUT_BYTES]) -> [u8; OUTPUT_BYTES];

    /// `outputs[i] = compress(inputs[i])`. This is the entry point callers
    /// use; an implementation with a batched kernel overrides it.
    fn compress_many(&self, inputs: &[[u8; INPUT_BYTES]], outputs: &mut [[u8; OUTPUT_BYTES]]) {
        assert_eq!(inputs.len(), outputs.len());
        // indexed rather than `zip`, which the Lean extraction lacks a model for
        for index in 0..inputs.len() {
            outputs[index] = self.compress(&inputs[index]);
        }
    }
}
