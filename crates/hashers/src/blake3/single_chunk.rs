// BLAKE3 for inputs of at most one chunk: the compression function and the
// chunk chaining rule, with no tree above them.
// spec: https://github.com/BLAKE3-team/BLAKE3-specs/blob/master/blake3.pdf (section 2)

/// The longest input: one chunk.
pub(crate) const MAX_INPUT: usize = 1024;

pub(crate) const IV: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];
const MSG_PERMUTATION: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];

const CHUNK_START: u32 = 1 << 0;
const CHUNK_END: u32 = 1 << 1;
const ROOT: u32 = 1 << 3;
pub(crate) const KEYED_HASH: u32 = 1 << 4;
pub(crate) const DERIVE_KEY_CONTEXT: u32 = 1 << 5;
pub(crate) const DERIVE_KEY_MATERIAL: u32 = 1 << 6;

/// The quarter-round.
#[inline(always)]
fn g(state: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, mx: u32, my: u32) {
    state[a] = state[a].wrapping_add(state[b]).wrapping_add(mx);
    state[d] = (state[d] ^ state[a]).rotate_right(16);
    state[c] = state[c].wrapping_add(state[d]);
    state[b] = (state[b] ^ state[c]).rotate_right(12);
    state[a] = state[a].wrapping_add(state[b]).wrapping_add(my);
    state[d] = (state[d] ^ state[a]).rotate_right(8);
    state[c] = state[c].wrapping_add(state[d]);
    state[b] = (state[b] ^ state[c]).rotate_right(7);
}

#[inline(always)]
fn round(state: &mut [u32; 16], m: &[u32; 16]) {
    // Columns.
    g(state, 0, 4, 8, 12, m[0], m[1]);
    g(state, 1, 5, 9, 13, m[2], m[3]);
    g(state, 2, 6, 10, 14, m[4], m[5]);
    g(state, 3, 7, 11, 15, m[6], m[7]);
    // Diagonals.
    g(state, 0, 5, 10, 15, m[8], m[9]);
    g(state, 1, 6, 11, 12, m[10], m[11]);
    g(state, 2, 7, 8, 13, m[12], m[13]);
    g(state, 3, 4, 9, 14, m[14], m[15]);
}

/// The compression function, truncated to the chaining value: the first
/// eight words of its output. The chunk counter is zero, as it is for the
/// only chunk of an input.
pub(crate) fn compress(cv: &[u32; 8], block: &[u8; 64], block_len: u32, flags: u32) -> [u32; 8] {
    let mut m = [0u32; 16];
    for index in 0..16 {
        m[index] = u32::from_le_bytes([
            block[4 * index],
            block[4 * index + 1],
            block[4 * index + 2],
            block[4 * index + 3],
        ]);
    }
    let mut state = [
        cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7], IV[0], IV[1], IV[2], IV[3], 0, 0,
        block_len, flags,
    ];
    for r in 0..7 {
        round(&mut state, &m);
        if r < 6 {
            let mut permuted = [0u32; 16];
            for index in 0..16 {
                permuted[index] = m[MSG_PERMUTATION[index]];
            }
            m = permuted;
        }
    }
    let mut out = [0u32; 8];
    for index in 0..8 {
        out[index] = state[index] ^ state[index + 8];
    }
    out
}

/// The root chaining value of the single chunk `input` under `key`, in the
/// mode `mode_flags` selects.
#[allow(
    clippy::manual_memcpy,
    reason = "kept in the form the Lean extraction models"
)]
pub(crate) fn chunk(key: &[u32; 8], mode_flags: u32, input: &[u8]) -> [u32; 8] {
    assert!(input.len() <= MAX_INPUT, "input exceeds one chunk");
    // An empty input is one empty block.
    let blocks = if input.is_empty() {
        1
    } else {
        input.len().div_ceil(64)
    };
    let mut cv = *key;
    for b in 0..blocks {
        let start = 64 * b;
        let len = if input.len() - start < 64 {
            input.len() - start
        } else {
            64
        };
        let mut block = [0u8; 64];
        for index in 0..len {
            block[index] = input[start + index];
        }
        let mut flags = mode_flags;
        if b == 0 {
            flags |= CHUNK_START;
        }
        if b == blocks - 1 {
            flags |= CHUNK_END | ROOT;
        }
        cv = compress(&cv, &block, len as u32, flags);
    }
    cv
}
