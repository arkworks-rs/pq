// The message length and vertex index are written as `as u64` below; that is
// lossless only while `usize` is at most 64 bits wide.
const _: () = assert!(usize::BITS <= 64);

// Note: if λ = 128 bits == 16 bytes, then 2λ bytes = 32 bytes etc.
/// The byte length of a separator for a security parameter measured in bytes.
pub const fn separator_len_bytes(lambda_bytes: usize) -> usize {
    4 * lambda_bytes + 19
}

/// A layer's fixed separator prefix, completed separately for every node.
/// Hashers report the position of each output node. `indices`, when present,
/// maps those positions onto the global indices the nodes were committed
/// under; verification reconstructs a subset, committing walks whole layers.
#[derive(Clone, Copy)]
pub struct Separator<'a, const SEP_LEN_BYTES: usize> {
    buf: [u8; SEP_LEN_BYTES],
    indices: Option<&'a [usize]>,
    first: usize,
}

impl<'a, const SEP_LEN_BYTES: usize> Separator<'a, SEP_LEN_BYTES> {
    /// `protocol_id || session_id`, fixed once for a tree configuration. The
    /// message length, layer, index, and count fields are completed later.
    /// Returns `None` unless `SEP_LEN_BYTES` is twice the id length plus the
    /// nineteen bytes of those fields.
    pub fn prefix<const TWO_LAMBDA_BYTES: usize>(
        protocol_id: &[u8; TWO_LAMBDA_BYTES],
        session_id: &[u8; TWO_LAMBDA_BYTES],
    ) -> Option<[u8; SEP_LEN_BYTES]> {
        if SEP_LEN_BYTES != 2 * TWO_LAMBDA_BYTES + 19 {
            return None;
        }
        let mut buf = [0u8; SEP_LEN_BYTES];
        buf[..TWO_LAMBDA_BYTES].copy_from_slice(protocol_id);
        buf[TWO_LAMBDA_BYTES..2 * TWO_LAMBDA_BYTES].copy_from_slice(session_id);
        Some(buf)
    }

    /// Fix the message length and this layer's index on top of a prefix.
    /// Positions are global indices. Every separator of a commitment carries
    /// the message length, so an opening only verifies under the length the
    /// message was committed with.
    pub fn for_layer(prefix: &[u8; SEP_LEN_BYTES], message_len: usize, layer: u16) -> Self {
        let mut buf = *prefix;
        let p = SEP_LEN_BYTES - 19;
        buf[p..p + 8].copy_from_slice(&(message_len as u64).to_le_bytes());
        buf[p + 8..p + 10].copy_from_slice(&layer.to_le_bytes());
        Self {
            buf,
            indices: None,
            first: 0,
        }
    }

    /// The same layer, where positions name only these global indices: the
    /// queried leaves, or the single parent of a reconstructed window.
    pub fn for_queried<'b>(&self, indices: &'b [usize]) -> Separator<'b, SEP_LEN_BYTES> {
        Separator {
            buf: self.buf,
            indices: Some(indices),
            first: 0,
        }
    }

    /// Complete the separator with this node's global index and child count.
    /// The same layer, with position 0 standing for vertex `first`: for
    /// hashing a range of a layer that does not start at its first vertex.
    pub fn starting_at(&self, first: usize) -> Separator<'a, SEP_LEN_BYTES> {
        Separator {
            buf: self.buf,
            indices: self.indices,
            first,
        }
    }

    /// The bytes every vertex of the layer shares: `pid ‖ sid ‖ n ‖ level`.
    ///
    /// A hasher need not absorb the separator as message bytes. It may derive
    /// a key from these bytes once per layer and bind [`Self::index`] and the
    /// child count per vertex, as long as distinct `(layer bytes, index,
    /// count)` triples stay distinguishable.
    #[inline]
    pub fn layer_bytes(&self) -> &[u8] {
        &self.buf[..SEP_LEN_BYTES - 9]
    }

    /// The vertex index within its layer of the vertex at `position`.
    #[inline]
    pub fn index(&self, position: usize) -> usize {
        // Copied out before matching: Aeneas cannot match on the borrowed field.
        let indices = self.indices;
        match indices {
            Some(indices) => indices[self.first + position],
            None => self.first + position,
        }
    }

    #[inline]
    #[allow(
        clippy::expect_used,
        reason = "placement validation rejects arities above 255, and a vertex has at most its arity's children"
    )]
    pub fn for_node(&self, position: usize, count: usize) -> [u8; SEP_LEN_BYTES] {
        let index = self.index(position);
        let mut buf = self.buf;
        let p = SEP_LEN_BYTES - 9;
        buf[p..p + 8].copy_from_slice(&(index as u64).to_le_bytes());
        // The arity is validated (at most 255) when the tree is built.
        // `Option::unwrap`, not `expect` or `Result::unwrap`: the Lean
        // extraction has no model of `Debug` for `TryFromIntError`, and a
        // message string becomes Aeneas's `toStr`, whose length proof uses
        // `native_decide`.
        #[allow(
            clippy::unwrap_used,
            reason = "arity validated at construction; see above"
        )]
        let count = u8::try_from(count).ok().unwrap();
        buf[p + 8] = count;
        buf
    }
}

#[cfg(test)]
mod tests {
    use super::{separator_len_bytes, Separator};

    const LAMBDA_BYTES: usize = 2;
    const TWO_LAMBDA_BYTES: usize = 2 * LAMBDA_BYTES;
    const SEP_LEN_BYTES: usize = separator_len_bytes(LAMBDA_BYTES);

    fn separator(
        protocol_id: &[u8; TWO_LAMBDA_BYTES],
        session_id: &[u8; TWO_LAMBDA_BYTES],
        message_len: usize,
        layer: u16,
    ) -> Separator<'static, SEP_LEN_BYTES> {
        Separator::for_layer(
            &Separator::prefix(protocol_id, session_id).unwrap(),
            message_len,
            layer,
        )
    }

    #[test]
    fn separator_layout() {
        let t = separator(b"prot", b"sess", 77, 3).for_node(9, 2);
        assert_eq!(&t[..4], b"prot");
        assert_eq!(&t[4..8], b"sess");
        assert_eq!(t[8..16], 77u64.to_le_bytes());
        assert_eq!(t[16..18], 3u16.to_le_bytes());
        assert_eq!(t[18..26], 9u64.to_le_bytes());
        assert_eq!(t[26], 2);
        assert_eq!(t.len(), 27);
    }

    #[test]
    fn injective_in_each_domain() {
        let base = separator(b"prot", b"sess", 5, 0).for_node(0, 2);
        assert_ne!(base, separator(b"prot", b"sess", 5, 0).for_node(1, 2)); // index
        assert_ne!(base, separator(b"prot", b"sess", 5, 0).for_node(0, 1)); // count
        assert_ne!(base, separator(b"prot", b"sess", 5, 1).for_node(0, 2)); // layer
        assert_ne!(base, separator(b"prot", b"sess", 6, 0).for_node(0, 2)); // length
        assert_ne!(base, separator(b"prot", b"xess", 5, 0).for_node(0, 2)); // session
        assert_ne!(base, separator(b"qrot", b"sess", 5, 0).for_node(0, 2)); // protocol
    }

    #[test]
    fn prefix_constant_within_layer() {
        let s = separator(b"prot", b"sess", 5, 5);
        let a = s.for_node(0, 3);
        let b = s.for_node(1, 3);
        assert_eq!(
            a[..2 * TWO_LAMBDA_BYTES + 10],
            b[..2 * TWO_LAMBDA_BYTES + 10]
        );
        assert_ne!(
            a[2 * TWO_LAMBDA_BYTES + 10..],
            b[2 * TWO_LAMBDA_BYTES + 10..]
        );
    }

    #[test]
    fn length_comes_from_lambda_bytes() {
        assert_eq!(separator_len_bytes(16), 83);
    }

    #[test]
    fn prefix_rejects_a_mismatched_separator_length() {
        assert!(Separator::<26>::prefix(b"prot", b"sess").is_none());
        assert!(Separator::<27>::prefix(b"prot", b"sess").is_some());
    }
}
