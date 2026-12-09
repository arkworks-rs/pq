import Merkle.Binding

/-!
# Keyed instantiation

The Rust `blake3` hashers do not hash the separator as message bytes. They
derive one key per layer and hash an encoding of the children that ends in the
vertex index and the child count. This file states what a collision of the
specification's layer hash means for such a hasher: a collision of the keyed
hash under one key.

`H key message` is the keyed hash (for the Rust crate: keyed BLAKE3 truncated
to the digest length), `key j` the layer key, and `enc i k children` the
message of vertex `i` with `k` genuine children. The only property of the
encoding that is used is that it is injective in the children for fixed
`(i, k)` and a fixed number of children.
-/

namespace Merkle

/-- A collision of a keyed hash under one key. -/
def KeyedCollision {κ β α : Type} (H : κ → β → α) : Prop :=
  ∃ key m m', m ≠ m' ∧ H key m = H key m'

/-- Parameters whose layer hash is a keyed hash of an encoding. -/
def Params.keyed {κ β α : Type} (depth : Nat) (arity : Nat → Nat) (carry : Nat → Bool)
    (capWidth : Nat) (H : κ → β → α) (key : Nat → κ) (enc : Nat → Nat → List α → β) :
    Params α :=
  { depth, arity, carry, capWidth, hash := fun j i k cs => H (key j) (enc i k cs) }

/-- A collision of the specification's layer hash is a collision of the keyed
hash under one key, when the encoding is injective on child lists of equal
length. -/
theorem keyed_collision {κ β α : Type} (depth : Nat) (arity : Nat → Nat) (carry : Nat → Bool)
    (capWidth : Nat) (H : κ → β → α) (key : Nat → κ) (enc : Nat → Nat → List α → β)
    (inj : ∀ i k (cs cs' : List α), cs.length = cs'.length → enc i k cs = enc i k cs' → cs = cs')
    (h : (Params.keyed depth arity carry capWidth H key enc).Collision) : KeyedCollision H := by
  obtain ⟨j, i, k, cs, cs', hlen, hne, heq⟩ := h
  exact ⟨key j, enc i k cs, enc i k cs', fun e => hne (inj i k cs cs' hlen e), heq⟩

end Merkle
