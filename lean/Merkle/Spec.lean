/-!
# Capped Merkle commitment: executable specification

This file is the Lean statement of the construction in
`crates/merkle-commitment/docs/tex/textbook_chapter_draft.tex` (Definition "shape",
"Direct commitment", "Opening", "Checking").

Conventions, all taken from the document:

* layers are numbered from the top: layer `0` produces the cap, layer
  `depth - 1` receives the message;
* indices are 0-based;
* the per-layer adapter, the padding to full arity and the separator
  `pid ‖ sid ‖ n ‖ j ‖ i ‖ k` are folded into one function
  `hash j i k children`, where `k = children.length` is the genuine child
  count. The message length `n` is part of the separator, so a `Params` value
  describes the scheme for one message length: its `hash` is
  `fun j i k cs => h_j(ν_(n,j,i,k), pad(φ_j(cs)))`. The binding theorem fixes
  `(cap, n)`, hence one `Params`.
  Nothing here says how the separator enters the hash: `hash` may equally be
  a keyed function whose key is derived from `(pid, sid, n, j)` and whose
  message ends in `(i, k)`, as the BLAKE3 hashers of the Rust crate do. The
  binding theorem only uses `hash j i k` as a function of the child list, so
  it covers both; what changes is which concrete collision a `Collision`
  unfolds to (same key, same `(i, k)` suffix, different children).
-/

namespace Merkle

/-- Public parameters: a floorplan (per-layer arity), a placement (per-layer
carry bit), the cap width, and the per-layer hash with separator arguments. -/
structure Params (α : Type) where
  depth : Nat
  arity : Nat → Nat
  carry : Nat → Bool
  capWidth : Nat
  /-- `hash j i k children`: label of vertex `i` of layer `j` with `k` genuine children. -/
  hash : Nat → Nat → Nat → List α → α

namespace Params

variable {α : Type} (P : Params α)

/-! ## Shape (Definition "shape") -/

/-- Number of full blocks among `w` arrivals at layer `j`. -/
def full (j w : Nat) : Nat := w / P.arity j

/-- Number of leftover arrivals at layer `j`. -/
def rem (j w : Nat) : Nat := w % P.arity j

/-- The leftover block is hashed at this layer (as opposed to promoted or absent). -/
def closes (j w : Nat) : Bool := decide (0 < P.rem j w) && !P.carry j

/-- Number of hashed vertices of layer `j`. -/
def vertices (j w : Nat) : Nat := if P.closes j w then P.full j w + 1 else P.full j w

/-- Arrival width of layer `j - 1`: this layer's digests, then promoted leftovers. -/
def nextWidth (j w : Nat) : Nat := P.vertices j w + (if P.carry j then P.rem j w else 0)

/-- Genuine child count of vertex `i` of layer `j`. -/
def childCount (j w i : Nat) : Nat := min (P.arity j) (w - i * P.arity j)

/-- Positions, among the arrivals of layer `j`, of the children of vertex `i`. -/
def childPositions (j w i : Nat) : List Nat :=
  (List.range (P.childCount j w i)).map (i * P.arity j + ·)

/-- Width after running `fuel` layers `fuel - 1, …, 0` on `w` arrivals. -/
def topWidth : Nat → Nat → Nat
  | 0, w => w
  | j + 1, w => topWidth j (P.nextWidth j w)

/-- Validity of the placement for message length `n` (Definition "valid placement"). -/
def Valid (n : Nat) : Prop :=
  0 < n ∧ (∀ j, j < P.depth → 0 < P.arity j) ∧ (0 < P.depth → P.carry 0 = false) ∧
    P.topWidth P.depth n ≤ P.capWidth

/-! ## Commitment -/

/-- One layer of the direct commitment: hash every vertex, then append promoted leftovers. -/
def step (j : Nat) (y : List α) : List α :=
  let w := y.length
  (List.range (P.vertices j w)).map
      (fun i => P.hash j i (P.childCount j w i) ((y.drop (i * P.arity j)).take (P.arity j)))
    ++ (if P.carry j then y.drop (P.full j w * P.arity j) else [])

/-- All arrival rows, bottom layer first; the last row is the cap. -/
def rows : Nat → List α → List (List α)
  | 0, y => [y]
  | j + 1, y => y :: rows j (P.step j y)

/-- The cap of a message. The commitment is `(cap, message.length)`. -/
def cap : Nat → List α → List α
  | 0, y => y
  | j + 1, y => cap j (P.step j y)

/-- Direct commitment. -/
def commit (msg : List α) : List α := P.cap P.depth msg

/-! ## Paths and cosets -/

/-- Vertices of layer `j` with at least one child among the positions `pos`. -/
def touched (j w : Nat) (pos : List Nat) : List Nat :=
  ((pos.map (· / P.arity j)).filter (· < P.vertices j w)).eraseDups

/-- Positions the checker cannot derive itself: children of touched vertices
that are not already known. Transmitted in this order. -/
def needed (j w : Nat) (pos : List Nat) : List Nat :=
  ((P.touched j w pos).flatMap (P.childPositions j w)).filter (fun p => !pos.contains p)

/-- Known positions at the next layer: touched vertices, then promoted known leftovers. -/
def nextPositions (j w : Nat) (pos : List Nat) : List Nat :=
  P.touched j w pos ++
    (if P.carry j then
      pos.filterMap fun p =>
        if P.full j w * P.arity j ≤ p then some (P.vertices j w + (p - P.full j w * P.arity j))
        else none
    else [])

/-! ## Opening -/

/-- Coset rows, bottom layer first: for each layer, the needed arrivals. -/
def openRows [Inhabited α] : Nat → List α → List Nat → List (List α)
  | 0, _, _ => []
  | j + 1, y, pos =>
    (P.needed j y.length pos).map (fun p => y[p]?.getD default)
      :: openRows j (P.step j y) (P.nextPositions j y.length pos)

/-- Direct opening of the index list `Q`. -/
def «open» [Inhabited α] (msg : List α) (Q : List Nat) : List (List α) :=
  P.openRows P.depth msg Q

/-! ## Checking -/

/-- Labels the checker computes at layer `j`: one per touched vertex. Children
are read from `all`, the known arrivals extended by this layer's coset row. -/
def stepDigests [Inhabited α] (j w : Nat) (pos : List Nat) (all : List (Nat × α)) :
    List (Nat × α) :=
  (P.touched j w pos).map fun i =>
    (i, P.hash j i (P.childCount j w i)
      ((P.childPositions j w i).map fun p => (all.lookup p).getD default))

/-- Known leftovers promoted to the next layer, re-indexed after the digests. -/
def stepCarried (j w : Nat) (known : List (Nat × α)) : List (Nat × α) :=
  if P.carry j then
    known.filterMap fun e =>
      if P.full j w * P.arity j ≤ e.1 then
        some (P.vertices j w + (e.1 - P.full j w * P.arity j), e.2)
      else none
  else []

/-- One layer of checking. `known` maps positions among this layer's arrivals to
values; `row` is this layer's part of the coset. -/
def verifyStep [Inhabited α] (j w : Nat) (known : List (Nat × α)) (row : List α) :
    Option (List (Nat × α)) :=
  if row.length ≠ (P.needed j w (known.map (·.1))).length then none
  else
    some (P.stepDigests j w (known.map (·.1))
        (known ++ (P.needed j w (known.map (·.1))).zip row)
      ++ P.stepCarried j w known)

/-- Run the remaining `fuel` layers. Rejects a coset with the wrong number of rows. -/
def run [Inhabited α] : Nat → Nat → List (Nat × α) → List (List α) → Option (List (Nat × α))
  | 0, _, known, [] => some known
  | 0, _, _, _ :: _ => none
  | _ + 1, _, _, [] => none
  | j + 1, w, known, row :: rest =>
    match P.verifyStep j w known row with
    | none => none
    | some known' => run j (P.nextWidth j w) known' rest

/-- Strictly ascending. -/
def ascending : List Nat → Bool
  | a :: b :: rest => decide (a < b) && ascending (b :: rest)
  | _ => true

/-- Direct checking of the commitment `(cap, n)` against opened `(index, value)`
pairs and a coset. -/
def verify [Inhabited α] [DecidableEq α] (cap : List α) (n : Nat)
    (opened : List (Nat × α)) (proof : List (List α)) : Bool :=
  decide (0 < n) && !opened.isEmpty && opened.all (fun e => decide (e.1 < n)) &&
    ascending (opened.map (·.1)) &&
    decide (cap.length = P.topWidth P.depth n) && decide (cap.length ≤ P.capWidth) &&
    match P.run P.depth n opened proof with
    | none => false
    | some top => top.all fun e => decide (cap[e.1]? = some e.2)

end Params

end Merkle
