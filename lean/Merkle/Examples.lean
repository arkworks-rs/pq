import Merkle.Binding

/-!
# Executable checks

The binding theorem would be vacuous for a checker that rejects everything.
These guards run the specification on concrete shapes: honest openings are
accepted, tampered ones are rejected.
-/

namespace Merkle.Examples

open Merkle

/-- A toy hash; positional mixing so different inputs give different labels on
these small examples. It is not cryptographic. -/
def toyHash (n j i k : Nat) (cs : List Nat) : Nat :=
  cs.foldl (fun acc c => (acc * 1000003 + c + 1) % 18446744073709551557)
    ((((n + 1) * 15485863 + j + 1) * 7919 + i) * 104729 + k)

/-- Arities `(2, 2, 2, 5)` from the top, as in the document's greedy remark. -/
def arities (j : Nat) : Nat := if j = 3 then 5 else 2

def never (n : Nat) : Params Nat :=
  { depth := 4, arity := arities, carry := fun _ => false, capWidth := 1, hash := toyHash n }

/-- Promote leftovers at the bottom layer. -/
def promote (n : Nat) : Params Nat :=
  { never n with carry := fun j => j == 3 }

/-- Depth 2 with a cap of up to four digests. -/
def capped (n : Nat) : Params Nat :=
  { depth := 2, arity := fun _ => 2, carry := fun _ => false, capWidth := 4, hash := toyHash n }

def msg (n : Nat) : List Nat := (List.range n).map (· * 31 + 5)

def roundtrip (P : Nat → Params Nat) (n : Nat) (Q : List Nat) : Bool :=
  let m := msg n
  let P := P n
  P.verify (P.commit m) n (Q.map fun i => (i, m[i]?.getD 0)) (P.open m Q)

def tampered (P : Nat → Params Nat) (n : Nat) (Q : List Nat) : Bool :=
  let m := msg n
  let P := P n
  P.verify (P.commit m) n (Q.map fun i => (i, m[i]?.getD 0 + 1)) (P.open m Q)

/-- Every single index and every pair, for every length up to `maxN`. -/
def exhaustive (P : Nat → Params Nat) (maxN : Nat)
    (ok : (Nat → Params Nat) → Nat → List Nat → Bool) : Bool :=
  (List.range maxN).all fun n' =>
    let n := n' + 1
    (List.range n).all fun a =>
      ok P n [a] && (List.range n).all fun b => a ≥ b || ok P n [a, b]

#guard exhaustive never 40 roundtrip
#guard exhaustive never 40 (fun P n Q => !tampered P n Q)
#guard exhaustive promote 24 roundtrip
#guard exhaustive promote 24 (fun P n Q => !tampered P n Q)
#guard exhaustive capped 16 roundtrip
#guard exhaustive capped 16 (fun P n Q => !tampered P n Q)

-- The cap really has several entries, and promotion really shortens the tree.
#guard ((capped 13).commit (msg 13)).length = 4
#guard ((promote 19).commit (msg 19)).length = 1
#guard (promote 19).nextWidth 3 19 = 3 + 4

-- The message length is part of every separator: an opening is rejected under
-- a wrong length wherever the opened index lies.
#guard !(never 20).verify ((never 19).commit (msg 19)) 20 [(18, 563)] ((never 19).open (msg 19) [18])
#guard !(never 20).verify ((never 19).commit (msg 19)) 20 [(3, 98)] ((never 19).open (msg 19) [3])

-- Rejections the document requires: unsorted or duplicate indices,
-- out-of-range index, surplus coset items, wrong cap size.
#guard !(never 19).verify ((never 19).commit (msg 19)) 19 [(4, 129), (3, 98)]
    ((never 19).open (msg 19) [3, 4])
#guard !(never 19).verify ((never 19).commit (msg 19)) 19 [(3, 98), (3, 98)]
    ((never 19).open (msg 19) [3])
#guard !(never 19).verify ((never 19).commit (msg 19)) 19 [(19, 0)] ((never 19).open (msg 19) [3])
#guard !(never 19).verify ((never 19).commit (msg 19)) 19 [(3, 98)]
    (((never 19).open (msg 19) [3]).map (· ++ [0]))
#guard !(capped 13).verify ((capped 13).commit (msg 13) ++ [0]) 13 [(3, 98)]
    ((capped 13).open (msg 13) [3])
#guard !(capped 17).verify ((capped 17).commit (msg 17)) 17 [(3, 98)] ((capped 17).open (msg 17) [3])

end Merkle.Examples
