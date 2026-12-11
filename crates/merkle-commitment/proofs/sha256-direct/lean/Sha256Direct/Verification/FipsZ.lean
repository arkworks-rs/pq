import Sha256Direct.Verification.FipsSpec
import spec.HashAlgorithms.SHA256

/-! # SHA-256: the FIPS 180-4 definitions of `FipsSpec.lean` equal fips-180-4-lean's

The specification is `SHS.SHA256` from fips-180-4-lean
(<https://github.com/remix7531/fips-180-4-lean>, commit
`f30e5e23f296e4fe41fa63a0d75cf0c447ec1b36`, `spec/HashAlgorithms/SHA256.lean`,
`spec/Preprocessing.lean`, `spec/Functions.lean`, `spec/Setup.lean`), a Lake
dependency of this project, used unmodified. The definitions in
`ark_mc.fips180` (`FipsSpec.lean`) are internal; this file proves them equal to
the specification, with only the conversions below in between, each proved
bijective (or injective with an explicit inverse on its range):

* `toVec n` : a `List (BitVec 32)` of length `n` ↔ `Vector (BitVec 32) n`
  (fips-180-4-lean's `HashValue` for `n = 8`, `Block` for `n = 16`), inverse
  `Vector.toList` (`toVec_toList`, `toList_toVec`);
* `toBits` : bytes → bits, most significant bit first in each byte (the order
  of fips-180-4-lean's `Message.fromString`, checked on "abc" below), inverse
  `ofBits` (`ofBits_toBits`, and `toBits_ofBits` on lists whose length is a
  multiple of 8);
* `digestToBytes` : `Digest 256` → 32 bytes, big-endian, inverse
  `bytesToDigest` (`bytesToDigest_digestToBytes`, `digestToBytes_bytesToDigest`).

Main results: `compress_eq` (one block) and `hash_eq` (every byte message whose
bit length is below `2^64`). -/

namespace ark_mc.fipsz
open scoped SHS.SHA256

/-! ## Conversions -/

/-- A list of words as a `Vector` of length `n` (fips-180-4-lean's `HashValue` for `n = 8`,
`Block` for `n = 16`). Missing entries read as `0`; on lists of length `n` it is the inverse
of `Vector.toList`. -/
def toVec (n : Nat) (l : List (BitVec 32)) : Vector (BitVec 32) n := Vector.ofFn fun i => l.getD i 0

/-- `toVec n` is a left inverse of `Vector.toList`. -/
theorem toVec_toList {n : Nat} (v : Vector (BitVec 32) n) : toVec n v.toList = v := by
  ext i hi; simp [toVec]

/-- `Vector.toList` is a left inverse of `toVec n` on lists of length `n`. -/
theorem toList_toVec {n : Nat} (l : List (BitVec 32)) (h : l.length = n) : (toVec n l).toList = l := by
  subst h
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [toVec, List.getD_eq_getElem?_getD]

theorem getElem!_toVec {n : Nat} (l : List (BitVec 32)) (i : Nat) (hi : i < n) :
    (toVec n l)[i]! = l.getD i 0 := by
  rw [getElem!_pos (toVec n l) i hi]
  simp [toVec]


/-- The eight bits of a byte, most significant first (`b₇, …, b₀`). -/
def byteBits (b : BitVec 8) : List Bool := (List.range 8).reverse.map b.getLsbD

/-- A byte message as fips-180-4-lean's `Message` (a `List Bool`), each byte most
significant bit first, bytes left to right. -/
def toBits (m : List (BitVec 8)) : List Bool := m.flatMap byteBits

/-- The inverse of `toBits`: consecutive groups of eight bits, most significant first
(a trailing group shorter than eight bits is dropped). -/
def ofBits : List Bool → List (BitVec 8)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      BitVec.ofBoolListBE [b0, b1, b2, b3, b4, b5, b6, b7] :: ofBits rest
  | _ => []

theorem byteBits_eq (b : BitVec 8) : byteBits b =
    [b.getLsbD 7, b.getLsbD 6, b.getLsbD 5, b.getLsbD 4, b.getLsbD 3, b.getLsbD 2, b.getLsbD 1,
      b.getLsbD 0] := rfl

theorem byteBits_length (b : BitVec 8) : (byteBits b).length = 8 := rfl

theorem toBits_length (m : List (BitVec 8)) : (toBits m).length = 8 * m.length := by
  induction m with
  | nil => rfl
  | cons b m ih => simp only [toBits, List.flatMap_cons, List.length_append, byteBits_length] at ih ⊢; simp [ih]; omega

theorem toBits_cons (b : BitVec 8) (m : List (BitVec 8)) : toBits (b :: m) = byteBits b ++ toBits m := rfl
theorem toBits_append (a b : List (BitVec 8)) : toBits (a ++ b) = toBits a ++ toBits b := by
  simp [toBits]

theorem ofBoolListBE_byteBits (b : BitVec 8) :
    (BitVec.ofBoolListBE [b.getLsbD 7, b.getLsbD 6, b.getLsbD 5, b.getLsbD 4, b.getLsbD 3,
      b.getLsbD 2, b.getLsbD 1, b.getLsbD 0] : BitVec 8) = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ofBoolListBE]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

/-- `ofBits` is a left inverse of `toBits`. -/
theorem ofBits_toBits (m : List (BitVec 8)) : ofBits (toBits m) = m := by
  induction m with
  | nil => rfl
  | cons b m ih =>
    rw [toBits_cons, byteBits_eq]
    simp only [List.cons_append, List.nil_append, ofBits, ih, ofBoolListBE_byteBits]

/-- `toBits` is a left inverse of `ofBits` on bit lists whose length is a multiple of 8. -/
theorem toBits_ofBits (bs : List Bool) (h : bs.length % 8 = 0) : toBits (ofBits bs) = bs := by
  match bs with
  | [] => rfl
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    simp only [List.length_cons] at h
    rw [ofBits, toBits_cons, toBits_ofBits rest (by omega), byteBits_eq]
    simp only [BitVec.getLsbD_ofBoolListBE]
    rfl
  | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] => simp at h

theorem toBits_injective : Function.Injective toBits := fun a b h => by
  rw [← ofBits_toBits a, h, ofBits_toBits]


/-- The bits of a bit vector, most significant first. -/
def bvBits {n : Nat} (x : BitVec n) : List Bool := List.ofFn fun i : Fin n => x.getMsbD i

/-- A 256-bit digest as 32 bytes, big-endian (byte `k` is bits `255 - 8k … 248 - 8k`). -/
def digestToBytes (d : BitVec 256) : List (BitVec 8) := ofBits (bvBits d)

/-- The inverse of `digestToBytes` on 32-byte lists. -/
def bytesToDigest (l : List (BitVec 8)) : BitVec 256 := (BitVec.ofBoolListBE (toBits l)).setWidth 256

theorem bvBits_length {n : Nat} (x : BitVec n) : (bvBits x).length = n := by simp [bvBits]

/-- `bytesToDigest` is a left inverse of `digestToBytes`. -/
theorem bytesToDigest_digestToBytes (d : BitVec 256) : bytesToDigest (digestToBytes d) = d := by
  unfold bytesToDigest digestToBytes
  rw [toBits_ofBits _ (by rw [bvBits_length])]
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  rw [BitVec.getMsbD_setWidth, BitVec.getMsbD_ofBoolListBE]
  rw [bvBits_length, Nat.sub_self, Nat.add_sub_cancel]
  rw [decide_eq_true (Nat.zero_le i), Bool.true_and, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by rw [bvBits_length]; exact hi)]
  simp only [bvBits, List.getElem_ofFn, Option.getD_some]

theorem bvBits_bytesToDigest (l : List (BitVec 8)) (h : l.length = 32) :
    bvBits (bytesToDigest l) = toBits l := by
  have hl : (toBits l).length = 256 := by rw [toBits_length, h]
  apply List.ext_getElem (by rw [bvBits_length, hl])
  intro i h1 h2
  simp only [bvBits, List.getElem_ofFn, bytesToDigest]
  rw [BitVec.getMsbD_setWidth, BitVec.getMsbD_ofBoolListBE]
  simp only [hl, Nat.sub_self, Nat.zero_le, decide_true, Bool.true_and, Nat.add_sub_cancel,
    List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem h2]
  rfl

/-- `digestToBytes` is a left inverse of `bytesToDigest` on 32-byte lists. -/
theorem digestToBytes_bytesToDigest (l : List (BitVec 8)) (h : l.length = 32) :
    digestToBytes (bytesToDigest l) = l := by
  rw [digestToBytes, bvBits_bytesToDigest l h, ofBits_toBits]

theorem bvBits_append {n m : Nat} (x : BitVec n) (y : BitVec m) :
    bvBits (x ++ y) = bvBits x ++ bvBits y := by
  apply List.ext_getElem (by simp [bvBits_length])
  intro i h1 h2
  simp only [bvBits, List.getElem_ofFn, BitVec.getMsbD_append, List.getElem_append, List.length_ofFn]
  by_cases h : n ≤ i
  · have h' : ¬ i < n := by omega
    simp only [h, h', ↓reduceIte, ↓reduceDIte]
  · have h' : i < n := by omega
    simp only [h, h', ↓reduceIte, ↓reduceDIte]

theorem bvBits_word (w : BitVec 32) : bvBits w =
    toBits [w.extractLsb' 24 8, w.extractLsb' 16 8, w.extractLsb' 8 8, w.extractLsb' 0 8] := by
  simp [bvBits, toBits, byteBits_eq, List.ofFn_succ, BitVec.getMsbD_eq_getLsbD]

theorem digest_eq (H : Vector (BitVec 32) 8) :
    digestToBytes (H[0] ++ H[1] ++ H[2] ++ H[3] ++ H[4] ++ H[5] ++ H[6] ++ H[7]) =
      H.toList.flatMap (fun w => [w.extractLsb' 24 8, w.extractLsb' 16 8, w.extractLsb' 8 8,
        w.extractLsb' 0 8]) := by
  unfold digestToBytes
  rw [bvBits_append, bvBits_append, bvBits_append, bvBits_append, bvBits_append, bvBits_append,
    bvBits_append]
  simp only [bvBits_word, ← toBits_append]
  rw [ofBits_toBits]
  obtain ⟨⟨l⟩, hl⟩ := H
  match l, hl with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _ => rfl

/-! ## Internal lemmas: loops -/

theorem loop_eq {β : Type} (a b : Nat) (init : β)
    (body : (t : Nat) → t ∈ [a:b] → β → Id (ForInStep β)) (g : Nat → β → β)
    (hg : ∀ t m s, body t m s = pure (.yield (g t s))) :
    Id.run (forIn' [a:b] init body) = (List.range' a (b - a)).foldl (fun s t => g t s) init := by
  rw [forIn'_eq_forIn _ _ body (fun t s => pure (.yield (g t s))) hg,
    Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
  simp [Std.Legacy.Range.size]

theorem foldl_range'_inv {β : Type} (P : Nat → β → Prop) (g : Nat → β → β) (a n : Nat) (init : β)
    (h0 : P a init) (hs : ∀ t s, a ≤ t → t < a + n → P t s → P (t + 1) (g t s)) :
    P (a + n) ((List.range' a n).foldl (fun s t => g t s) init) := by
  induction n generalizing a init with
  | zero => simpa using h0
  | succ n ih =>
    rw [List.range'_succ, List.foldl_cons]
    have := ih (a + 1) (g a init) (hs a init (Nat.le_refl _) (by omega) h0)
      (fun t s h1 h2 => hs t s (by omega) (by omega))
    simpa [Nat.add_assoc, Nat.add_comm 1 n] using this

theorem foldl_hom_mem {α β γ : Type} (φ : β → γ) (f : β → α → β) (g : γ → α → γ) (l : List α)
    (init : β) (h : ∀ a ∈ l, ∀ s, φ (f s a) = g (φ s) a) :
    φ (l.foldl f init) = l.foldl g (φ init) := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun b hb s => h b (List.mem_cons_of_mem _ hb) s), h a List.mem_cons_self]

/-! ## Functions -/

theorem ROTR_eq (n : Nat) (x : BitVec 32) (h : n < 32) : SHS.ROTR n x = fips180.ROTR n x := by
  unfold fips180.ROTR
  rw [BitVec.rotateRight_eq_rotateRightAux_of_lt h]
  rfl

theorem Ch_eq (x y z : BitVec 32) : SHS.SHA256.Ch x y z = fips180.Ch x y z := rfl
theorem Maj_eq (x y z : BitVec 32) : SHS.SHA256.Maj x y z = fips180.Maj x y z := by
  simp only [SHS.SHA256.Maj, fips180.Maj, BitVec.xor_assoc]
theorem bigSigma0_eq (x : BitVec 32) : SHS.SHA256.bigSigma0 x = fips180.Sigma0 x := by
  simp (discharger := decide) only [SHS.SHA256.bigSigma0, fips180.Sigma0, ROTR_eq, BitVec.xor_assoc]
theorem bigSigma1_eq (x : BitVec 32) : SHS.SHA256.bigSigma1 x = fips180.Sigma1 x := by
  simp (discharger := decide) only [SHS.SHA256.bigSigma1, fips180.Sigma1, ROTR_eq, BitVec.xor_assoc]
theorem smallSigma0_eq (x : BitVec 32) : SHS.SHA256.smallSigma0 x = fips180.sigma0 x := by
  simp (discharger := decide) only [SHS.SHA256.smallSigma0, fips180.sigma0, ROTR_eq, BitVec.xor_assoc]
  rfl
theorem smallSigma1_eq (x : BitVec 32) : SHS.SHA256.smallSigma1 x = fips180.sigma1 x := by
  simp (discharger := decide) only [SHS.SHA256.smallSigma1, fips180.sigma1, ROTR_eq, BitVec.xor_assoc]
  rfl

theorem K_eq : fips180.K = SHS.SHA256.K.toList := by decide

theorem K_getD (t : Nat) (ht : t < 64) : fips180.K.getD t 0 = SHS.SHA256.K[t]! := by
  rw [K_eq, getElem!_pos SHS.SHA256.K t ht]
  simp [List.getD_eq_getElem?_getD, ht]

/-! ## Our schedule's recurrence -/

theorem schedFrom_length (n : Nat) (M : List (BitVec 32)) :
    (fips180.schedFrom n M).length = M.length + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fips180.schedFrom, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil, List.length_append, List.length_singleton] at ih ⊢
    omega

theorem schedFrom_succ (n : Nat) (M : List (BitVec 32)) :
    fips180.schedFrom (n + 1) M = fips180.schedFrom n M ++
      [fips180.sigma1 ((fips180.schedFrom n M).getD (n + 14) 0) + (fips180.schedFrom n M).getD (n + 9) 0 +
        fips180.sigma0 ((fips180.schedFrom n M).getD (n + 1) 0) + (fips180.schedFrom n M).getD n 0] := by
  simp only [fips180.schedFrom, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem schedFrom_getD_stable (n k : Nat) (M : List (BitVec 32)) (i : Nat) (hi : i < M.length + n) :
    (fips180.schedFrom (n + k) M).getD i 0 = (fips180.schedFrom n M).getD i 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, schedFrom_succ, ← ih]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by rw [schedFrom_length]; omega)]

theorem schedule_getD_lt16 (M : List (BitVec 32)) (hM : M.length = 16) (i : Nat) (hi : i < 16) :
    (fips180.schedule M).getD i 0 = M.getD i 0 := by
  have := schedFrom_getD_stable 0 48 M i (by omega)
  simpa [fips180.schedule, fips180.schedFrom] using this

theorem schedule_getD_ge16 (M : List (BitVec 32)) (hM : M.length = 16) (t : Nat) (h1 : 16 ≤ t) (h2 : t < 64) :
    (fips180.schedule M).getD t 0 =
      fips180.sigma1 ((fips180.schedule M).getD (t - 2) 0) + (fips180.schedule M).getD (t - 7) 0 +
        fips180.sigma0 ((fips180.schedule M).getD (t - 15) 0) + (fips180.schedule M).getD (t - 16) 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 16 := ⟨t - 16, by omega⟩
  have hS : ∀ i, i < n + 16 → (fips180.schedule M).getD i 0 = (fips180.schedFrom n M).getD i 0 := by
    intro i hi
    have := schedFrom_getD_stable n (48 - n) M i (by omega)
    rwa [show n + (48 - n) = 48 by omega] at this
  have hT := schedFrom_getD_stable (n + 1) (48 - (n + 1)) M (n + 16) (by omega)
  rw [show n + 1 + (48 - (n + 1)) = 48 by omega] at hT
  unfold fips180.schedule
  rw [hT, schedFrom_succ]
  have := hS (n + 16 - 2) (by omega)
  have := hS (n + 16 - 7) (by omega)
  have := hS (n + 16 - 15) (by omega)
  have := hS (n + 16 - 16) (by omega)
  simp only [fips180.schedule] at *
  simp only [List.getD_eq_getElem?_getD] at *
  rw [List.getElem?_append_right (by rw [schedFrom_length]; omega)]
  rw [schedFrom_length, hM]
  simp_all [show n + 16 - 2 = n + 14 by omega, show n + 16 - 7 = n + 9 by omega,
    show n + 16 - 15 = n + 1 by omega, show n + 16 - (16 + n) = 0 by omega]

/-! ## Their schedule -/

theorem set!_eq_set {α : Type} {n : Nat} (xs : Vector α n) (i : Nat) (h : i < n) (x : α) :
    xs.set! i x = xs.set i x := by
  ext j hj
  simp only [Vector.set!_eq_setIfInBounds, Vector.getElem_setIfInBounds, Vector.getElem_set]

theorem schedule_getElem (M : List (BitVec 32)) (hM : M.length = 16) (t : Nat) (ht : t < 64) :
    (SHS.SHA256.schedule (toVec 16 M))[t] = (fips180.schedule M).getD t 0 := by
  let S := fips180.schedule M
  let P : Nat → Vector (BitVec 32) 64 → Prop := fun k W => ∀ i (hi : i < 64), i < k → W[i] = S.getD i 0
  suffices h : P 64 (SHS.SHA256.schedule (toVec 16 M)) from h t ht ht
  unfold SHS.SHA256.schedule
  change P 64 (Id.run (forIn' [16:64] (Id.run (forIn' [0:16] (Vector.replicate 64 default) _)) _))
  rw [loop_eq 0 16 _ _ (fun t W => W.set! t (toVec 16 M)[t]!) ?h1,
    loop_eq 16 64 _ _ (fun t W => W.set! t (SHS.SHA256.smallSigma1 W[t-2]! + W[t-7]! +
      SHS.SHA256.smallSigma0 W[t-15]! + W[t-16]!)) ?h2]
  case h1 =>
    intro t m W
    have h : t < 16 := m.upper
    rw [set!_eq_set _ _ (by omega), getElem!_pos (toVec 16 M) t h]
  case h2 =>
    intro t m W
    have h1 : t < 64 := m.upper
    have h2 : 16 ≤ t := m.lower
    rw [set!_eq_set _ _ h1]
    simp (discharger := omega) only [getElem!_pos]
  have h16 : P 16 ((List.range' 0 (16 - 0)).foldl (fun s t => s.set! t (toVec 16 M)[t]!)
      (Vector.replicate 64 default)) := by
    refine foldl_range'_inv P _ 0 16 _ (fun i hi h => absurd h (Nat.not_lt_zero _)) ?_
    intro t W _ h2 hP i hi hit
    rw [Vector.getElem_set!]
    split
    · subst_vars
      rw [getElem!_toVec _ _ h2, schedule_getD_lt16 M hM _ h2]
    · exact hP i hi (by omega)
  refine foldl_range'_inv P _ 16 48 _ h16 ?_
  intro t W h1 h2 hP i hi hit
  rw [Vector.getElem_set!]
  split
  · subst_vars
    rw [schedule_getD_ge16 M hM _ h1 hi]
    simp (discharger := omega) only [getElem!_pos, smallSigma0_eq, smallSigma1_eq]
    rw [hP (i - 2) (by omega) (by omega), hP (i - 7) (by omega) (by omega),
      hP (i - 15) (by omega) (by omega), hP (i - 16) (by omega) (by omega)]
  · exact hP i hi (by omega)

/-! ## Compression -/

abbrev Tuple8 := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32

def ofTuple (s : Tuple8) : List (BitVec 32) :=
  [s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2]

def toTuple (l : List (BitVec 32)) : Tuple8 :=
  (l.getD 0 0, l.getD 1 0, l.getD 2 0, l.getD 3 0, l.getD 4 0, l.getD 5 0, l.getD 6 0, l.getD 7 0)

/-- **One block.** For a state `H` of 8 words and a block `M` of 16 words, `fips180.compress`
is fips-180-4-lean's `SHS.SHA256.compress`. -/
theorem compress_eq (H M : List (BitVec 32)) (hH : H.length = 8) (hM : M.length = 16) :
    fips180.compress H M = (SHS.SHA256.compress (toVec 8 H) (toVec 16 M)).toList := by
  match H, hH with
  | [h0, h1, h2, h3, h4, h5, h6, h7], _ =>
  unfold SHS.SHA256.compress
  simp only [Id.run_bind]
  rw [loop_eq 0 64 _ _ (fun t s => toTuple (fips180.round (ofTuple s) (fips180.K.getD t 0)
    ((fips180.schedule M).getD t 0))) ?hg]
  case hg =>
    intro t m s
    have ht : t < 64 := m.upper
    rw [K_getD t ht, ← schedule_getElem M hM t ht, getElem!_pos SHS.SHA256.K t ht]
    simp only [toTuple, fips180.round, ofTuple, List.getD_cons_zero, List.getD_cons_succ,
      bigSigma0_eq, bigSigma1_eq, Ch_eq, Maj_eq]
  generalize hR : List.foldl _ _ _ = R
  have hR' : ofTuple R = fips180.rounds 64 (fips180.schedule M) [h0, h1, h2, h3, h4, h5, h6, h7] := by
    rw [← hR, foldl_hom_mem ofTuple _
      (fun v t => fips180.round v (fips180.K.getD t 0) ((fips180.schedule M).getD t 0))]
    · simp [fips180.rounds, List.range_eq_range', toVec, ofTuple]
    · intro t _ s
      simp only [fips180.round, toTuple, ofTuple, List.getD_cons_zero, List.getD_cons_succ]
  unfold fips180.compress
  rw [← hR']
  simp [ofTuple, toVec, BitVec.add_comm]
  rfl

/-! ## Padding -/

theorem toBits_replicate_zero (z : Nat) : toBits (List.replicate z 0#8) = List.replicate (8 * z) false := by
  induction z with
  | zero => rfl
  | succ z ih =>
    rw [List.replicate_succ, toBits_cons, ih, Nat.mul_succ, Nat.add_comm, ← List.replicate_append_replicate]
    rfl

theorem toBits_lengthField (L : Nat) :
    toBits ((List.range 8).map (fun k => (BitVec.ofNat 64 L).extractLsb' (8 * (7 - k)) 8)) =
      (List.range 64).reverse.map L.testBit := by
  have h : ∀ i (hi : i < 64), (BitVec.ofNat 64 L)[i] = L.testBit i := by
    intro i hi
    rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat]
    simp [hi]
  simp [toBits, byteBits_eq, List.range_succ, h]

theorem padZeros_eq (len : Nat) :
    ((List.range 512).find? (fun k => decide (Nat.mod (8 * len + 1 + k) 512 = Nat.mod 448 512))).getD 0 =
      7 + 8 * ((119 - len % 64) % 64) := by
  have : (List.range 512).find? (fun k => decide (Nat.mod (8 * len + 1 + k) 512 = Nat.mod 448 512)) =
      some (7 + 8 * ((119 - len % 64) % 64)) := by
    rw [List.find?_range_eq_some]
    refine ⟨?_, ?_, ?_⟩
    · simp only [decide_eq_true_eq]; show (8 * len + 1 + _) % 512 = 448 % 512; omega
    · simp only [List.mem_range]; omega
    · intro j hj
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      show ¬ (8 * len + 1 + j) % 512 = 448 % 512
      omega
  rw [this]; rfl

/-- §5.1.1 padding: `fips180.pad` is fips-180-4-lean's `SHS.SHA256.pad` on bytes (every
length). -/
theorem pad_eq (m : List (BitVec 8)) : SHS.SHA256.pad (toBits m) = toBits (fips180.pad m) := by
  unfold SHS.SHA256.pad fips180.pad
  simp only [toBits_append, toBits_length, toBits_replicate_zero, toBits_lengthField]
  rw [padZeros_eq, ← List.replicate_append_replicate]
  simp only [List.append_assoc]
  rfl

/-! ## Parsing -/

/-- Finished chunks are a prefix of every result of `listChunks.go`. -/
theorem listChunks_go_append {α : Type} (width : Nat) (items : List α) (finished : Array (List α)) :
    SHS.listChunks.go width items finished = finished.toList ++ SHS.listChunks.go width items #[] := by
  cases items with
  | nil => simp [SHS.listChunks.go]
  | cons item rest =>
    simp only [SHS.listChunks.go, List.splitAt_eq]
    rw [listChunks_go_append width (rest.drop width) (finished.push (item :: rest.take width)),
      listChunks_go_append width (rest.drop width) (#[].push (item :: rest.take width))]
    simp [List.append_assoc]
termination_by items.length
decreasing_by
  all_goals
    simp only [List.length_drop, List.length_cons]
    omega

theorem listChunks_cons {α : Type} (n : Nat) (hn : 0 < n) (L : List α) (hL : n ≤ L.length) :
    SHS.listChunks n L = L.take n :: SHS.listChunks n (L.drop n) := by
  cases n with
  | zero => omega
  | succ width =>
    cases L with
    | nil => simp at hL
    | cons item rest =>
      change SHS.listChunks.go width (item :: rest) #[] =
        (item :: rest.take width) :: SHS.listChunks (width + 1) (rest.drop width)
      rw [SHS.listChunks.go, List.splitAt_eq, listChunks_go_append]
      simp only [Array.toList_push, List.nil_append, List.singleton_append]
      cases rest.drop width <;> simp [SHS.listChunks, SHS.listChunks.go]

theorem listChunks_eq {α : Type} (n : Nat) (hn : 0 < n) (L : List α) (k : Nat) (hL : L.length = n * k) :
    SHS.listChunks n L = (List.range k).map (fun i => (L.drop (n * i)).take n) := by
  induction k generalizing L with
  | zero =>
    have : L = [] := List.length_eq_zero_iff.mp (by simpa using hL)
    subst this
    simp [SHS.listChunks]
  | succ k ih =>
    rw [listChunks_cons n hn L (by rw [hL, Nat.mul_succ]; omega),
      ih (L.drop n) (by rw [List.length_drop, hL, Nat.mul_succ]; omega), List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Nat.mul_zero, List.drop_zero]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp, List.drop_drop, Nat.mul_succ, Nat.add_comm]

theorem toBits_drop (l : List (BitVec 8)) (k : Nat) : (toBits l).drop (8 * k) = toBits (l.drop k) := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    rcases l with _ | ⟨b, bs⟩
    · rfl
    · rw [toBits_cons, show 8 * (k + 1) = (byteBits b).length + 8 * k by rw [byteBits_length]; omega,
        List.drop_length_add_append, ih, List.drop_succ_cons]

theorem toBits_take (l : List (BitVec 8)) (k : Nat) : (toBits l).take (8 * k) = toBits (l.take k) := by
  induction k generalizing l with
  | zero => simp [toBits]
  | succ k ih =>
    rcases l with _ | ⟨b, bs⟩
    · rfl
    · rw [toBits_cons, show 8 * (k + 1) = (byteBits b).length + 8 * k by rw [byteBits_length]; omega,
        List.take_length_add_append, ih, List.take_succ_cons, toBits_cons]

theorem fromBits_foldl_init {N : Nat} (x : BitVec N) (r : List Bool) :
    r.foldl (fun (acc : BitVec N) b => acc <<< 1 ||| (if b then 1 else 0)) x =
      (x <<< r.length) ||| SHS.Word.fromBits (n := N) r := by
  induction r generalizing x with
  | nil => simp [SHS.Word.fromBits]
  | cons bit tail ih =>
    change (bit :: tail).foldl _ x = _ ||| (bit :: tail).foldl _ 0
    rw [List.foldl_cons, List.foldl_cons, ih, ih]
    simp only [List.length_cons, BitVec.shiftLeft_or_distrib, ← BitVec.shiftLeft_add,
      Nat.add_comm 1, BitVec.or_assoc]
    have zeroShift : (0 : BitVec N) <<< (tail.length + 1) = 0 := BitVec.zero_shiftLeft _
    have zeroOr (a : BitVec N) : (0 : BitVec N) ||| a = a := BitVec.zero_or
    simp only [zeroShift, zeroOr]

theorem fromBits_append {N : Nat} (l r : List Bool) :
    SHS.Word.fromBits (n := N) (l ++ r) =
      (SHS.Word.fromBits (n := N) l) <<< r.length ||| SHS.Word.fromBits (n := N) r := by
  show (l ++ r).foldl _ 0 = _
  rw [List.foldl_append, fromBits_foldl_init]; rfl

theorem fromBits_eq_ofBoolListBE {N : Nat} (bits : List Bool) :
    SHS.Word.fromBits (n := N) bits = (BitVec.ofBoolListBE bits).setWidth N := by
  induction bits with
  | nil => simp [SHS.Word.fromBits, BitVec.ofBoolListBE]
  | cons head tail ih =>
    change SHS.Word.fromBits (n := N) ([head] ++ tail) = _
    rw [fromBits_append, ih]
    simp only [BitVec.ofBoolListBE, BitVec.cons, BitVec.setWidth_cast,
      BitVec.setWidth_append_eq_shiftLeft_setWidth_or]
    congr 2
    cases head <;> simp [SHS.Word.fromBits,
      BitVec.setWidth_ofNat_one_eq_ofNat_one_of_lt (by decide : 0 < 1)]

theorem fromBits_word (a b c d : BitVec 8) :
    SHS.Word.fromBits (n := 32) (toBits [a, b, c, d]) = fips180.word a b c d := by
  rw [fromBits_eq_ofBoolListBE]
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  rw [BitVec.getMsbD_setWidth, BitVec.getMsbD_ofBoolListBE, toBits_length]
  simp only [List.length_cons, List.length_nil]
  simp only [toBits, byteBits_eq, List.flatMap_cons, List.flatMap_nil, List.cons_append,
    List.nil_append, List.append_nil, fips180.word]
  rw [BitVec.getMsbD_append (x := a ++ b ++ c) (y := d), BitVec.getMsbD_append (x := a ++ b) (y := c),
    BitVec.getMsbD_append (x := a) (y := b)]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _
  | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _
  | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ =>
    simp [BitVec.getMsbD_eq_getLsbD]
  | _ + 32, h => omega

theorem drop_take4 (l : List (BitVec 8)) (j : Nat) (h : j + 4 ≤ l.length) :
    (l.drop j).take 4 = [l.getD j 0, l.getD (j + 1) 0, l.getD (j + 2) 0, l.getD (j + 3) 0] := by
  apply List.ext_getElem (by simp; omega)
  intro n h1 h2
  simp only [List.getElem_take, List.getElem_drop, List.getD_eq_getElem?_getD]
  match n, h2 with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    rw [List.getElem?_eq_getElem (by omega)]
    simp

/-- §5.2.1 parsing of a padded message (length a multiple of 64 bytes). -/
theorem parse_eq (p : List (BitVec 8)) (hp : p.length % 64 = 0) :
    (SHS.SHA256.parse (toBits p)).toList = (fips180.parse p).map (toVec 16) := by
  unfold SHS.SHA256.parse fips180.parse
  rw [Array.toList_map, List.toList_toArray,
    listChunks_eq 512 (by decide) (toBits p) (p.length / 64) (by rw [toBits_length]; omega),
    List.map_map, List.map_map]
  apply List.map_congr_left
  intro i hi
  have hi : i < p.length / 64 := List.mem_range.mp hi
  simp only [Function.comp]
  rw [show 512 * i = 8 * (64 * i) by omega, toBits_drop, show (512 : Nat) = 8 * 64 from rfl, toBits_take]
  have hB : ((p.drop (64 * i)).take 64).length = 64 := by simp; omega
  rw [listChunks_eq 32 (by decide) _ 16 (by rw [toBits_length, hB])]
  apply Vector.ext
  intro k hk
  simp only [Vector.getElem_ofFn, toVec, fips180.blockWords, List.map_map]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  simp only [Fin.getElem?_fin, Option.map_some, Option.getD_some, List.getElem?_toArray, List.getElem?_map,
    List.getElem?_range hk, Function.comp]
  rw [show 32 * k = 8 * (4 * k) by omega, toBits_drop,
    (toBits_take _ 4 : List.take 32 (toBits _) = _), drop_take4 _ _ (by omega), fromBits_word]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
  rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]

/-! ## The whole hash -/

theorem H0_eq : fips180.H0 = SHS.SHA256.H0_256.toList := by decide

theorem pad_length_mod (m : List (BitVec 8)) : (fips180.pad m).length % 64 = 0 := by
  simp [fips180.pad]; omega

theorem blockWords_length (b : List (BitVec 8)) : (fips180.blockWords b).length = 16 := by
  simp [fips180.blockWords]

theorem hashWords_eq (m : List (BitVec 8)) :
    fips180.hashWords m = ((SHS.SHA256.parse (SHS.SHA256.pad (toBits m))).foldl
      SHS.SHA256.compress SHS.SHA256.H0_256).toList := by
  rw [pad_eq, ← Array.foldl_toList, parse_eq _ (pad_length_mod m), List.foldl_map]
  unfold fips180.hashWords
  rw [H0_eq, foldl_hom_mem Vector.toList _ fips180.compress]
  intro b hb s
  have hb : b.length = 16 := by
    unfold fips180.parse at hb
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
    exact blockWords_length _
  rw [compress_eq s.toList b (by simp) hb, toVec_toList]

/-- **The whole hash.** For every byte message `m` of bit length below `2^64`, `fips180.hash m`
is fips-180-4-lean's `SHS.SHA256.sha256` of its bits, as 32 big-endian bytes. -/
theorem hash_eq (m : List (BitVec 8)) (h : 8 * m.length < 2 ^ 64) :
    fips180.hash m = digestToBytes (SHS.SHA256.sha256 (toBits m) (by rw [toBits_length]; exact h)) := by
  unfold SHS.SHA256.sha256
  rw [digest_eq, ← hashWords_eq]
  rfl

/-- `hash_eq` read the other way: the digest is fips-180-4-lean's `sha256`. -/
theorem hash_eq' (m : List (BitVec 8)) (h : 8 * m.length < 2 ^ 64) :
    bytesToDigest (fips180.hash m) = SHS.SHA256.sha256 (toBits m) (by rw [toBits_length]; exact h) := by
  rw [hash_eq m h, bytesToDigest_digestToBytes]

/-! ## The FIPS "abc" vector (FIPS 180-2 Appendix B.1), by kernel evaluation -/

/-- `toBits` is fips-180-4-lean's own encoding of the ASCII string "abc". -/
example : toBits [0x61#8, 0x62#8, 0x63#8] = SHS.Message.fromString "abc" := by decide +kernel

/-- fips-180-4-lean's SHA-256 of "abc", through `digestToBytes`, is the published digest. -/
example : digestToBytes (SHS.SHA256.sha256 (toBits [0x61#8, 0x62#8, 0x63#8]) (by decide)) = [
    0xba#8, 0x78#8, 0x16#8, 0xbf#8, 0x8f#8, 0x01#8, 0xcf#8, 0xea#8,
    0x41#8, 0x41#8, 0x40#8, 0xde#8, 0x5d#8, 0xae#8, 0x22#8, 0x23#8,
    0xb0#8, 0x03#8, 0x61#8, 0xa3#8, 0x96#8, 0x17#8, 0x7a#8, 0x9c#8,
    0xb4#8, 0x10#8, 0xff#8, 0x61#8, 0xf2#8, 0x00#8, 0x15#8, 0xad#8] := by decide +kernel

/-- Both sides agree on "abc", computed independently. -/
example : fips180.hash [0x61#8, 0x62#8, 0x63#8] =
    digestToBytes (SHS.SHA256.sha256 (toBits [0x61#8, 0x62#8, 0x63#8]) (by decide)) := by
  decide +kernel

end ark_mc.fipsz
