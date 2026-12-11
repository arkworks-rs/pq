/-! The hand-transcribed FIPS 180-4 SHA-256 of `Fips180.lean`, in a file of its
own so that it depends on nothing in this project. Internal: the
specification the final theorems use is fips-180-4-lean (`SHS.SHA256`), and
`FipsZ.lean` proves these definitions equal to it. -/

namespace ark_mc.fips180

abbrev Word := BitVec 32

/-! ### §4.1.2 SHA-256 functions -/

/-- `ROTR^n(x)`, §2.2.2. -/
def ROTR (n : Nat) (x : Word) : Word := x.rotateRight n
/-- `SHR^n(x)`, §2.2.2. -/
def SHR (n : Nat) (x : Word) : Word := x >>> n

def Ch (x y z : Word) : Word := (x &&& y) ^^^ (~~~x &&& z)
def Maj (x y z : Word) : Word := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
def Sigma0 (x : Word) : Word := ROTR 2 x ^^^ ROTR 13 x ^^^ ROTR 22 x
def Sigma1 (x : Word) : Word := ROTR 6 x ^^^ ROTR 11 x ^^^ ROTR 25 x
def sigma0 (x : Word) : Word := ROTR 7 x ^^^ ROTR 18 x ^^^ SHR 3 x
def sigma1 (x : Word) : Word := ROTR 17 x ^^^ ROTR 19 x ^^^ SHR 10 x

/-! ### §4.2.2 SHA-256 constants -/

def K : List Word := [
  0x428a2f98#32, 0x71374491#32, 0xb5c0fbcf#32, 0xe9b5dba5#32, 0x3956c25b#32, 0x59f111f1#32, 0x923f82a4#32, 0xab1c5ed5#32,
  0xd807aa98#32, 0x12835b01#32, 0x243185be#32, 0x550c7dc3#32, 0x72be5d74#32, 0x80deb1fe#32, 0x9bdc06a7#32, 0xc19bf174#32,
  0xe49b69c1#32, 0xefbe4786#32, 0x0fc19dc6#32, 0x240ca1cc#32, 0x2de92c6f#32, 0x4a7484aa#32, 0x5cb0a9dc#32, 0x76f988da#32,
  0x983e5152#32, 0xa831c66d#32, 0xb00327c8#32, 0xbf597fc7#32, 0xc6e00bf3#32, 0xd5a79147#32, 0x06ca6351#32, 0x14292967#32,
  0x27b70a85#32, 0x2e1b2138#32, 0x4d2c6dfc#32, 0x53380d13#32, 0x650a7354#32, 0x766a0abb#32, 0x81c2c92e#32, 0x92722c85#32,
  0xa2bfe8a1#32, 0xa81a664b#32, 0xc24b8b70#32, 0xc76c51a3#32, 0xd192e819#32, 0xd6990624#32, 0xf40e3585#32, 0x106aa070#32,
  0x19a4c116#32, 0x1e376c08#32, 0x2748774c#32, 0x34b0bcb5#32, 0x391c0cb3#32, 0x4ed8aa4a#32, 0x5b9cca4f#32, 0x682e6ff3#32,
  0x748f82ee#32, 0x78a5636f#32, 0x84c87814#32, 0x8cc70208#32, 0x90befffa#32, 0xa4506ceb#32, 0xbef9a3f7#32, 0xc67178f2#32]

/-! ### §5.3.3 Initial hash value -/

def H0 : List Word := [
  0x6a09e667#32, 0xbb67ae85#32, 0x3c6ef372#32, 0xa54ff53a#32,
  0x510e527f#32, 0x9b05688c#32, 0x1f83d9ab#32, 0x5be0cd19#32]

/-! ### §6.2.2 SHA-256 hash computation (one block) -/

/-- Step 1, the message schedule: `W_t = M_t` for `0 ≤ t ≤ 15`, and for
`16 ≤ t ≤ 63`, `W_t = σ₁(W_{t-2}) + W_{t-7} + σ₀(W_{t-15}) + W_{t-16}`.
`schedFrom n M` is `W_0 … W_{15+n}`; iteration `t` appends `W_{t+16}`. -/
def schedFrom (n : Nat) (M : List Word) : List Word :=
  (List.range n).foldl (fun W t =>
    W ++ [sigma1 (W.getD (t + 14) 0) + W.getD (t + 9) 0 + sigma0 (W.getD (t + 1) 0) + W.getD t 0]) M

/-- `W_0 … W_63`. -/
def schedule (M : List Word) : List Word := schedFrom 48 M

/-- Step 3, one round `t` on the working variables `[a, b, c, d, e, f, g, h]`. -/
def round (v : List Word) (Kt Wt : Word) : List Word :=
  let a := v.getD 0 0
  let b := v.getD 1 0
  let c := v.getD 2 0
  let d := v.getD 3 0
  let e := v.getD 4 0
  let f := v.getD 5 0
  let g := v.getD 6 0
  let h := v.getD 7 0
  let T1 := h + Sigma1 e + Ch e f g + Kt + Wt
  let T2 := Sigma0 a + Maj a b c
  [T1 + T2, a, b, c, d + T1, e, f, g]

/-- The working variables after rounds `0 … n-1` (step 2 initialises them to `H`). -/
def rounds (n : Nat) (W H : List Word) : List Word :=
  (List.range n).foldl (fun v t => round v (K.getD t 0) (W.getD t 0)) H

/-- Steps 1–4 for one block: `H^{(i)} = H^{(i-1)} + (a, …, h)` (word-wise). -/
def compress (H M : List Word) : List Word :=
  List.zipWith (· + ·) H (rounds 64 (schedule M) H)

/-! ### §5.1.1 padding, §5.2.1 parsing, and the whole hash (byte messages) -/

/-- A big-endian word from four bytes. -/
def word (b0 b1 b2 b3 : BitVec 8) : Word := b0 ++ b1 ++ b2 ++ b3

/-- The 16 words `M_0 … M_15` of a 64-byte block (big-endian, §3.1 and §5.2.1). -/
def blockWords (bytes : List (BitVec 8)) : List Word :=
  (List.range 16).map (fun j =>
    word (bytes.getD (4 * j) 0) (bytes.getD (4 * j + 1) 0) (bytes.getD (4 * j + 2) 0)
      (bytes.getD (4 * j + 3) 0))

/-- §5.1.1 for a message of `ℓ = 8·len` bits: append the bit 1 (byte `0x80`), then
`k` zero bits with `ℓ + 1 + k ≡ 448 (mod 512)` (here `k + 1 ≡ 56 - len (mod 64)`
bytes), then `ℓ` as a 64-bit big-endian integer. -/
def pad (m : List (BitVec 8)) : List (BitVec 8) :=
  m ++ [0x80#8] ++ List.replicate ((119 - m.length % 64) % 64) 0#8 ++
    (List.range 8).map (fun k => (BitVec.ofNat 64 (8 * m.length)).extractLsb' (8 * (7 - k)) 8)

/-- §5.2.1: the padded message as `N` blocks of 16 words. -/
def parse (p : List (BitVec 8)) : List (List Word) :=
  (List.range (p.length / 64)).map (fun i => blockWords (p.drop (64 * i)))

/-- §6.2.2 over all blocks, starting from `H0`; the result `H^{(N)}`. -/
def hashWords (m : List (BitVec 8)) : List Word := (parse (pad m)).foldl compress H0

/-- The 256-bit digest `H_0^{(N)} ‖ … ‖ H_7^{(N)}` as 32 bytes, big-endian. -/
def hash (m : List (BitVec 8)) : List (BitVec 8) :=
  (hashWords m).flatMap (fun w => [w.extractLsb' 24 8, w.extractLsb' 16 8, w.extractLsb' 8 8, w.extractLsb' 0 8])

/-! ### Test vectors (kernel evaluation) -/

/-- "abc" (FIPS 180-2 Appendix B.1). -/
theorem test_abc : hashWords [0x61#8, 0x62#8, 0x63#8] =
    [0xba7816bf#32, 0x8f01cfea#32, 0x414140de#32, 0x5dae2223#32,
     0xb00361a3#32, 0x96177a9c#32, 0xb410ff61#32, 0xf20015ad#32] := by decide +kernel

/-- The empty message. -/
theorem test_empty : hashWords [] =
    [0xe3b0c442#32, 0x98fc1c14#32, 0x9afbf4c8#32, 0x996fb924#32,
     0x27ae41e4#32, 0x649b934c#32, 0xa495991b#32, 0x7852b855#32] := by decide +kernel


/-- "abc" as digest bytes. -/
theorem test_abc_bytes : hash [0x61#8, 0x62#8, 0x63#8] = [
    0xba#8, 0x78#8, 0x16#8, 0xbf#8, 0x8f#8, 0x01#8, 0xcf#8, 0xea#8,
    0x41#8, 0x41#8, 0x40#8, 0xde#8, 0x5d#8, 0xae#8, 0x22#8, 0x23#8,
    0xb0#8, 0x03#8, 0x61#8, 0xa3#8, 0x96#8, 0x17#8, 0x7a#8, 0x9c#8,
    0xb4#8, 0x10#8, 0xff#8, 0x61#8, 0xf2#8, 0x00#8, 0x15#8, 0xad#8] := by decide +kernel

end ark_mc.fips180
