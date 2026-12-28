import CommitGolf.Parameters
import CommitGolf.Oracle
import Mathlib.Data.Finset.Card

/-! Pure cryptographic specification of the mixed-radix hardened Merkle tree:
- Pure 512->256 compression oracle only (zero permutation queries).
- 100 pairwise-disjoint 1-byte domain tags in byte 63 (bits 504..511):
    0x00..0x07 : leaf absorption calls 0..7
    0x10..0x1F : internal first calls for heights h = 1..16
    0x20..0x63 : hardening continuation calls s = 1..4 for heights h = 0..16
    0x70..0x76 : cap internal calls for heights h = 17..23 (248-bit outputs)
    0x77       : root call at height h = 24 (full 256-bit output)
- Hardened levels h = 0..16 use k = 5 rounds and output reduction M = 17 * 2^229. -/

namespace CommitGolfCandidate
open CommitGolf

def DEPTH : Nat := LOG_LENGTH
def CAP_START : Nat := 17

abbrev Digest := BitVec 256
abbrev Salt := BitVec 117
abbrev Word64 := BitVec 64

/-- Zero-pad a 64-byte (512-bit) logical block into a 96-byte (768-bit) compression input. -/
def pad96 (x : BitVec 512) : BitVec 768 :=
  (0#256) ++ x

theorem getLsbD_pad96 (x : BitVec 512) (i : Nat) (hi : i < 512) :
    (pad96 x).getLsbD i = x.getLsbD i := by
  unfold pad96
  rw [BitVec.getLsbD_append]
  simp [hi]

theorem extractLsb'_pad96 (x : BitVec 512) (s len : Nat) (hle : s + len ≤ 512) :
    (pad96 x).extractLsb' s len = x.extractLsb' s len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  exact getLsbD_pad96 x (s + i) (by omega)

theorem pad96_inj {x y : BitVec 512} (h : pad96 x = pad96 y) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h' := congrArg (fun z : BitVec 768 => z.getLsbD i) h
  simpa only [getLsbD_pad96 _ i hi] using h'

/-- Byte 63 (bits 504..511) of a 768-bit compression input is the domain separation tag. -/
def tagByte (input : BitVec 768) : BitVec 8 :=
  input.extractLsb' 504 8

/-- Low 256 bits of a 768-bit compression input (chaining state for continuation calls). -/
def low256Input (input : BitVec 768) : Digest :=
  input.extractLsb' 0 256

/-- Concatenate four 64-bit words, little-endian word order (`w0` at bits 0..63). -/
def ofWords4 (w0 w1 w2 w3 : Word64) : Digest :=
  ((w3 ++ w2) ++ w1) ++ w0

/-- Concatenate eight 64-bit words, little-endian word order (`w0` at bits 0..63). -/
def ofWords8 (w0 w1 w2 w3 w4 w5 w6 w7 : Word64) : BitVec 512 :=
  ofWords4 w4 w5 w6 w7 ++ ofWords4 w0 w1 w2 w3

/-- Extract 64-bit word `j` (`0 ≤ j < 4`) from a 256-bit digest. -/
def wordOf256 (d : Digest) (j : Nat) : Word64 :=
  d.extractLsb' (64 * j) 64

/-- Extract 64-bit word `j` (`0 ≤ j < 32`) from a 2048-bit leaf entry. -/
def wordOfEntry (entry : Entry) (j : Nat) : Word64 :=
  entry.extractLsb' (64 * j) 64

/-! ### Mixed-Radix Reduction `M = 17 * 2^229` and 248-Bit Cap Mask -/

/-- Exact mixed-radix key `(low229, top17)` of a 256-bit digest. -/
def reduce17Key (d : Digest) : BitVec 229 × Fin 17 :=
  (d.extractLsb' 0 229, ⟨(d.extractLsb' 229 27).toNat % 17, Nat.mod_lt _ (by decide)⟩)

/-- Canonical 256-bit embedding of `reduce17Key`:
bits 0..228 hold `low229`, bits 229..233 hold `top17 ∈ 0..16`, bits 234..255 are zero. -/
def embedReduce17 (k : BitVec 229 × Fin 17) : Digest :=
  BitVec.ofNat 256 (k.1.toNat + k.2.val * 2 ^ 229)

def reduce17 (d : Digest) : Digest :=
  embedReduce17 (reduce17Key d)

/-- Word-level form computed directly by RV64IM (`sub_harden4`). -/
def reduce17Words (d : Digest) : Digest :=
  let w0 := wordOf256 d 0
  let w1 := wordOf256 d 1
  let w2 := wordOf256 d 2
  let w3 := wordOf256 d 3
  let top := (w3 >>> 37) % 17#64
  let low3 := (w3 <<< 27) >>> 27
  ofWords4 w0 w1 w2 (low3 ||| (top <<< 37))

theorem embedReduce17_toNat (k : BitVec 229 × Fin 17) :
    (embedReduce17 k).toNat = k.1.toNat + k.2.val * 2 ^ 229 := by
  unfold embedReduce17
  rw [BitVec.toNat_ofNat]
  have h1 : k.1.toNat < 2 ^ 229 := k.1.isLt
  have h2 : k.2.val < 17 := k.2.isLt
  have hlt : k.1.toNat + k.2.val * 2 ^ 229 < 2 ^ 256 := by
    have : (k.2.val + 1) * 2 ^ 229 ≤ 17 * 2 ^ 229 := Nat.mul_le_mul_right _ h2
    have hpow : 17 * 2 ^ 229 < 2 ^ 256 := by decide
    linarith
  exact Nat.mod_eq_of_lt hlt

theorem embedReduce17_inj {a b : BitVec 229 × Fin 17}
    (h : embedReduce17 a = embedReduce17 b) : a = b := by
  have hnat : a.1.toNat + a.2.val * 2 ^ 229 = b.1.toNat + b.2.val * 2 ^ 229 := by
    simpa [embedReduce17_toNat] using congrArg BitVec.toNat h
  have ha : a.1.toNat < 2 ^ 229 := a.1.isLt
  have hb : b.1.toNat < 2 ^ 229 := b.1.isLt
  have hlow : a.1.toNat = b.1.toNat := by
    have hmod := congrArg (· % 2 ^ 229) hnat
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
    exact hmod
  have htop : a.2.val = b.2.val := by
    have hdiv := congrArg (· / 2 ^ 229) hnat
    rw [Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ 229),
      Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ 229),
      Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, Nat.zero_add, Nat.zero_add] at hdiv
    exact hdiv
  exact Prod.ext (BitVec.eq_of_toNat_eq hlow) (Fin.ext htop)

theorem reduce17_eq_iff (a b : Digest) :
    reduce17 a = reduce17 b ↔ reduce17Key a = reduce17Key b :=
  ⟨embedReduce17_inj, congrArg embedReduce17⟩

theorem reduce17_toNat_lt (d : Digest) : (reduce17 d).toNat < 2 ^ 234 := by
  unfold reduce17
  rw [embedReduce17_toNat]
  have h1 : (reduce17Key d).1.toNat < 2 ^ 229 := (reduce17Key d).1.isLt
  have h2 : (reduce17Key d).2.val ≤ 16 := Nat.lt_succ_iff.mp (reduce17Key d).2.isLt
  have hpow : 17 * 2 ^ 229 < 2 ^ 234 := by decide
  have : (reduce17Key d).1.toNat + (reduce17Key d).2.val * 2 ^ 229 < 17 * 2 ^ 229 := by
    nlinarith
  exact lt_trans this hpow

theorem reduce17_clean248 (d : Digest) : (reduce17 d).extractLsb' 248 8 = 0#8 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have hlt : (reduce17 d).toNat < 2 ^ 248 :=
    lt_trans (reduce17_toNat_lt d) (by decide)
  rw [Nat.div_eq_of_lt hlt]

private theorem toNat_ofWords4 (w0 w1 w2 w3 : Word64) :
    (ofWords4 w0 w1 w2 w3).toNat =
      w0.toNat + w1.toNat * 2 ^ 64 + w2.toNat * 2 ^ 128 + w3.toNat * 2 ^ 192 := by
  unfold ofWords4
  simp only [BitVec.toNat_append, Nat.shiftLeft_eq]
  have h0 : w0.toNat < 2 ^ 64 := w0.isLt
  have h1 : w1.toNat < 2 ^ 64 := w1.isLt
  have h2 : w2.toNat < 2 ^ 64 := w2.isLt
  have hor1 : (w3.toNat * 2 ^ 64 ||| w2.toNat) = w3.toNat * 2 ^ 64 + w2.toNat := by
    rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt h2]
  rw [hor1]
  have hor2 : ((w3.toNat * 2 ^ 64 + w2.toNat) * 2 ^ 64 ||| w1.toNat) =
      (w3.toNat * 2 ^ 64 + w2.toNat) * 2 ^ 64 + w1.toNat := by
    rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt h1]
  rw [hor2]
  have hor3 : (((w3.toNat * 2 ^ 64 + w2.toNat) * 2 ^ 64 + w1.toNat) * 2 ^ 64 ||| w0.toNat) =
      ((w3.toNat * 2 ^ 64 + w2.toNat) * 2 ^ 64 + w1.toNat) * 2 ^ 64 + w0.toNat := by
    rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt h0]
  rw [hor3]
  ring

/-- The RV64IM word-level `reduce17Words` matches the canonical `reduce17` bit-for-bit. -/
theorem reduce17Words_eq (d : Digest) : reduce17Words d = reduce17 d := by
  apply BitVec.eq_of_toNat_eq
  unfold reduce17Words reduce17 reduce17Key wordOf256
  rw [toNat_ofWords4, embedReduce17_toNat]
  -- Decompose d.toNat at 2^64, 2^128, 2^192, 2^229
  have hd : d.toNat < 2 ^ 256 := d.isLt
  set w0 := d.toNat % 2 ^ 64
  set w1 := (d.toNat / 2 ^ 64) % 2 ^ 64
  set w2 := (d.toNat / 2 ^ 128) % 2 ^ 64
  set w3 := (d.toNat / 2 ^ 192) % 2 ^ 64
  have hw0 : (d.extractLsb' 0 64).toNat = w0 := by
    simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow, w0]
  have hw1 : (d.extractLsb' 64 64).toNat = w1 := by
    simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow, w1]
  have hw2 : (d.extractLsb' 128 64).toNat = w2 := by
    simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow, w2]
  have hw3 : (d.extractLsb' 192 64).toNat = w3 := by
    simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow, w3]
  have hw3_eq : w3 = d.toNat / 2 ^ 192 := by
    apply Nat.mod_eq_of_lt
    have : d.toNat < 2 ^ 64 * 2 ^ 192 := by simpa only [← pow_add] using hd
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hw3_hi : ((d.extractLsb' 192 64 >>> 37) % 17#64).toNat = (d.toNat / 2 ^ 229) % 17 := by
    rw [BitVec.toNat_umod, BitVec.toNat_ushiftRight, hw3, hw3_eq]
    simp only [Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    rw [Nat.div_div_eq_div_mul, show 2 ^ 192 * 2 ^ 37 = 2 ^ 229 by decide,
      Nat.mod_eq_of_lt (by decide : 17 < 2 ^ 64)]
  have hw3_lo : (((d.extractLsb' 192 64) <<< 27) >>> 27).toNat = w3 % 2 ^ 37 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, hw3]
    simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    have hmul : w3 * 2 ^ 27 % 2 ^ 64 = (w3 % 2 ^ 37) * 2 ^ 27 := by
      rw [show (2 : Nat) ^ 64 = 2 ^ 37 * 2 ^ 27 by decide, Nat.mul_mod_mul_right]
    rw [hmul, Nat.mul_div_cancel _ (by positivity)]
  have hor_w3 :
      ((((d.extractLsb' 192 64) <<< 27) >>> 27) |||
        (((d.extractLsb' 192 64 >>> 37) % 17#64) <<< 37)).toNat =
      w3 % 2 ^ 37 + ((d.toNat / 2 ^ 229) % 17) * 2 ^ 37 := by
    rw [BitVec.toNat_or, hw3_lo, BitVec.toNat_shiftLeft, hw3_hi]
    have hmod_lt : (d.toNat / 2 ^ 229) % 17 < 17 := Nat.mod_lt _ (by decide)
    have hsh_lt : ((d.toNat / 2 ^ 229) % 17) * 2 ^ 37 < 2 ^ 64 := by
      have : 17 * 2 ^ 37 < 2 ^ 64 := by decide
      nlinarith
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt hsh_lt, Nat.or_comm,
      ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt w3 (by positivity)),
      Nat.shiftLeft_eq, Nat.add_comm]
  rw [hw0, hw1, hw2, hor_w3]
  have hlow229 : (d.extractLsb' 0 229).toNat = d.toNat % 2 ^ 229 := by
    simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
  have hhi27 : (d.extractLsb' 229 27).toNat = d.toNat / 2 ^ 229 := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    apply Nat.mod_eq_of_lt
    have : d.toNat < 2 ^ 27 * 2 ^ 229 := by simpa only [← pow_add] using hd
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  dsimp only
  rw [hlow229, hhi27]
  -- Show w0 + w1*2^64 + w2*2^128 + (w3 % 2^37)*2^192 = d.toNat % 2^229
  have hdecomp : w0 + w1 * 2 ^ 64 + w2 * 2 ^ 128 + (w3 % 2 ^ 37) * 2 ^ 192 = d.toNat % 2 ^ 229 := by
    have h1 : d.toNat % 2 ^ 128 = w0 + w1 * 2 ^ 64 := by
      have := Nat.mod_mul_right_div_self d.toNat (2 ^ 64) (2 ^ 64)
      have hdiv := Nat.div_add_mod (d.toNat % 2 ^ 128) (2 ^ 64)
      have h64 : (d.toNat % 2 ^ 128) % 2 ^ 64 = w0 := by
        rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 128)]
      have h64d : (d.toNat % 2 ^ 128) / 2 ^ 64 = w1 := by
        simpa [show (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 128 by decide, w1] using this
      omega
    have h2 : d.toNat % 2 ^ 192 = d.toNat % 2 ^ 128 + w2 * 2 ^ 128 := by
      have := Nat.mod_mul_right_div_self d.toNat (2 ^ 128) (2 ^ 64)
      have hdiv := Nat.div_add_mod (d.toNat % 2 ^ 192) (2 ^ 128)
      have h128 : (d.toNat % 2 ^ 192) % 2 ^ 128 = d.toNat % 2 ^ 128 :=
        Nat.mod_mod_of_dvd _ (by decide : 2 ^ 128 ∣ 2 ^ 192)
      have h128d : (d.toNat % 2 ^ 192) / 2 ^ 128 = w2 := by
        simpa [show (2 : Nat) ^ 128 * 2 ^ 64 = 2 ^ 192 by decide, w2] using this
      omega
    have h3 : d.toNat % 2 ^ 229 = d.toNat % 2 ^ 192 + (w3 % 2 ^ 37) * 2 ^ 192 := by
      have := Nat.mod_mul_right_div_self d.toNat (2 ^ 192) (2 ^ 37)
      have hdiv := Nat.div_add_mod (d.toNat % 2 ^ 229) (2 ^ 192)
      have h192 : (d.toNat % 2 ^ 229) % 2 ^ 192 = d.toNat % 2 ^ 192 :=
        Nat.mod_mod_of_dvd _ (by decide : 2 ^ 192 ∣ 2 ^ 229)
      have h192d : (d.toNat % 2 ^ 229) / 2 ^ 192 = w3 % 2 ^ 37 := by
        rw [hw3_eq]
        simpa [show (2 : Nat) ^ 192 * 2 ^ 37 = 2 ^ 229 by decide] using this
      omega
    omega
  rw [← hdecomp]
  ring

/-- Exact fiber cardinality bound for `reduce17Key`: at most `ceil(2^27 / 17) = 7895161`
256-bit digests map to any given `(low229, top17)` pair. -/
theorem reduce17Key_fiber_card (k : BitVec 229 × Fin 17) :
    (Finset.univ.filter (fun d : Digest => reduce17Key d = k)).card ≤ 7895161 := by
  classical
  have hinj : Set.InjOn
      (fun d : Digest => (⟨(d.extractLsb' 229 27).toNat / 17, by
        have hlt : (d.extractLsb' 229 27).toNat < 2 ^ 27 := (d.extractLsb' 229 27).isLt
        omega⟩ : Fin 7895161))
      (Finset.univ.filter (fun d : Digest => reduce17Key d = k) : Set Digest) := by
    intro a ha b hb heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have hlow : a.extractLsb' 0 229 = b.extractLsb' 0 229 := by
      have := congrArg Prod.fst (ha.trans hb.symm)
      simpa [reduce17Key] using this
    have hmod : (a.extractLsb' 229 27).toNat % 17 = (b.extractLsb' 229 27).toNat % 17 := by
      have := congrArg (fun p => p.2.val) (ha.trans hb.symm)
      simpa [reduce17Key] using this
    have hdiv : (a.extractLsb' 229 27).toNat / 17 = (b.extractLsb' 229 27).toNat / 17 := by
      simpa using congrArg Fin.val heq
    have hhi : a.extractLsb' 229 27 = b.extractLsb' 229 27 := by
      apply BitVec.eq_of_toNat_eq
      omega
    have ha_eq : a = a.extractLsb' 229 27 ++ a.extractLsb' 0 229 :=
      (BitVec.extractLsb'_append_extractLsb' (w := 27) (len := 229)).symm
    have hb_eq : b = b.extractLsb' 229 27 ++ b.extractLsb' 0 229 :=
      (BitVec.extractLsb'_append_extractLsb' (w := 27) (len := 229)).symm
    rw [ha_eq, hb_eq, hhi, hlow]
  have hcard := Finset.card_le_card_of_injOn
    (fun d : Digest => (⟨(d.extractLsb' 229 27).toNat / 17, by
      have hlt : (d.extractLsb' 229 27).toNat < 2 ^ 27 := (d.extractLsb' 229 27).isLt
      omega⟩ : Fin 7895161))
    (fun _ _ => Finset.mem_univ _) hinj
  simpa using hcard

/-- 248-bit cap digest mask (top byte zeroed). -/
def mask248 (d : Digest) : Digest :=
  (0#8) ++ d.extractLsb' 0 248

def low248 (d : Digest) : BitVec 248 :=
  d.extractLsb' 0 248

theorem mask248_eq_iff (a b : Digest) : mask248 a = mask248 b ↔ low248 a = low248 b := by
  constructor
  · intro h
    have h' := congrArg (fun x : Digest => x.extractLsb' 0 248) h
    unfold mask248 at h'
    rw [BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_right] at h'
    exact h'
  · intro h
    unfold mask248
    exact congrArg (0#8 ++ ·) h

theorem mask248_clean248 (d : Digest) : (mask248 d).extractLsb' 248 8 = 0#8 := by
  unfold mask248
  exact BitVec.extractLsb'_append_eq_left

theorem low248_mask248 (d : Digest) : low248 (mask248 d) = low248 d := by
  unfold low248 mask248
  exact BitVec.extractLsb'_append_eq_right

/-! ### Internal Node Packing (`packPair31`) and Hardening Continuation (`hardenInput`) -/

/-- Pack two 248-bit-clean digests and an 8-bit tag into a 512-bit logical block:
`bits 0..247 = L[0..247]`, `bits 248..495 = R[0..247]`, `bits 496..503 = 0`, `bits 504..511 = tag`. -/
def packPair31_512 (L R : Digest) (tag : BitVec 8) : BitVec 512 :=
  tag ++ (0#8) ++ R.extractLsb' 0 248 ++ L.extractLsb' 0 248

def packPair31 (L R : Digest) (tag : BitVec 8) : BitVec 768 :=
  pad96 (packPair31_512 L R tag)

theorem tagByte_packPair31 (L R : Digest) (tag : BitVec 8) :
    tagByte (packPair31 L R tag) = tag := by
  unfold tagByte packPair31
  rw [extractLsb'_pad96 _ 504 8 (by decide)]
  unfold packPair31_512
  have h1 : (tag ++ 0#8 ++ R.extractLsb' 0 248 ++ L.extractLsb' 0 248).extractLsb' 504 8 =
      ((tag ++ 0#8 ++ R.extractLsb' 0 248).extractLsb' 256 8) :=
    BitVec.extractLsb'_append_eq_of_le (by decide : 248 ≤ 504)
  have h2 : (tag ++ 0#8 ++ R.extractLsb' 0 248).extractLsb' 256 8 =
      ((tag ++ 0#8).extractLsb' 8 8) :=
    BitVec.extractLsb'_append_eq_of_le (by decide : 248 ≤ 256)
  have h3 : (tag ++ 0#8).extractLsb' 8 8 = tag :=
    BitVec.extractLsb'_append_eq_left
  exact h1.trans (h2.trans h3)

theorem packPair31_inj {L₁ R₁ L₂ R₂ : Digest} {t₁ t₂ : BitVec 8}
    (hL₁ : L₁.extractLsb' 248 8 = 0#8) (hR₁ : R₁.extractLsb' 248 8 = 0#8)
    (hL₂ : L₂.extractLsb' 248 8 = 0#8) (hR₂ : R₂.extractLsb' 248 8 = 0#8)
    (heq : packPair31 L₁ R₁ t₁ = packPair31 L₂ R₂ t₂) :
    L₁ = L₂ ∧ R₁ = R₂ ∧ t₁ = t₂ := by
  have ht : t₁ = t₂ := by
    have := congrArg tagByte heq
    simpa [tagByte_packPair31] using this
  have heq512 : packPair31_512 L₁ R₁ t₁ = packPair31_512 L₂ R₂ t₂ := pad96_inj heq
  have hL : L₁.extractLsb' 0 248 = L₂.extractLsb' 0 248 := by
    have h' := congrArg (fun x : BitVec 512 => x.extractLsb' 0 248) heq512
    unfold packPair31_512 at h'
    rw [BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_right] at h'
    exact h'
  have hR : R₁.extractLsb' 0 248 = R₂.extractLsb' 0 248 := by
    have := congrArg (fun x : BitVec 512 => x.extractLsb' 248 248) heq512
    have hx : ∀ (L R : Digest) (t : BitVec 8),
        (packPair31_512 L R t).extractLsb' 248 248 = R.extractLsb' 0 248 := fun L R t => by
      unfold packPair31_512
      exact (BitVec.extractLsb'_append_eq_of_le (by decide : 248 ≤ 248)).trans
        BitVec.extractLsb'_append_eq_right
    simpa [hx] using this
  have hL_eq : L₁ = L₂ := by
    have e1 : L₁ = L₁.extractLsb' 248 8 ++ L₁.extractLsb' 0 248 :=
      (BitVec.extractLsb'_append_extractLsb' (w := 8) (len := 248)).symm
    have e2 : L₂ = L₂.extractLsb' 248 8 ++ L₂.extractLsb' 0 248 :=
      (BitVec.extractLsb'_append_extractLsb' (w := 8) (len := 248)).symm
    rw [e1, e2, hL₁, hL₂, hL]
  have hR_eq : R₁ = R₂ := by
    have e1 : R₁ = R₁.extractLsb' 248 8 ++ R₁.extractLsb' 0 248 :=
      (BitVec.extractLsb'_append_extractLsb' (w := 8) (len := 248)).symm
    have e2 : R₂ = R₂.extractLsb' 248 8 ++ R₂.extractLsb' 0 248 :=
      (BitVec.extractLsb'_append_extractLsb' (w := 8) (len := 248)).symm
    rw [e1, e2, hR₁, hR₂, hR]
  exact ⟨hL_eq, hR_eq, ht⟩

/-- Hardening continuation compression input: `y` in low 256 bits, zeros in bits 256..503, `tag` in bits 504..511. -/
def hardenInput_512 (y : Digest) (tag : BitVec 8) : BitVec 512 :=
  tag ++ (0#248) ++ y

def hardenInput (y : Digest) (tag : BitVec 8) : BitVec 768 :=
  pad96 (hardenInput_512 y tag)

theorem tagByte_hardenInput (y : Digest) (tag : BitVec 8) :
    tagByte (hardenInput y tag) = tag := by
  unfold tagByte hardenInput
  rw [extractLsb'_pad96 _ 504 8 (by decide)]
  unfold hardenInput_512
  exact (BitVec.extractLsb'_append_eq_of_le (by decide : 256 ≤ 504)).trans
    BitVec.extractLsb'_append_eq_left

theorem low256Input_hardenInput (y : Digest) (tag : BitVec 8) :
    low256Input (hardenInput y tag) = y := by
  unfold low256Input hardenInput
  rw [extractLsb'_pad96 _ 0 256 (by decide)]
  unfold hardenInput_512
  exact BitVec.extractLsb'_append_eq_right

theorem hardenInput_inj {y₁ y₂ : Digest} {t₁ t₂ : BitVec 8}
    (h : hardenInput y₁ t₁ = hardenInput y₂ t₂) : y₁ = y₂ ∧ t₁ = t₂ :=
  ⟨by simpa [low256Input_hardenInput] using congrArg low256Input h,
   by simpa [tagByte_hardenInput] using congrArg tagByte h⟩

/-- Apply 4 hardening continuation calls with tags `tagBase .. tagBase + 3`, then `reduce17`. -/
def harden4Raw (compress : Compression) (y0 : Digest) (tagBase : Nat) : Digest :=
  let y1 := compress (hardenInput y0 (BitVec.ofNat 8 tagBase))
  let y2 := compress (hardenInput y1 (BitVec.ofNat 8 (tagBase + 1)))
  let y3 := compress (hardenInput y2 (BitVec.ofNat 8 (tagBase + 2)))
  compress (hardenInput y3 (BitVec.ofNat 8 (tagBase + 3)))

def harden4 (compress : Compression) (y0 : Digest) (tagBase : Nat) : Digest :=
  reduce17 (harden4Raw compress y0 tagBase)

/-! ### Leaf Compression Chain (`0x00..0x07` + `0x20..0x23` + `reduce17`) -/

/-- Leaf call 0 input (tag `0x00`):
`m[0..4]` (words 0..4), `salt[0..63]` (word 5), `salt[64..116] | idx[0..7]<<56` (word 6),
`idx[8..23]` (word 7, top byte `0x00`). -/
def leafCall0Input_512 (salt : Salt) (idx : Index) (entry : Entry) : BitVec 512 :=
  let sLo : Word64 := salt.extractLsb' 0 64
  let sHi : Word64 := (0#11) ++ salt.extractLsb' 64 53
  let idxW : Word64 := BitVec.ofNat 64 idx.val
  ofWords8
    (wordOfEntry entry 0) (wordOfEntry entry 1) (wordOfEntry entry 2)
    (wordOfEntry entry 3) (wordOfEntry entry 4)
    sLo
    (sHi ||| (idxW <<< 56))
    (idxW >>> 8)

def leafCall0Input (salt : Salt) (idx : Index) (entry : Entry) : BitVec 768 :=
  pad96 (leafCall0Input_512 salt idx entry)

/-- Extract the 7-byte (56-bit) tail slice for leaf call `j ∈ 1..7` from `entry` words `26..31`. -/
def leafTail56 (entry : Entry) (j : Nat) : BitVec 56 :=
  (entry.extractLsb' (64 * 26 + 56 * (j - 1)) 56)

/-- Leaf call `j` (`1 ≤ j ≤ 7`, tag `0x0j`) input:
`y` (words 0..3), `m[5+3(j-1)..7+3(j-1)]` (words 4..6), `tail56 || tag` (word 7). -/
def leafCallJInput_512 (y : Digest) (entry : Entry) (j : Nat) : BitVec 512 :=
  let b := 5 + 3 * (j - 1)
  let tailW : Word64 := (BitVec.ofNat 8 j) ++ leafTail56 entry j
  ofWords4 (wordOfEntry entry b) (wordOfEntry entry (b + 1)) (wordOfEntry entry (b + 2)) tailW ++ y

def leafCallJInput (y : Digest) (entry : Entry) (j : Nat) : BitVec 768 :=
  pad96 (leafCallJInput_512 y entry j)

theorem tagByte_leafCallJInput (y : Digest) (entry : Entry) (j : Nat) :
    tagByte (leafCallJInput y entry j) = BitVec.ofNat 8 j := by
  unfold tagByte leafCallJInput
  rw [extractLsb'_pad96 _ 504 8 (by decide)]
  unfold leafCallJInput_512 ofWords4
  have h1 :
      ((((BitVec.ofNat 8 j ++ leafTail56 entry j) ++ wordOfEntry entry (5 + 3 * (j - 1) + 2)) ++
        wordOfEntry entry (5 + 3 * (j - 1) + 1)) ++ wordOfEntry entry (5 + 3 * (j - 1)) ++ y).extractLsb' 504 8 =
      ((((BitVec.ofNat 8 j ++ leafTail56 entry j) ++ wordOfEntry entry (5 + 3 * (j - 1) + 2)) ++
        wordOfEntry entry (5 + 3 * (j - 1) + 1)) ++ wordOfEntry entry (5 + 3 * (j - 1))).extractLsb' 248 8 :=
    BitVec.extractLsb'_append_eq_of_le (by decide : 256 ≤ 504)
  have h2 :
      ((((BitVec.ofNat 8 j ++ leafTail56 entry j) ++ wordOfEntry entry (5 + 3 * (j - 1) + 2)) ++
        wordOfEntry entry (5 + 3 * (j - 1) + 1)) ++ wordOfEntry entry (5 + 3 * (j - 1))).extractLsb' 248 8 =
      (((BitVec.ofNat 8 j ++ leafTail56 entry j) ++ wordOfEntry entry (5 + 3 * (j - 1) + 2)) ++
        wordOfEntry entry (5 + 3 * (j - 1) + 1)).extractLsb' 184 8 :=
    BitVec.extractLsb'_append_eq_of_le (by decide : 64 ≤ 248)
  have h3 :
      (((BitVec.ofNat 8 j ++ leafTail56 entry j) ++ wordOfEntry entry (5 + 3 * (j - 1) + 2)) ++
        wordOfEntry entry (5 + 3 * (j - 1) + 1)).extractLsb' 184 8 =
      ((BitVec.ofNat 8 j ++ leafTail56 entry j) ++ wordOfEntry entry (5 + 3 * (j - 1) + 2)).extractLsb' 120 8 :=
    BitVec.extractLsb'_append_eq_of_le (by decide : 64 ≤ 184)
  have h4 :
      ((BitVec.ofNat 8 j ++ leafTail56 entry j) ++ wordOfEntry entry (5 + 3 * (j - 1) + 2)).extractLsb' 120 8 =
      (BitVec.ofNat 8 j ++ leafTail56 entry j).extractLsb' 56 8 :=
    BitVec.extractLsb'_append_eq_of_le (by decide : 64 ≤ 120)
  have h5 : (BitVec.ofNat 8 j ++ leafTail56 entry j).extractLsb' 56 8 = BitVec.ofNat 8 j :=
    BitVec.extractLsb'_append_eq_left
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

theorem low256Input_leafCallJInput (y : Digest) (entry : Entry) (j : Nat) :
    low256Input (leafCallJInput y entry j) = y := by
  unfold low256Input leafCallJInput
  rw [extractLsb'_pad96 _ 0 256 (by decide)]
  unfold leafCallJInput_512
  exact BitVec.extractLsb'_append_eq_right

theorem tagByte_leafCall0Input (salt : Salt) (idx : Index) (entry : Entry) :
    tagByte (leafCall0Input salt idx entry) = 0#8 := by
  unfold tagByte leafCall0Input
  rw [extractLsb'_pad96 _ 504 8 (by decide)]
  unfold leafCall0Input_512 ofWords8 ofWords4
  have h1 :
      ((((BitVec.ofNat 64 idx.val >>> 8) ++
          (((0#11 ++ salt.extractLsb' 64 53) ||| (BitVec.ofNat 64 idx.val <<< 56)))) ++
        salt.extractLsb' 0 64) ++ wordOfEntry entry 4 ++
       (((wordOfEntry entry 3 ++ wordOfEntry entry 2) ++ wordOfEntry entry 1) ++ wordOfEntry entry 0)).extractLsb' 504 8 =
      (BitVec.ofNat 64 idx.val >>> 8).extractLsb' 56 8 := by
    refine (BitVec.extractLsb'_append_eq_of_le (by decide : 256 ≤ 504)).trans ?_
    refine (BitVec.extractLsb'_append_eq_of_le (by decide : 64 ≤ 248)).trans ?_
    refine (BitVec.extractLsb'_append_eq_of_le (by decide : 64 ≤ 184)).trans ?_
    exact BitVec.extractLsb'_append_eq_of_le (by decide : 64 ≤ 120)
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  have hlt : idx.val < 2 ^ 24 := idx.isLt
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega : idx.val < 2 ^ 64)]
  rw [Nat.div_div_eq_div_mul]
  have : idx.val < 2 ^ 8 * 2 ^ 56 := by omega
  rw [Nat.div_eq_of_lt this]

/-- Extract the 117-bit salt and 24-bit index directly from a `leafCall0Input`. -/
theorem leafCall0Input_salt (salt : Salt) (idx : Index) (entry : Entry) :
    (leafCall0Input salt idx entry).extractLsb' 320 117 = salt := by
  unfold leafCall0Input
  rw [extractLsb'_pad96 _ 320 117 (by decide)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold leafCall0Input_512 ofWords8 ofWords4
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  have s1 : ¬ (320 + i < 256) := by lia
  have e1 : 320 + i - 256 = 64 + i := by lia
  have s2 : ¬ (64 + i < 64) := by lia
  have e2 : 64 + i - 64 = i := by lia
  by_cases h64 : i < 64
  · simp only [s1, e1, s2, e2, h64, ↓reduceIte, decide_true, Bool.true_and, Nat.zero_add]
  · have s3 : i - 64 < 64 := by lia
    have s4 : i - 64 < 53 := by lia
    have hge : ¬ (56 ≤ i - 64) := by lia
    have heq : 64 + (i - 64) = i := by lia
    simp [s1, e1, s2, e2, h64, s3, s4, hge, heq]

theorem leafCall0Input_index (salt : Salt) (idx : Index) (entry : Entry) :
    ((leafCall0Input salt idx entry).extractLsb' 440 24).toNat = idx.val := by
  have hlt : idx.val < 2 ^ 24 := idx.isLt
  have hbv : (leafCall0Input salt idx entry).extractLsb' 440 24 = BitVec.ofNat 24 idx.val := by
    unfold leafCall0Input
    rw [extractLsb'_pad96 _ 440 24 (by decide)]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    unfold leafCall0Input_512 ofWords8 ofWords4
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
    have hbit_eq : (BitVec.ofNat 64 idx.val)[i]'(by omega) = (BitVec.ofNat 24 idx.val)[i]'hi := by
      simp only [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : idx.val < 2 ^ 64)]
    have s1 : ¬ (440 + i < 256) := by lia
    have e1 : 440 + i - 256 = 184 + i := by lia
    have s2 : ¬ (184 + i < 64) := by lia
    have e2 : 184 + i - 64 = 120 + i := by lia
    have s3 : ¬ (120 + i < 64) := by lia
    have e3 : 120 + i - 64 = 56 + i := by lia
    by_cases h8 : i < 8
    · have s4 : 56 + i < 64 := by lia
      have s5 : ¬ (56 + i < 53) := by lia
      have s6 : ¬ (56 + i < 56) := by lia
      have e5 : 56 + i - 56 = i := by lia
      simp only [s1, e1, s2, e2, s3, e3, s4, s5, s6, e5, ↓reduceIte,
        BitVec.getLsbD_zero, decide_false, decide_true, Bool.not_false, Bool.true_and,
        BitVec.getLsbD_eq_getElem, hi, show i < 64 by lia, hbit_eq, Bool.false_or]
    · have s4 : ¬ (56 + i < 64) := by lia
      have e4 : 56 + i - 64 = i - 8 := by lia
      have e5 : 8 + (i - 8) = i := by lia
      simp only [s1, e1, s2, e2, s3, e3, s4, e4, e5, ↓reduceIte,
        BitVec.getLsbD_eq_getElem, hi, show i < 64 by lia, hbit_eq]
  rw [hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-- Leaf absorption state after calls `0..7` (before the 4 hardening calls). -/
def leafAbsorb (compress : Compression) (salt : Salt) (idx : Index) (entry : Entry) : Digest :=
  let y0 := compress (leafCall0Input salt idx entry)
  let y1 := compress (leafCallJInput y0 entry 1)
  let y2 := compress (leafCallJInput y1 entry 2)
  let y3 := compress (leafCallJInput y2 entry 3)
  let y4 := compress (leafCallJInput y3 entry 4)
  let y5 := compress (leafCallJInput y4 entry 5)
  let y6 := compress (leafCallJInput y5 entry 6)
  compress (leafCallJInput y6 entry 7)

/-- Full canonical leaf digest (`8` absorption calls + `4` hardening calls `0x20..0x23` + `reduce17`). -/
def leafDigest (compress : Compression) (salt : Salt) (idx : Index) (entry : Entry) : Digest :=
  harden4 compress (leafAbsorb compress salt idx entry) 0x20

/-- Canonical internal-node digest for parent at height `parentH ∈ 1..DEPTH`. -/
def parentDigest (compress : Compression) (parentH : Nat) (L R : Digest) : Digest :=
  if parentH < CAP_START then
    let y0 := compress (packPair31 L R (BitVec.ofNat 8 (0x10 + (parentH - 1))))
    harden4 compress y0 (0x20 + 4 * parentH)
  else if parentH < DEPTH then
    mask248 (compress (packPair31 L R (BitVec.ofNat 8 (0x70 + (parentH - CAP_START)))))
  else
    compress (packPair31 L R (BitVec.ofNat 8 (0x70 + (DEPTH - CAP_START))))

theorem leafDigest_clean248 (compress : Compression) (salt : Salt) (idx : Index) (entry : Entry) :
    (leafDigest compress salt idx entry).extractLsb' 248 8 = 0#8 :=
  reduce17_clean248 _

theorem parentDigest_clean248 (compress : Compression) (parentH : Nat) (L R : Digest)
    (hlt : parentH < DEPTH) :
    (parentDigest compress parentH L R).extractLsb' 248 8 = 0#8 := by
  unfold parentDigest
  by_cases h1 : parentH < CAP_START
  · simp only [h1, ↓reduceIte]; exact reduce17_clean248 _
  · simp only [h1, hlt, ↓reduceIte]; exact mask248_clean248 _

/-- Every bit of `entry : BitVec 2048` is determined by `leafCall0Input` and `leafCallJInput` (`j = 1..7`). -/
theorem leaf_inputs_determine_entry {salt₁ salt₂ : Salt} {idx₁ idx₂ : Index}
    {e₁ e₂ : Entry} {y₁ y₂ : Fin 7 → Digest}
    (h0 : leafCall0Input salt₁ idx₁ e₁ = leafCall0Input salt₂ idx₂ e₂)
    (hj : ∀ j : Fin 7, leafCallJInput (y₁ j) e₁ (j.val + 1) = leafCallJInput (y₂ j) e₂ (j.val + 1)) :
    e₁ = e₂ := by
  have h0' : leafCall0Input_512 salt₁ idx₁ e₁ = leafCall0Input_512 salt₂ idx₂ e₂ := pad96_inj h0
  have hj' : ∀ j : Fin 7, leafCallJInput_512 (y₁ j) e₁ (j.val + 1) = leafCallJInput_512 (y₂ j) e₂ (j.val + 1) :=
    fun j => pad96_inj (hj j)
  apply BitVec.eq_of_getLsbD_eq
  intro bit hbit
  by_cases hlow : bit < 320
  · -- bits 0..319 sit in words 0..4 of leafCall0Input (bits 0..319!)
    have hbit0 := congrArg (fun x : BitVec 512 => x.getLsbD bit) h0'
    have hextract : ∀ (s : Salt) (idx : Index) (e : Entry),
        (leafCall0Input_512 s idx e).getLsbD bit = e.getLsbD bit := by
      intro s idx e
      unfold leafCall0Input_512 ofWords8 ofWords4 wordOfEntry
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
      have h0' : bit < 64 ∨ (64 ≤ bit ∧ bit < 128) ∨ (128 ≤ bit ∧ bit < 192) ∨
          (192 ≤ bit ∧ bit < 256) ∨ (256 ≤ bit ∧ bit < 320) := by omega
      rcases h0' with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h, show bit < 256 by omega]
      · simp [show ¬ bit < 64 by omega, show bit < 256 by omega,
          show bit - 64 < 64 by omega, show 64 + (bit - 64) = bit by omega]
      · simp [show ¬ bit < 64 by omega, show bit < 256 by omega,
          show ¬ bit - 64 < 64 by omega, show bit - 64 - 64 < 64 by omega,
          show 128 + (bit - 64 - 64) = bit by omega]
      · simp [show ¬ bit < 64 by omega, show bit < 256 by omega,
          show ¬ bit - 64 < 64 by omega, show ¬ bit - 64 - 64 < 64 by omega,
          show bit - 64 - 64 - 64 < 64 by omega,
          show 192 + (bit - 64 - 64 - 64) = bit by omega]
      · simp [show ¬ bit < 256 by omega, show bit - 256 < 64 by omega,
          show 256 + (bit - 256) = bit by omega]
    rw [hextract, hextract] at hbit0
    exact hbit0
  · by_cases hmid : bit < 1664
    · -- bits 320..1663 sit in words 5..25 -> call j = (bit - 320) / 192, word offset (bit - 320) % 192
      let q := (bit - 320) / 192
      let r := (bit - 320) % 192
      have hq : q < 7 := by omega
      have hcall := congrArg (fun x : BitVec 512 => x.getLsbD (256 + r)) (hj' ⟨q, hq⟩)
      have hextract : ∀ (y : Digest) (e : Entry),
          (leafCallJInput_512 y e (q + 1)).getLsbD (256 + r) = e.getLsbD bit := by
        intro y e
        unfold leafCallJInput_512 ofWords4 wordOfEntry
        simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
        have hnr : ¬ (256 + r < 256) := by omega
        have hsub : 256 + r - 256 = r := by omega
        simp only [hnr, ↓reduceIte, hsub]
        have hr_cases : r < 64 ∨ (64 ≤ r ∧ r < 128) ∨ (128 ≤ r ∧ r < 192) := by omega
        rcases hr_cases with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [h, ↓reduceIte, Nat.add_sub_cancel]
          have : 64 * (5 + 3 * q) + r = bit := by omega
          simp [this]
        · simp only [show ¬ r < 64 by omega, show r - 64 < 64 by omega, ↓reduceIte, Nat.add_sub_cancel]
          have : 64 * (5 + 3 * q + 1) + (r - 64) = bit := by omega
          simp [this]
        · simp only [show ¬ r < 64 by omega, show ¬ r - 64 < 64 by omega,
            show r - 64 - 64 < 64 by omega, ↓reduceIte, Nat.add_sub_cancel]
          have : 64 * (5 + 3 * q + 2) + (r - 64 - 64) = bit := by omega
          simp [this]
      rw [hextract, hextract] at hcall
      exact hcall
    · -- bits 1664..2047 (384 bits = 48 bytes) sit in leafTail56 of calls j = 0..6 (56 bits each, last 48 bits!)
      change bit < 2048 at hbit
      let q := (bit - 1664) / 56
      let r := (bit - 1664) % 56
      have hq : q < 7 := by omega
      have hr : r < 56 := Nat.mod_lt _ (by decide)
      have hbit_eq : 64 * 26 + 56 * q + r = bit := by omega
      have hcall := congrArg (fun x : BitVec 512 => x.getLsbD (448 + r)) (hj' ⟨q, hq⟩)
      have hextract : ∀ (y : Digest) (e : Entry),
          (leafCallJInput_512 y e (q + 1)).getLsbD (448 + r) = e.getLsbD bit := by
        intro y e
        unfold leafCallJInput_512 ofWords4 leafTail56
        simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.add_sub_cancel]
        have s1 : ¬ (448 + r < 256) := by lia
        have e1 : 448 + r - 256 = 192 + r := by lia
        have s2 : ¬ (192 + r < 64) := by lia
        have e2 : 192 + r - 64 = 128 + r := by lia
        have s3 : ¬ (128 + r < 64) := by lia
        have e3 : 128 + r - 64 = 64 + r := by lia
        have s4 : ¬ (64 + r < 64) := by lia
        have e4 : 64 + r - 64 = r := by lia
        simp only [s1, e1, s2, e2, s3, e3, s4, e4, hr, ↓reduceIte, hbit_eq, decide_true, Bool.true_and]
      rw [hextract, hextract] at hcall
      exact hcall

end CommitGolfCandidate
