import CommitGolf.Parameters
import CommitGolf.Oracle
import Mathlib.Data.Finset.Card

/-! Pure cryptographic specification of the hybrid 2-call permutation-sponge leaf +
3-class hardened mixed-radix binary tree (`h = 0..16`) + 4-ary permutation cap (`h = 16..24`):

- Permutation `π : Equiv.Perm (BitVec 1600)` with 576-bit capacity in bits `0..575` (words 0..8)
  and 1024-bit rate in bits `576..1599` (words 9..24):
  - Overwrite-mode 2-call leaf sponge (`capInitTag 0x01`): absorbs `entry[0..1023]` then
    `entry[1024..2047]`, outputting `eHash = out256(S2)` (bits 0..255).
  - 4-ary cap (`capInitTag (0x10 + l)` for `l = 0..3`, i.e., `256 -> 64 -> 16 -> 4 -> 1`):
    absorbs 4 full 256-bit children, outputting full 256-bit `out256`.
- Compression `C : BitVec 512 → BitVec 256` with pairwise-disjoint 1-byte tags in byte 63:
  - `0x00`           : leaf salt/index binding call `leafCall0Input(eHash, salt, idx)`
  - `0x10..0x1F`     : internal combining calls `packPair31 L R (0x10 + (h - 1))` for `h = 1..16`
  - `0x20 + 8*h + s` : hardening continuation calls (`s = 0..7` at `h=0`, `s = 0..3` at `h=1..11`,
                       `s = 0..4` at `h=12..16`), all in `0x20..0xA4` and pairwise disjoint!
- Per-height mixed-radix reduction `M_h * 2^227`:
  - `h = 0` (`k = 9`)      : `M = 21` (`reduce21`, fiber `≤ 25565282`)
  - `h = 1..11` (`k = 5`)  : `M = 67` (`reduce17` / `reduce67`, fiber `≤ 8012999`)
  - `h = 12..16` (`k = 6`) : `M = 47` (`reduce47`, fiber `≤ 11422786`) -/

namespace CommitGolfCandidate
set_option maxRecDepth 8192
open CommitGolf

def DEPTH : Nat := LOG_LENGTH
def CAP_START : Nat := 16

abbrev Digest := BitVec 256
abbrev Salt := BitVec 117
abbrev Word64 := BitVec 64
abbrev PermState := BitVec PERMUTATION_WIDTH

/-- Byte 63 (bits 504..511) of a 512-bit compression input is the domain separation tag. -/
def tagByte (input : BitVec 512) : BitVec 8 :=
  input.extractLsb' 504 8

/-- Low 256 bits of a 512-bit compression input (chaining state for continuation calls). -/
def low256Input (input : BitVec 512) : Digest :=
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

/-- Extract 64-bit word `j` (`0 ≤ j < 25`) from a 1600-bit permutation state. -/
def wordOf1600 (s : PermState) (j : Nat) : Word64 :=
  s.extractLsb' (64 * j) 64

/-! ### Generic Mixed-Radix Reduction `M * 2^227` (`M ∈ {21, 67, 47}`) -/

def reduceModKey (M : Nat) (hM : 0 < M) (d : Digest) : BitVec 227 × Fin M :=
  (d.extractLsb' 0 227, ⟨(d.extractLsb' 227 29).toNat % M, Nat.mod_lt _ hM⟩)

def embedReduceMod (M : Nat) (k : BitVec 227 × Fin M) : Digest :=
  BitVec.ofNat 256 (k.1.toNat + k.2.val * 2 ^ 227)

def reduceMod (M : Nat) (hM : 0 < M) (d : Digest) : Digest :=
  embedReduceMod M (reduceModKey M hM d)

def reduceModWords (M : Nat) (d : Digest) : Digest :=
  let w0 := wordOf256 d 0
  let w1 := wordOf256 d 1
  let w2 := wordOf256 d 2
  let w3 := wordOf256 d 3
  let top := (w3 >>> 35) % (BitVec.ofNat 64 M)
  let low3 := (w3 <<< 29) >>> 29
  ofWords4 w0 w1 w2 (low3 ||| (top <<< 35))

theorem embedReduceMod_toNat {M : Nat} (hMlt : M ≤ 128) (k : BitVec 227 × Fin M) :
    (embedReduceMod M k).toNat = k.1.toNat + k.2.val * 2 ^ 227 := by
  unfold embedReduceMod
  rw [BitVec.toNat_ofNat]
  have h1 : k.1.toNat < 2 ^ 227 := k.1.isLt
  have h2 : k.2.val < M := k.2.isLt
  have hlt : k.1.toNat + k.2.val * 2 ^ 227 < 2 ^ 256 := by
    have : (k.2.val + 1) * 2 ^ 227 ≤ 128 * 2 ^ 227 :=
      Nat.mul_le_mul_right _ (by omega)
    have hpow : 128 * 2 ^ 227 < 2 ^ 256 := by decide
    linarith
  exact Nat.mod_eq_of_lt hlt

theorem embedReduceMod_inj {M : Nat} (hMlt : M ≤ 128) {a b : BitVec 227 × Fin M}
    (h : embedReduceMod M a = embedReduceMod M b) : a = b := by
  have hnat : a.1.toNat + a.2.val * 2 ^ 227 = b.1.toNat + b.2.val * 2 ^ 227 := by
    simpa [embedReduceMod_toNat hMlt] using congrArg BitVec.toNat h
  have ha : a.1.toNat < 2 ^ 227 := a.1.isLt
  have hb : b.1.toNat < 2 ^ 227 := b.1.isLt
  have hlow : a.1.toNat = b.1.toNat := by
    have hmod := congrArg (· % 2 ^ 227) hnat
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
    exact hmod
  have htop : a.2.val = b.2.val := by
    have hdiv := congrArg (· / 2 ^ 227) hnat
    rw [Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ 227),
      Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ 227),
      Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, Nat.zero_add, Nat.zero_add] at hdiv
    exact hdiv
  exact Prod.ext (BitVec.eq_of_toNat_eq hlow) (Fin.ext htop)

theorem reduceMod_eq_iff {M : Nat} (hM : 0 < M) (hMlt : M ≤ 128) (a b : Digest) :
    reduceMod M hM a = reduceMod M hM b ↔ reduceModKey M hM a = reduceModKey M hM b :=
  ⟨embedReduceMod_inj hMlt, congrArg (embedReduceMod M)⟩

theorem reduceMod_toNat_lt {M : Nat} (hM : 0 < M) (hMlt : M ≤ 128) (d : Digest) :
    (reduceMod M hM d).toNat < 2 ^ 234 := by
  unfold reduceMod
  rw [embedReduceMod_toNat hMlt]
  have h1 : (reduceModKey M hM d).1.toNat < 2 ^ 227 := (reduceModKey M hM d).1.isLt
  have h2 : (reduceModKey M hM d).2.val ≤ M - 1 := by
    have := (reduceModKey M hM d).2.isLt; omega
  have hpow : 128 * 2 ^ 227 = 2 ^ 234 := by decide
  have : (reduceModKey M hM d).1.toNat + (reduceModKey M hM d).2.val * 2 ^ 227 < M * 2 ^ 227 := by
    have : ((reduceModKey M hM d).2.val + 1) * 2 ^ 227 ≤ M * 2 ^ 227 :=
      Nat.mul_le_mul_right _ (by omega)
    linarith
  have hM2 : M * 2 ^ 227 ≤ 128 * 2 ^ 227 := Nat.mul_le_mul_right _ hMlt
  omega

theorem reduceMod_clean248 {M : Nat} (hM : 0 < M) (hMlt : M ≤ 128) (d : Digest) :
    (reduceMod M hM d).extractLsb' 248 8 = 0#8 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have hlt : (reduceMod M hM d).toNat < 2 ^ 248 :=
    lt_trans (reduceMod_toNat_lt hM hMlt d) (by decide)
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

theorem reduceModWords_eq {M : Nat} (hM : 0 < M) (hMlt : M ≤ 128) (d : Digest) :
    reduceModWords M d = reduceMod M hM d := by
  apply BitVec.eq_of_toNat_eq
  unfold reduceModWords reduceMod reduceModKey wordOf256
  rw [toNat_ofWords4, embedReduceMod_toNat hMlt]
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
  have hw3_hi : ((d.extractLsb' 192 64 >>> 35) % BitVec.ofNat 64 M).toNat = (d.toNat / 2 ^ 227) % M := by
    rw [BitVec.toNat_umod, BitVec.toNat_ushiftRight, hw3, hw3_eq]
    simp only [Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    rw [Nat.div_div_eq_div_mul, show 2 ^ 192 * 2 ^ 35 = 2 ^ 227 by decide,
      Nat.mod_eq_of_lt (by omega : M < 2 ^ 64)]
  have hw3_lo : (((d.extractLsb' 192 64) <<< 29) >>> 29).toNat = w3 % 2 ^ 35 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, hw3]
    simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    have hmul : w3 * 2 ^ 29 % 2 ^ 64 = (w3 % 2 ^ 35) * 2 ^ 29 := by
      rw [show (2 : Nat) ^ 64 = 2 ^ 35 * 2 ^ 29 by decide, Nat.mul_mod_mul_right]
    rw [hmul, Nat.mul_div_cancel _ (by positivity)]
  have hor_w3 :
      ((((d.extractLsb' 192 64) <<< 29) >>> 29) |||
        (((d.extractLsb' 192 64 >>> 35) % BitVec.ofNat 64 M) <<< 35)).toNat =
      w3 % 2 ^ 35 + ((d.toNat / 2 ^ 227) % M) * 2 ^ 35 := by
    rw [BitVec.toNat_or, hw3_lo, BitVec.toNat_shiftLeft, hw3_hi]
    have hmod_lt : (d.toNat / 2 ^ 227) % M < M := Nat.mod_lt _ hM
    have hsh_lt : ((d.toNat / 2 ^ 227) % M) * 2 ^ 35 < 2 ^ 64 := by
      have : 128 * 2 ^ 35 < 2 ^ 64 := by decide
      nlinarith
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt hsh_lt, Nat.or_comm,
      ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt w3 (by positivity)),
      Nat.shiftLeft_eq, Nat.add_comm]
  rw [hw0, hw1, hw2, hor_w3]
  have hlow227 : (d.extractLsb' 0 227).toNat = d.toNat % 2 ^ 227 := by
    simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
  have hhi29 : (d.extractLsb' 227 29).toNat = d.toNat / 2 ^ 227 := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    apply Nat.mod_eq_of_lt
    have : d.toNat < 2 ^ 29 * 2 ^ 227 := by simpa only [← pow_add] using hd
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  dsimp only
  rw [hlow227, hhi29]
  have hdecomp : w0 + w1 * 2 ^ 64 + w2 * 2 ^ 128 + (w3 % 2 ^ 35) * 2 ^ 192 = d.toNat % 2 ^ 227 := by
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
    have h3 : d.toNat % 2 ^ 227 = d.toNat % 2 ^ 192 + (w3 % 2 ^ 35) * 2 ^ 192 := by
      have := Nat.mod_mul_right_div_self d.toNat (2 ^ 192) (2 ^ 35)
      have hdiv := Nat.div_add_mod (d.toNat % 2 ^ 227) (2 ^ 192)
      have h192 : (d.toNat % 2 ^ 227) % 2 ^ 192 = d.toNat % 2 ^ 192 :=
        Nat.mod_mod_of_dvd _ (by decide : 2 ^ 192 ∣ 2 ^ 227)
      have h192d : (d.toNat % 2 ^ 227) / 2 ^ 192 = w3 % 2 ^ 35 := by
        rw [hw3_eq]
        simpa [show (2 : Nat) ^ 192 * 2 ^ 35 = 2 ^ 227 by decide] using this
      omega
    omega
  rw [← hdecomp]
  ring

theorem reduceModKey_fiber_card {M F : Nat} (hM : 0 < M) (hMF : 2 ^ 29 ≤ M * F)
    (k : BitVec 227 × Fin M) :
    (Finset.univ.filter (fun d : Digest => reduceModKey M hM d = k)).card ≤ F := by
  classical
  have hinj : Set.InjOn
      (fun d : Digest => (⟨(d.extractLsb' 227 29).toNat / M, by
        have hlt : (d.extractLsb' 227 29).toNat < 2 ^ 29 := (d.extractLsb' 227 29).isLt
        exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le hlt hMF)⟩ : Fin F))
      (Finset.univ.filter (fun d : Digest => reduceModKey M hM d = k) : Set Digest) := by
    intro a ha b hb heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have hlow : a.extractLsb' 0 227 = b.extractLsb' 0 227 := by
      have := congrArg Prod.fst (ha.trans hb.symm)
      simpa [reduceModKey] using this
    have hmod : (a.extractLsb' 227 29).toNat % M = (b.extractLsb' 227 29).toNat % M := by
      have := congrArg (fun p => p.2.val) (ha.trans hb.symm)
      simpa [reduceModKey] using this
    have hdiv : (a.extractLsb' 227 29).toNat / M = (b.extractLsb' 227 29).toNat / M := by
      simpa using congrArg Fin.val heq
    have hhi : a.extractLsb' 227 29 = b.extractLsb' 227 29 := by
      apply BitVec.eq_of_toNat_eq
      have ha1 := Nat.div_add_mod (a.extractLsb' 227 29).toNat M
      have hb1 := Nat.div_add_mod (b.extractLsb' 227 29).toNat M
      rw [← ha1, ← hb1, hdiv, hmod]
    have ha_eq : a = a.extractLsb' 227 29 ++ a.extractLsb' 0 227 :=
      (BitVec.extractLsb'_append_extractLsb' (w := 29) (len := 227)).symm
    have hb_eq : b = b.extractLsb' 227 29 ++ b.extractLsb' 0 227 :=
      (BitVec.extractLsb'_append_extractLsb' (w := 29) (len := 227)).symm
    rw [ha_eq, hb_eq, hhi, hlow]
  have hcard := Finset.card_le_card_of_injOn
    (fun d : Digest => (⟨(d.extractLsb' 227 29).toNat / M, by
      have hlt : (d.extractLsb' 227 29).toNat < 2 ^ 29 := (d.extractLsb' 227 29).isLt
      exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le hlt hMF)⟩ : Fin F))
    (fun _ _ => Finset.mem_univ _) hinj
  simpa using hcard

/-! ### Specializations: `reduce21` (`h = 0`), `reduce17` (`h = 1..11`, `M = 67`), `reduce47` (`h = 12..16`) -/

def reduce21Key (d : Digest) : BitVec 227 × Fin 21 := reduceModKey 21 (by decide) d
def embedReduce21 (k : BitVec 227 × Fin 21) : Digest := embedReduceMod 21 k
def reduce21 (d : Digest) : Digest := reduceMod 21 (by decide) d
def reduce21Words (d : Digest) : Digest := reduceModWords 21 d

def reduce17Key (d : Digest) : BitVec 227 × Fin 67 := reduceModKey 67 (by decide) d
def embedReduce17 (k : BitVec 227 × Fin 67) : Digest := embedReduceMod 67 k
def reduce17 (d : Digest) : Digest := reduceMod 67 (by decide) d
def reduce17Words (d : Digest) : Digest := reduceModWords 67 d

def reduce47Key (d : Digest) : BitVec 227 × Fin 47 := reduceModKey 47 (by decide) d
def embedReduce47 (k : BitVec 227 × Fin 47) : Digest := embedReduceMod 47 k
def reduce47 (d : Digest) : Digest := reduceMod 47 (by decide) d
def reduce47Words (d : Digest) : Digest := reduceModWords 47 d

theorem embedReduce21_toNat (k : BitVec 227 × Fin 21) :
    (embedReduce21 k).toNat = k.1.toNat + k.2.val * 2 ^ 227 := embedReduceMod_toNat (by decide) k
theorem embedReduce17_toNat (k : BitVec 227 × Fin 67) :
    (embedReduce17 k).toNat = k.1.toNat + k.2.val * 2 ^ 227 := embedReduceMod_toNat (by decide) k
theorem embedReduce47_toNat (k : BitVec 227 × Fin 47) :
    (embedReduce47 k).toNat = k.1.toNat + k.2.val * 2 ^ 227 := embedReduceMod_toNat (by decide) k

theorem reduce21_eq_iff (a b : Digest) : reduce21 a = reduce21 b ↔ reduce21Key a = reduce21Key b :=
  reduceMod_eq_iff (by decide) (by decide) a b
theorem reduce17_eq_iff (a b : Digest) : reduce17 a = reduce17 b ↔ reduce17Key a = reduce17Key b :=
  reduceMod_eq_iff (by decide) (by decide) a b
theorem reduce47_eq_iff (a b : Digest) : reduce47 a = reduce47 b ↔ reduce47Key a = reduce47Key b :=
  reduceMod_eq_iff (by decide) (by decide) a b

theorem reduce21_toNat_lt (d : Digest) : (reduce21 d).toNat < 2 ^ 234 := reduceMod_toNat_lt (by decide) (by decide) d
theorem reduce17_toNat_lt (d : Digest) : (reduce17 d).toNat < 2 ^ 234 := reduceMod_toNat_lt (by decide) (by decide) d
theorem reduce47_toNat_lt (d : Digest) : (reduce47 d).toNat < 2 ^ 234 := reduceMod_toNat_lt (by decide) (by decide) d

theorem reduce21_clean248 (d : Digest) : (reduce21 d).extractLsb' 248 8 = 0#8 := reduceMod_clean248 (by decide) (by decide) d
theorem reduce17_clean248 (d : Digest) : (reduce17 d).extractLsb' 248 8 = 0#8 := reduceMod_clean248 (by decide) (by decide) d
theorem reduce47_clean248 (d : Digest) : (reduce47 d).extractLsb' 248 8 = 0#8 := reduceMod_clean248 (by decide) (by decide) d

theorem reduce21Words_eq (d : Digest) : reduce21Words d = reduce21 d := reduceModWords_eq (by decide) (by decide) d
theorem reduce17Words_eq (d : Digest) : reduce17Words d = reduce17 d := reduceModWords_eq (by decide) (by decide) d
theorem reduce47Words_eq (d : Digest) : reduce47Words d = reduce47 d := reduceModWords_eq (by decide) (by decide) d

theorem reduce21Key_fiber_card (k : BitVec 227 × Fin 21) :
    (Finset.univ.filter (fun d : Digest => reduce21Key d = k)).card ≤ 25565282 :=
  reduceModKey_fiber_card (by decide) (by decide) k

theorem reduce17Key_fiber_card (k : BitVec 227 × Fin 67) :
    (Finset.univ.filter (fun d : Digest => reduce17Key d = k)).card ≤ 8012999 :=
  reduceModKey_fiber_card (by decide) (by decide) k

theorem reduce47Key_fiber_card (k : BitVec 227 × Fin 47) :
    (Finset.univ.filter (fun d : Digest => reduce47Key d = k)).card ≤ 11422786 :=
  reduceModKey_fiber_card (by decide) (by decide) k

/-! ### 1600-Bit Overwrite-Mode Permutation Sponge & 4-Ary Cap -/

/-- Low 576 bits (words 0..8, bytes 0..71) are the permutation sponge capacity. -/
def cap576 (s : PermState) : BitVec 576 :=
  s.extractLsb' 0 576

/-- High 1024 bits (words 9..24, bytes 72..199) are the permutation sponge rate. -/
def rate1024 (s : PermState) : BitVec 1024 :=
  s.extractLsb' 576 1024

/-- Low 256 bits (words 0..3, bytes 0..31) are the squeezed 256-bit digest. -/
def out256 (s : PermState) : Digest :=
  s.extractLsb' 0 256

/-- Domain-separated initial 576-bit capacity: `0#512` (words 0..7) ++ `t#64` (word 8). -/
def capInitTag (t : Nat) : BitVec 576 :=
  BitVec.ofNat 64 t ++ 0#512

/-- Leaf sponge call 1 input: `entry[0..1023]` in high 1024 bits, `capInitTag 1` in low 576 bits. -/
def leafPermIn0 (entry : Entry) : PermState :=
  entry.extractLsb' 0 1024 ++ capInitTag 1

/-- Leaf sponge call 2 input (overwrite mode): `entry[1024..2047]` in high 1024 bits,
`cap576 s1` preserved in low 576 bits. -/
def leafPermIn1 (s1 : PermState) (entry : Entry) : PermState :=
  entry.extractLsb' 1024 1024 ++ cap576 s1

/-- 2-call overwrite-mode permutation sponge hash of a 256-byte leaf entry (salt-free!). -/
def leafEHash (perm : Perm) (entry : Entry) : Digest :=
  out256 (perm (leafPermIn1 (perm (leafPermIn0 entry)) entry))

/-- Concatenate four 256-bit digests into a 1024-bit rate block (`c0` in low 256 bits). -/
def ofDigests4 (c0 c1 c2 c3 : Digest) : BitVec 1024 :=
  ((c3 ++ c2) ++ c1) ++ c0

/-- 4-ary cap permutation input at level `l ∈ {0, 1, 2, 3}` (tags `0x10..0x13`). -/
def cap4Input (l : Nat) (c0 c1 c2 c3 : Digest) : PermState :=
  ofDigests4 c0 c1 c2 c3 ++ capInitTag (0x10 + l)

/-- 4-ary cap digest: full 256-bit output `out256 (perm (cap4Input l c0 c1 c2 c3))`. -/
def cap4Digest (perm : Perm) (l : Nat) (c0 c1 c2 c3 : Digest) : Digest :=
  out256 (perm (cap4Input l c0 c1 c2 c3))

theorem cap576_append (r : BitVec 1024) (c : BitVec 576) :
    cap576 (r ++ c) = c := by
  unfold cap576; exact BitVec.extractLsb'_append_eq_right

theorem rate1024_append (r : BitVec 1024) (c : BitVec 576) :
    rate1024 (r ++ c) = r := by
  unfold rate1024; exact BitVec.extractLsb'_append_eq_left

theorem cap576_leafPermIn0 (entry : Entry) :
    cap576 (leafPermIn0 entry) = capInitTag 1 := cap576_append _ _

theorem rate1024_leafPermIn0 (entry : Entry) :
    rate1024 (leafPermIn0 entry) = entry.extractLsb' 0 1024 := rate1024_append _ _

theorem cap576_leafPermIn1 (s1 : PermState) (entry : Entry) :
    cap576 (leafPermIn1 s1 entry) = cap576 s1 := cap576_append _ _

theorem rate1024_leafPermIn1 (s1 : PermState) (entry : Entry) :
    rate1024 (leafPermIn1 s1 entry) = entry.extractLsb' 1024 1024 := rate1024_append _ _

theorem cap576_cap4Input (l : Nat) (c0 c1 c2 c3 : Digest) :
    cap576 (cap4Input l c0 c1 c2 c3) = capInitTag (0x10 + l) := cap576_append _ _

theorem cap4Input_inj {l : Nat} {a0 a1 a2 a3 b0 b1 b2 b3 : Digest}
    (h : cap4Input l a0 a1 a2 a3 = cap4Input l b0 b1 b2 b3) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
  have hr : ofDigests4 a0 a1 a2 a3 = ofDigests4 b0 b1 b2 b3 := by
    have := congrArg rate1024 h
    simpa only [cap4Input, rate1024_append] using this
  have hbit : ∀ k < 1024, (ofDigests4 a0 a1 a2 a3).getLsbD k = (ofDigests4 b0 b1 b2 b3).getLsbD k :=
    fun k _ => congrArg (fun x : BitVec 1024 => x.getLsbD k) hr
  have hex : ∀ (c0 c1 c2 c3 : Digest) (k : Nat), k < 1024 →
      (ofDigests4 c0 c1 c2 c3).getLsbD k =
        if k < 256 then c0.getLsbD k
        else if k < 512 then c1.getLsbD (k - 256)
        else if k < 768 then c2.getLsbD (k - 512)
        else c3.getLsbD (k - 768) := by
    intro c0 c1 c2 c3 k hk
    unfold ofDigests4
    simp only [BitVec.getLsbD_append]
    by_cases h1 : k < 256
    · simp [h1]
    · by_cases h2 : k < 512
      · simp [h1, h2, show k - 256 < 256 by omega]
      · by_cases h3 : k < 768
        · simp [h1, h2, h3, show ¬ (k - 256 < 256) by omega,
            show k - 256 - 256 = k - 512 by omega, show k - 512 < 256 by omega]
        · simp [h1, h2, h3, show ¬ (k - 256 < 256) by omega,
            show ¬ (k - 256 - 256 < 256) by omega, show k - 256 - 256 - 256 = k - 768 by omega]
  refine ⟨BitVec.eq_of_getLsbD_eq fun i hi => ?_, BitVec.eq_of_getLsbD_eq fun i hi => ?_,
          BitVec.eq_of_getLsbD_eq fun i hi => ?_, BitVec.eq_of_getLsbD_eq fun i hi => ?_⟩
  · have := hbit i (by omega); rw [hex _ _ _ _ i (by omega), hex _ _ _ _ i (by omega)] at this
    simpa [hi] using this
  · have := hbit (256 + i) (by omega)
    rw [hex _ _ _ _ (256 + i) (by omega), hex _ _ _ _ (256 + i) (by omega)] at this
    simpa [show ¬ (256 + i < 256) by omega, show 256 + i < 512 by omega] using this
  · have := hbit (512 + i) (by omega)
    rw [hex _ _ _ _ (512 + i) (by omega), hex _ _ _ _ (512 + i) (by omega)] at this
    simpa [show ¬ (512 + i < 256) by omega, show ¬ (512 + i < 512) by omega, show 512 + i < 768 by omega] using this
  · have := hbit (768 + i) (by omega)
    rw [hex _ _ _ _ (768 + i) (by omega), hex _ _ _ _ (768 + i) (by omega)] at this
    simpa [show ¬ (768 + i < 256) by omega, show ¬ (768 + i < 512) by omega, show ¬ (768 + i < 768) by omega] using this

theorem entry_eq_of_halves {e1 e2 : Entry}
    (h0 : e1.extractLsb' 0 1024 = e2.extractLsb' 0 1024)
    (h1 : e1.extractLsb' 1024 1024 = e2.extractLsb' 1024 1024) : e1 = e2 := by
  have ea : e1 = e1.extractLsb' 1024 1024 ++ e1.extractLsb' 0 1024 :=
    (BitVec.extractLsb'_append_extractLsb' (w := 1024) (len := 1024)).symm
  have eb : e2 = e2.extractLsb' 1024 1024 ++ e2.extractLsb' 0 1024 :=
    (BitVec.extractLsb'_append_extractLsb' (w := 1024) (len := 1024)).symm
  rw [ea, eb, h0, h1]

/-! ### Internal Node Packing (`packPair31`) and Hardening Continuation (`hardenInput`) -/

def packPair31 (L R : Digest) (tag : BitVec 8) : BitVec 512 :=
  tag ++ R.extractLsb' 0 248 ++ L

theorem tagByte_packPair31 (L R : Digest) (tag : BitVec 8) :
    tagByte (packPair31 L R tag) = tag := by
  unfold tagByte packPair31
  exact (BitVec.extractLsb'_append_eq_of_le (by decide : 256 ≤ 504)).trans
    BitVec.extractLsb'_append_eq_left

theorem packPair31_inj {L₁ R₁ L₂ R₂ : Digest} {t₁ t₂ : BitVec 8}
    (_hL₁ : L₁.extractLsb' 248 8 = 0#8) (hR₁ : R₁.extractLsb' 248 8 = 0#8)
    (_hL₂ : L₂.extractLsb' 248 8 = 0#8) (hR₂ : R₂.extractLsb' 248 8 = 0#8)
    (heq : packPair31 L₁ R₁ t₁ = packPair31 L₂ R₂ t₂) :
    L₁ = L₂ ∧ R₁ = R₂ ∧ t₁ = t₂ := by
  have ht : t₁ = t₂ := by
    have := congrArg tagByte heq
    simpa [tagByte_packPair31] using this
  have hL : L₁ = L₂ := by
    have h' := congrArg (fun x : BitVec 512 => x.extractLsb' 0 256) heq
    simp only [packPair31] at h'
    rwa [BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_right] at h'
  have hR : R₁.extractLsb' 0 248 = R₂.extractLsb' 0 248 := by
    have hx : ∀ (L R : Digest) (t : BitVec 8),
        (packPair31 L R t).extractLsb' 256 248 = R.extractLsb' 0 248 := fun L R t => by
      unfold packPair31
      exact (BitVec.extractLsb'_append_eq_of_le (by decide : 256 ≤ 256)).trans
        BitVec.extractLsb'_append_eq_right
    have := congrArg (fun x : BitVec 512 => x.extractLsb' 256 248) heq
    simpa [hx] using this
  have hR_eq : R₁ = R₂ := by
    have e1 : R₁ = R₁.extractLsb' 248 8 ++ R₁.extractLsb' 0 248 :=
      (BitVec.extractLsb'_append_extractLsb' (w := 8) (len := 248)).symm
    have e2 : R₂ = R₂.extractLsb' 248 8 ++ R₂.extractLsb' 0 248 :=
      (BitVec.extractLsb'_append_extractLsb' (w := 8) (len := 248)).symm
    rw [e1, e2, hR₁, hR₂, hR]
  exact ⟨hL, hR_eq, ht⟩

def hardenInput (y : Digest) (tag : BitVec 8) : BitVec 512 :=
  tag ++ (0#248) ++ y

theorem tagByte_hardenInput (y : Digest) (tag : BitVec 8) :
    tagByte (hardenInput y tag) = tag := by
  unfold tagByte hardenInput
  exact (BitVec.extractLsb'_append_eq_of_le (by decide : 256 ≤ 504)).trans
    BitVec.extractLsb'_append_eq_left

theorem low256Input_hardenInput (y : Digest) (tag : BitVec 8) :
    low256Input (hardenInput y tag) = y := by
  unfold low256Input hardenInput
  exact BitVec.extractLsb'_append_eq_right

theorem hardenInput_inj {y₁ y₂ : Digest} {t₁ t₂ : BitVec 8}
    (h : hardenInput y₁ t₁ = hardenInput y₂ t₂) : y₁ = y₂ ∧ t₁ = t₂ :=
  ⟨by simpa [low256Input_hardenInput] using congrArg low256Input h,
   by simpa [tagByte_hardenInput] using congrArg tagByte h⟩

/-- Apply `n` hardening continuation calls with tags `tagBase .. tagBase + n - 1`. -/
def hardenNRaw (compress : Compression) : Nat → Digest → Nat → Digest
  | 0, y, _ => y
  | n + 1, y, tagBase =>
      hardenNRaw compress n (compress (hardenInput y (BitVec.ofNat 8 tagBase))) (tagBase + 1)

def harden4Raw (compress : Compression) (y0 : Digest) (tagBase : Nat) : Digest :=
  let y1 := compress (hardenInput y0 (BitVec.ofNat 8 tagBase))
  let y2 := compress (hardenInput y1 (BitVec.ofNat 8 (tagBase + 1)))
  let y3 := compress (hardenInput y2 (BitVec.ofNat 8 (tagBase + 2)))
  compress (hardenInput y3 (BitVec.ofNat 8 (tagBase + 3)))

def harden5Raw (compress : Compression) (y0 : Digest) (tagBase : Nat) : Digest :=
  let y4 := harden4Raw compress y0 tagBase
  compress (hardenInput y4 (BitVec.ofNat 8 (tagBase + 4)))

def harden8Raw (compress : Compression) (y0 : Digest) (tagBase : Nat) : Digest :=
  let y4 := harden4Raw compress y0 tagBase
  harden4Raw compress y4 (tagBase + 4)

def harden4 (compress : Compression) (y0 : Digest) (tagBase : Nat) : Digest :=
  reduce17 (harden4Raw compress y0 tagBase)

def harden5 (compress : Compression) (y0 : Digest) (tagBase : Nat) : Digest :=
  reduce47 (harden5Raw compress y0 tagBase)

def harden8 (compress : Compression) (y0 : Digest) (tagBase : Nat) : Digest :=
  reduce21 (harden8Raw compress y0 tagBase)

theorem hardenNRaw_4 (c : Compression) (y0 : Digest) (tb : Nat) :
    hardenNRaw c 4 y0 tb = harden4Raw c y0 tb := rfl

theorem hardenNRaw_5 (c : Compression) (y0 : Digest) (tb : Nat) :
    hardenNRaw c 5 y0 tb = harden5Raw c y0 tb := rfl

theorem hardenNRaw_8 (c : Compression) (y0 : Digest) (tb : Nat) :
    hardenNRaw c 8 y0 tb = harden8Raw c y0 tb := rfl

/-! ### Leaf Compression Chain (`0x00` + `0x20..0x27` + `reduce21`) -/

/-- Leaf call 0 input (tag `0x00`, 8 aligned 64-bit words):
words 0..3 = `eHash` (`leafEHash perm entry`), word 4 = `salt[0..63]`,
word 5 = `0#11 ++ salt[64..116]`, word 6 = `idx`, word 7 = `0#64` (tag `0x00` in byte 63). -/
def leafCall0Input (eHash : Digest) (salt : Salt) (idx : Index) : BitVec 512 :=
  let sLo : Word64 := salt.extractLsb' 0 64
  let sHi : Word64 := (0#11) ++ salt.extractLsb' 64 53
  let idxW : Word64 := BitVec.ofNat 64 idx.val
  ofWords4 sLo sHi idxW 0#64 ++ eHash

theorem tagByte_leafCall0Input (eHash : Digest) (salt : Salt) (idx : Index) :
    tagByte (leafCall0Input eHash salt idx) = 0#8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold tagByte leafCall0Input ofWords4
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  have s1 : ¬ (504 + i < 256) := by omega
  have s2 : ¬ (504 + i - 256 < 64) := by omega
  have s3 : ¬ (504 + i - 256 - 64 < 64) := by omega
  have s4 : ¬ (504 + i - 256 - 64 - 64 < 64) := by omega
  simp only [s1, s2, s3, s4, ↓reduceIte, BitVec.getLsbD_zero]

theorem low256Input_leafCall0Input (eHash : Digest) (salt : Salt) (idx : Index) :
    low256Input (leafCall0Input eHash salt idx) = eHash := by
  unfold low256Input leafCall0Input
  exact BitVec.extractLsb'_append_eq_right

theorem leafCall0Input_salt (eHash : Digest) (salt : Salt) (idx : Index) :
    (leafCall0Input eHash salt idx).extractLsb' 256 117 = salt := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold leafCall0Input ofWords4
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  have s1 : ¬ (256 + i < 256) := by omega
  have e1 : 256 + i - 256 = i := by omega
  simp only [s1, e1, ↓reduceIte]
  by_cases h64 : i < 64
  · simp [h64]
  · have s3 : i - 64 < 64 := by omega
    have s4 : i - 64 < 53 := by omega
    have heq : 64 + (i - 64) = i := by omega
    simp [h64, s3, s4, heq]

theorem leafCall0Input_index (eHash : Digest) (salt : Salt) (idx : Index) :
    ((leafCall0Input eHash salt idx).extractLsb' 384 24).toNat = idx.val := by
  have hlt : idx.val < 2 ^ 24 := idx.isLt
  have hbv : (leafCall0Input eHash salt idx).extractLsb' 384 24 = BitVec.ofNat 24 idx.val := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    unfold leafCall0Input ofWords4
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    have s1 : ¬ (384 + i < 256) := by omega
    have s2 : ¬ (384 + i - 256 < 64) := by omega
    have s3 : ¬ (384 + i - 256 - 64 < 64) := by omega
    have e4 : 384 + i - 256 - 64 - 64 = i := by omega
    simp only [s1, s2, s3, e4, ↓reduceIte, BitVec.getLsbD_ofNat]
    simp [show i < 64 by omega, hi]
  rw [hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

theorem leafCall0Input_inj {e1 e2 : Digest} {s1 s2 : Salt} {i1 i2 : Index}
    (h : leafCall0Input e1 s1 i1 = leafCall0Input e2 s2 i2) :
    e1 = e2 ∧ s1 = s2 ∧ i1 = i2 := by
  have he : e1 = e2 := by
    simpa [low256Input_leafCall0Input] using congrArg low256Input h
  have hs : s1 = s2 := by
    simpa [leafCall0Input_salt] using congrArg (fun x : BitVec 512 => x.extractLsb' 256 117) h
  have hi : i1 = i2 := Fin.ext (by
    rw [← leafCall0Input_index e1 s1 i1, ← leafCall0Input_index e2 s2 i2, h])
  exact ⟨he, hs, hi⟩

/-- Full canonical leaf digest (`2` perm calls + `1` salt-binding comp call `0x00` +
`8` hardening calls `0x20..0x27` + `reduce21`). -/
def leafDigest (compress : Compression) (perm : Perm) (salt : Salt) (idx : Index) (entry : Entry) : Digest :=
  harden8 compress (compress (leafCall0Input (leafEHash perm entry) salt idx)) 0x20

/-- Canonical internal binary-node digest for `parentH ∈ 1..16`.
- `1 ≤ parentH ≤ 11`: 1 combining call (`0x10 + parentH - 1`) + 4 harden calls (`0x20 + 8*parentH .. +3`) + `reduce17` (`M=67`).
- `12 ≤ parentH ≤ 16`: 1 combining call (`0x10 + parentH - 1`) + 5 harden calls (`0x20 + 8*parentH .. +4`) + `reduce47` (`M=47`). -/
def parentDigest (compress : Compression) (parentH : Nat) (L R : Digest) : Digest :=
  let y0 := compress (packPair31 L R (BitVec.ofNat 8 (0x10 + (parentH - 1))))
  if parentH < 12 then
    harden4 compress y0 (0x20 + 8 * parentH)
  else
    harden5 compress y0 (0x20 + 8 * parentH)

theorem leafDigest_clean248 (compress : Compression) (perm : Perm) (salt : Salt) (idx : Index) (entry : Entry) :
    (leafDigest compress perm salt idx entry).extractLsb' 248 8 = 0#8 :=
  reduce21_clean248 _

theorem parentDigest_clean248 (compress : Compression) (parentH : Nat) (L R : Digest) :
    (parentDigest compress parentH L R).extractLsb' 248 8 = 0#8 := by
  unfold parentDigest
  split_ifs
  · exact reduce17_clean248 _
  · exact reduce47_clean248 _

theorem wordOfEntry_getLsbD (e : Entry) (k r : Nat) (hr : r < 64) :
    (wordOfEntry e k).getLsbD r = e.getLsbD (64 * k + r) := by
  unfold wordOfEntry
  simp [hr]

end CommitGolfCandidate
