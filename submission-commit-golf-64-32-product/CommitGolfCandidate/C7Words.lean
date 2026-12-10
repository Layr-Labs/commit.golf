import CommitGolfCandidate.C7Block
import CommitGolfCandidate.C7Tag.GPaths

/-! # C7: machine words and the specification's 256- and 512-bit encodings

Every lemma is proved through `toNat`: a 256-bit value is the sum of its four little-endian words,
and each machine sub-word operation (`replaceHalfword`, `replaceWord32`, masks) has an exact
natural-number description. -/

namespace CommitGolfCandidate.C7
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open CommitGolfCandidate.ShortTree CommitGolfCandidate.C2.T CommitGolfCandidate.C2.T.Rows

set_option autoImplicit false

theorem two64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num

/-! ### Words and 256-bit values -/

theorem append_toNat {m n : Nat} (x : BitVec m) (y : BitVec n) : (x ++ y).toNat = 2 ^ n * x.toNat + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq, Nat.mul_comm]

theorem pdw_toNat (w : Words 4) :
    (packDigestWords w).toNat = (w 0).toNat + 2 ^ 64 * (w 1).toNat + 2 ^ 128 * (w 2).toNat + 2 ^ 192 * (w 3).toNat := by
  show (((w 3 ++ w 2) ++ w 1) ++ w 0).toNat = _
  simp only [append_toNat]
  ring

theorem dw_toNat (d : BitVec 256) (i : Fin 4) : (digestWords d i).toNat = d.toNat / 2 ^ (64 * i.val) % 2 ^ 64 := by
  unfold digestWords
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem state_eq_of_words {x : BitVec 256} {w : Words 4} (h : ∀ i, w i = digestWords x i) : packDigestWords w = x := by
  rw [show w = digestWords x from funext h, pack_digest_words_digest]

/-- A packed value whose top word is below `2^r` is below `2^(192+r)`. -/
theorem pdw_lt (w : Words 4) {r : Nat} (hr : (w 3).toNat < 2 ^ r) : (packDigestWords w).toNat < 2 ^ (192 + r) := by
  rw [pdw_toNat, pow_add]
  have h0 := (w 0).isLt
  have h1 := (w 1).isLt
  have h2 := (w 2).isLt
  have : (w 0).toNat + 2 ^ 64 * (w 1).toNat + 2 ^ 128 * (w 2).toNat < 2 ^ 192 := by
    have e1 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by norm_num
    have e2 : (2 : Nat) ^ 192 = 2 ^ 64 * 2 ^ 128 := by norm_num
    nlinarith
  have hr' : (w 3).toNat + 1 ≤ 2 ^ r := hr
  nlinarith

/-! ### Machine sub-word operations -/

theorem rw32_toNat (w : Word) (v : BitVec 32) : (replaceWord32 w 1 v).toNat = w.toNat % 2 ^ 32 + 2 ^ 32 * v.toNat := by
  unfold replaceWord32
  have hM : (~~~(0xFFFFFFFF#64 <<< (1 * 32)) : Word) = BitVec.ofNat 64 (2 ^ 32 - 1) := by decide
  have hv := v.isLt
  simp only [hM, BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (show 2 ^ 32 - 1 < 2 ^ 64 by norm_num), Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (show v.toNat < 2 ^ 64 by omega), Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show v.toNat * 2 ^ (1 * 32) < 2 ^ 64 by norm_num; omega), Nat.lor_comm,
    show v.toNat * 2 ^ (1 * 32) = v.toNat <<< 32 by rw [Nat.shiftLeft_eq],
    ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by norm_num)), Nat.shiftLeft_eq]
  ring

theorem ew32_toNat (w : Word) : (extractWord32 w 1).toNat = w.toNat / 2 ^ 32 % 2 ^ 32 := by
  unfold extractWord32
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem rhw3_toNat (w : Word) (t : BitVec 16) : (replaceHalfword w 3 t).toNat = w.toNat % 2 ^ 48 + 2 ^ 48 * t.toNat := by
  unfold replaceHalfword
  have hM : (~~~(0xFFFF#64 <<< (3 * 16)) : Word) = BitVec.ofNat 64 (2 ^ 48 - 1) := by decide
  have ht := t.isLt
  simp only [hM, BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (show 2 ^ 48 - 1 < 2 ^ 64 by norm_num), Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (show t.toNat < 2 ^ 64 by omega), Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show t.toNat * 2 ^ (3 * 16) < 2 ^ 64 by norm_num; omega), Nat.lor_comm,
    show t.toNat * 2 ^ (3 * 16) = t.toNat <<< 48 by rw [Nat.shiftLeft_eq],
    ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by norm_num)), Nat.shiftLeft_eq]
  ring

/-- `lwu t4,28(x); and(i) t4,t4,M; sw t4,28(x)` on the top word of a value. -/
def maskTop (M w : Word) : Word := replaceWord32 w 1 ((((extractWord32 w 1).zeroExtend 64) &&& M).truncate 32)

theorem maskTop_toNat (M w : Word) {m : Nat} (hm : m ≤ 32) (hM : M.toNat = 2 ^ m - 1) :
    (maskTop M w).toNat = w.toNat % 2 ^ (32 + m) := by
  unfold maskTop
  rw [rw32_toNat]
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and, hM, ew32_toNat]
  have e : (w.toNat / 2 ^ 32 % 2 ^ 32 % 2 ^ 64) &&& (2 ^ m - 1) = w.toNat / 2 ^ 32 % 2 ^ 32 % 2 ^ 64 % 2 ^ m :=
    Nat.and_two_pow_sub_one_eq_mod _ _
  rw [e]
  have hm3 : (2 : Nat) ^ m ∣ 2 ^ 64 := pow_dvd_pow 2 (by omega)
  have hm2 : (2 : Nat) ^ m ∣ 2 ^ 32 := pow_dvd_pow 2 hm
  rw [Nat.mod_mod_of_dvd _ hm3, Nat.mod_mod_of_dvd _ hm2,
    Nat.mod_eq_of_lt (a := w.toNat / 2 ^ 32 % 2 ^ m) (lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
      (Nat.pow_le_pow_right (by norm_num) hm)), pow_add, Nat.mod_mul]

/-! ### Stored parents -/

theorem state_toNat_eq {x y : BitVec 256} (h : x.toNat = y.toNat) : x = y := BitVec.eq_of_toNat_eq h

/-- The stored top word after a mask of the low `m` bits of the upper half-word. -/
theorem store_mask (y : BitVec 256) (M : Word) {m : Nat} (hm : m ≤ 32) (hM : M.toNat = 2 ^ m - 1) :
    packDigestWords (fun i => if i.val = 3 then maskTop M (digestWords y 3) else digestWords y i) =
      BitVec.ofNat 256 (y.toNat % 2 ^ (224 + m)) := by
  apply state_toNat_eq
  rw [pdw_toNat]
  simp only [show ((0 : Fin 4).val = 3) = False by decide, show ((1 : Fin 4).val = 3) = False by decide,
    show ((2 : Fin 4).val = 3) = False by decide, show ((3 : Fin 4).val = 3) = True by decide, ite_false, ite_true]
  rw [maskTop_toNat M _ hm hM, dw_toNat, dw_toNat, dw_toNat, dw_toNat, BitVec.toNat_ofNat]
  have hy := y.isLt
  have hm' : (2 : Nat) ^ (224 + m) ≤ 2 ^ 256 := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) hm')]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
  rw [show 224 + m = 192 + (32 + m) by omega, pow_add (2 : Nat) 192 (32 + m)]
  rw [Nat.mod_mul, Nat.mul_comm (2 ^ 192)]
  have h192 : y.toNat % 2 ^ 192 = y.toNat % 2 ^ 64 + 2 ^ 64 * (y.toNat / 2 ^ 64 % 2 ^ 64) +
      2 ^ 128 * (y.toNat / 2 ^ 128 % 2 ^ 64) := by
    have := Nat.mod_add_div y.toNat (2 ^ 64)
    have := Nat.mod_add_div (y.toNat / 2 ^ 64) (2 ^ 64)
    have := Nat.mod_add_div (y.toNat / 2 ^ 128) (2 ^ 64)
    have e1 : y.toNat / 2 ^ 64 / 2 ^ 64 = y.toNat / 2 ^ 128 := by rw [Nat.div_div_eq_div_mul]; norm_num
    have e2 : y.toNat / 2 ^ 128 / 2 ^ 64 = y.toNat / 2 ^ 192 := by rw [Nat.div_div_eq_div_mul]; norm_num
    have e3 : y.toNat % 2 ^ 192 = y.toNat - 2 ^ 192 * (y.toNat / 2 ^ 192) := by
      have := Nat.mod_add_div y.toNat (2 ^ 192); omega
    norm_num at *
    omega
  have hmod : y.toNat / 2 ^ 192 % 2 ^ 64 % 2 ^ (32 + m) = y.toNat / 2 ^ 192 % 2 ^ (32 + m) :=
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))
  simp only [Nat.mul_zero, pow_zero, Nat.div_one, Nat.mul_one] at *
  rw [hmod, h192]
  norm_num
  ring

theorem store_narrow (y : BitVec 256) :
    packDigestWords (fun i => if i.val = 3 then maskTop (BitVec.ofNat 64 16383) (digestWords y 3) else digestWords y i) =
      narrowStore y := by
  rw [store_mask y _ (m := 14) (by norm_num) (by decide)]
  apply state_toNat_eq
  unfold narrowStore CommitGolfCandidate.low238
  rw [append_toNat, BitVec.toNat_ofNat, BitVec.extractLsb'_toNat]
  have hy := y.isLt
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (by norm_num : (2 : Nat) ^ 238 ≤ 2 ^ 256))]
  simp

theorem store_hard (y : BitVec 256) (h : H) (M : Word) (hM : M.toNat = 2 ^ (b h - 224) - 1) :
    packDigestWords (fun i => if i.val = 3 then maskTop M (digestWords y 3) else digestWords y i) =
      hardStore h y := by
  have hb := b_le h
  have hb2 : 224 ≤ b h := by unfold b; split_ifs <;> norm_num
  rw [store_mask y M (m := b h - 224) (by omega) hM]
  unfold hardStore low
  rw [show 224 + (b h - 224) = b h by omega]

theorem store_padLow (y : BitVec 256) :
    packDigestWords (fun i => if i.val = 3 then replaceHalfword (digestWords y 3) 3 0 else digestWords y i) =
      padLow y := by
  have e : (fun i : Fin 4 => if i.val = 3 then replaceHalfword (digestWords y 3) 3 0 else digestWords y i) =
      (fun i => if i.val = 3 then maskTop (BitVec.ofNat 64 65535) (digestWords y 3) else digestWords y i) := by
    funext i
    split
    · apply BitVec.eq_of_toNat_eq
      rw [rhw3_toNat, maskTop_toNat _ _ (m := 16) (by norm_num) (by decide)]
      simp
    · rfl
  rw [e, store_mask y _ (m := 16) (by norm_num) (by decide)]
  apply state_toNat_eq
  unfold padLow low240
  rw [append_toNat, BitVec.toNat_ofNat, BitVec.extractLsb'_toNat]
  have hy := y.isLt
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (by norm_num : (2 : Nat) ^ 240 ≤ 2 ^ 256))]
  simp

end CommitGolfCandidate.C7
