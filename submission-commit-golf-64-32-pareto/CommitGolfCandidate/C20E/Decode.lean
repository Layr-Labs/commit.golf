import CommitGolfCandidate.C20E.Codec
namespace C20E
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (fastBits slowBits proofBase slowBase)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

theorem nw_bit (s : MachineState) (a n i : Nat) (al : a%8=0) (hi : i < 64*n) :
    (nw s a n).testBit i = bitAt s (8*a+i) := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    rw [nw_succ,Nat.add_comm,Nat.testBit_two_pow_mul_add _ (s.getMem (bv a)).isLt]
    split
    · unfold bitAt
      rw [show 8*((8*a+i)/64)=a by omega,show (8*a+i)%64=i by omega];rfl
    · rw [ih _ _ (by omega) (by omega), show 8*(a+8)+(i-64)=8*a+i by omega]

theorem window_bit (s : MachineState) (Q r i : Nat) (hr : r < 64) (hi : i < r) :
    (window2 (s.getMem (bv (8*(Q/64)))) (s.getMem (bv (8*(Q/64)+8))) (Q%64) r).testBit i =
      bitAt s (Q+i) := by
  have pair : nw s (8*(Q/64)) 2 = (s.getMem (bv (8*(Q/64)))).toNat +
      2^64 * (s.getMem (bv (8*(Q/64)+8))).toNat := by simp [nw]
  rw [window2,← pair,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,
    Nat.testBit_div_two_pow,nw_bit s _ _ _ (by omega) (by omega)]
  congr 1;omega

theorem field_extract {fs : Fields} (v : Digest) {w j : Nat} (lt : j < 64*(w/64)) :
    (fastBits ((w,v)::fs)).getD j false = (GradedParent.C8.encodeVal w v).getLsbD j := by
  have len : (wordPart w v).length = 64*(w/64) := by
    simp only [wordPart,fieldBits,List.length_take,List.length_map,List.length_range];omega
  rw [fastBits,List.flatMap_cons,List.getD_eq_getElem?_getD]
  dsimp only
  rw [List.getElem?_append_left (by omega),wordPart,List.getElem?_take_of_lt lt,
    fieldBits,List.getElem?_eq_getElem (by simp;omega)]
  simp

theorem Decoder.words {s : MachineState} {A Q w n : Nat} {v : Digest} {fs : Fields}
    (h : Decoder s A Q ((w,v)::fs)) (le : n ≤ w/64) :
    nw s A n = (GradedParent.C8.encodeVal w v).toNat % 2^(64*n) := by
  have len : (wordPart w v).length = 64*(w/64) := by
    simp only [wordPart,fieldBits,List.length_take,List.length_map,List.length_range];omega
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i < 64*n
  · rw [decide_eq_true hi,Bool.true_and,nw_bit s _ _ _ h.align hi,h.fast _
      (by simp only [fastBits,List.flatMap_cons,List.length_append,len]; omega)]
    exact field_extract v (by omega)
  · rw [Nat.testBit_lt_two_pow ((nw_lt s A n).trans_le (Nat.pow_le_pow_right (by decide) (by omega : 64*n ≤ i)))]
    simp [hi]

theorem Decoder.salt {s : MachineState} {A Q : Nat} {salt : BitVec 128} {fs : Fields}
    (h : Decoder s A Q ((128,salt.setWidth 256)::fs)) :
    (s.getMem (bv A)).toNat + 2^64 * (s.getMem (bv (A+8))).toNat = salt.toNat := by
  have e := h.words (n := 2) (by decide)
  simp only [GradedParent.C8.encodeVal, show ¬(192 ≤ 128 ∧ 128 < 256) by decide, ↓reduceIte] at e
  rw [BitVec.toNat_setWidth_of_le (by decide), Nat.mod_eq_of_lt salt.isLt] at e
  simpa [nw] using e

theorem Decoder.full {s : MachineState} {A Q : Nat} {v : Digest} {fs : Fields}
    (h : Decoder s A Q ((256,v)::fs)) : nw s A 4 = v.toNat := by
  have e := h.words (n := 4) (by decide)
  simp only [GradedParent.C8.encodeVal, show ¬(192 ≤ 256 ∧ 256 < 256) by decide, ↓reduceIte] at e
  exact e.trans (Nat.mod_eq_of_lt v.isLt)

theorem Decoder.window {s : MachineState} {A Q r : Nat} {v : Digest} {fs : Fields}
    (h : Decoder s A Q ((192+r,v)::fs)) (hr : r < 64) :
    window2 (s.getMem (bv (8*(Q/64)))) (s.getMem (bv (8*(Q/64)+8))) (Q%64) r =
      v.toNat / 2^128 % 2^r := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  by_cases hi : i < r
  · have e : slowBits ((192+r,v)::fs) =
        (List.range r).map (v.extractLsb' 128 64).getLsbD ++ slowBits fs := by
      simp only [slowBits,List.flatMap_cons,C20B.reference_remainder v r hr]
    rw [window_bit s Q r i hr hi,h.slow i (by rw [e,List.length_append,List.length_map,List.length_range];omega),
      e,List.getD_eq_getElem?_getD,List.getElem?_append_left (by simpa using hi),
      List.getElem?_eq_getElem (by simpa using hi),Option.getD_some,List.getElem_map,List.getElem_range,
      BitVec.getLsbD_extractLsb',decide_eq_true (by omega : i < 64),Bool.true_and,
      decide_eq_true hi,Bool.true_and,Nat.add_comm 128]
    rfl
  · rw [window2,Nat.testBit_mod_two_pow];simp [hi]

/-- Exact correspondence to the sibling supplied to C20C.setupP_run. -/
theorem Decoder.sibling {s : MachineState} {A Q r : Nat} {v : Digest} {fs : Fields}
    (h : Decoder s A Q ((192+r,v)::fs)) (hr : r < 64) (small : w2Bound v.toNat r) :
    sibP s A Q r = v.toNat := by
  have e := h.words (n := 3) (by omega)
  simp only [GradedParent.C8.encodeVal, show 192 ≤ 192 + r ∧ 192 + r < 256 by omega,
    and_self, ↓reduceIte] at e
  have sw : (GradedParent.C2.T.swapW23 v).toNat % 2^192 =
      v.toNat % 2^128 + 2^128 * (v.toNat / 2^192 % 2^64) := by
    rw [swapW23_toNat]
    have a0 : v.toNat % 2^128 < 2^128 := Nat.mod_lt _ (by positivity)
    have a3 : v.toNat / 2^192 % 2^64 < 2^64 := Nat.mod_lt _ (by positivity)
    have L : v.toNat % 2^128 + 2^128 * (v.toNat / 2^192 % 2^64) < 2^192 := by
      have : 2^128 * (v.toNat / 2^192 % 2^64) ≤ 2^128 * (2^64 - 1) := Nat.mul_le_mul_left _ (by omega)
      norm_num at *; omega
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt L]
  have e3 : (s.getMem (bv A)).toNat + 2^64 * (s.getMem (bv (A+8))).toNat +
      2^128 * (s.getMem (bv (A+16))).toNat =
      v.toNat % 2^128 + 2^128 * (v.toNat / 2^192 % 2^64) := by
    rw [← sw, ← show nw s A 3 = (GradedParent.C2.T.swapW23 v).toNat % 2^192 from e]
    simp only [nw, show A+8+8=A+16 by omega]; ring
  have a0 := (s.getMem (bv A)).isLt
  have a1 := (s.getMem (bv (A+8))).isLt
  have a3 := (s.getMem (bv (A+16))).isLt
  have L128 : (s.getMem (bv A)).toNat + 2^64 * (s.getMem (bv (A+8))).toNat < 2^128 := by
    have : 2^64 * (s.getMem (bv (A+8))).toNat ≤ 2^64 * (2^64 - 1) := Nat.mul_le_mul_left _ (by omega)
    norm_num at *; omega
  have lo : (s.getMem (bv A)).toNat + 2^64 * (s.getMem (bv (A+8))).toNat = v.toNat % 2^128 := by
    have m := congrArg (· % 2^128) e3
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt L128,
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))] at m
    exact m
  have hi : (s.getMem (bv (A+16))).toNat = v.toNat / 2^192 % 2^64 := by
    have d := congrArg (· / 2^128) e3
    rw [Nat.add_comm _ (2^128 * (s.getMem (bv (A+16))).toNat),
      Nat.add_comm (v.toNat % 2^128) (2^128 * (v.toNat / 2^192 % 2^64)),
      Nat.mul_add_div (by positivity), Nat.mul_add_div (by positivity),
      Nat.div_eq_of_lt L128, Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)),
      Nat.add_zero, Nat.add_zero] at d
    exact d
  have w2eq : v.toNat / 2^128 % 2^r = v.toNat / 2^128 % 2^64 := by
    rw [← Nat.mod_mod_of_dvd (v.toNat / 2^128) (Nat.pow_dvd_pow 2 (by omega : r ≤ 64)),
      Nat.mod_eq_of_lt small.2]
  rw [sibP, lo, hi, h.window hr, w2eq]
  have hv := v.isLt
  have h1 : v.toNat / 2^192 % 2^64 = v.toNat / 2^192 := Nat.mod_eq_of_lt (by omega)
  rw [h1]
  omega

theorem Decoder.padding {s : MachineState} {A Q : Nat} (h : Decoder s A Q []) :
    s.getMem (bv (8*(Q/64))) >>> (Q%64) = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ushiftRight]
  by_cases beyond : 64 ≤ Q%64+i
  · simp [BitVec.getLsbD_of_ge _ _ beyond]
  have bit := h.slow i (by simpa [slowBits] using hi)
  rw [bitAt,show (Q+i)/64=Q/64 by omega,show (Q+i)%64=Q%64+i by omega] at bit
  rw [bit]; simp [slowBits]

end C20E
