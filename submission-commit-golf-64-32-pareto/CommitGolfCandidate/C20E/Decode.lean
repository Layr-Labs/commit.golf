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
    (fastBits ((w,v)::fs)).getD j false = v.getLsbD j := by
  have len : (wordPart w v).length = 64*(w/64) := by
    simp only [wordPart,fieldBits,List.length_take,List.length_map,List.length_range];omega
  rw [fastBits,List.flatMap_cons,List.getD_eq_getElem?_getD]
  dsimp only
  rw [List.getElem?_append_left (by omega),wordPart,List.getElem?_take_of_lt lt,
    fieldBits,List.getElem?_eq_getElem (by simp;omega)]
  simp

theorem Decoder.words {s : MachineState} {A Q w n : Nat} {v : Digest} {fs : Fields}
    (h : Decoder s A Q ((w,v)::fs)) (le : n ≤ w/64) :
    nw s A n = v.toNat % 2^(64*n) := by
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

theorem Decoder.salt {s : MachineState} {A Q : Nat} {salt : BitVec 120} {fs : Fields}
    (h : Decoder s A Q ((120,salt.setWidth 256)::fs)) :
    (s.getMem (bv A)).toNat +
      2^64 * window2 (s.getMem (bv (8*(Q/64)))) (s.getMem (bv (8*(Q/64)+8))) (Q%64) 56 = salt.toNat := by
  have e := h.words (n := 1) (by decide)
  rw [BitVec.toNat_setWidth_of_le (by decide)] at e
  have w0 : (s.getMem (bv A)).toNat = salt.toNat % 2^64 := by simpa [nw] using e
  have w1 : window2 (s.getMem (bv (8*(Q/64)))) (s.getMem (bv (8*(Q/64)+8))) (Q%64) 56 = salt.toNat / 2^64 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_div_two_pow]
    by_cases hi : i < 56
    · have es : slowBits ((120, salt.setWidth 256)::fs) =
          restPart 120 (salt.setWidth 256) ++ slowBits fs := by simp [slowBits]
      have rlen : (restPart 120 (salt.setWidth 256)).length = 56 := by
        simp [restPart, fieldBits]
      rw [window_bit s Q 56 i (by decide) hi,
        h.slow i (by rw [es, List.length_append, rlen]; omega),
        es, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega),
        List.getElem?_eq_getElem (by omega), Option.getD_some]
      simp only [restPart, fieldBits, List.getElem_drop, List.getElem_map, List.getElem_range]
      rw [BitVec.getLsbD_setWidth, decide_eq_true (by omega : 64 + i < 256), Bool.true_and,
        show 64 * (120 / 64) + i = i + 64 by omega]
      rfl
    · rw [window2, Nat.testBit_mod_two_pow, decide_eq_false hi, Bool.false_and]
      symm
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le salt.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [w0, w1, Nat.mod_add_div]

theorem Decoder.full {s : MachineState} {A Q : Nat} {v : Digest} {fs : Fields}
    (h : Decoder s A Q ((256,v)::fs)) : nw s A 4 = v.toNat :=
  (h.words (by decide)).trans (Nat.mod_eq_of_lt v.isLt)

theorem Decoder.window {s : MachineState} {A Q r : Nat} {v : Digest} {fs : Fields}
    (h : Decoder s A Q ((192+r,v)::fs)) (hr : r < 64) :
    window2 (s.getMem (bv (8*(Q/64)))) (s.getMem (bv (8*(Q/64)+8))) (Q%64) r =
      v.toNat / 2^192 % 2^r := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  by_cases hi : i < r
  · have e : slowBits ((192+r,v)::fs) =
        (List.range r).map (v.extractLsb' 192 64).getLsbD ++ slowBits fs := by
      simp only [slowBits,List.flatMap_cons,C20B.reference_remainder v r hr]
    rw [window_bit s Q r i hr hi,h.slow i (by rw [e,List.length_append,List.length_map,List.length_range];omega),
      e,List.getD_eq_getElem?_getD,List.getElem?_append_left (by simpa using hi),
      List.getElem?_eq_getElem (by simpa using hi),Option.getD_some,List.getElem_map,List.getElem_range,
      BitVec.getLsbD_extractLsb',decide_eq_true (by omega : i < 64),Bool.true_and,
      decide_eq_true hi,Bool.true_and,Nat.add_comm 192]
    rfl
  · rw [window2,Nat.testBit_mod_two_pow];simp [hi]

/-- Exact correspondence to the sibling supplied to C20C.setupP_run. -/
theorem Decoder.sibling {s : MachineState} {A Q r : Nat} {v : Digest} {fs : Fields}
    (h : Decoder s A Q ((192+r,v)::fs)) (hr : r < 64) (small : v.toNat < 2^(192+r)) :
    sibP s A Q r = v.toNat := by
  have e := h.words (n := 3) (by omega)
  have upper : v.toNat / 2^192 < 2^r :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [← Nat.pow_add,Nat.add_comm r];exact small)
  have sum : (s.getMem (bv A)).toNat + 2^64*(s.getMem (bv (A+8))).toNat +
      2^128*(s.getMem (bv (A+16))).toNat = v.toNat % 2^192 := by
    rw [← show nw s A 3 = v.toNat % 2^192 from e]
    simp only [nw,show A+8+8=A+16 by omega]; ring
  rw [sibP,sum,h.window hr,Nat.mod_eq_of_lt upper,Nat.mod_add_div]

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
