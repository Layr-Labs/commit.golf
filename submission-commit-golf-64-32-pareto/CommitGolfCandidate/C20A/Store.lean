import CommitGolfCandidate.C20A.Memory

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

def patchWord {w : Nat} (v : Word) (p : Nat) (u : BitVec w) : Word :=
  (v &&& ~~~((BitVec.ofNat 64 (2^w-1)) <<< p)) ||| (u.zeroExtend 64 <<< p)

theorem patch_bit {w j : Nat} (v : Word) (p : Nat) (u : BitVec w) (hj : j < 64) :
    (patchWord v p u).getLsbD j =
    if p ≤ j ∧ j < p+w then u.getLsbD (j-p) else v.getLsbD j := by
  simp only [patchWord,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ofNat,BitVec.zeroExtend,BitVec.getLsbD_setWidth,
    Nat.testBit_two_pow_sub_one,decide_eq_true hj,decide_eq_true (show j-p < 64 by omega),Bool.true_and]
  by_cases e : j < p
  · simp [e,show ¬(p ≤ j) by omega]
  by_cases d : j < p+w
  · simp [e,d,show j-p < w by omega,show p ≤ j by omega]
  · simp [e,d,show ¬(j-p < w) by omega, BitVec.getLsbD_of_ge u (j-p) (by omega)]

theorem store64 (s : MachineState) (a : Word) (u : Word) (al : a.toNat%8=0)
    (hi : a.toNat+8 ≤ 68719476736) :
    view (s.setMem a u) = put (view s) a.toNat u := by
  funext k
  by_cases ok : k < 549755813888
  · have iff' : BitVec.ofNat 64 (k/64*8) = a ↔ 8*a.toNat ≤ k ∧ k < 8*a.toNat+64 := by
      constructor
      · intro e
        have t := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat,two_pow_64] at t; omega
      · intro e;apply BitVec.eq_of_toNat_eq;rw [BitVec.toNat_ofNat,two_pow_64];omega
    rw [view_word _ _ ok,put,view_word _ _ ok]
    simp only [MachineState.getMem,MachineState.setMem,beq_iff_eq,iff']
    split
    · rw [show k%64=k-8*a.toNat by omega]
    · rfl
  · rw [put,ite_eq_right (by omega),view,view,ite_eq_right ok,ite_eq_right ok]

theorem storePatch {w : Nat} (s : MachineState) (a : Word) (u : BitVec w)
    (hi : a.toNat < 68719476736) (fits : a.toNat%8*8+w ≤ 64) :
    view (s.setMem (alignToDword a)
      (patchWord (s.getMem (alignToDword a)) (a.toNat%8*8) u)) =
      put (view s) a.toNat u := by
  have ha : (alignToDword a).toNat = a.toNat-a.toNat%8 := by rw [align_toNat]
  rw [store64 _ _ _ (by omega) (by omega),ha,load64 _ _ (by omega) (by omega),ha]
  funext k
  unfold put
  split
  · rw [patch_bit _ _ _ (by omega),bit_rd _ _ (by omega)]
    split
    · rw [ite_eq_left (by omega)];congr 1;omega
    · rw [ite_eq_right (by omega)];congr 1;omega
  · rw [ite_eq_right (by omega)]

theorem store16 (s : MachineState) (a : Word) (u : BitVec 16) (al : a.toNat%2=0)
    (hi : a.toNat+2 ≤ 68719476736) : view (s.setHalfword a u) = put (view s) a.toNat u := by
  unfold MachineState.setHalfword replaceHalfword
  simp only [byteOffset_mod,show a.toNat%8/2*16=a.toNat%8*8 by omega]
  exact storePatch s a u (by omega) (by omega)

theorem store32 (s : MachineState) (a : Word) (u : BitVec 32) (al : a.toNat%4=0)
    (hi : a.toNat+4 ≤ 68719476736) : view (s.setWord32 a u) = put (view s) a.toNat u := by
  unfold MachineState.setWord32 replaceWord32
  simp only [byteOffset_mod,show a.toNat%8/4*32=a.toNat%8*8 by omega]
  exact storePatch s a u (by omega) (by omega)

end C20A
