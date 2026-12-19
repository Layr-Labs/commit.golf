import CommitGolfCandidate.C20B.Queue

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


theorem earlier_half (x : Word) (v : BitVec 16) (i j : Nat) (lt : i < j) (hi : j < 4) :
    extractHalfword (replaceHalfword x j v) i = extractHalfword x i := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have a : i*16+k < j*16 := by omega
  have b : i*16+k < 64 := by omega
  simp [extractHalfword,replaceHalfword,BitVec.truncate,BitVec.zeroExtend,
    BitVec.getLsbD_ushiftRight,hk,a,b]

theorem same_half (x : Word) (v : BitVec 16) (j : Nat) (hi : j < 4) :
    extractHalfword (replaceHalfword x j v) j = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have a : ¬ j*16+k < j*16 := by omega
  have b : j*16+k < 64 := by omega
  have mask : (0xFFFF#64).getLsbD k = true := by
    change (BitVec.ofNat 64 (2^16-1)).getLsbD k = _
    rw [BitVec.getLsbD_ofNat,Nat.testBit_two_pow_sub_one]
    simp [hk, show k<64 by omega]
  simp [extractHalfword,replaceHalfword,BitVec.truncate,BitVec.zeroExtend,
    hk,a,b,mask,show k<64 by omega]

theorem half_before (s : MachineState) {x y : Nat} (lt : x+2 ≤ y) (hi : y < 2^64)
    (v : BitVec 16) :
    (s.setHalfword (bv y) v).getHalfword (bv x) = s.getHalfword (bv x) := by
  unfold MachineState.getHalfword MachineState.setHalfword
  by_cases h : alignToDword (bv x) = alignToDword (bv y)
  · rw [h,MachineState.getMem_setMem_eq]
    have e := congrArg BitVec.toNat h
    rw [align_toNat,align_toNat,bv,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt (by omega : x < 2^64)] at e
    apply earlier_half
    all_goals simp only [byteOffset_mod,bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi,
      Nat.mod_eq_of_lt (by omega : x < 2^64)];omega
  · rw [MachineState.getMem_setMem_ne h]

theorem half_at (s : MachineState) (y : Nat) (v : BitVec 16) :
    (s.setHalfword (bv y) v).getHalfword (bv y) = v := by
  unfold MachineState.getHalfword MachineState.setHalfword
  rw [MachineState.getMem_setMem_eq]
  exact same_half _ _ _ (by rw [byteOffset_mod];omega)

/-- An unselected node still executes its store. The next slot may
replace it without changing earlier entries, even in the same word. -/
theorem queue_store {s : MachineState} {a : Nat} {ns : List Nat} {n : Nat}
    (q : Queue s a ns) (hi : a+2*ns.length < 2^64) (lt : n < 1024) (take : Bool) :
    Queue (s.setHalfword (bv (a+2*ns.length)) (BitVec.ofNat 16 n)) a
      (ns ++ (if take then [n] else [])) := by
  induction ns generalizing a with
  | nil =>
    cases take
    · trivial
    · simp only [List.length_nil,Nat.mul_zero,Nat.add_zero,↓reduceIte,List.nil_append,
        Queue,half_at,BitVec.toNat_ofNat,and_true];omega
  | cons x xs ih =>
    rw [Queue] at q
    simp only [List.cons_append,Queue]
    refine ⟨?_,?_⟩
    · rw [half_before _ (by simp) hi]; exact q.1
    · rw [show a+2*(x::xs).length=a+2+2*xs.length by simp;omega]
      exact ih q.2 (by simp at hi;omega)
end C20B
