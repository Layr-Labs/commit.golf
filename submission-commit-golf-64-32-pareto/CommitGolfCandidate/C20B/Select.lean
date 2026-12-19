import CommitGolfCandidate.C20B.Recovery

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


theorem side_bit {i : Index} {z : Word} (h : z = bv i.val) :
    z &&& signExtend12 1 = bv (i.val%2) := by
  have bound : i.val < 16777216 := i.isLt
  subst z
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : i.val < 2^64), Nat.mod_eq_of_lt (by omega : i.val%2 < 2^64)]
  exact Nat.and_two_pow_sub_one_eq_mod i.val 1

theorem select_pair {s : MachineState} {d : TD} {idx : Nat} {i : Index}
    (o : Oracle) (pc : At 4329 s) (stored : Stored d s)
    (tag : s.getReg .x5 = 0) (pairs : s.getReg .x28 = 9126805504)
    (source : s.getReg .x18 = bv idx) (valid : Readable idx)
    (load : wordAt s idx = bv i.val) :
    FixedCut o s 14 17 0 (fun v => At 4343 v ∧ Selected v d i ∧
      v.getReg .x19 = bv i.val ∧ v.mem = s.mem ∧
      v.getReg .x27 = bv (8589934592+pairAt i-32*(i.val%2)) ∧
      ∀ r : Reg, r ∉ [Reg.x1, .x2, .x6, .x7, .x19, .x26, .x27] → v.getReg r = s.getReg r) := by
  have limit : i.val < 16777216 := i.isLt
  have rd := offset8 (i := 0) (x := 0) source rfl (by have := valid.1; omega) valid.2 (by decide)
  have ok : linearOK s findPair := by
    simp only [findPair,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet,rd];simp
  let t := seq s findPair
  have loaded : s.getMem (s.getReg .x18 + signExtend12 0) = bv i.val := by
    rw [source, show signExtend12 0 = 0#64 by decide, BitVec.add_zero]
    exact load
  have x : t.getReg .x19 = bv i.val := loaded
  have side : t.getReg .x1 = bv (i.val%2) := side_bit x
  have base : t.getReg .x26 = bv (8589934592+pairAt i) := by
    change s.getReg .x28 + ((t.getReg .x19 >>> (1 : Nat)) * bv 416) = _
    have num : (t.getReg .x19).toNat = i.val := by
      rw [x, bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [show s.getReg .x28 = bv 9126805504 from pairs,
      shifted_small 1 (by omega), num, bv, BitVec.ofNat_mul_ofNat, BitVec.ofNat_add_ofNat]
    unfold pairAt
    congr 1
    omega
  have ext : t.getReg .x2 = bv (8589934592+pairAt i+8*(i.val%2)) := by
    change t.getReg .x26 + (t.getReg .x1 <<< (3:Nat)) = _
    rw [base,side,sh3,bvSmall (by omega)]
    exact BitVec.ofNat_add_ofNat _ _
  have ptr : t.getReg .x26 + (t.getReg .x1 <<< (5:Nat)) =
      bv (8589934592+pairAt i+32*(i.val%2)) := by
    rw [base,side,shift5,bvSmall (by omega)]
    exact BitVec.ofNat_add_ofNat _ _
  have al : pairAt i%8 = 0 := by unfold pairAt; omega
  have bound : pairAt i + 416 ≤ 4026531840 := by unfold pairAt; omega
  have re := offset8 (i := 400) (x := 400) ext rfl (by omega) (by omega) (by decide)
  have rw' := offset8 (i := 168) (x := 168) ptr rfl (by omega) (by omega) (by decide)
  have ok' : linearOK t readWords := by
    simp (disch := decide) only [readWords,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,re,↓reduceIte]
    simp; exact rw'
  let v := seq t readWords
  have dst : v.getReg .x2 + signExtend12 168 = bv (8589934592+digestAt i) := by
    change t.getReg .x26 + (t.getReg .x1 <<< (5:Nat)) + bv 168 = _
    rw [ptr,bv,BitVec.ofNat_add_ofNat]
    unfold digestAt
    congr 1
    omega
  have extra : t.getReg .x2 + signExtend12 400 = bv (8589934592+extraAt i) := by
    rw [ext, show signExtend12 400 = bv 400 by rfl, bv, BitVec.ofNat_add_ofNat]
    unfold extraAt
    congr 1
    omega
  have old : v.getReg .x7 = wordAt v (8589934592+digestAt i) := by
    change t.getMem (v.getReg .x2 + signExtend12 168) = _
    rw [dst]; rfl
  have flip : v.getReg .x6 = v.getReg .x7 ^^^ (sparse d).lowWord i := by
    change v.getReg .x7 ^^^ t.getMem (t.getReg .x2 + signExtend12 400) = _
    rw [extra]
    exact congrArg (v.getReg .x7 ^^^ ·) (stored.feed i)
  have bud : v.getReg .x27 = bv (8589934592+pairAt i-32*(i.val%2)) := by
    change t.getReg .x26 - (t.getReg .x1 <<< (5:Nat)) = _
    rw [base,side,shift5,bvSmall (by omega)]
    exact BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)
  refine (fixedStraight (o := o) pc findPair_code ok).bind (m := 6) (d := 6) (r := 0) ?_
  rintro _ ⟨pt,rfl⟩
  apply (fixedStraight pt readWords_code ok').imp
  rintro _ ⟨pv,rfl⟩
  refine ⟨pv, ⟨stored,tag,side,base,dst,old,flip⟩, x, rfl, bud, ?_⟩
  intro r hr
  cases r <;> first | rfl | simp at hr

end C20B
