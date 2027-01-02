import CommitGolfCandidate.C20B.Order93

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


theorem positive_entry (o : Oracle) (td : TD) (p : Positions) (pos : 0 < p.card)
    (lim : p.card ≤ 16777216) :
    Reaches o (init td p) (fun t => At 15 t ∧ MarkInv p.card 0 t ∧ LowMarks t [] ∧
      high (init td p) t) := by
  let s := init td p
  have pc : At 0 s := rfl
  have x16 : s.getReg .x16 = w p.card := rfl
  have x0 : s.getReg .x0 = 0#64 := rfl
  have nz : w p.card ≠ 0#64 := by
    intro e
    have h := congrArg BitVec.toNat e
    simp only [w,BitVec.toNat_ofNat,two_pow_64] at h; omega
  let u := s.setPC (s.pc+signExtend13 32)
  have fst : FixedCut o s 1 1 0 (· = u) :=
    fixedOrd (i := .BNE .x16 .x0 32) pc rfl (by simp)
      (t := u) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,x16,x0,
        bne_iff_ne,↓reduceIte,u]; rw [ite_eq_left nz])
  have hp : At 8 u := pc_branch pc (signExtend13 32) rfl rfl
  refine fst.reaches.bind ?_
  rintro _ rfl
  have v : linearOK u boot := by simp only [boot,linearOK,ordinaryStep,memoryArgumentsValid,
    memAccess,execInstrBr,instructionCycles,↓reduceIte,pcPut]; simp
  refine (fixedStraight hp boot_code v).reaches.bind ?_
  rintro _ ⟨pb,rfl⟩
  obtain ⟨_,keep,hmem,hflag⟩ := root_once (s := seq u boot) rfl
  apply (fixedStraight pb rootE_code (rootE_ok rfl)).reaches.imp
  rintro _ ⟨pr,rfl⟩
  have low : LowMarks (seq (seq u boot) rootE) [] := entry_low td p (fun _ _ => rfl) hflag
  refine ⟨pr,⟨⟨(keep .x9).trans rfl,(keep .x15).trans rfl,(keep .x16).trans rfl,
    (keep .x18).trans rfl,(load_init td p).move lim hmem⟩,(keep .x3).trans rfl,
    (keep .x1).trans rfl,(keep .x2).trans ?_,⟨[],low,fun h => absurd h (lt_irrefl 0)⟩⟩,low,hmem⟩
  change (w p.card <<< (3 : Nat)) + w 17179869184 = _
  exact end_ptr p.card lim

theorem group_bounds (i : Index) : 512 ≤ c4Group i ∧ c4Group i < 1024 := by
  have len : LENGTH = 16777216 := rfl
  have lt := i.isLt
  unfold c4Group;omega

theorem group_read (o : Oracle) {k j : Nat} {s : MachineState} {gs : List Nat} {i : Index}
    (pc : At 15 s) (h : MarkInv k j s) (marks : LowMarks s gs) (lt : j < k)
    (lim : k ≤ 16777216) (idx : wordAt s (17179869184+8*j) = bv i.val) :
    Reaches o s (fun v => At 17 v ∧ MarkInv k j v ∧ LowMarks v gs ∧ regs v .x4 + 512 = c4Group i ∧
      high s v) := by
  have ok : accessValid (s.getReg .x1 + signExtend12 0) 8 = true := by
    rw [h.ptr,show signExtend12 0 = 0#64 by decide,BitVec.add_zero]
    simp [accessValid,rangeValid,w,MEMORY_BYTES,BitVec.toNat_ofNat]; omega
  have v : linearOK s loadF := by
    simp only [loadF,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,ok,↓reduceIte,pcPut]; simp
  apply (fixedStraight pc loadF_code v).reaches.imp
  rintro _ ⟨pv,rfl⟩
  refine ⟨pv,⟨⟨h.trap,h.out,h.size,h.start,h.loaded⟩,h.tag,h.ptr,h.left,?_⟩,
    marks,?_,fun _ _ => rfl⟩
  · obtain ⟨g,m,ne⟩ := h.flags; exact ⟨g,m,ne⟩
  have addr : s.getMem (s.getReg .x1 + signExtend12 0) = bv i.val := by
    rw [h.ptr,show signExtend12 0 = 0#64 by decide,BitVec.add_zero];exact idx
  have len : LENGTH = 16777216 := rfl
  have lt' := i.isLt
  simp only [regs,seq,loadF,List.foldl_cons,List.foldl_nil,execInstrBr,MachineState.getReg_setPC,
    MachineState.getReg_setReg_eq (by decide : Reg.x4 ≠ .x0),addr,BitVec.toNat_ushiftRight,
    show (15 : BitVec 6).toNat = 15 by decide,
    Nat.shiftRight_eq_div_pow,bv,BitVec.toNat_ofNat,two_pow_64,c4Group]
  omega

theorem group_walk (o : Oracle) {k j : Nat} {s : MachineState} {gs : List Nat} {i : Index}
    (pc : At 17 s) (h : MarkInv k j s) (marks : LowMarks s gs) (lim : k ≤ 16777216)
    (reg : regs s .x4 + 512 = c4Group i) :
    Reaches o s (fun v => At 20 v ∧ MarkInv k j v ∧ LowMarks v (c4Group i::gs) ∧ high s v) := by
  obtain ⟨lo,hi⟩ := group_bounds i
  have v := walkF_effect 1 s (c4Group i) 512 hi lo (by omega) (by decide) le_rfl (by omega) h.tag
  have run := fixedStraight (o := o) pc walkF_code v.1
  rw [(walkF_len 1 512).1] at run
  apply run.reaches.imp
  rintro _ ⟨pt,rfl⟩
  exact ⟨pt,moved_inv h lo hi lim v.2,insert_low lo hi marks v.2,v.2.2.1⟩

end C20B
