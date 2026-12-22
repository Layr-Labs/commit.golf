import CommitGolfCandidate.C20B.Record

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


theorem positive_entry (o : Oracle) (td : TD) (p : Positions) (pos : 0 < p.card)
    (lim : p.card ≤ 16777216) :
    Reaches o (init td p) (fun t => At 11 t ∧ MarkInv p.card 0 t ∧ Marks t [] ∧
      high (init td p) t) := by
  let s := init td p
  have pc : At 0 s := rfl
  have x16 : s.getReg .x16 = w p.card := rfl
  have x0 : s.getReg .x0 = 0#64 := rfl
  have nz : w p.card ≠ 0#64 := by
    intro e
    have h := congrArg BitVec.toNat e
    simp only [w,BitVec.toNat_ofNat,two_pow_64] at h; omega
  let u := s.setPC (s.pc+signExtend13 20)
  have fst : FixedCut o s 1 1 0 (· = u) :=
    fixedOrd (i := .BNE .x16 .x0 20) pc rfl (by simp)
      (t := u) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,x16,x0,
        bne_iff_ne,↓reduceIte,u]; rw [ite_eq_left nz])
  have hp : At 5 u := pc_branch pc (signExtend13 20) rfl rfl
  refine fst.reaches.bind ?_
  rintro _ rfl
  have v : linearOK u boot := by simp only [boot,linearOK,ordinaryStep,memoryArgumentsValid,
    memAccess,execInstrBr,instructionCycles,↓reduceIte,pcPut]; simp
  apply (fixedStraight hp boot_code v).reaches.imp
  rintro _ ⟨pt,rfl⟩
  have empty : Marks (seq u boot) [] := by
    intro d n _ b
    change flag (init td p) n = _
    rw [clear_init _ _ _ (lvl_lt b)]
    rfl
  refine ⟨pt,⟨⟨rfl,rfl,rfl,rfl,load_init td p⟩,rfl,rfl,?_,⟨[],empty⟩⟩,empty,fun _ _ => rfl⟩
  change (w p.card <<< (3 : Nat)) + w 17179869184 = _
  exact end_ptr p.card lim

theorem group_bounds (i : Index) : 512 ≤ c4Group i ∧ c4Group i < 1024 := by
  have len : LENGTH = 16777216 := rfl
  have lt := i.isLt
  unfold c4Group;omega

theorem group_read (o : Oracle) {k j : Nat} {s : MachineState} {gs : List Nat} {i : Index}
    (pc : At 11 s) (h : MarkInv k j s) (marks : Marks s gs) (lt : j < k)
    (lim : k ≤ 16777216) (idx : wordAt s (17179869184+8*j) = bv i.val) :
    Reaches o s (fun v => At 14 v ∧ MarkInv k j v ∧ Marks v gs ∧ regs v .x4 = c4Group i ∧
      high s v) := by
  have ok : accessValid (s.getReg .x1 + signExtend12 0) 8 = true := by
    rw [h.ptr,show signExtend12 0 = 0#64 by decide,BitVec.add_zero]
    simp [accessValid,rangeValid,w,MEMORY_BYTES,BitVec.toNat_ofNat]; omega
  have v : linearOK s load := by
    simp only [load,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,ok,↓reduceIte,pcPut]; simp
  apply (fixedStraight pc load_code v).reaches.imp
  rintro _ ⟨pv,rfl⟩
  refine ⟨pv,⟨⟨h.trap,h.out,h.size,h.start,h.loaded⟩,h.tag,h.ptr,h.left,⟨gs,marks⟩⟩,
    marks,?_,fun _ _ => rfl⟩
  have addr : s.getMem (s.getReg .x1 + signExtend12 0) = bv i.val := by
    rw [h.ptr,show signExtend12 0 = 0#64 by decide,BitVec.add_zero];exact idx
  have len : LENGTH = 16777216 := rfl
  have lt' := i.isLt
  simp only [regs,seq,load,List.foldl_cons,List.foldl_nil,execInstrBr,MachineState.getReg_setPC,
    MachineState.getReg_setReg_eq (by decide : Reg.x4 ≠ .x0),addr,BitVec.toNat_add,BitVec.toNat_ushiftRight,
    show (15 : BitVec 6).toNat = 15 by decide,show (signExtend12 512).toNat = 512 by decide,
    Nat.shiftRight_eq_div_pow,bv,BitVec.toNat_ofNat,two_pow_64,c4Group]
  omega

theorem group_walk (o : Oracle) {k j : Nat} {s : MachineState} {gs : List Nat} {i : Index}
    (pc : At 14 s) (h : MarkInv k j s) (marks : Marks s gs) (lim : k ≤ 16777216)
    (reg : regs s .x4 = c4Group i) :
    Reaches o s (fun v => At 33 v ∧ MarkInv k j v ∧ Marks v (c4Group i::gs) ∧ high s v) := by
  obtain ⟨lo,hi⟩ := group_bounds i
  have v := walk_effect 9 s _ hi reg h.tag
  have run := fixedStraight (o := o) pc walk_code v.1
  rw [(walk_len 9).1] at run
  apply run.reaches.imp
  rintro _ ⟨pt,rfl⟩
  exact ⟨pt,moved h lo hi lim v.2,insert_group lo hi marks v.2,v.2.2.1⟩

end C20B
