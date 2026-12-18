import CommitGolfCandidate.C19B.OpenBudget

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! The frontier loop reads even arbitrary halfwords safely from the range
[8192, 8448). The two field branches occupy different instruction ranges. -/

theorem same {s v : MachineState} {i r a b u len : Nat} (h : Edge i r a b u len s)
    (new : Cursor a b u v) (t : v.getReg .x9 = s.getReg .x9)
    (x : v.getReg .x20 = s.getReg .x20) (y : v.getReg .x21 = s.getReg .x21)
    (z : v.getReg .x25 = s.getReg .x25) : Edge i r a b u len v :=
  ⟨new,t.trans h.td,x.trans h.start,y.trans h.last,z.trans h.report⟩

theorem jump0 {s : MachineState} {p q : Nat} {off : BitVec 21}
    (pc : At p s) (op : atWord p = some (.JAL .x0 off))
    (dest : tgt p (signExtend21 off).toNat = some q) :
    Seg s 1 0 (fun v => At q v ∧ v = s.setPC (s.pc + signExtend21 off)) := by
  apply ord pc op (by simp) (t := execInstrBr s (.JAL .x0 off)) rfl rfl (by exact Nat.le_refl 1)
  exact ⟨pc_branch pc (signExtend21 off) rfl dest,rfl⟩

theorem advance {s : MachineState} {i r a b u len : Nat}
    (pc : At 4912 s) (h : Edge i (r+1) a b u len s) :
    Seg s 2 0 (fun v => At 4863 v ∧ Edge (i+2) r a b u len v) := by
  let n := execInstrBr s (.ADDI .x20 .x20 2)
  have add : Seg s 1 0 (fun v => v = n) :=
    ord (i := .ADDI .x20 .x20 2) pc rfl (by simp) (t := n) rfl rfl (by decide) rfl
  have pn : At 4913 n := pc_next pc (by decide)
  have ptr : s.getReg .x20 + signExtend12 2 = bv (i+2) := by
    rw [h.start]; exact BitVec.ofNat_add_ofNat i 2
  have e : Edge (i+2) r a b u len n :=
    ⟨⟨h.cursor.fast,h.cursor.slow,h.cursor.used⟩,h.td,ptr,
      by rw [show i+2+2*r=i+2*(r+1) by omega];exact h.last,h.report⟩
  refine add.bind (a := 1) (b := 0) ?_
  rintro _ rfl
  apply (jump0 (q := 4863) (off := 2096952) pn rfl rfl).imp
  rintro _ ⟨p,rfl⟩; exact ⟨p,e.pc _⟩

def frLoad : List Instr := [
  .LHU .x26 .x20 0, .SLLI .x27 .x26 5, .ADD .x27 .x9 .x27,
  .ADDI .x1 .x0 256]
theorem frLoad_code : covers 4864 frLoad = true := by decide +kernel

theorem shift5 (x : Word) : x <<< (5 : Nat) = bv (32*x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,bv,BitVec.toNat_ofNat,Nat.mul_comm]

theorem locate {s : MachineState} {i r a b u len : Nat} (pc : At 4863 s)
    (h : Edge i (r+1) a b u len s) (even : i%2=0) (lim : i+2*(r+1) ≤ 8448) :
    Seg s 5 0 (fun v => At 4868 v ∧ Edge i (r+1) a b u len v ∧
      ∃ y, v.getReg .x27 = bv y ∧ Readable y) := by
  have ne : s.getReg .x20 ≠ s.getReg .x21 := by
    rw [h.start,h.last]
    intro e; have g := congrArg BitVec.toNat e
    simp only [bv,BitVec.toNat_ofNat,two_pow_64] at g; omega
  let t := s.setPC (s.pc+4)
  have branch : Seg s 1 0 (fun n => n=t) := ord (i := .BEQ .x20 .x21 204) pc rfl (by simp)
    (t := t) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,beq_iff_eq,
      ne,↓reduceIte,t]) rfl (by decide) rfl
  have pt : At 4864 t := pc_next pc (by decide)
  have ht := h.pc (s.pc+4)
  have ok : accessValid (t.getReg .x20 + signExtend12 0) 2 = true := by
    rw [show t.getReg .x20 = bv i from ht.start,show signExtend12 0 = 0#64 by decide,BitVec.add_zero]
    simp [accessValid,rangeValid,bv,MEMORY_BYTES,BitVec.toNat_ofNat];omega
  have valid : linearOK t frLoad := by
    simp only [frLoad,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,ok,
      pcSet,instructionCycles,↓reduceIte]; simp
  refine branch.bind (a := 4) (b := 0) ?_
  rintro _ rfl
  apply (straight pt frLoad_code valid).imp
  rintro _ ⟨p,rfl⟩
  let x := (t.getHalfword (t.getReg .x20+signExtend12 0)).zeroExtend 64
  have bnd : x.toNat < 65536 := by
    unfold x; rw [BitVec.toNat_setWidth_of_le (by decide)]; exact BitVec.isLt _
  refine ⟨p,⟨⟨h.cursor.fast,h.cursor.slow,h.cursor.used⟩,h.td,h.start,h.last,h.report⟩,
      8589934592+32*x.toNat,?_,by unfold Readable; constructor <;> omega⟩
  change t.getReg .x9 + (x <<< (5 : Nat)) = _
  rw [show t.getReg .x9 = bv 8589934592 from ht.td,shift5]
  exact BitVec.ofNat_add_ofNat _ _

theorem internal : covers 4891 (field 46) = true := by decide +kernel
theorem bottom : covers 4869 (field 39) = true := by decide +kernel

end C19B.Op
