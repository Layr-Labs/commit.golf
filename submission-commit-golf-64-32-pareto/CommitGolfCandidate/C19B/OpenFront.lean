import CommitGolfCandidate.C19B.OpenBudget
import CommitGolfCandidate.C19B.OpenFieldK
import CommitGolfCandidate.C19B.OpenFieldM
import CommitGolfCandidate.C19B.OpenFieldI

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

theorem shift5 (x : Word) : x <<< (5 : Nat) = bv (32*x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,bv,BitVec.toNat_ofNat,Nat.mul_comm]

/-! The deployed frontier loop (4863..4918): an entry test, the constants
`x11 = 64` (field length), `x12 = 256` (internal/leaf threshold), `x13 = 64+39` and
`x16 = 64+46` (spill shift bases of the two in-place field writers), then a
bottom-tested loop whose two unmasked field branches close with a BNE. -/

structure EdgeK (i r a b u len : Nat) (s : MachineState) : Prop where
  edge : Edge i r a b u len s
  k64 : s.getReg .x11 = 64
  k256 : s.getReg .x12 = 256
  k103 : s.getReg .x13 = bv 103
  k110 : s.getReg .x16 = bv 110

theorem EdgeK.pc {s : MachineState} {i r a b u len : Nat} (h : EdgeK i r a b u len s) (w : Word) :
    EdgeK i r a b u len (s.setPC w) :=
  ⟨h.edge.pc w,by rw [MachineState.getReg_setPC]; exact h.k64,
    by rw [MachineState.getReg_setPC]; exact h.k256,
    by rw [MachineState.getReg_setPC]; exact h.k103,
    by rw [MachineState.getReg_setPC]; exact h.k110⟩

def frConst : List Instr :=
  [.ADDI .x11 .x0 64, .ADDI .x12 .x0 256, .ADDI .x13 .x0 103, .ADDI .x16 .x0 110]
theorem frConst_code : covers 4864 frConst = true := by decide +kernel

theorem enter {s : MachineState} {i r a b u len : Nat} (pc : At 4863 s)
    (h : Edge i (r+1) a b u len s) (lim : i+2*(r+1) ≤ 8704) :
    Seg s 5 0 (fun v => At 4868 v ∧ EdgeK i (r+1) a b u len v) := by
  have ne : s.getReg .x20 ≠ s.getReg .x21 := by
    rw [h.start,h.last]
    intro e; have g := congrArg BitVec.toNat e
    simp only [bv,BitVec.toNat_ofNat,two_pow_64] at g; omega
  let t := s.setPC (s.pc+4)
  have branch : Seg s 1 0 (fun n => n=t) := ord (i := .BEQ .x20 .x21 204) pc rfl (by simp)
    (t := t) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,beq_iff_eq,
      ne,↓reduceIte,t]) rfl (by decide) rfl
  have pt : At 4864 t := pc_next pc (by decide)
  have valid : linearOK t frConst := by
    simp only [frConst,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      pcSet,instructionCycles,↓reduceIte]; simp
  refine branch.bind (a := 4) (b := 0) ?_
  rintro _ rfl
  apply (straight pt frConst_code valid).imp
  rintro _ ⟨p,rfl⟩
  exact ⟨p,⟨⟨⟨h.cursor.fast,h.cursor.slow,h.cursor.used⟩,h.td,h.start,h.last,h.report⟩,rfl,rfl,rfl,rfl⟩⟩

def frLoadK : List Instr := [
  .LHU .x26 .x20 0, .SLLI .x27 .x26 5, .ADD .x27 .x9 .x27, .ADDI .x20 .x20 2]
theorem frLoadK_code : covers 4868 frLoadK = true := by decide +kernel

theorem locateK {s : MachineState} {i r a b u len : Nat} (pc : At 4868 s)
    (h : EdgeK i (r+1) a b u len s) (even : i%2=0) (lim : i+2*(r+1) ≤ 8704) :
    Seg s 4 0 (fun v => At 4872 v ∧ EdgeK (i+2) r a b u len v ∧
      ∃ y, v.getReg .x27 = bv y ∧ Readable y) := by
  have ok : accessValid (s.getReg .x20 + signExtend12 0) 2 = true := by
    rw [show s.getReg .x20 = bv i from h.edge.start,show signExtend12 0 = 0#64 by decide,BitVec.add_zero]
    simp [accessValid,rangeValid,bv,MEMORY_BYTES,BitVec.toNat_ofNat];omega
  have valid : linearOK s frLoadK := by
    simp only [frLoadK,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,ok,
      pcSet,instructionCycles,↓reduceIte]; simp
  apply (straight pc frLoadK_code valid).imp
  rintro _ ⟨p,rfl⟩
  let x := (s.getHalfword (s.getReg .x20+signExtend12 0)).zeroExtend 64
  have bnd : x.toNat < 65536 := by
    unfold x; rw [BitVec.toNat_setWidth_of_le (by decide)]; exact BitVec.isLt _
  have e := h.edge
  refine ⟨p,⟨⟨⟨e.cursor.fast,e.cursor.slow,e.cursor.used⟩,e.td,?_,?_,e.report⟩,h.k64,h.k256,h.k103,h.k110⟩,
      8589934592+32*x.toNat,?_,by unfold Readable; constructor <;> omega⟩
  · change s.getReg .x20 + signExtend12 2 = _
    rw [e.start]; exact BitVec.ofNat_add_ofNat _ _
  · change s.getReg .x21 = _
    rw [e.last,show i+2+2*r = i+2*(r+1) by omega]
  · change s.getReg .x9 + (x <<< (5 : Nat)) = _
    rw [show s.getReg .x9 = bv 8589934592 from e.td,shift5]
    exact BitVec.ofNat_add_ofNat _ _

/-- The leaf field is the fixed-offset masked in-place writer followed by the cursor bump. -/
def bumpF : List Instr := [.ADDI .x15 .x15 24]
theorem leafK : covers 4873 (fieldMI 0 39 .x13) = true := by decide +kernel
theorem leafBump : covers 4890 bumpF = true := by decide +kernel
theorem internalN : covers 4896 (fieldNI 46 .x16) = true := by decide +kernel

end C19B.Op
