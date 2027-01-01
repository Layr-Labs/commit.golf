import CommitGolfCandidate.C19B.OpenFirst

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! Graft record head, first part (words 2947..2957). The index `i` is loaded, the residue
`r = (i & 4095) % 11` of the rival counter salt scheme is formed, the counter word
`256 (i - r + 16)` (the message address of leaf `i - r`) is stored at 336 in front of the key copy,
and the permutation arguments are set. Only control and addresses matter here. -/

def Start (s : MachineState) : Prop :=
  s.getReg .x5 = 0 ∧ s.getReg .x9 = 8589934592 ∧ s.getReg .x28 = 9126805504 ∧
    (∃ i, s.getReg .x18 = bv i ∧ Readable i) ∧ (s.getMem (s.getReg .x18)).toNat < 16777216

def headPre : List Instr :=
  [.LD .x19 .x18 0, .AND .x1 .x19 .x31, .REMU .x1 .x1 .x29, .SUB .x2 .x19 .x1,
   .ADDI .x2 .x2 16, .SLLI .x2 .x2 8, .SD .x0 .x2 336,
   .ADDI .x10 .x0 336, .ADDI .x11 .x0 200, .ADDI .x12 .x0 128, .ADDI .x13 .x0 1]
theorem headPre_code : covers 2947 headPre = true := by decide +kernel

theorem remu11 (a : Word) : (rv64_remu a 11#64).toNat < 11 := by
  unfold rv64_remu
  rw [if_neg (by decide)]
  rw [BitVec.toNat_umod]
  exact Nat.mod_lt _ (by decide)

theorem headPre_run {s : MachineState} {a b u : Nat} (pc : At 2947 s)
    (g : Start s) (k : Consts s) (cur : Cursor a b u s) :
    Seg s 14 0 (fun v => At 2958 v ∧ Rest s v ∧ Cursor a b u v ∧ WithIndex v ∧
      v.getReg .x10 = 336 ∧ v.getReg .x11 = 200 ∧ v.getReg .x12 = 128 ∧ v.getReg .x13 = 1 ∧
      v.getReg .x1 = rv64_remu (s.getMem (s.getReg .x18) &&& 4095#64) 11#64 ∧
      v.getReg .x19 = s.getMem (s.getReg .x18)) := by
  obtain ⟨tag,trap,pairs,⟨i,hi,hb,al⟩,idx⟩ := g
  have load := offset8 (i := 0) (x := 0) hi rfl (by omega) al (by decide)
  have st := offset8 (i := 336) (x := 336) (show s.getReg .x0 = bv 0 from rfl) (by decide) (by decide)
    (by decide) (by decide)
  have ok : linearOK s headPre := by
    simp (disch := decide) only [headPre,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,load,st,↓reduceIte]
    simp
  have frame : Protect s (seq s headPre) := by
    intro p lo hi'
    have ne : p ≠ s.getReg .x0 + signExtend12 336 := by
      intro e; rw [e, show s.getReg .x0 = 0#64 from rfl] at lo; revert lo; decide
    simp (disch := decide) only [seq,headPre,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
    simp only [memPC,memReg,memFar _ _ ne]
  have z0 : s.getMem (s.getReg .x18 + signExtend12 0) = s.getMem (s.getReg .x18) := by
    rw [show signExtend12 0 = 0#64 by rfl,BitVec.add_zero]
  apply (straight pc headPre_code ok).imp
  rintro _ ⟨pt,rfl⟩
  have r19 : (seq s headPre).getReg .x19 = s.getMem (s.getReg .x18) := by
    rw [← z0]
    simp (disch := decide) only [seq,headPre,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
  have r1 : (seq s headPre).getReg .x1 =
      rv64_remu (s.getMem (s.getReg .x18 + signExtend12 0) &&& s.getReg .x31) (s.getReg .x29) := by
    simp (disch := decide) only [seq,headPre,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
  refine ⟨pt,⟨frame,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨cur.fast,cur.slow,cur.used⟩,
    ⟨tag,trap,pairs,by rw [r19]; exact idx⟩,?_,?_,?_,?_,?_,r19⟩
  all_goals try (rw [r1,z0,k.x31,k.x29]; done)
  all_goals
    simp (disch := decide) only [seq,headPre,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem,
      show s.getReg .x0 = 0#64 from rfl]
    decide

end C19B.Op
