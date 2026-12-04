import CommitGolfCandidate.QuadOpeningRecordData

/-! # Per-record stub path selection

Before each record (words 886..948) the opener loads `x14` with the 32-byte stub path for the
record's destination alignment, so the record's ten 32-byte fields `jalr x10,0(x14)` straight into
their copy path instead of dispatching on `x21 & 7` every time. `x17` holds the split path's
address (`4096+4*777`), set once in the setup. -/

namespace TwoPermutationPrototype.QuadOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64

/-- Word 886: the record loop's head. -/
def selectPC : Word := BitVec.ofNat 64 (4096+4*886)

/-- `x17` holds the block table's address (set once in the setup). -/
def splitPath : Nat := 4096+4*tableWord

def selectAnd (s : MachineState) : MachineState := execInstrBr s (.ANDI .x14 .x21 7)
def selectShift (s : MachineState) : MachineState := execInstrBr (selectAnd s) (.SLLI .x14 .x14 7)
def selectAdd (s : MachineState) : MachineState := execInstrBr (selectShift s) (.ADD .x14 .x14 .x17)

def selectState (s : MachineState) : MachineState := execInstrBr (selectAdd s) (.JAL .x0 2093664)

def selectCost (_target : Nat) : Nat := 4

@[local simp] private theorem sel_pc_setPC (state : MachineState) (pc : Word) :
    (state.setPC pc).pc = pc := rfl

@[local simp] private theorem sel_zero (state : MachineState) : state.getReg .x0 = 0#64 := rfl

private theorem upd_ne (s : MachineState) (v pc : Word) (r : Reg) (h : r ≠ .x14) :
    ((s.setReg .x14 v).setPC pc).getReg r = s.getReg r := by
  rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)

private theorem upd_eq (s : MachineState) (v pc : Word) :
    ((s.setReg .x14 v).setPC pc).getReg .x14 = v := by
  rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq (by decide)

private theorem jal_keep (s : MachineState) (off : BitVec 21) (r : Reg) :
    (execInstrBr s (.JAL .x0 off)).getReg r = s.getReg r := by
  by_cases z : r = .x0
  · subst z; rfl
  · simp only [execInstrBr, MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm z)

structure SelectCode : Prop where
  d939 : Decodes 886 (.ANDI .x14 .x21 7)
  d940 : Decodes 887 (.SLLI .x14 .x14 7)
  d941 : Decodes 888 (.ADD .x14 .x14 .x17)
  d942 : Decodes 889 (.JAL .x0 2093664)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem select_code : SelectCode := by
  constructor <;> decide

structure Selected (s t : MachineState) (target : Nat) : Prop where
  run : RunsOpeningBlock s t (selectCost target)
  pc : t.pc = 0x1044
  path : t.getReg .x14 = BitVec.ofNat 64 (blockPtr target)
  regs : ∀ r, r ≠ .x14 → t.getReg r = s.getReg r
  mem : t.mem = s.mem

private theorem shift_low (m : Nat) (small : m < 8) :
    BitVec.ofNat 64 m <<< (7 : BitVec 6).toNat + BitVec.ofNat 64 splitPath =
      BitVec.ofNat 64 (4096+4*tableWord+128*m) := by
  unfold splitPath tableWord
  interval_cases m <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem execute_select (s : MachineState) (target : Nat) (pc : s.pc = selectPC)
    (dest : s.getReg .x21 = BitVec.ofNat 64 target) (fit : target < 2^64)
    (base : s.getReg .x17 = BitVec.ofNat 64 splitPath) (even : target % 2 = 0) :
    Selected s (selectState s) target := by
  have code := select_code
  have bits := low_bits (s.getReg .x21) target fit dest
  have r1 := run_step s 886 _ (by norm_num) pc code.d939 rfl rfl
  have aPC : (selectAnd s).pc = BitVec.ofNat 64 (4096+4*887) := by
    show s.pc + 4 = _
    rw [pc, selectPC]; decide
  have r2 := run_step (selectAnd s) 887 _ (by norm_num) aPC code.d940 rfl rfl
  have bPC : (selectShift s).pc = BitVec.ofNat 64 (4096+4*888) := by
    show (selectAnd s).pc + 4 = _
    rw [aPC]; decide
  have r3 := run_step (selectShift s) 888 _ (by norm_num) bPC code.d941 rfl rfl
  have cPC : (selectAdd s).pc = BitVec.ofNat 64 (4096+4*889) := by
    show (selectShift s).pc + 4 = _
    rw [bPC]; decide
  have r4 := run_step (selectAdd s) 889 _ (by norm_num) cPC code.d942 rfl rfl
  have eA : selectAnd s = (s.setReg .x14 (s.getReg .x21 &&& signExtend12 7)).setPC (s.pc+4) := rfl
  have eS : selectShift s = ((selectAnd s).setReg .x14 ((selectAnd s).getReg .x14 <<< (7 : BitVec 6).toNat)).setPC
      ((selectAnd s).pc+4) := rfl
  have eD : selectAdd s = ((selectShift s).setReg .x14 ((selectShift s).getReg .x14 + (selectShift s).getReg .x17)).setPC
      ((selectShift s).pc+4) := rfl
  have keep (r : Reg) (h : r ≠ .x14) : (selectState s).getReg r = s.getReg r := by
    rw [selectState, jal_keep, eD, upd_ne _ _ _ _ h, eS, upd_ne _ _ _ _ h, eA, upd_ne _ _ _ _ h]
  refine ⟨?_, ?_, ?_, keep, ?_⟩
  · simpa [selectCost, selectState, selectAdd, selectShift] using ((r1.next r2).next r3).next r4
  · show (selectAdd s).pc + signExtend21 2093664 = _
    rw [cPC]; decide
  · rw [selectState, jal_keep, eD, upd_eq, eS, upd_eq, upd_ne _ _ _ .x17 (by decide), eA, upd_eq,
      upd_ne _ _ _ .x17 (by decide), bits, base]
    unfold blockPtr
    exact shift_low _ (Nat.mod_lt _ (by decide))
  · simp [selectState, selectAdd, selectShift, selectAnd, execInstrBr, MachineState.setPC, MachineState.setReg]

end TwoPermutationPrototype.QuadOpening
