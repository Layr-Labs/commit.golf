import CommitGolfCandidate.QuadOpeningMark
import CommitGolfCandidate.QuadOpeningCapMoves

namespace TwoPermutationPrototype.QuadOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64 OracleComp

open QOpening (markBase machineMarks markParent markWord mark_word_parent nat_address_injective)

attribute [local irreducible] markLoopPrefix
set_option maxRecDepth 4096

attribute [local simp] QOpening.getReg_setReg QOpening.getReg_setMem

@[local simp] private theorem prep_pc_setPC (state : MachineState) (pc : Word) :
    (state.setPC pc).pc = pc := rfl

@[local simp] private theorem prep_mem_setReg (s : MachineState) (r : Reg) (w : Word) :
    (s.setReg r w).mem = s.mem := by cases r <;> rfl

@[local simp] private theorem prep_mem_setPC (s : MachineState) (w : Word) :
    (s.setPC w).mem = s.mem := rfl

def markEntryCode : List Instr := [.ADDI .x6 .x26 2040, .ADDI .x7 .x26 2047, .JAL .x0 92]

def markEntryPrefix (state : MachineState) (count : Nat) : MachineState :=
  (markEntryCode.take count).foldl execInstrBr state

def markSweepEntry (state : MachineState) : MachineState := markEntryPrefix state 3

def cursorEntry (state : MachineState) : MachineState :=
  (state.setReg .x6 1).setPC (chainPC 0)

def sweepExit (state : MachineState) : MachineState := state.setPC 0x1c14

theorem cursor_entry_pc (state : MachineState) : (cursorEntry state).pc = chainPC 0 := rfl

theorem cursor_entry_node (state : MachineState) : (cursorEntry state).getReg .x6 = 1#64 := rfl

theorem cursor_sweep_mem (state : MachineState) : (cursorEntry (sweepExit state)).mem = state.mem := by
  simp [cursorEntry, sweepExit]

/-- Point both loop registers at parent 255, immediately after the last record, and jump to the
unrolled sweep. -/
theorem execute_mark_entry (state : MachineState) (pc : state.pc = 0x1be8)
    (fuel : Nat) (allowCoins : Bool) :
    execute openingImage (3 + fuel) state allowCoins =
      (do let result ← execute openingImage fuel (markSweepEntry state) allowCoins
          return result.charge 3 0) := by
  apply execute_unit_steps (states := markEntryPrefix state)
  intro i bounded
  refine ⟨.base (markEntryCode[i]?.getD .EBREAK), ?_, ?_, ?_⟩
  · apply packed_fetch_base _ (762 + i) _ (by omega)
    · interval_cases i <;> simp [markEntryPrefix, markEntryCode, execInstrBr, pc]
    · interval_cases i <;> rfl
  · interval_cases i <;> rfl
  · interval_cases i <;> rfl

theorem mark_entry_at (state : MachineState) (pc : state.pc = 0x1be8)
    (base : state.getReg .x26 = BitVec.ofNat 64 markBase) :
    (markSweepEntry state).pc = 0x1c4c ∧ LoopAt (markSweepEntry state) 51 := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩⟩
  · simp [markSweepEntry, markEntryPrefix, markEntryCode, execInstrBr, signExtend21, pc]
  · simp [markSweepEntry, markEntryPrefix, markEntryCode, execInstrBr, base]
  · simp [markSweepEntry, markEntryPrefix, markEntryCode, execInstrBr, signExtend12, base]
    unfold markBase
    rfl
  · simp [markSweepEntry, markEntryPrefix, markEntryCode, execInstrBr, signExtend12, base]
    unfold markBase
    rfl

theorem mark_entry_register (state : MachineState) (reg : Reg) (a : reg ≠ .x6) (b : reg ≠ .x7) :
    (markSweepEntry state).getReg reg = state.getReg reg := by
  simp [markSweepEntry, markEntryPrefix, markEntryCode, execInstrBr, Ne.symm a, Ne.symm b]

/-- Leave the sweep by jumping back to the cursor entry. -/
theorem execute_sweep_exit (state : MachineState) (pc : state.pc = 0x1ca8)
    (fuel : Nat) (allowCoins : Bool) :
    execute openingImage (1 + fuel) state allowCoins =
      (do let result ← execute openingImage fuel (sweepExit state) allowCoins
          return result.charge 1 0) := by
  have fetched := packed_fetch_base state 810 (.JAL .x0 2097004) (by decide) pc rfl
  have stepped : ordinaryStep state (.base (.JAL .x0 2097004)) = some (sweepExit state) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, signExtend21,
      sweepExit, pc]
    rfl
  rw [Nat.add_comm 1 fuel, execute_ordinary_step _ _ _ _ _ _ fetched stepped]
  rfl

private def entryStates (state : MachineState) : Nat → MachineState
  | 0 => state
  | 1 => (state.setReg .x6 1).setPC 0x1c18
  | _ => cursorEntry state

/-- Start the cap cursor at the root after all parent marks are set, jumping to lookup copy `C₀`. -/
theorem execute_cursor_entry (state : MachineState) (pc : state.pc = 0x1c14)
    (fuel : Nat) (allowCoins : Bool) :
    execute openingImage (2 + fuel) state allowCoins =
      (do let result ← execute openingImage fuel (cursorEntry state) allowCoins
          return result.charge 2 0) := by
  apply execute_unit_steps (states := entryStates state)
  intro i bounded
  interval_cases i
  · refine ⟨.base (.ADDI .x6 .x0 1), packed_fetch_base state 773 _ (by decide) pc rfl, ?_, rfl⟩
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, signExtend12, entryStates, pc,
      show state.getReg .x0 = 0#64 from rfl]
  · refine ⟨.base (.JAL .x0 2472), packed_fetch_base _ 774 _ (by decide) rfl rfl, ?_, rfl⟩
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, signExtend21, entryStates,
      cursorEntry, chainPC, chainWord]
    rfl

attribute [local irreducible] execute

def capPreparation (state : MachineState) : MachineState :=
  cursorEntry (sweepExit (markLoopMachine (markSweepEntry state) 51))

/-- Starting one instruction after the final record, prepare all subtree marks
and enter the real cursor at node one in 1,179 cycles (3 + 23 · 51 + 1 + 2). -/
theorem execute_cap_preparation (state : MachineState) (pc : state.pc = 0x1be8)
    (base : state.getReg .x26 = BitVec.ofNat 64 markBase) (fuel : Nat) (allowCoins : Bool) :
    execute openingImage (1179 + fuel) state allowCoins =
      (do let result ← execute openingImage fuel (capPreparation state) allowCoins
          return result.charge 1179 0) := by
  let first := markSweepEntry state
  have ⟨firstPC, firstAt⟩ := mark_entry_at state pc base
  have markEntry := execute_mark_entry state pc (1176 + fuel) allowCoins
  have sweep := execute_mark_sweep first 51 (3+fuel) allowCoins (by decide)
    (by simpa using firstPC) firstAt
  have beforeExit := mark_sweep_finished first 51 (by decide) (by simpa using firstPC) firstAt
  have leave := execute_sweep_exit _ beforeExit (2+fuel) allowCoins
  have walkEntry := execute_cursor_entry (sweepExit (markLoopMachine first 51)) rfl fuel allowCoins
  rw [show 1179 + fuel = 3 + (1176 + fuel) by omega, markEntry,
    show 1176 + fuel = 23 * 51 + (3 + fuel) by omega, sweep,
    show 3 + fuel = 1 + (2 + fuel) by omega, leave, walkEntry]
  simp [capPreparation, Execution.charge, ← Nat.add_assoc, first]

theorem cap_preparation_register (state : MachineState) (reg : Reg)
    (a : reg ≠ .x6) (b : reg ≠ .x7) (c : reg ≠ .x28) (d : reg ≠ .x29) :
    (capPreparation state).getReg reg = state.getReg reg := by
  unfold capPreparation cursorEntry sweepExit
  simp only [MachineState.getReg_setPC, QOpening.getReg_setReg, Ne.symm a, false_and, ite_false]
  rw [mark_sweep_register _ _ reg a b c d]
  exact mark_entry_register state reg a b

theorem prep_marks_of (m : MachineState) (groups : List Nat)
    (h : ∀ node, 0 < node → node < 512 → machineMarks m node = markWord groups node) :
    ∀ node, 0 < node → node < 512 →
      machineMarks (cursorEntry (sweepExit m)) node = markWord groups node := by
  intro node p i
  unfold machineMarks MachineState.getMem at *
  rw [cursor_sweep_mem]
  exact h node p i

/-- The packed cap enters the exact traversal with the same marks, heap and output cursor. -/
theorem cap_preparation_context (state : MachineState) (groups : List Nat) (dest : Nat)
    (pc : state.pc = 0x1be8)
    (markBaseReg : state.getReg .x26 = BitVec.ofNat 64 markBase)
    (heap : state.getReg .x25 = BitVec.ofNat 64 QOpening.trapdoorBase)
    (leaves : state.getReg .x27 = 256#64)
    (proofStart : state.getReg .x20 = BitVec.ofNat 64 QOpening.proofBase)
    (pointer : state.getReg .x21 = BitVec.ofNat 64 dest)
    (table : state.getReg .x17 = BitVec.ofNat 64 capTable)
    (marks : ∀ node, 255 < node → node < 512 → machineMarks state node = markWord groups node) :
    let after := capPreparation state
    after.pc = chainPC 0 ∧ CapPosition groups after 1 dest := by
  have ⟨firstPC, firstAt⟩ := mark_entry_at state pc markBaseReg
  have preserve (reg : Reg) (a : reg ≠ .x6) (b : reg ≠ .x7) (c : reg ≠ .x28) (d : reg ≠ .x29) :=
    cap_preparation_register state reg a b c d
  have entryMarks : ∀ node, 255 < node → node < 512 →
      machineMarks (markSweepEntry state) node = markWord groups node := by
    intro node above inside
    have same : (markSweepEntry state).mem = state.mem := by
      simp [markSweepEntry, markEntryPrefix, markEntryCode, execInstrBr]
    unfold machineMarks MachineState.getMem
    rw [same]
    exact marks node above inside
  refine ⟨cursor_entry_pc _, ⟨⟨(preserve .x25 (by decide) (by decide) (by decide) (by decide)).trans heap,
      (preserve .x26 (by decide) (by decide) (by decide) (by decide)).trans markBaseReg,
      (preserve .x27 (by decide) (by decide) (by decide) (by decide)).trans leaves,
      (preserve .x20 (by decide) (by decide) (by decide) (by decide)).trans proofStart, ?_⟩, cursor_entry_node _,
    (preserve .x21 (by decide) (by decide) (by decide) (by decide)).trans pointer,
    (preserve .x17 (by decide) (by decide) (by decide) (by decide)).trans table⟩⟩
  exact prep_marks_of _ groups (fun node positive inside =>
    (machine_sweep (markSweepEntry state) 51 (by decide) (by simpa using firstPC) firstAt node inside).trans
      (QOpening.mark_sweep_correct (machineMarks (markSweepEntry state)) groups 255 (by decide) entryMarks
        node positive inside))

end TwoPermutationPrototype.QuadOpening
