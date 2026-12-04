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

private theorem observed_mark_update (before after : MachineState) (node other : Nat)
    (bounded : node < 256) (otherBound : other < 512)
    (memory : after.mem = (before.setMem (BitVec.ofNat 64 (markBase + 8 * node))
      (machineMarks before (2 * node) ||| machineMarks before (2 * node + 1))).mem) :
    machineMarks after other = markParent (machineMarks before) node other := by
  have point := congrFun memory (BitVec.ofNat 64 (markBase + 8 * other))
  unfold machineMarks at *
  refine point.trans ?_
  by_cases same : other = node
  · subst other
    simp [markParent, MachineState.setMem, MachineState.getMem]
  · have different : BitVec.ofNat 64 (markBase + 8 * other) ≠
        BitVec.ofNat 64 (markBase + 8 * node) := by
      intro equal
      unfold markBase at equal
      have := nat_address_injective (by omega) (by omega) equal
      omega
    simp [markParent, same, MachineState.setMem, MachineState.getMem, different]

/-- In physical memory, one mark iteration implements the corresponding array update. -/
theorem machine_mark_parent (state : MachineState) (node other : Nat)
    (bounded : node < 256) (otherBound : other < 512) (pc : state.pc = 0x1b1c)
    (at_ : LoopAt state node) :
    machineMarks (markLoopPrefix state 7) other = markParent (machineMarks state) node other := by
  have ⟨left, right, parent⟩ := loop_addresses state node at_ bounded
  have memory := (mark_parent_post state pc).1
  rw [right, left, parent] at memory
  exact observed_mark_update state _ node other bounded otherBound memory

/-- Memory after the complete sweep contains the exact occupancy of every cap subtree. -/
theorem machine_mark_sweep (state : MachineState) (groups : List Nat) (remaining : Nat)
    (bounded : remaining < 256)
    (pc : state.pc = if remaining = 0 then 0x1b38 else 0x1b1c)
    (at_ : LoopAt state remaining)
    (finished : ∀ node, remaining < node → node < 512 →
      machineMarks state node = markWord groups node) :
    ∀ node, 0 < node → node < 512 →
      machineMarks (markLoopMachine state remaining) node = markWord groups node := by
  induction remaining generalizing state with
  | zero => exact finished
  | succ remaining ih =>
    have headPC : state.pc = 0x1b1c := by simpa using pc
    have ⟨nextAt, nextPC⟩ := loop_next state remaining at_ (by omega) headPC
    apply ih _ (by omega) nextPC nextAt
    intro node after inside
    rw [machine_mark_parent state (remaining+1) node bounded inside headPC at_]
    by_cases same : node = remaining + 1
    · subst node
      have children := mark_word_parent groups ⟨remaining + 1, bounded⟩
        (show 0 < remaining + 1 by omega)
      change markWord groups (remaining + 1) =
        markWord groups (2 * (remaining + 1)) ||| markWord groups (2 * (remaining + 1) + 1) at children
      rw [markParent, ite_eq_left rfl, finished _ (by omega) (by omega),
        finished _ (by omega) (by omega), children]
    · rw [markParent, ite_eq_right same, finished _ (by omega) inside]

def markEntryCode : List Instr := [.ADDI .x6 .x26 2040, .ADDI .x7 .x26 2047]

def markEntryPrefix (state : MachineState) (count : Nat) : MachineState :=
  (markEntryCode.take count).foldl execInstrBr state

def markSweepEntry (state : MachineState) : MachineState := markEntryPrefix state 2

def cursorEntry (state : MachineState) : MachineState :=
  (state.setReg .x6 1).setPC 0x1b44

def sweepExit (state : MachineState) : MachineState := state.setPC 0x1b40

theorem cursor_entry_pc (state : MachineState) : (cursorEntry state).pc = 0x1b44 := rfl

theorem cursor_entry_node (state : MachineState) : (cursorEntry state).getReg .x6 = 1#64 := rfl

theorem cursor_sweep_mem (state : MachineState) : (cursorEntry (sweepExit state)).mem = state.mem := by
  simp [cursorEntry, sweepExit]

/-- Point both loop registers at parent 255, immediately after the last record. -/
theorem execute_mark_entry (state : MachineState) (pc : state.pc = 0x1b14)
    (fuel : Nat) (allowCoins : Bool) :
    execute openingImage (2 + fuel) state allowCoins =
      (do let result ← execute openingImage fuel (markSweepEntry state) allowCoins
          return result.charge 2 0) := by
  apply execute_unit_steps (states := markEntryPrefix state)
  intro i bounded
  refine ⟨.base (markEntryCode[i]?.getD .EBREAK), ?_, ?_, ?_⟩
  · apply packed_fetch_base _ (709 + i) _ (by omega)
    · interval_cases i <;> simp [markEntryPrefix, markEntryCode, execInstrBr, pc]
    · interval_cases i <;> rfl
  · interval_cases i <;> rfl
  · interval_cases i <;> rfl

theorem mark_entry_at (state : MachineState) (pc : state.pc = 0x1b14)
    (base : state.getReg .x26 = BitVec.ofNat 64 markBase) :
    (markSweepEntry state).pc = 0x1b1c ∧ LoopAt (markSweepEntry state) 255 := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩⟩
  · simp [markSweepEntry, markEntryPrefix, markEntryCode, execInstrBr, pc]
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

/-- Leave the sweep by jumping over the spare word to the cursor entry. -/
theorem execute_sweep_exit (state : MachineState) (pc : state.pc = 0x1b38)
    (fuel : Nat) (allowCoins : Bool) :
    execute openingImage (1 + fuel) state allowCoins =
      (do let result ← execute openingImage fuel (sweepExit state) allowCoins
          return result.charge 1 0) := by
  have fetched := packed_fetch_base state 718 (.JAL .x0 8) (by decide) pc rfl
  have stepped : ordinaryStep state (.base (.JAL .x0 8)) = some (sweepExit state) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, signExtend21,
      sweepExit, pc]
    rfl
  rw [Nat.add_comm 1 fuel, execute_ordinary_step _ _ _ _ _ _ fetched stepped]
  rfl

/-- Start the cap cursor at the root after all parent marks are set. -/
theorem execute_cursor_entry (state : MachineState) (pc : state.pc = 0x1b40)
    (fuel : Nat) (allowCoins : Bool) :
    execute openingImage (1 + fuel) state allowCoins =
      (do let result ← execute openingImage fuel (cursorEntry state) allowCoins
          return result.charge 1 0) := by
  have fetched := packed_fetch_base state 720 (.ADDI .x6 .x0 1) (by decide) pc rfl
  have stepped : ordinaryStep state (.base (.ADDI .x6 .x0 1)) = some (cursorEntry state) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, signExtend12,
      cursorEntry, pc, show state.getReg .x0 = 0#64 from rfl]
  rw [Nat.add_comm 1 fuel, execute_ordinary_step _ _ _ _ _ _ fetched stepped]
  rfl

attribute [local irreducible] execute

def capPreparation (state : MachineState) : MachineState :=
  cursorEntry (sweepExit (markLoopMachine (markSweepEntry state) 255))

/-- Starting one instruction after the final record, prepare all subtree marks
and enter the real cursor at node one in 1,736 cycles (2 + 7 · 255 + 1 + 1). -/
theorem execute_cap_preparation (state : MachineState) (pc : state.pc = 0x1b14)
    (base : state.getReg .x26 = BitVec.ofNat 64 markBase) (fuel : Nat) (allowCoins : Bool) :
    execute openingImage (1789 + fuel) state allowCoins =
      (do let result ← execute openingImage fuel (capPreparation state) allowCoins
          return result.charge 1789 0) := by
  let first := markSweepEntry state
  have ⟨firstPC, firstAt⟩ := mark_entry_at state pc base
  have markEntry := execute_mark_entry state pc (1787 + fuel) allowCoins
  have sweep := execute_mark_sweep first 255 (2+fuel) allowCoins (by decide)
    (by simpa using firstPC) firstAt
  have beforeExit := mark_sweep_finished first 255 (by decide) (by simpa using firstPC) firstAt
  have leave := execute_sweep_exit _ beforeExit (1+fuel) allowCoins
  have walkEntry := execute_cursor_entry (sweepExit (markLoopMachine first 255)) rfl fuel allowCoins
  rw [show 1789 + fuel = 2 + (1787 + fuel) by omega, markEntry,
    show 1787 + fuel = 7 * 255 + (2 + fuel) by omega, sweep,
    show 2 + fuel = 1 + (1 + fuel) by omega, leave, walkEntry]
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
    (pc : state.pc = 0x1b14)
    (markBaseReg : state.getReg .x26 = BitVec.ofNat 64 markBase)
    (heap : state.getReg .x25 = BitVec.ofNat 64 QOpening.trapdoorBase)
    (leaves : state.getReg .x27 = 256#64)
    (proofStart : state.getReg .x20 = BitVec.ofNat 64 QOpening.proofBase)
    (pointer : state.getReg .x21 = BitVec.ofNat 64 dest)
    (one : state.getReg .x23 = 1#64)
    (marks : ∀ node, 255 < node → node < 512 → machineMarks state node = markWord groups node) :
    let after := capPreparation state
    after.pc = 0x1b44 ∧ CapPosition groups after 1 dest := by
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
    (preserve .x23 (by decide) (by decide) (by decide) (by decide)).trans one⟩⟩
  exact prep_marks_of _ groups (machine_mark_sweep (markSweepEntry state) groups 255 (by decide)
    (by simpa using firstPC) firstAt entryMarks)

end TwoPermutationPrototype.QuadOpening
