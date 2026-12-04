import CommitGolfCandidate.QuadOpeningCapAdvance
import CommitGolfCandidate.QOpeningCapFlow

namespace TwoPermutationPrototype.QuadOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate TwoPermutationPrototype.Sampling
  RiscvZkvm.Rv64 OracleComp

open QOpening (CapSpan markBase aligned_access markWord cap_span_height cap_span_node)

attribute [local simp] QOpening.getReg_setReg QOpening.getReg_setMem

@[local simp] private theorem flow_pc_set (state : MachineState) (pc : Word) :
    (state.setPC pc).pc = pc := rfl

@[local simp] private theorem flow_reg_zero (state : MachineState) : state.getReg .x0 = 0#64 := rfl

private theorem mem_setReg (state : MachineState) (reg : Reg) (value : Word) :
    (state.setReg reg value).mem = state.mem := by cases reg <;> rfl

private theorem mem_setPC (state : MachineState) (pc : Word) :
    (state.setPC pc).mem = state.mem := rfl

attribute [local simp] mem_setReg mem_setPC

theorem cap_mark_address (state : MachineState) (node : Nat)
    (_base : state.getReg .x26 = BitVec.ofNat 64 markBase)
    (cursor : state.getReg .x6 = BitVec.ofNat 64 node) :
    cursorMarkAddress state = BitVec.ofNat 64 (markBase + node) := by
  rw [cursorMarkAddress, cursor]
  change BitVec.ofNat 64 node + BitVec.ofNat 64 2040 = _
  rw [← BitVec.ofNat_add, markBase]
  congr 1
  omega

private theorem mark_word_zero (groups : List Nat) (node height : Nat)
    (span : CapSpan node height) :
    markWord groups node = 0#64 ↔ capIsMarked groups node height = false := by
  rw [markWord, cap_span_height node height span]
  cases capIsMarked groups node height <;> decide

/-- The three-cycle lookup dispatches to exactly the branch in the pure frontier. -/
theorem cap_lookup (k : Nat) (hk : k < 9) (state : MachineState) (groups : List Nat) (node height fuel : Nat)
    (allowCoins : Bool) (span : CapSpan node height) (context : CapContext groups state)
    (pc : state.pc = chainPC k) (nodeWord : state.getReg .x6 = BitVec.ofNat 64 node) :
    execute openingImage (2 + fuel) state allowCoins =
      (do let result ← execute openingImage fuel (cursorVisitPrefix k state 2) allowCoins
          return result.charge 2 0) ∧
    (cursorVisitPrefix k state 2).pc = (if capIsMarked groups node height then chainKnownPC k else 0x1b54) ∧
    (cursorVisitPrefix k state 2).getReg .x6 = state.getReg .x6 ∧
    (cursorVisitPrefix k state 2).getReg .x21 = state.getReg .x21 ∧
    (cursorVisitPrefix k state 2).mem = state.mem ∧
    CapContext groups (cursorVisitPrefix k state 2) := by
  have ⟨positive, bounded⟩ := cap_span_node node height span
  have markAddr := cap_mark_address state node context.markBaseWord nodeWord
  have safe : accessValid (cursorMarkAddress state) 1 = true := by
    rw [markAddr]
    exact mark_access_valid node bounded
  have raw : cursorMark state = markWord groups node := by
    rw [cursorMark, markAddr]
    exact context.markValue node positive bounded
  refine ⟨execute_cursor_visit k hk state pc fuel allowCoins safe, ?_,
    cursor_visit_register k state .x6 (by decide) (by decide),
    cursor_visit_register k state .x21 (by decide) (by decide), cursor_visit_memory k state, ?_⟩
  · rw [cursor_visit_pc k hk state pc, raw]
    cases mark : capIsMarked groups node height
    · have empty := (mark_word_zero groups node height span).mpr mark
      simp [empty]
    · have occupied : markWord groups node ≠ 0#64 := by
        intro empty
        have impossible := (mark_word_zero groups node height span).mp empty
        rw [mark] at impossible
        cases impossible
      simp [occupied]
  · apply context.of_preserved
    · intro r member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl <;> exact cursor_visit_register k state _ (by decide) (by decide)
    · intro target _ _
      exact marks_of_mem (cursor_visit_memory k state) target

theorem cap_lookup_x17 (k : Nat) (state : MachineState) :
    (cursorVisitPrefix k state 2).getReg .x17 = state.getReg .x17 :=
  cursor_visit_register k state .x17 (by decide) (by decide)

end TwoPermutationPrototype.QuadOpening
