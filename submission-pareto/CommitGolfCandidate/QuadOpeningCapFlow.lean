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

theorem mark_word_zero (groups : List Nat) (node height : Nat)
    (span : CapSpan node height) :
    markWord groups node = 0#64 ↔ capIsMarked groups node height = false := by
  rw [markWord, cap_span_height node height span]
  cases capIsMarked groups node height <;> decide

end TwoPermutationPrototype.QuadOpening
