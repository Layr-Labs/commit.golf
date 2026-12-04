import CommitGolfCandidate.QuadOpeningCapFlow

namespace TwoPermutationPrototype.QuadOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate TwoPermutationPrototype.Sampling
  RiscvZkvm.Rv64 OracleComp

open QOpening (CapSpan CapContext markBase cap_span_is_leaf cap_span_node cap_span_is_internal nat_address_injective)

attribute [local simp] QOpening.getReg_setReg QOpening.getReg_setMem

@[local simp] private theorem moves_pc_set (state : MachineState) (pc : Word) :
    (state.setPC pc).pc = pc := rfl

@[local simp] private theorem moves_reg_zero (state : MachineState) : state.getReg .x0 = 0#64 := rfl

private theorem mem_setReg (state : MachineState) (reg : Reg) (value : Word) :
    (state.setReg reg value).mem = state.mem := by cases reg <;> rfl

attribute [local simp] mem_setReg

def RunsOpeningBlock (before after : MachineState) (cycles : Nat) : Prop :=
  ∀ fuel allowCoins, execute openingImage (cycles + fuel) before allowCoins =
    (do let result ← execute openingImage fuel after allowCoins
        return result.charge cycles 0)

attribute [local irreducible] execute

theorem RunsOpeningBlock.next {first middle last : MachineState} {a b : Nat}
    (head : RunsOpeningBlock first middle a) (tail : RunsOpeningBlock middle last b) :
    RunsOpeningBlock first last (a + b) := by
  intro fuel coins
  rw [Nat.add_assoc, head (b+fuel) coins, tail fuel coins]
  simp [Execution.charge, ← Nat.add_assoc]

/-- A block that charges `cycles` but may retire fewer instructions (a `mul` costs four
cycles in one step), so it hands `slack` unused fuel on to the rest of the run. -/
def RunsSlack (before after : MachineState) (cycles : Nat) : Prop :=
  ∃ slack, ∀ fuel allowCoins, execute openingImage (cycles + fuel) before allowCoins =
    (do let result ← execute openingImage (slack + fuel) after allowCoins
        return result.charge cycles 0)

theorem RunsOpeningBlock.slack {before after : MachineState} {cycles : Nat}
    (run : RunsOpeningBlock before after cycles) : RunsSlack before after cycles :=
  ⟨0, fun fuel coins => by rw [Nat.zero_add]; exact run fuel coins⟩

theorem RunsSlack.next {first middle last : MachineState} {a b : Nat}
    (head : RunsSlack first middle a) (tail : RunsSlack middle last b) :
    RunsSlack first last (a + b) := by
  obtain ⟨sa, h⟩ := head
  obtain ⟨sb, t⟩ := tail
  refine ⟨sa+sb, fun fuel coins => ?_⟩
  rw [Nat.add_assoc, h (b+fuel) coins, show sa+(b+fuel) = b+(sa+fuel) by omega, t (sa+fuel) coins,
    show sb+(sa+fuel) = sa+sb+fuel by omega]
  simp [Execution.charge, ← Nat.add_assoc]

theorem RunsSlack.nextExact {first middle last : MachineState} {a b : Nat}
    (head : RunsSlack first middle a) (tail : RunsOpeningBlock middle last b) :
    RunsSlack first last (a + b) := head.next tail.slack

theorem RunsOpeningBlock.nextSlack {first middle last : MachineState} {a b : Nat}
    (head : RunsOpeningBlock first middle a) (tail : RunsSlack middle last b) :
    RunsSlack first last (a + b) := head.slack.next tail

/-- The opener's path table address, held in `x17` from the setup on. -/
def capTable : Nat := 4096+4*943

structure CapPosition (groups : List Nat) (state : MachineState) (node dest : Nat) : Prop where
  context : CapContext groups state
  nodeWord : state.getReg .x6 = BitVec.ofNat 64 node
  destWord : state.getReg .x21 = BitVec.ofNat 64 dest
  table : state.getReg .x17 = BitVec.ofNat 64 capTable

private theorem context_memory {groups : List Nat} {before after : MachineState}
    (context : CapContext groups before)
    (register : ∀ r, r ∈ ([.x25,.x26,.x27,.x20] : List Reg) → after.getReg r = before.getReg r)
    (memory : after.mem = before.mem) : CapContext groups after :=
  context.of_preserved register (fun n _ _ => congrFun memory (BitVec.ofNat 64 (markBase+8*n)))

/-- A finished cap node waits either at the advance label or at the parent test. -/
def Finished (state : MachineState) : Prop := state.pc = 0x1cb8 ∨ state.pc = 0x1cc4

private theorem leaf_compare {groups : List Nat} {state : MachineState} {node dest : Nat}
    (position : CapPosition groups state node dest) (bounded : node < 512) :
    BitVec.ult (state.getReg .x6) (state.getReg .x27) = decide (node < 256) := by
  rw [position.nodeWord, position.context.capLeavesWord, BitVec.ult_eq_decide]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : node < 2 ^ 64)]
  all_goals rfl

/-- A marked leaf emits no bytes and goes straight to the advance label. -/
theorem cap_prune_step (k : Nat) (hk : k < 9) (groups : List Nat) (state : MachineState) (node dest : Nat)
    (position : CapPosition groups state node dest) (span : CapSpan node 0)
    (pc : state.pc = chainKnownPC k) :
    RunsOpeningBlock state (cursorKnownPrefix k state 1) 1 ∧
    (cursorKnownPrefix k state 1).pc = 0x1cb8 ∧
    CapPosition groups (cursorKnownPrefix k state 1) node dest ∧
    (cursorKnownPrefix k state 1).mem = state.mem := by
  have leaf := cap_span_is_leaf node span
  have bounded := (cap_span_node node 0 span).2
  have comparison : BitVec.ult (state.getReg .x6) (state.getReg .x27) = false := by
    rw [leaf_compare position bounded]
    simp [show ¬ node < 256 by omega]
  have next := cursor_prune_post k hk state pc comparison
  refine ⟨fun fuel coins => execute_cursor_prune k hk _ pc fuel coins, ?_⟩
  rw [next]
  exact ⟨rfl, ⟨context_memory position.context (fun _ _ => rfl) rfl,
    position.nodeWord, position.destWord, position.table⟩, rfl⟩

/-- A marked internal node descends to the left child, falling into the next lookup copy. -/
theorem cap_descend_step (k : Nat) (hk : k < 9) (groups : List Nat) (state : MachineState) (node height dest : Nat)
    (position : CapPosition groups state node dest) (span : CapSpan node (height + 1))
    (pc : state.pc = chainKnownPC k) :
    RunsOpeningBlock state (cursorKnownPrefix k state 2) 2 ∧
    (cursorKnownPrefix k state 2).pc = chainPC (k+1) ∧
    CapPosition groups (cursorKnownPrefix k state 2) (2 * node) dest ∧
    (cursorKnownPrefix k state 2).mem = state.mem := by
  have internal := cap_span_is_internal node height span
  have bounded := (cap_span_node node (height+1) span).2
  have comparison : BitVec.ult (state.getReg .x6) (state.getReg .x27) = true := by
    rw [leaf_compare position bounded]
    simp [internal]
  have ⟨target, nodeAfter, regsAfter, memAfter⟩ := cursor_descend_post k hk state pc comparison
  refine ⟨fun fuel coins => execute_cursor_descend k hk _ pc fuel coins comparison, target, ⟨?_, ?_, ?_, ?_⟩, memAfter⟩
  · apply context_memory position.context _ memAfter
    intro r member
    have notNode : r ≠ .x6 := by intro same; subst r; simp at member
    exact regsAfter r notNode
  · rw [nodeAfter, position.nodeWord, BitVec.shiftLeft_eq_mul_twoPow]
    change BitVec.ofNat 64 node * BitVec.ofNat 64 2 = _
    rw [← BitVec.ofNat_mul, Nat.mul_comm node]
  · exact (regsAfter .x21 (by decide)).trans position.destWord
  · exact (regsAfter .x17 (by decide)).trans position.table

theorem node_parity_word (node : Nat) (bounded : node < 512) :
    (BitVec.ofNat 64 node &&& 1#64) = 0#64 ↔ node % 2 = 0 := by
  have lowBits : (BitVec.ofNat 64 node &&& 1#64) = BitVec.ofNat 64 (node % 2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : node < 2 ^ 64)]
    have small : node % 2 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt small]
    exact Nat.and_two_pow_sub_one_eq_mod _ 1
  rw [lowBits]
  constructor
  · exact nat_address_injective (left := node%2) (right := 0) (by omega) (by decide)
  · intro h
    rw [h]

/-- The two parity tests (advance label or parent test), as one two-cycle step. -/
theorem finished_test (state : MachineState) (finished : Finished state) :
    ∃ after, RunsOpeningBlock state after 2 ∧
      after.pc = (if (state.getReg .x6 &&& 1#64) = 0#64 then 0x1ccc else 0x1cc0) ∧
      after.getReg .x6 = state.getReg .x6 ∧
      (∀ r, r ≠ .x6 → r ≠ .x7 → after.getReg r = state.getReg r) ∧ after.mem = state.mem := by
  rcases finished with pc | pc
  · exact ⟨_, fun fuel coins => execute_advance_test state pc fuel coins, advance_test_target state pc,
      advance_test_x6 state, advance_test_register state, advance_test_mem state⟩
  · exact ⟨_, fun fuel coins => execute_parent_test state pc fuel coins, parent_test_target state pc,
      parent_test_x6 state, advance_parent_register state, advance_parent_mem state⟩

private theorem moved_position {groups : List Nat} {before after : MachineState} {node dest : Nat}
    (position : CapPosition groups before node dest)
    (regs : ∀ r, r ≠ .x6 → r ≠ .x7 → after.getReg r = before.getReg r)
    (memory : after.mem = before.mem) (newNode : Nat)
    (nodeWord : after.getReg .x6 = BitVec.ofNat 64 newNode) :
    CapPosition groups after newNode dest := by
  refine ⟨?_, nodeWord, (regs .x21 (by decide) (by decide)).trans position.destWord,
    (regs .x17 (by decide) (by decide)).trans position.table⟩
  apply context_memory position.context _ memory
  intro r member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;> exact regs _ (by decide) (by decide)

/-- A finished left child steps to its right sibling and enters the first lookup copy. -/
theorem finish_left (groups : List Nat) (state : MachineState) (parent dest : Nat)
    (positive : 0 < parent) (bounded : 2 * parent < 512)
    (position : CapPosition groups state (2 * parent) dest) (finished : Finished state) :
    ∃ after, RunsOpeningBlock state after 4 ∧ after.pc = chainPC 0 ∧
      CapPosition groups after (2 * parent + 1) dest ∧ after.mem = state.mem := by
  obtain ⟨tested, run, target, node6, regs, memory⟩ := finished_test state finished
  have evenTest : (state.getReg .x6 &&& 1#64) = 0#64 := by
    rw [position.nodeWord]; exact (node_parity_word _ bounded).mpr (by omega)
  have zeroPC : tested.pc = 0x1ccc := by rw [target, if_pos evenTest]
  have nonzero : tested.getReg .x6 ≠ 0#64 := by
    rw [node6, position.nodeWord]
    intro zero
    have := nat_address_injective (left := 2*parent) (right := 0) (by omega) (by decide) zero
    omega
  let checked := advancePrefix tested 5 1
  have checkedPC : checked.pc = BitVec.ofNat 64 (4096+4*1391) := by
    rw [zero_test_target tested zeroPC, if_neg nonzero]
  have ⟨rightPC, rightNode, rightRegs, rightMem⟩ := right_step_post checked checkedPC
  refine ⟨rightStep checked, (run.next (fun fuel coins => execute_zero_test tested zeroPC fuel coins)).next
      (fun fuel coins => execute_right_step checked checkedPC fuel coins), rightPC, ?_, ?_⟩
  · apply moved_position position _ _ (2*parent+1)
    · rw [rightNode, zero_test_x6, node6, position.nodeWord]
      exact (BitVec.ofNat_add (n := 64) (2*parent) 1).symm
    · intro r a b
      rw [rightRegs r a, advance_zero_register tested r a b, regs r a b]
    · rw [rightMem, advance_zero_mem, memory]
  · rw [rightMem, advance_zero_mem, memory]

theorem parent_word (parent : Nat) (bounded : 2 * parent + 1 < 512) :
    BitVec.ofNat 64 (2*parent+1) >>> 1 = BitVec.ofNat 64 parent := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : 2*parent+1 < 2^64), Nat.mod_eq_of_lt (by omega : parent < 2^64)]
  omega

/-- A finished right child shifts to its parent, which is then finished at the parent test. -/
theorem finish_right (groups : List Nat) (state : MachineState) (parent dest : Nat)
    (bounded : 2 * parent + 1 < 512)
    (position : CapPosition groups state (2 * parent + 1) dest) (finished : Finished state) :
    ∃ after, RunsOpeningBlock state after 3 ∧ after.pc = 0x1cc4 ∧
      CapPosition groups after parent dest ∧ after.mem = state.mem := by
  obtain ⟨tested, run, target, node6, regs, memory⟩ := finished_test state finished
  have oddTest : (state.getReg .x6 &&& 1#64) ≠ 0#64 := by
    rw [position.nodeWord]
    intro h
    have := (node_parity_word _ bounded).mp h
    omega
  have shiftPC : tested.pc = 0x1cc0 := by rw [target, if_neg oddTest]
  refine ⟨advancePrefix tested 2 1, run.next (fun fuel coins => execute_advance_shift tested shiftPC fuel coins),
    advance_shift_pc tested shiftPC, ?_, ?_⟩
  · apply moved_position position _ _ parent
    · rw [advance_shift_value, node6, position.nodeWord]
      exact parent_word parent bounded
    · intro r a b
      rw [advance_shift_register tested r a b, regs r a b]
    · rw [advance_shift_mem, memory]
  · rw [advance_shift_mem, memory]

end TwoPermutationPrototype.QuadOpening
