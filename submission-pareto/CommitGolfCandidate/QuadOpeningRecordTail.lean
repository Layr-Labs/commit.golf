import CommitGolfCandidate.QuadOpeningSibling
import CommitGolfCandidate.QOpeningRecordTail
import CommitGolfCandidate.QuadByteMarks

/-! # The record tail, inlined at the end of every chain

Chain `b` ends at word `chainHead b 12` with
`addi x21,x21,570; sb x23,2040(x6); addi x8,x8,8; beq x8,x18,stub`. The cap marks are bytes at
`markBase = 2040`, the store's immediate, so the mark address is `x6 + 2040`.
If records remain it falls through into the chain of the next record's class `(b+1) % 4`, except
that the last chain in the layout (class 3) jumps back to chain 0. When the batch is finished the
branch goes to a one-word stub (`jal` to the unrolled mark sweep, word 2877). -/

namespace TwoPermutationPrototype.QuadOpening
set_option maxRecDepth 4096
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64 OracleComp

attribute [local simp] QOpening.getReg_setReg QOpening.getReg_setMem

@[local simp] theorem tail_pc_setPC (state : MachineState) (pc : Word) :
    (state.setPC pc).pc = pc := rfl

@[local simp] theorem tail_zero (state : MachineState) : state.getReg .x0 = 0#64 := rfl

@[local simp] private theorem mem_setReg (s : MachineState) (r : Reg) (w : Word) :
    (s.setReg r w).mem = s.mem := by cases r <;> rfl

@[local simp] private theorem mem_setPC (s : MachineState) (w : Word) :
    (s.setPC w).mem = s.mem := rfl

@[local simp] private theorem mem_setMem (s : MachineState) (address value : Word) :
    (s.setMem address value).mem =
      fun atAddress => if atAddress = address then value else s.mem atAddress := by
  funext atAddress
  simp [MachineState.setMem]

open QOpening (recordMarkAddress)

/-- The exit stub chain `b`'s branch reaches: the word before chain 0 for class 0, the word after
the last chain otherwise. -/
def stubWord (b : Nat) : Nat := if b = 0 then 1393 else 2876

def stubJump (b : Nat) : BitVec 21 := BitVec.ofNat 21 (2^21+4*2877-4*stubWord b)

def tailBranch (b : Nat) : BitVec 13 := BitVec.ofNat 13 (2^13+4*stubWord b-4*(chainHead b 12+3))

/-- The class whose chain the layout places last; it jumps back to chain 0. -/
def wrapClass : Nat := 3

def wrapJump : BitVec 21 := BitVec.ofNat 21 (2^21+4*at4 nonceWord 0-4*(chainHead wrapClass 12+4))

def recordTailInstructions (b : Nat) : List Instr :=
  [.ADDI .x21 .x21 570, .SB .x6 .x23 2040, .ADDI .x8 .x8 8, .BEQ .x8 .x18 (tailBranch b)]

/-- The tail's mark byte: the marks sit at `markBase = 2040`, the store's immediate. -/
def tailMarkAddress (state : MachineState) : Word := state.getReg .x6 + 2040#64

theorem tail_mark_address (state : MachineState) (group : Nat)
    (position : state.getReg .x6 = BitVec.ofNat 64 group) :
    tailMarkAddress state = BitVec.ofNat 64 (QOpening.markBase + group) := by
  rw [tailMarkAddress, position]
  change BitVec.ofNat 64 group + BitVec.ofNat 64 2040 = _
  rw [← BitVec.ofNat_add, QOpening.markBase]
  congr 1
  omega

@[local simp] private theorem setByte_setReg_mem (s : MachineState) (r : Reg) (w : Word) (a : Word) (b : BitVec 8) :
    ((s.setReg r w).setByte a b).mem = (s.setByte a b).mem := by
  cases r <;> rfl

@[local simp] private theorem setByte_setPC_mem (s : MachineState) (p : Word) (a : Word) (b : BitVec 8) :
    ((s.setPC p).setByte a b).mem = (s.setByte a b).mem := rfl

@[local simp] private theorem getReg_setByte (s : MachineState) (r : Reg) (a : Word) (b : BitVec 8) :
    (s.setByte a b).getReg r = s.getReg r := by
  simp [MachineState.setByte]

@[local simp] private theorem setPC_setByte_mem (s : MachineState) (p : Word) (a : Word) (b : BitVec 8) :
    ((s.setByte a b).setPC p).mem = (s.setByte a b).mem := rfl

def recordTailPrefix (b : Nat) (state : MachineState) (count : Nat) : MachineState :=
  ((recordTailInstructions b).take count).foldl execInstrBr state

set_option maxRecDepth 100000 in
private theorem record_tail_decoded : ∀ (b : Fin 4) (i : Fin 4),
    (openingImage.code[chainHead b 12 + i.val]?).bind QOpening.decodeBase =
      some ((recordTailInstructions b)[i.val]?.getD .EBREAK) := by
  decide

set_option maxRecDepth 100000 in
theorem tail_facts : ∀ b : Fin 4,
    chainHead b 12+4 < 3521 ∧ stubWord b < 3521 ∧
    BitVec.ofNat 64 (4096+4*(chainHead b 12+3)) + signExtend13 (tailBranch b) =
      BitVec.ofNat 64 (4096+4*stubWord b) ∧
    Decodes (stubWord b) (.JAL .x0 (stubJump b)) ∧
    BitVec.ofNat 64 (4096+4*stubWord b) + signExtend21 (stubJump b) = 0x3cf4 ∧
    (b.val ≠ wrapClass → chainHead b 12+4 = at4 nonceWord ((b.val+1)%4)) := by
  decide

set_option maxRecDepth 100000 in
theorem wrap_facts :
    Decodes (chainHead wrapClass 12+4) (.JAL .x0 wrapJump) ∧ chainHead wrapClass 12+4 < 3521 ∧
    BitVec.ofNat 64 (4096+4*(chainHead wrapClass 12+4)) + signExtend21 wrapJump =
      BitVec.ofNat 64 (4096+4*at4 nonceWord 0) := by
  decide

private theorem record_tail_prefix_succ (b : Nat) (state : MachineState) (i : Nat) (bounded : i < 4) :
    recordTailPrefix b state (i + 1) =
      execInstrBr (recordTailPrefix b state i) ((recordTailInstructions b)[i]?.getD .EBREAK) := by
  have inside : i < (recordTailInstructions b).length := by
    change i < 4; omega
  rw [recordTailPrefix, recordTailPrefix, List.take_succ_eq_append_getElem inside,
    List.foldl_append, List.getElem?_eq_getElem inside]
  rfl

private theorem record_tail_ordinary (b : Nat) (state : MachineState) (i : Fin 4)
    (valid : memoryArgumentsValid state ((recordTailInstructions b)[i.val]?.getD .EBREAK) = true) :
    ordinaryStep state (.base ((recordTailInstructions b)[i.val]?.getD .EBREAK)) =
      some (execInstrBr state ((recordTailInstructions b)[i.val]?.getD .EBREAK)) := by
  fin_cases i <;> simp [recordTailInstructions, QOpening.recordTailInstructions] at valid ⊢ <;>
    exact ite_eq_left valid

private theorem pc_offset (start i : Nat) :
    BitVec.ofNat 64 (4096+4*start) + BitVec.ofNat 64 (4*i) = BitVec.ofNat 64 (4096+4*(start+i)) := by
  rw [← BitVec.ofNat_add]; congr 1; omega

/-- Bump the destination to the next record, mark the current cap group, advance the ordinal, and
branch out if the batch is done. -/
theorem execute_record_tail (b : Fin 4) (state : MachineState)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*chainHead b 12)) (fuel : Nat)
    (allowCoins : Bool) (markAccess : accessValid (tailMarkAddress state) 1 = true) :
    execute openingImage (4 + fuel) state allowCoins =
      (do let result ← execute openingImage fuel (recordTailPrefix b state 4) allowCoins
          return result.charge 4 0) := by
  have small := (tail_facts b).1
  apply execute_unit_steps (states := recordTailPrefix b state)
  intro i bounded
  refine ⟨.base ((recordTailInstructions b)[i]?.getD .EBREAK), ?_, ?_, ?_⟩
  · apply packed_fetch_base _ (chainHead b 12+i) _ (by omega) _ (record_tail_decoded b ⟨i, by omega⟩)
    rw [← pc_offset]
    interval_cases i <;> simp [recordTailPrefix, recordTailInstructions, QOpening.recordTailInstructions,
      execInstrBr, pc, BitVec.add_assoc]
  · rw [record_tail_prefix_succ b state i (by omega)]
    apply record_tail_ordinary _ _ ⟨i, by omega⟩
    simp only [tailMarkAddress] at markAccess
    interval_cases i <;>
      simp [memoryArgumentsValid, memAccess, recordTailPrefix, recordTailInstructions,
        QOpening.recordTailInstructions, execInstrBr, signExtend12, markAccess]
  · interval_cases i <;> rfl

theorem record_tail_post (b : Fin 4) (state : MachineState)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*chainHead b 12)) :
    let after := recordTailPrefix b state 4
    after.mem = (state.setByte (tailMarkAddress state) ((state.getReg .x23).truncate 8)).mem ∧
    after.getReg .x8 = state.getReg .x8 + 8#64 ∧
    after.getReg .x18 = state.getReg .x18 ∧
    after.getReg .x21 = state.getReg .x21 + BitVec.ofNat 64 570 ∧
    (∀ reg, reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x21 → after.getReg reg = state.getReg reg) ∧
    after.pc = if state.getReg .x8 + 8#64 = state.getReg .x18
      then BitVec.ofNat 64 (4096+4*stubWord b) else BitVec.ofNat 64 (4096+4*(chainHead b 12+4)) := by
  have facts := tail_facts b
  have at5 : state.pc + 12#64 = BitVec.ofNat 64 (4096+4*(chainHead b 12+3)) := by
    rw [pc, show (12#64 : Word) = BitVec.ofNat 64 (4*3) from rfl, pc_offset]
  have at6 : state.pc + 16#64 = BitVec.ofNat 64 (4096+4*(chainHead b 12+4)) := by
    rw [pc, show (16#64 : Word) = BitVec.ofNat 64 (4*4) from rfl, pc_offset]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases done : state.getReg .x8 + 8#64 = state.getReg .x18 <;>
      simp [recordTailPrefix, recordTailInstructions, QOpening.recordTailInstructions, execInstrBr,
        tailMarkAddress, signExtend12, done]
  · by_cases done : state.getReg .x8 + 8#64 = state.getReg .x18 <;>
      simp [recordTailPrefix, recordTailInstructions, QOpening.recordTailInstructions, execInstrBr,
        signExtend12, done]
  · by_cases done : state.getReg .x8 + 8#64 = state.getReg .x18 <;>
      simp [recordTailPrefix, recordTailInstructions, QOpening.recordTailInstructions, execInstrBr,
        signExtend12, done]
  · by_cases done : state.getReg .x8 + 8#64 = state.getReg .x18 <;>
      simp [recordTailPrefix, recordTailInstructions, QOpening.recordTailInstructions, execInstrBr,
        signExtend12, done] <;> rfl
  · intro reg a c d
    by_cases done : state.getReg .x8 + 8#64 = state.getReg .x18 <;>
      simp [recordTailPrefix, recordTailInstructions, QOpening.recordTailInstructions, execInstrBr,
        signExtend12, done, Ne.symm a, Ne.symm c, Ne.symm d]
  · by_cases done : state.getReg .x8 + 8#64 = state.getReg .x18
    · rw [if_pos done, ← facts.2.2.1, ← at5]
      simp [recordTailPrefix, recordTailInstructions, QOpening.recordTailInstructions, execInstrBr,
        signExtend12, done, BitVec.add_assoc]
    · rw [if_neg done, ← at6]
      simp [recordTailPrefix, recordTailInstructions, QOpening.recordTailInstructions, execInstrBr,
        signExtend12, done, BitVec.add_assoc]

/-- A single `jal x0` step. -/
theorem execute_jump (state : MachineState) (word : Nat) (offset : BitVec 21) (target : Word)
    (small : word < 3521) (pc : state.pc = BitVec.ofNat 64 (4096+4*word))
    (decoded : Decodes word (.JAL .x0 offset))
    (lands : BitVec.ofNat 64 (4096+4*word) + signExtend21 offset = target) :
    RunsOpeningBlock state (state.setPC target) 1 := by
  intro fuel allowCoins
  have fetched := packed_fetch_base state word (.JAL .x0 offset) small pc decoded
  have step : ordinaryStep state (.base (.JAL .x0 offset)) = some (state.setPC target) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, pc, lands, MachineState.setReg]
  rw [Nat.add_comm 1 fuel, execute_ordinary_step _ _ _ _ _ _ fetched step]
  rfl

end TwoPermutationPrototype.QuadOpening
