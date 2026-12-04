import CommitGolfCandidate.QuadOpeningFields
import CommitGolfCandidate.QuadByteMarks

/-! # The cap cursor

The stackless cap walk visits nodes in pre-order.

* **Lookup chain.** The lookup is unrolled into nine identical copies `C₀..C₈` at words
  `1339 + 4k`. The cap marks are bytes at `markBase = 2040`, the load's immediate, so each copy
  runs `lbu x28,2040(x6); beq x28,x0,emit; bgeu x6,x27,advance; slli x6,x6,1`, and a marked
  internal node descends by falling through into the next copy.
* **Finishing a node.** A finished node is either at the advance label (word 761) or at the parent
  test (word 764), with `x6` holding the node:
  - an even node (a left child) steps right: `bne x6,x0` jumps to word 1338 (`addi x6,x6,1`),
    which falls into `C₀`;
  - an odd node (a right child) shifts to its parent and lands on the parent test again.
  - Node 0, reached only after the root, falls out to the exit jump. -/

namespace TwoPermutationPrototype.QuadOpening
set_option maxRecDepth 4096
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64 OracleComp

attribute [local simp] QOpening.getReg_setReg QOpening.getReg_setMem

@[local simp] private theorem cursor_pc_setPC (state : MachineState) (pc : Word) :
    (state.setPC pc).pc = pc := rfl

@[local simp] private theorem cursor_zero (state : MachineState) : state.getReg .x0 = 0#64 := rfl

@[local simp] private theorem cursor_mem_setReg (state : MachineState) (reg : Reg) (word : Word) :
    (state.setReg reg word).mem = state.mem := by cases reg <;> rfl

@[local simp] private theorem cursor_mem_setPC (state : MachineState) (pc : Word) :
    (state.setPC pc).mem = state.mem := rfl

@[local simp] private theorem ofNat_add_four (n : Nat) :
    BitVec.ofNat 64 n + 4#64 = BitVec.ofNat 64 (n+4) := (BitVec.ofNat_add n 4).symm

def chainWord (k : Nat) : Nat := 1339 + 4*k

def chainPC (k : Nat) : Word := BitVec.ofNat 64 (4096+4*chainWord k)

def chainKnownPC (k : Nat) : Word := BitVec.ofNat 64 (4096+4*(chainWord k+2))

def emitBranch (k : Nat) : BitVec 13 := BitVec.ofNat 13 (8192+4*725-4*(chainWord k+1))

def pruneBranch (k : Nat) : BitVec 13 := BitVec.ofNat 13 (8192+4*761-4*(chainWord k+2))

def visitCode (k : Nat) : List Instr :=
  [.LBU .x28 .x6 2040, .BEQ .x28 .x0 (emitBranch k),
   .BGEU .x6 .x27 (pruneBranch k), .SLLI .x6 .x6 1]

def cursorMarkAddress (state : MachineState) : Word :=
  state.getReg .x6 + 2040#64

/-- The looked-up mark: the zero-extended byte the `lbu` reads. -/
def cursorMark (state : MachineState) : Word :=
  (state.getByte (cursorMarkAddress state)).zeroExtend 64

def cursorVisitPrefix (k : Nat) (state : MachineState) (count : Nat) : MachineState :=
  ((visitCode k).take count).foldl execInstrBr state

def cursorKnownPrefix (k : Nat) (state : MachineState) (count : Nat) : MachineState :=
  (((visitCode k).drop 2).take count).foldl execInstrBr state

set_option maxRecDepth 20000 in
theorem chain_decode (k : Nat) (hk : k < 9) (i : Nat) (hi : i < 4) :
    (openingImage.code[chainWord k + i]?).bind QOpening.decodeBase =
      some ((visitCode k)[i]?.getD .EBREAK) := by
  interval_cases k <;> interval_cases i <;> rfl

private theorem visit_succ (k : Nat) (state : MachineState) (i : Nat) (bounded : i < 2) :
    cursorVisitPrefix k state (i + 1) =
      execInstrBr (cursorVisitPrefix k state i) ((visitCode k)[i]?.getD .EBREAK) := by
  have inside : i < (visitCode k).length := by
    change i < 4
    omega
  rw [cursorVisitPrefix, cursorVisitPrefix, List.take_succ_eq_append_getElem inside,
    List.foldl_append, List.getElem?_eq_getElem inside]
  rfl

/-- Lookup of the current cap mark and the branch to output or to the known-mark block. -/
theorem execute_cursor_visit (k : Nat) (hk : k < 9) (state : MachineState) (pc : state.pc = chainPC k)
    (fuel : Nat) (allowCoins : Bool)
    (valid : accessValid (cursorMarkAddress state) 1 = true) :
    execute openingImage (2 + fuel) state allowCoins =
      (do let result ← execute openingImage fuel (cursorVisitPrefix k state 2) allowCoins
          return result.charge 2 0) := by
  apply execute_unit_steps (states := cursorVisitPrefix k state)
  intro i bounded
  refine ⟨.base ((visitCode k)[i]?.getD .EBREAK), ?_, ?_, ?_⟩
  · apply packed_fetch_base _ (chainWord k + i) _ (by unfold chainWord; omega) _
      (chain_decode k hk i (by omega))
    unfold chainPC at pc
    interval_cases i <;> simp [cursorVisitPrefix, visitCode, execInstrBr, pc] <;> congr 1
  · rw [visit_succ k state i bounded]
    simp only [cursorMarkAddress] at valid
    interval_cases i <;>
      simp [ordinaryStep, memoryArgumentsValid, memAccess, cursorVisitPrefix, visitCode,
        execInstrBr, signExtend12, valid]
  · interval_cases i <;> rfl

theorem cursor_visit_pc (k : Nat) (hk : k < 9) (state : MachineState) (pc : state.pc = chainPC k) :
    (cursorVisitPrefix k state 2).pc =
      if cursorMark state = 0#64 then 0x1b54 else chainKnownPC k := by
  unfold chainPC at pc
  unfold chainKnownPC
  by_cases mark : cursorMark state = 0#64 <;>
    simp [cursorMark, cursorMarkAddress] at mark ⊢ <;>
    interval_cases k <;>
    simp [cursorVisitPrefix, visitCode, emitBranch, chainWord, execInstrBr, signExtend12, signExtend13,
      pc, mark] <;> decide

theorem cursor_visit_memory (k : Nat) (state : MachineState) :
    (cursorVisitPrefix k state 2).mem = state.mem := by
  by_cases zero : cursorMark state = 0#64 <;>
    simp [cursorMark, cursorMarkAddress] at zero <;>
    simp [cursorVisitPrefix, visitCode, execInstrBr, signExtend12, zero]

theorem cursor_visit_register (k : Nat) (state : MachineState) (r : Reg) (a : r ≠ .x7) (b : r ≠ .x28) :
    (cursorVisitPrefix k state 2).getReg r = state.getReg r := by
  by_cases zero : cursorMark state = 0#64 <;>
    simp [cursorMark, cursorMarkAddress] at zero <;>
    simp [cursorVisitPrefix, visitCode, execInstrBr, signExtend12, zero, Ne.symm a, Ne.symm b]

/-- An occupied internal cap node descends to its left child and falls into the next copy. -/
theorem execute_cursor_descend (k : Nat) (hk : k < 9) (state : MachineState) (pc : state.pc = chainKnownPC k)
    (fuel : Nat) (allowCoins : Bool)
    (inside : BitVec.ult (state.getReg .x6) (state.getReg .x27) = true) :
    execute openingImage (2 + fuel) state allowCoins =
      (do let result ← execute openingImage fuel (cursorKnownPrefix k state 2) allowCoins
          return result.charge 2 0) := by
  apply execute_unit_steps (states := cursorKnownPrefix k state)
  intro i bounded
  refine ⟨.base (((visitCode k).drop 2)[i]?.getD .EBREAK), ?_, ?_, ?_⟩
  · apply packed_fetch_base _ (chainWord k + 2 + i) _ (by unfold chainWord; omega)
    · unfold chainKnownPC at pc
      interval_cases i
      · simpa [cursorKnownPrefix] using pc
      · interval_cases k <;>
          simp [cursorKnownPrefix, visitCode, pruneBranch, chainWord, execInstrBr, signExtend13, pc, inside] <;> decide
    · have := chain_decode k hk (2+i) (by omega)
      rw [show chainWord k + 2 + i = chainWord k + (2+i) by omega, this]
      interval_cases i <;> rfl
  · interval_cases i <;> rfl
  · interval_cases i <;> rfl

theorem cursor_descend_post (k : Nat) (hk : k < 9) (state : MachineState) (pc : state.pc = chainKnownPC k)
    (inside : BitVec.ult (state.getReg .x6) (state.getReg .x27) = true) :
    let next := cursorKnownPrefix k state 2
    next.pc = chainPC (k+1) ∧ next.getReg .x6 = state.getReg .x6 <<< 1 ∧
    (∀ r, r ≠ .x6 → next.getReg r = state.getReg r) ∧ next.mem = state.mem := by
  unfold chainKnownPC at pc
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold chainPC
    interval_cases k <;>
      simp [cursorKnownPrefix, visitCode, pruneBranch, chainWord, execInstrBr, signExtend13, pc, inside] <;> decide
  · simp [cursorKnownPrefix, visitCode, execInstrBr, signExtend13, inside]
  · intro r h
    simp [cursorKnownPrefix, visitCode, execInstrBr, signExtend13, inside, Ne.symm h]
  · simp [cursorKnownPrefix, visitCode, execInstrBr, signExtend13, inside]

/-- An occupied cap leaf goes directly to the advance block in one cycle. -/
theorem execute_cursor_prune (k : Nat) (hk : k < 9) (state : MachineState) (pc : state.pc = chainKnownPC k)
    (fuel : Nat) (allowCoins : Bool) :
    execute openingImage (1 + fuel) state allowCoins =
      (do let result ← execute openingImage fuel (cursorKnownPrefix k state 1) allowCoins
          return result.charge 1 0) := by
  apply execute_unit_steps (states := cursorKnownPrefix k state)
  intro i bounded
  have zero : i = 0 := by omega
  subst i
  refine ⟨.base (.BGEU .x6 .x27 (pruneBranch k)), ?_, rfl, rfl⟩
  apply packed_fetch_base _ (chainWord k + 2) _ (by unfold chainWord; omega)
  · simpa [cursorKnownPrefix, chainKnownPC] using pc
  · exact chain_decode k hk 2 (by omega)

theorem cursor_prune_post (k : Nat) (hk : k < 9) (state : MachineState) (pc : state.pc = chainKnownPC k)
    (leaf : BitVec.ult (state.getReg .x6) (state.getReg .x27) = false) :
    cursorKnownPrefix k state 1 = state.setPC 0x1be4 := by
  unfold chainKnownPC at pc
  interval_cases k <;>
    simp [cursorKnownPrefix, visitCode, pruneBranch, chainWord, execInstrBr, signExtend13, pc, leaf] <;> decide

/-! ## The advance block (words 761..821) and the right step (word 1338) -/

def advanceCode : List Instr :=
  [.ANDI .x7 .x6 1, .BEQ .x7 .x0 16, .SRLI .x6 .x6 1, .ANDI .x7 .x6 1,
   .BNE .x7 .x0 8184, .BNE .x6 .x0 2288, .JAL .x0 8]

set_option maxRecDepth 20000 in
theorem advance_decode (i : Nat) (hi : i < 7) :
    (openingImage.code[761 + i]?).bind QOpening.decodeBase = some (advanceCode[i]?.getD .EBREAK) := by
  interval_cases i <;> rfl

theorem right_decode :
    (openingImage.code[1338]?).bind QOpening.decodeBase = some (.ADDI .x6 .x6 1) := by rfl

/-- Run the advance instructions `index ..< index+count` (no other code in between). -/
def advancePrefix (state : MachineState) (index count : Nat) : MachineState :=
  ((advanceCode.drop index).take count).foldl execInstrBr state

/-- Straight-line advance instructions: each one's predecessor falls through. -/
private theorem execute_advance_run (state : MachineState) (index count : Nat) (fuel : Nat)
    (allowCoins : Bool) (bounded : index + count ≤ 7)
    (pcs : ∀ i < count, (advancePrefix state index i).pc = BitVec.ofNat 64 (4096 + 4 * (761 + index + i))) :
    execute openingImage (count + fuel) state allowCoins =
      (do let result ← execute openingImage fuel (advancePrefix state index count) allowCoins
          return result.charge count 0) := by
  apply execute_unit_steps (states := advancePrefix state index)
  intro i hi
  refine ⟨.base ((advanceCode.drop index)[i]?.getD .EBREAK), ?_, ?_, ?_⟩
  · apply packed_fetch_base _ (761 + index + i) _ (by omega) (pcs i hi)
    rw [show 761 + index + i = 761 + (index + i) by omega, advance_decode (index+i) (by omega),
      List.getElem?_drop]
  · have inside : i < (advanceCode.drop index).length := by simp [advanceCode]; omega
    have succ : advancePrefix state index (i+1) =
        execInstrBr (advancePrefix state index i) ((advanceCode.drop index)[i]?.getD .EBREAK) := by
      rw [advancePrefix, advancePrefix, List.take_succ_eq_append_getElem inside, List.foldl_append,
        List.getElem?_eq_getElem inside]
      rfl
    rw [succ, List.getElem?_drop]
    have ordinary : ∀ j < 7, ∀ s : MachineState, ordinaryStep s (.base (advanceCode[j]?.getD .EBREAK)) =
        some (execInstrBr s (advanceCode[j]?.getD .EBREAK)) := by
      intro j hj s
      interval_cases j <;> rfl
    exact ordinary (index+i) (by omega) _
  · have cost : ∀ j < 7, instructionCycles (.base (advanceCode[j]?.getD .EBREAK)) = 1 := by
      intro j hj
      interval_cases j <;> rfl
    simpa [List.getElem?_drop] using cost (index+i) (by omega)

/-- The right step: `addi x6,x6,1` at word 1338, falling into `C₀`. -/
def rightStep (state : MachineState) : MachineState := execInstrBr state (.ADDI .x6 .x6 1)

theorem execute_right_step (state : MachineState) (pc : state.pc = BitVec.ofNat 64 (4096+4*1338))
    (fuel : Nat) (allowCoins : Bool) :
    execute openingImage (1 + fuel) state allowCoins =
      (do let result ← execute openingImage fuel (rightStep state) allowCoins
          return result.charge 1 0) := by
  have fetched := packed_fetch_base state 1338 (.ADDI .x6 .x6 1) (by decide) pc right_decode
  rw [Nat.add_comm 1 fuel, execute_ordinary_step _ _ _ _ _ _ fetched rfl]
  rfl

theorem right_step_post (state : MachineState) (pc : state.pc = BitVec.ofNat 64 (4096+4*1338)) :
    let next := rightStep state
    next.pc = chainPC 0 ∧ next.getReg .x6 = state.getReg .x6 + 1#64 ∧
      (∀ r, r ≠ .x6 → next.getReg r = state.getReg r) ∧ next.mem = state.mem := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [rightStep, execInstrBr, pc, chainPC, chainWord]
  · simp [rightStep, execInstrBr, signExtend12]
  · intro r h
    simp [rightStep, execInstrBr, Ne.symm h]
  · simp [rightStep, execInstrBr]

/-- Parity test at the advance label (761..815). -/
theorem execute_advance_test (state : MachineState) (pc : state.pc = 0x1be4) (fuel : Nat) (allowCoins : Bool) :
    execute openingImage (2 + fuel) state allowCoins =
      (do let result ← execute openingImage fuel (advancePrefix state 0 2) allowCoins
          return result.charge 2 0) := by
  apply execute_advance_run _ 0 2 _ _ (by decide)
  intro i hi
  interval_cases i <;> simp [advancePrefix, advanceCode, execInstrBr, pc]

theorem advance_test_target (state : MachineState) (pc : state.pc = 0x1be4) :
    (advancePrefix state 0 2).pc =
      if (state.getReg .x6 &&& 1#64) = 0#64 then 0x1bf8 else 0x1bec := by
  by_cases even : (state.getReg .x6 &&& 1#64) = 0#64 <;>
    simp [advancePrefix, advanceCode, execInstrBr, signExtend12, signExtend13, pc, even]

/-- The shift to the parent (763). -/
theorem execute_advance_shift (state : MachineState) (pc : state.pc = 0x1bec) (fuel : Nat) (allowCoins : Bool) :
    execute openingImage (1 + fuel) state allowCoins =
      (do let result ← execute openingImage fuel (advancePrefix state 2 1) allowCoins
          return result.charge 1 0) := by
  apply execute_advance_run _ 2 1 _ _ (by decide)
  intro i hi
  interval_cases i <;> simp [advancePrefix, advanceCode, execInstrBr, pc]

/-- The parent test (764..818). -/
theorem execute_parent_test (state : MachineState) (pc : state.pc = 0x1bf0) (fuel : Nat) (allowCoins : Bool) :
    execute openingImage (2 + fuel) state allowCoins =
      (do let result ← execute openingImage fuel (advancePrefix state 3 2) allowCoins
          return result.charge 2 0) := by
  apply execute_advance_run _ 3 2 _ _ (by decide)
  intro i hi
  interval_cases i <;> simp [advancePrefix, advanceCode, execInstrBr, pc]

theorem parent_test_target (state : MachineState) (pc : state.pc = 0x1bf0) :
    (advancePrefix state 3 2).pc =
      if (state.getReg .x6 &&& 1#64) = 0#64 then 0x1bf8 else 0x1bec := by
  by_cases even : (state.getReg .x6 &&& 1#64) = 0#64 <;>
    simp [advancePrefix, advanceCode, execInstrBr, signExtend12, signExtend13, pc, even]

/-- The node-zero test (766). -/
theorem execute_zero_test (state : MachineState) (pc : state.pc = 0x1bf8) (fuel : Nat) (allowCoins : Bool) :
    execute openingImage (1 + fuel) state allowCoins =
      (do let result ← execute openingImage fuel (advancePrefix state 5 1) allowCoins
          return result.charge 1 0) := by
  apply execute_advance_run _ 5 1 _ _ (by decide)
  intro i hi
  interval_cases i <;> simp [advancePrefix, advanceCode, execInstrBr, pc]

theorem zero_test_target (state : MachineState) (pc : state.pc = 0x1bf8) :
    (advancePrefix state 5 1).pc =
      if state.getReg .x6 = 0#64 then 0x1bfc else BitVec.ofNat 64 (4096+4*1338) := by
  by_cases zero : state.getReg .x6 = 0#64 <;>
    simp [advancePrefix, advanceCode, execInstrBr, signExtend13, pc, zero] <;> decide

/-- The exit jump (767). -/
theorem execute_leave_jump (state : MachineState) (pc : state.pc = 0x1bfc) (fuel : Nat) (allowCoins : Bool) :
    execute openingImage (1 + fuel) state allowCoins =
      (do let result ← execute openingImage fuel (advancePrefix state 6 1) allowCoins
          return result.charge 1 0) := by
  apply execute_advance_run _ 6 1 _ _ (by decide)
  intro i hi
  interval_cases i <;> simp [advancePrefix, advanceCode, execInstrBr, pc]

theorem leave_jump_target (state : MachineState) (pc : state.pc = 0x1bfc) :
    (advancePrefix state 6 1).pc = 0x1c04 := by
  simp [advancePrefix, advanceCode, execInstrBr, signExtend21, pc]

theorem advance_test_mem (state : MachineState) :
    (advancePrefix state 0 2).mem = state.mem := by
  by_cases even : (state.getReg .x6 &&& 1#64) = 0#64 <;>
    simp [advancePrefix, advanceCode, execInstrBr, signExtend12, signExtend13, signExtend21, even, MachineState.getReg_setPC]

theorem advance_test_register (state : MachineState) (r : Reg) (a : r ≠ .x6) (b : r ≠ .x7) :
    (advancePrefix state 0 2).getReg r = state.getReg r := by
  by_cases even : (state.getReg .x6 &&& 1#64) = 0#64 <;>
    simp [advancePrefix, advanceCode, execInstrBr, signExtend12, signExtend13, signExtend21, even, Ne.symm a, Ne.symm b]

theorem advance_parent_mem (state : MachineState) :
    (advancePrefix state 3 2).mem = state.mem := by
  by_cases even : (state.getReg .x6 &&& 1#64) = 0#64 <;>
    simp [advancePrefix, advanceCode, execInstrBr, signExtend12, signExtend13, signExtend21, even, MachineState.getReg_setPC]

theorem advance_parent_register (state : MachineState) (r : Reg) (a : r ≠ .x6) (b : r ≠ .x7) :
    (advancePrefix state 3 2).getReg r = state.getReg r := by
  by_cases even : (state.getReg .x6 &&& 1#64) = 0#64 <;>
    simp [advancePrefix, advanceCode, execInstrBr, signExtend12, signExtend13, signExtend21, even, Ne.symm a, Ne.symm b]

theorem advance_shift_mem (state : MachineState) :
    (advancePrefix state 2 1).mem = state.mem := by
  simp [advancePrefix, advanceCode, execInstrBr, signExtend12, signExtend13, signExtend21, MachineState.getReg_setPC]

theorem advance_shift_register (state : MachineState) (r : Reg) (a : r ≠ .x6) (b : r ≠ .x7) :
    (advancePrefix state 2 1).getReg r = state.getReg r := by
  simp [advancePrefix, advanceCode, execInstrBr, signExtend12, signExtend13, signExtend21, Ne.symm a, Ne.symm b]

theorem advance_zero_mem (state : MachineState) :
    (advancePrefix state 5 1).mem = state.mem := by
  by_cases zero : state.getReg .x6 = 0#64 <;>
    simp [advancePrefix, advanceCode, execInstrBr, signExtend12, signExtend13, signExtend21, zero, MachineState.getReg_setPC]

theorem advance_zero_register (state : MachineState) (r : Reg) (a : r ≠ .x6) (b : r ≠ .x7) :
    (advancePrefix state 5 1).getReg r = state.getReg r := by
  by_cases zero : state.getReg .x6 = 0#64 <;>
    simp [advancePrefix, advanceCode, execInstrBr, signExtend12, signExtend13, signExtend21, zero, Ne.symm a, Ne.symm b]

theorem advance_leave_mem (state : MachineState) :
    (advancePrefix state 6 1).mem = state.mem := by
  simp [advancePrefix, advanceCode, execInstrBr, signExtend12, signExtend13, signExtend21, MachineState.getReg_setPC]

theorem advance_leave_register (state : MachineState) (r : Reg) (a : r ≠ .x6) (b : r ≠ .x7) :
    (advancePrefix state 6 1).getReg r = state.getReg r := by
  simp [advancePrefix, advanceCode, execInstrBr, signExtend12, signExtend13, signExtend21, Ne.symm a, Ne.symm b]

theorem advance_shift_value (state : MachineState) :
    (advancePrefix state 2 1).getReg .x6 = state.getReg .x6 >>> 1 := by
  simp [advancePrefix, advanceCode, execInstrBr]

theorem advance_shift_pc (state : MachineState) (pc : state.pc = 0x1bec) :
    (advancePrefix state 2 1).pc = 0x1bf0 := by
  simp [advancePrefix, advanceCode, execInstrBr, pc]

theorem advance_test_x6 (state : MachineState) :
    (advancePrefix state 0 2).getReg .x6 = state.getReg .x6 := by
  by_cases even : (state.getReg .x6 &&& 1#64) = 0#64 <;>
    simp [advancePrefix, advanceCode, execInstrBr, signExtend12, signExtend13, even]

theorem parent_test_x6 (state : MachineState) :
    (advancePrefix state 3 2).getReg .x6 = state.getReg .x6 := by
  by_cases even : (state.getReg .x6 &&& 1#64) = 0#64 <;>
    simp [advancePrefix, advanceCode, execInstrBr, signExtend12, signExtend13, even]

theorem zero_test_x6 (state : MachineState) :
    (advancePrefix state 5 1).getReg .x6 = state.getReg .x6 := by
  by_cases zero : state.getReg .x6 = 0#64 <;>
    simp [advancePrefix, advanceCode, execInstrBr, signExtend13, zero]

end TwoPermutationPrototype.QuadOpening
