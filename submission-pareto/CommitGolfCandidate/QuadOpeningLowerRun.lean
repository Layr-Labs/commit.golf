import CommitGolfCandidate.QuadOpeningNonceRun

namespace TwoPermutationPrototype.QuadOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64
open QOpening (proofBase)

def lowerRun (level : Nat) : Nat → MachineState → MachineState
  | 0, state => state
  | left+1, state =>
    if live : level < 12 then lowerRun (level+1) left (siblingBlock ⟨level,live⟩ state) else state

def lowerCost (ordinal level : Nat) : Nat → Nat
  | 0 => 0
  | left+1 => siblingCost ordinal level+lowerCost ordinal (level+1) left

theorem destination_mono (ordinal : Nat) : Monotone (siblingDestination ordinal) := by
  apply monotone_nat_of_le_succ
  intro level
  unfold siblingDestination
  rw [sibling_offset_next]
  omega

theorem field_outside {before after : MachineState} {source dest size : Nat}
    (copy : ByteCopy before after source dest size) (address : Nat)
    (fit : address < 2^64) (endFit : dest+size ≤ 2^64)
    (outside : address < dest ∨ dest+size ≤ address) :
    after.getByte (BitVec.ofNat 64 address) = before.getByte (BitVec.ofNat 64 address) := by
  apply copy.frame
  intro i inside equal
  have same := QOpening.nat_address_injective fit (by omega) equal
  omega

structure LowerTrace (before after : MachineState) (index : Index) (ordinal first count : Nat) : Prop where
  run : RunsOpeningBlock before after (lowerCost ordinal first count)
  next : ChainCursor after index ordinal (first+count)
  register : ∀ reg, reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x21 → reg ≠ .x31 → reg ≠ .x10 → reg ≠ .x11 →
    after.getReg reg = before.getReg reg
  input : ∀ address < proofBase,
    after.getMem (BitVec.ofNat 64 address) = before.getMem (BitVec.ofNat 64 address)
  frame : ∀ address < 2^64,
    address < siblingDestination ordinal first ∨ siblingDestination ordinal (first+count) ≤ address →
    after.getByte (BitVec.ofNat 64 address) = before.getByte (BitVec.ofNat 64 address)
  fields : ∀ level, first ≤ level → level < first+count → ∀ byte < siblingWidth level,
    after.getByte (BitVec.ofNat 64 (siblingDestination ordinal level+byte)) =
      before.getByte (BitVec.ofNat 64 (siblingAddress index level+byte))

theorem execute_lower (state : MachineState) (index : Index) (ordinal first count : Nat)
    (ordinalBound : ordinal < LENGTH) (limit : first+count ≤ 12)
    (cursor : ChainCursor state index ordinal first) :
    LowerTrace state (lowerRun first count state) index ordinal first count := by
  induction count generalizing first state with
  | zero =>
    refine ⟨?_, by simpa only [lowerRun, Nat.add_zero] using cursor, ?_, ?_, ?_, ?_⟩
    · intro fuel coins
      simp [lowerCost, lowerRun, Execution.charge]
    · intros
      rfl
    · intros
      rfl
    · intros
      rfl
    · intro level lower upper
      omega
  | succ count ih =>
    have live : first < 12 := by omega
    let level : Fin 12 := ⟨first,live⟩
    let middle := siblingBlock level state
    have step := execute_sibling state index ordinal ordinalBound level cursor
    have rest := ih middle (first+1) (by omega) step.next
    have total : first+(count+1) = first+1+count := by omega
    have width : siblingDestination ordinal (first+1) =
        siblingDestination ordinal first+siblingWidth first := by
      simp only [siblingDestination, sibling_offset_next, Nat.add_assoc]
    have levels := destination_mono ordinal
    have endFit := all_record_ends_fit ordinal ordinalBound
    have within (l : Nat) (hl : l ≤ 12) : siblingDestination ordinal l ≤ MEMORY_BYTES := by
      exact (levels hl).trans ((record_end ordinal).le.trans endFit)
    have ram : MEMORY_BYTES < 2^64 := by decide
    have writeEnd := within (first+1) (by omega)
    have writeFit : siblingDestination ordinal first+siblingWidth first ≤ 2^64 := by omega
    have data : ByteCopy state middle (siblingAddress index first) (siblingDestination ordinal first)
        (siblingWidth first) := step.bytes
    simp only [lowerRun, dite_eq_left live]
    have cost : lowerCost ordinal first (count+1) =
        siblingCost ordinal first+lowerCost ordinal (first+1) count := by
      simp only [lowerCost]
    refine ⟨by rw [cost]; exact step.run.next rest.run, by rw [total]; exact rest.next,
      fun reg a b c d e f => (rest.register reg a b c d e f).trans (step.register reg a b c d e f),
      fun address below => (rest.input address below).trans (step.input address below), ?_, ?_⟩
    · intro address fit outside
      rw [total] at outside
      have firstBelow := levels (show first ≤ first+1 by omega)
      have nextBelow := levels (show first+1 ≤ first+1+count by omega)
      exact (rest.frame address fit (outside.imp (by omega) id)).trans
        (field_outside data address fit writeFit (outside.imp id (by omega)))
    · intro l low hi byte valid
      by_cases initial : l = first
      · subst l
        have left : siblingDestination ordinal first+byte < siblingDestination ordinal (first+1) := by omega
        exact (rest.frame _ (by omega) (Or.inl left)).trans (data.copied byte valid)
      · have later := rest.fields l (by omega) (by omega) byte valid
        have srcFit := (all_sibling_copies_fit index ordinal l ordinalBound (by omega)).2.2.1
        have inputBefore : siblingAddress index l+byte < siblingDestination ordinal first := by
          have srcBound := lower_swap_bound index l
          have heapEnd := QOpening.heap_before_nonces
          have nonceEnd := QOpening.nonces_end_at_indices
          have order := QOpening.indices_before_records
          have small : siblingWidth l ≤ 32 := by unfold siblingWidth; split <;> decide
          unfold siblingAddress siblingDestination recordBase
          omega
        exact later.trans (field_outside data _ (by omega) writeFit (Or.inl inputBefore))

/-! ### Leaving the chain

The chain's last two words restore the destination register to the next record
(`addi x21,x21,570`) and jump back to the record tail (word 702). -/

def exitJump (b : Nat) : Instr := .JAL .x0 (BitVec.ofNat 21 (2^21+4*702-4*(chainHead b 12+1)))

def exitAt (pc : Word) : Instr :=
  if pc = BitVec.ofNat 64 (4096+4*(chainHead 0 12+1)) then exitJump 0
  else if pc = BitVec.ofNat 64 (4096+4*(chainHead 1 12+1)) then exitJump 1
  else if pc = BitVec.ofNat 64 (4096+4*(chainHead 2 12+1)) then exitJump 2
  else exitJump 3

def exitBump (s : MachineState) : MachineState := execInstrBr s (.ADDI .x21 .x21 570)

def chainExit (s : MachineState) : MachineState := execInstrBr (exitBump s) (exitAt (exitBump s).pc)

set_option maxRecDepth 100000 in
theorem exit_facts : ∀ b : Fin 4,
    Decodes (chainHead b 12) (.ADDI .x21 .x21 570) ∧
    Decodes (chainHead b 12+1) (exitJump b) ∧ chainHead b 12+1 < 2866 ∧
    exitAt (BitVec.ofNat 64 (4096+4*(chainHead b 12+1))) = exitJump b ∧
    BitVec.ofNat 64 (4096+4*(chainHead b 12+1)) +
      signExtend21 (BitVec.ofNat 21 (2^21+4*702-4*(chainHead b 12+1))) = 0x1af8 := by decide

theorem execute_chain_exit (s : MachineState) (index : Index) (ordinal : Nat)
    (cursor : ChainCursor s index ordinal 12) :
    RunsOpeningBlock s (chainExit s) 2 ∧ (chainExit s).mem = s.mem ∧
      (∀ r, r ≠ .x21 → (chainExit s).getReg r = s.getReg r) ∧
      LowerCursor (chainExit s) index ordinal 12 := by
  let b := chainClass ordinal
  have facts := exit_facts b
  have pc0 : s.pc = BitVec.ofNat 64 (4096+4*chainHead b 12) := cursor.pc
  have r0 := run_step s (chainHead b 12) _ (by omega) pc0 facts.1 rfl rfl
  have pc1 : (exitBump s).pc = BitVec.ofNat 64 (4096+4*(chainHead b 12+1)) := by
    show s.pc + 4#64 = _
    rw [pc0, ← BitVec.ofNat_add]; congr 1
  have r1 := run_step (exitBump s) (chainHead b 12+1) _ facts.2.2.1 pc1 facts.2.1 rfl rfl
  have same : chainExit s = execInstrBr (exitBump s) (exitJump b) := by
    unfold chainExit; rw [pc1, facts.2.2.2.1]
  have bump : ∀ r, r ≠ .x21 → (exitBump s).getReg r = s.getReg r := by
    intro r h
    show (s.setReg .x21 _ |>.setPC _).getReg r = _
    simp [MachineState.getReg_setPC, QOpening.getReg_setReg, Ne.symm h]
  have regs : ∀ r, (chainExit s).getReg r = (exitBump s).getReg r := by
    intro r
    rw [same]; rfl
  have mem : (chainExit s).mem = s.mem := by
    rw [same]; show (exitBump s).mem = s.mem; show (s.setReg .x21 _ |>.setPC _).mem = _
    simp only [MachineState.setPC]; cases s; rfl
  refine ⟨by rw [same]; exact (r0.next r1), mem, fun r h => (regs r).trans (bump r h),
    ⟨?_, (regs .x9).trans ((bump .x9 (by decide)).trans cursor.heap),
    (regs .x6).trans ((bump .x6 (by decide)).trans cursor.node), ?_,
    (regs .x14).trans ((bump .x14 (by decide)).trans cursor.path)⟩⟩
  · rw [same]
    show (exitBump s).pc + signExtend21 _ = _
    rw [pc1]
    exact facts.2.2.2.2
  · rw [regs]
    show (s.setReg .x21 (s.getReg .x21 + signExtend12 570) |>.setPC _).getReg .x21 = _
    simp only [MachineState.getReg_setPC, QOpening.getReg_setReg, if_true, cursor.dest]
    have e : signExtend12 (570 : BitVec 12) = BitVec.ofNat 64 570 := by decide
    rw [e, ← BitVec.ofNat_add]
    rfl

structure ChainTrace (before after : MachineState) (index : Index) (ordinal : Nat) : Prop where
  run : RunsOpeningBlock before after (lowerCost ordinal 0 12+2)
  next : LowerCursor after index ordinal 12
  register : ∀ reg, reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x21 → reg ≠ .x31 → reg ≠ .x10 → reg ≠ .x11 →
    after.getReg reg = before.getReg reg
  input : ∀ address < proofBase,
    after.getMem (BitVec.ofNat 64 address) = before.getMem (BitVec.ofNat 64 address)
  frame : ∀ address < 2^64,
    address < siblingDestination ordinal 0 ∨ siblingDestination ordinal (0+12) ≤ address →
    after.getByte (BitVec.ofNat 64 address) = before.getByte (BitVec.ofNat 64 address)
  fields : ∀ level, 0 ≤ level → level < 0+12 → ∀ byte < siblingWidth level,
    after.getByte (BitVec.ofNat 64 (siblingDestination ordinal level+byte)) =
      before.getByte (BitVec.ofNat 64 (siblingAddress index level+byte))

private theorem byte_congr {a b : MachineState} (h : a.mem = b.mem) (x : Word) : a.getByte x = b.getByte x := by
  simp only [MachineState.getByte, MachineState.getMem, h]

private theorem mem_congr {a b : MachineState} (h : a.mem = b.mem) (x : Word) : a.getMem x = b.getMem x := by
  simp only [MachineState.getMem, h]

/-- The whole lower half of a record: enter the chain, run its twelve levels, return to the tail. -/
theorem execute_chain (state : MachineState) (index : Index) (ordinal : Nat) (bounded : ordinal < LENGTH)
    (cursor : ChainCursor state index ordinal 0) :
    ChainTrace state (chainExit (lowerRun 0 12 state)) index ordinal := by
  have low := execute_lower state index ordinal 0 12 bounded (by decide) cursor
  have exit := execute_chain_exit (lowerRun 0 12 state) index ordinal low.next
  refine ⟨low.run.next exit.1, exit.2.2.2, ?_, ?_, ?_, ?_⟩
  · intro reg a b c d e f
    rw [exit.2.2.1 reg c, low.register reg a b c d e f]
  · intro address below
    rw [mem_congr exit.2.1, low.input address below]
  · intro address fit outside
    rw [byte_congr exit.2.1, low.frame address fit outside]
  · intro level a b byte c
    rw [byte_congr exit.2.1, low.fields level a b byte c]

end TwoPermutationPrototype.QuadOpening
