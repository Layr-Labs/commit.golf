import CommitGolfCandidate.TwoPermutationPackedRecordGeometry

namespace TwoPermutationPrototype.Packed.Checker
open CommitGolf CommitGolf.Riscv CommitGolfCandidate CommitGolfCandidate.ShortTree RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open TwoPermutationPrototype.Checker (check_recorded_bind)
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

structure LowerCursor (ordinal : Nat) (index : Index) (level : Nat) (state : MachineState) : Prop where
  pc : state.pc = if level=16 then 5056 else 4348
  node : state.getReg .x6 = BitVec.ofNat 64 (Opening.lowerNode index level)
  proof : state.getReg .x21 = BitVec.ofNat 64 (lowerProofByte ordinal level)
  counter : state.getReg .x29 = BitVec.ofNat 64 (16-level)
  digest : state.getReg .x23 = 12288
  pair : state.getReg .x24 = 12544
  selector : state.getReg .x5 = 0
  syscallBytes : state.getReg .x11 = 64
  syscallSelector : state.getReg .x13 = 0

def LowerFrame (before after : MachineState) : Prop :=
  ∀ word < 2^33, (word < 1536 ∨ 1540 ≤ word) → (word < 1568 ∨ 1576 ≤ word) →
    memoryView after word = memoryView before word

def LowerSaved (before after : MachineState) : Prop :=
  ∀ r, RecordSaved r → after.getReg r = before.getReg r

structure LowerStepFacts (oracle : Oracle) (ordinal : Nat) (index : Index) (level : Nat)
    (before : MachineState) (step : RecordBlock) : Prop where
  cursor : LowerCursor ordinal index (level+1) step.state
  steps : step.steps ≤ 118
  saved : LowerSaved before step.state
  frame : LowerFrame before step.state
  digest :
    let pair := pathPair (Opening.lowerNode index level) (readBuffer before 12288 32)
      (lowerWireSibling before ordinal level)
    readBuffer step.state 12288 32 = lowerPad (16-level) (oracle.compression pair)
  row :
    let pair := pathPair (Opening.lowerNode index level) (readBuffer before 12288 32)
      (lowerWireSibling before ordinal level)
    PublicRow.compression pair (oracle.compression pair) ∈ step.rows
  run : ∀ fuel,
    let tail := checkEvaluation oracle (recordRows (execute packedImage fuel step.state false))
    checkEvaluation oracle (recordRows (execute packedImage (step.steps+fuel) before false)) =
      ((tail.1.1.charge step.cycles 1, step.rows++tail.1.2),1+tail.2)

def LowerStepRefines (step : Oracle → Nat → Index → Nat → MachineState → RecordBlock) : Prop :=
  ∀ (oracle : Oracle) (ordinal : Nat) (index : Index) (level : Nat) (state : MachineState),
    level < 16 → checkProofByte ordinal+506 ≤ MEMORY_BYTES → LowerCursor ordinal index level state →
      LowerStepFacts oracle ordinal index level state (step oracle ordinal index level state)

def runLower (step : Oracle → Nat → Index → Nat → MachineState → RecordBlock)
    (oracle : Oracle) (ordinal : Nat) (index : Index) : Nat → Nat → MachineState → RecordBlock
  | 0, _, state => ⟨state,0,0,[]⟩
  | left+1, level, state =>
    let earlier := step oracle ordinal index level state
    let later := runLower step oracle ordinal index left (level+1) earlier.state
    ⟨later.state,earlier.steps+later.steps,earlier.cycles+later.cycles,earlier.rows++later.rows⟩

structure LowerRunFacts (oracle : Oracle) (ordinal : Nat) (index : Index) (level left : Nat)
    (before : MachineState) (run : RecordBlock) : Prop where
  cursor : LowerCursor ordinal index 16 run.state
  steps : run.steps ≤ 118*left
  saved : LowerSaved before run.state
  frame : LowerFrame before run.state
  path : ProjectedPath run.rows (Opening.lowerNode index level) left (readBuffer before 12288 32)
    (readBuffer run.state 12288 32)
  honest : ∀ leaves : DigestTape,
    let heap := transcriptHeap true oracle.compression leaves
    readBuffer before 12288 32 = heap (Opening.lowerNode index level) →
    (∀ j, level ≤ j → j < 16 →
      lowerWireSibling before ordinal j = heap (Opening.lowerNode index j ^^^ 1)) →
    readBuffer run.state 12288 32 = heap (capGroup index)
  exact_run : ∀ fuel,
    let tail := checkEvaluation oracle (recordRows (execute packedImage fuel run.state false))
    checkEvaluation oracle (recordRows (execute packedImage (run.steps+fuel) before false)) =
      ((tail.1.1.charge run.cycles left,run.rows++tail.1.2),left+tail.2)

private theorem saved_wire (before after : MachineState) (ordinal level : Nat)
    (room : checkProofByte ordinal+506 ≤ MEMORY_BYTES) (within : level<16) (framed : LowerFrame before after) :
    lowerWireSibling after ordinal level = lowerWireSibling before ordinal level := by
  apply lower_wire_sibling_frame
  intro j inside
  by_cases first : level ≤ 4
  · change checkProofByte ordinal+506 ≤ 2^36 at room
    simp only [lowerProofByte,lowerSiblingWidth,first,ite_true] at inside ⊢
    unfold checkProofByte at room ⊢
    exact framed _ (by omega) (Or.inr (by omega)) (Or.inr (by omega))
  · change checkProofByte ordinal+506 ≤ 2^36 at room
    simp only [lowerProofByte,lowerSiblingWidth,first,ite_false] at inside ⊢
    unfold checkProofByte at room ⊢
    exact framed _ (by omega) (Or.inr (by omega)) (Or.inr (by omega))

theorem lower_pad_node (index : Index) (level : Nat) (within : level < 16) (d : BitVec 256) :
    lowerPad (16-level) d = projectNode true (Opening.lowerNode index (level+1)) d := by
  have bounded := index.isLt
  change index.val < 16777216 at bounded
  unfold lowerPad projectNode
  by_cases zero : level < 4
  · have full : levelFull ≤ Opening.lowerNode index (level+1) := by
      unfold levelFull Opening.lowerNode
      apply (Nat.le_div_iff_mul_le (by positivity : 0 < (2:Nat)^(level+1))).mpr
      have scale : (2:Nat)^(level+1) ≤ 16 :=
        (Nat.pow_le_pow_right (by decide) (show level+1 ≤ 4 by omega)).trans (by decide)
      have : 1048576 * 2^(level+1) ≤ 1048576 * 16 := Nat.mul_le_mul_left _ scale
      have hL : LENGTH = 16777216 := rfl
      omega
    simp only [full, if_true, show ¬ (16 - level < 13) by omega, show ¬ (16 - level < 9) by omega, if_false, ↓reduceIte]
  have notFull : ¬ levelFull ≤ Opening.lowerNode index (level+1) := by
    unfold levelFull Opening.lowerNode
    intro h
    have := (Nat.le_div_iff_mul_le (by positivity : 0 < (2:Nat)^(level+1))).mp h
    have scale : 32 ≤ 2^(level+1) := by
      calc (32:Nat) = 2^5 := rfl
        _ ≤ 2^(level+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have : 1048576 * 32 ≤ 1048576 * 2^(level+1) := Nat.mul_le_mul_left _ scale
    have hL : LENGTH = 16777216 := rfl
    omega
  by_cases first : level < 8
  · have big : levelLow ≤ Opening.lowerNode index (level+1) := by
      unfold levelLow Opening.lowerNode
      apply (Nat.le_div_iff_mul_le (by positivity : 0 < (2:Nat)^(level+1))).mpr
      have scale : (2:Nat)^(level+1) ≤ 256 :=
        (Nat.pow_le_pow_right (by decide) (show level+1 ≤ 8 by omega)).trans (by decide)
      have : 65536 * 2^(level+1) ≤ 65536 * 256 := Nat.mul_le_mul_left _ scale
      have hL : LENGTH = 16777216 := rfl
      omega
    simp only [notFull, big, if_true, show ¬ (16 - level < 9) by omega, show 16 - level < 13 by omega, if_false, pad240, ↓reduceIte]
    rfl
  · have scale : 512 ≤ 2^(level+1) := by
      calc (512:Nat) = 2^9 := rfl
        _ ≤ 2^(level+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have small : ¬ levelLow ≤ Opening.lowerNode index (level+1) := by
      unfold levelLow Opening.lowerNode
      intro h
      have := (Nat.le_div_iff_mul_le (by positivity : 0 < (2:Nat)^(level+1))).mp h
      change 65536 * 2^(level+1) ≤ 16777216 + index.val at this
      have : 65536 * 512 ≤ 65536 * 2^(level+1) := Nat.mul_le_mul_left _ scale
      omega
    simp only [notFull, small, if_false, show 16 - level < 9 by omega, if_true, padLow, ↓reduceIte]
    rfl

attribute [local irreducible] execute checkEvaluation transcriptHeap readBuffer

theorem run_lower_facts (step : Oracle → Nat → Index → Nat → MachineState → RecordBlock)
    (kernel : LowerStepRefines step) (oracle : Oracle) (ordinal : Nat) (index : Index)
    (left level : Nat) (remaining : level+left=16) (room : checkProofByte ordinal+506 ≤ MEMORY_BYTES)
    (state : MachineState) (cursor : LowerCursor ordinal index level state) :
    LowerRunFacts oracle ordinal index level left state (runLower step oracle ordinal index left level state) := by
  induction left generalizing level state with
  | zero =>
    have done : level=16 := by omega
    subst level
    refine ⟨cursor,Nat.zero_le _,fun _ _ => rfl,fun _ _ _ _ => rfl,.done _ _,?_,?_⟩
    · intro leaves
      dsimp only
      intro child _
      exact child
    · intro fuel
      simp [runLower,Execution.charge]
  | succ left ih =>
    let head := step oracle ordinal index level state
    let rest := runLower step oracle ordinal index left (level+1) head.state
    have current : LowerStepFacts oracle ordinal index level state head :=
      kernel oracle ordinal index level state (by omega) room cursor
    have tail := ih (level+1) (by omega) head.state current.cursor
    rcases current with ⟨headCursor,headCost,headRegs,headMem,headDigest,headRow,headRun⟩
    rw [runLower]
    refine ⟨tail.cursor,?_,?_,?_,?_,?_,?_⟩
    · have tailCost : rest.steps ≤ 118*left := tail.steps
      change head.steps+rest.steps ≤ 118*(left+1)
      omega
    · intro r kept
      exact (tail.saved _ kept).trans (headRegs _ kept)
    · intro word bounded leftRange rightRange
      exact (tail.frame _ bounded leftRange rightRange).trans (headMem _ bounded leftRange rightRange)
    · have path := tail.path.mono (fun _ hit => List.mem_append_right head.rows hit)
      rw [Opening.lower_node_next,headDigest] at path
      exact .step (List.mem_append_left rest.rows headRow) (lower_pad_cases _ _) path
    · intro leaves
      dsimp only
      intro child siblings
      apply tail.honest leaves
      · have fit : level<16 := by omega
        have low : 2 ≤ Opening.lowerNode index level := by
          have powerBound : (2:Nat)^level ≤ 32768 :=
            (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (show level ≤ 15 by omega)).trans (by decide)
          apply (Nat.le_div_iff_mul_le (by positivity : 0 < (2:Nat)^level)).mpr
          change 2*2^level ≤ 16777216+index.val
          omega
        change readBuffer head.state 12288 32 =
          transcriptHeap true oracle.compression leaves (Opening.lowerNode index (level+1))
        rw [headDigest, child, siblings level (by omega) fit]
        refine (lower_pad_node index level fit _).trans ?_
        rw [Opening.lower_node_next]
        exact packed_honest_heap_climb oracle leaves _ low (Opening.lower_node_bound index level)
      · intro k next within
        rw [saved_wire state head.state ordinal k room within headMem]
        exact siblings k (by omega) within
    · intro fuel
      dsimp only
      show checkEvaluation oracle (recordRows (execute packedImage (head.steps+rest.steps+fuel) state false)) = _
      rw [show head.steps+rest.steps+fuel=head.steps+(rest.steps+fuel) by omega,headRun,tail.exact_run]
      simp only [Execution.charge,List.append_assoc,Nat.add_assoc,Nat.add_left_comm]
      rfl

end TwoPermutationPrototype.Packed.Checker
