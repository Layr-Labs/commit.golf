import CommitGolfCandidate.QuadOpeningPathSelect
import CommitGolfCandidate.QuadOpeningRecordTail
import CommitGolfCandidate.QuadOpeningSetup
import CommitGolfCandidate.QOpeningRecordGroups

namespace TwoPermutationPrototype.QuadOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64
open QOpening (OpeningLayout sortedIndex SameOpeningInput trapdoorBase indicesBase nonceBase proofBase markBase RecordMarks groupsBefore machineMarks nat_address_injective)

structure RecordBoundary (s : Submission) (trapdoor : BitVec (8*s.sizes.trapdoor))
    (positions : Positions) (state : MachineState) (ordinal : Nat) : Prop where
  pc : state.pc = if ordinal = positions.card then 0x1be8 else BitVec.ofNat 64 (4096+4*at4 nonceWord (chainClass ordinal))
  heap : state.getReg .x9 = BitVec.ofNat 64 trapdoorBase
  index : state.getReg .x8 = BitVec.ofNat 64 (indicesBase+8*ordinal)
  nonce : state.getReg .x22 = BitVec.ofNat 64 nonceBase
  dest : state.getReg .x21 = BitVec.ofNat 64 (recordBase ordinal)
  leaves : state.getReg .x19 = BitVec.ofNat 64 (32*LENGTH)
  input : SameOpeningInput (s.initialState .opening (trapdoor, positions)) state
  left : state.getReg .x18 = BitVec.ofNat 64 (indicesBase+8*positions.card)
  marks : state.getReg .x26 = BitVec.ofNat 64 markBase
  one : state.getReg .x23 = 1#64
  capHeap : state.getReg .x25 = BitVec.ofNat 64 trapdoorBase
  capLeaves : state.getReg .x27 = 256#64
  proofBegin : state.getReg .x20 = BitVec.ofNat 64 proofBase
  groups : state.getReg .x24 = BitVec.ofNat 64 QOpening.groupBase
  quads : state.getReg .x28 = BitVec.ofNat 64 quadBase
  quad2s : state.getReg .x29 = BitVec.ofNat 64 quad2Base
  split : state.getReg .x17 = BitVec.ofNat 64 splitPath
  scale : state.getReg .x1 = 368

theorem RecordBoundary.start {s : Submission} {trapdoor : BitVec (8*s.sizes.trapdoor)}
    {positions : Positions} {state : MachineState} {ordinal : Nat}
    (boundary : RecordBoundary s trapdoor positions state ordinal)
    (present : ordinal < positions.card) :
    RecordStart s trapdoor positions state ordinal := by
  have pc0 : state.pc = BitVec.ofNat 64 (4096+4*at4 nonceWord (chainClass ordinal)) := by
    simpa only [ite_eq_right (show ordinal ≠ positions.card by omega)] using boundary.pc
  exact ⟨pc0, boundary.heap, boundary.index, boundary.nonce, boundary.dest, boundary.leaves,
    boundary.groups, boundary.quads, boundary.quad2s, boundary.input, boundary.scale⟩

/-- Cycles after the record tail: the exit stub on the batch's last record, the jump back to
chain 0 after the layout's last chain, nothing otherwise (fall-through into the next chain). -/
def latchCost (ordinal : Nat) (final : Bool) : Nat :=
  if final then 1 else if (chainClass ordinal).val = wrapClass then 1 else 0

def recordCost (ordinal : Nat) (final : Bool) : Nat :=
  recordDataCost ordinal+5+latchCost ordinal final

def afterLatch (marked : MachineState) (ordinal : Nat) (final : Bool) : MachineState :=
  if final then marked.setPC 0x1be8
  else if (chainClass ordinal).val = wrapClass then marked.setPC (BitVec.ofNat 64 (4096+4*at4 nonceWord 0))
  else marked

def runRecord (state : MachineState) (ordinal : Nat) (final : Bool) : MachineState :=
  afterLatch (recordTailPrefix (chainClass ordinal) (recordData state) 5) ordinal final

structure OneRecord (s : Submission) (trapdoor : BitVec (8*s.sizes.trapdoor))
    (positions : Positions) (before after : MachineState) (ordinal : Nat)
    (present : ordinal < positions.card) : Prop where
  run : RunsSlack before after (recordCost ordinal (decide (ordinal+1=positions.card)))
  next : RecordBoundary s trapdoor positions after (ordinal+1)
  marks : ∀ node < 512, machineMarks after node =
    if node = Sampling.capGroup (sortedIndex positions ordinal present) then 1 else machineMarks before node
  frame : ∀ address < MEMORY_BYTES, trapdoorBase ≤ address →
    address < recordBase ordinal ∨ recordBase (ordinal+1) ≤ address →
    after.getByte (BitVec.ofNat 64 address) = before.getByte (BitVec.ofNat 64 address)
  nonce : ∀ byte < 16, after.getByte (BitVec.ofNat 64 (recordBase ordinal+byte)) =
    before.getByte (BitVec.ofNat 64 (nonceAddress (sortedIndex positions ordinal present)+byte))
  leaf : ∀ j < 3, ∀ byte < 32, after.getByte (BitVec.ofNat 64 (leafDestination ordinal j+byte)) =
    before.getByte (BitVec.ofNat 64 (leafAddress (sortedIndex positions ordinal present) j+byte))
  quad : ∀ j < 3, ∀ byte < 32, after.getByte (BitVec.ofNat 64 (quadDestination ordinal j+byte)) =
    before.getByte (BitVec.ofNat 64 (quadAddress (sortedIndex positions ordinal present) j+byte))
  quad2 : ∀ j < 3, ∀ byte < 32, after.getByte (BitVec.ofNat 64 (quad2Destination ordinal j+byte)) =
    before.getByte (BitVec.ofNat 64 (quad2Address (sortedIndex positions ordinal present) j+byte))
  sibling : ∀ level < 10, ∀ byte < siblingWidth level,
    after.getByte (BitVec.ofNat 64 (siblingDestination ordinal level+byte)) =
      before.getByte (BitVec.ofNat 64 (siblingAddress (sortedIndex positions ordinal present) level+byte))

def recordsCost (size ordinal : Nat) : Nat → Nat
  | 0 => 0
  | count+1 => recordCost ordinal (decide (ordinal+1=size))+recordsCost size (ordinal+1) count

def runRecords (size ordinal : Nat) : Nat → MachineState → MachineState
  | 0, state => state
  | remaining+1, state =>
    runRecords size (ordinal+1) remaining (runRecord state ordinal (decide (ordinal+1=size)))

def CompletedRecords (s : Submission) (trapdoor : BitVec (8*s.sizes.trapdoor)) (positions : Positions)
    (state : MachineState) (ordinal : Nat) : Prop :=
  ∀ prior (present : prior < positions.card), prior < ordinal →
    let index := sortedIndex positions prior present
    let loaded := s.initialState .opening (trapdoor, positions)
    (∀ byte < 16, state.getByte (BitVec.ofNat 64 (recordBase prior+byte)) =
      loaded.getByte (BitVec.ofNat 64 (nonceAddress index+byte))) ∧
    (∀ j < 3, ∀ byte < 32, state.getByte (BitVec.ofNat 64 (leafDestination prior j+byte)) =
      loaded.getByte (BitVec.ofNat 64 (leafAddress index j+byte))) ∧
    (∀ j < 3, ∀ byte < 32, state.getByte (BitVec.ofNat 64 (quadDestination prior j+byte)) =
      loaded.getByte (BitVec.ofNat 64 (quadAddress index j+byte))) ∧
    (∀ j < 3, ∀ byte < 32, state.getByte (BitVec.ofNat 64 (quad2Destination prior j+byte)) =
      loaded.getByte (BitVec.ofNat 64 (quad2Address index j+byte))) ∧
    ∀ level < 10, ∀ byte < siblingWidth level,
      state.getByte (BitVec.ofNat 64 (siblingDestination prior level+byte)) =
        loaded.getByte (BitVec.ofNat 64 (siblingAddress index level+byte))

structure RecordsFinished (s : Submission) (trapdoor : BitVec (8*s.sizes.trapdoor))
    (positions : Positions) (before after : MachineState) (ordinal count : Nat) : Prop where
  run : RunsSlack before after (recordsCost positions.card ordinal count)
  boundary : RecordBoundary s trapdoor positions after (ordinal+count)
  marks : RecordMarks positions after (ordinal+count)
  bytes : CompletedRecords s trapdoor positions after (ordinal+count)

def RecordExecute : Prop :=
  ∀ (s : Submission) (_layout : OpeningLayout s)
    (trapdoor : BitVec (8*s.sizes.trapdoor)) (positions : Positions)
    (state : MachineState) (ordinal : Nat) (present : ordinal < positions.card),
    RecordBoundary s trapdoor positions state ordinal →
    OneRecord s trapdoor positions state (runRecord state ordinal (decide (ordinal+1=positions.card))) ordinal present

def RecordsExecute : Prop :=
  ∀ (s : Submission) (_layout : OpeningLayout s)
    (trapdoor : BitVec (8*s.sizes.trapdoor)) (positions : Positions)
    (state : MachineState) (ordinal count : Nat), ordinal+count ≤ positions.card →
    RecordBoundary s trapdoor positions state ordinal →
    RecordMarks positions state ordinal →
    CompletedRecords s trapdoor positions state ordinal →
    RecordsFinished s trapdoor positions state (runRecords positions.card ordinal count state) ordinal count

theorem nonce_cost_cycles (T : Nat) : nonceCost T+2 = cost16 T := by
  unfold nonceCost cost16; split_ifs <;> simp_all

theorem body_cost_big (T : Nat) : bodyCost true T+2 = cost32 T := by
  unfold bodyCost cost32; split_ifs <;> simp_all

theorem body_cost_small (T : Nat) : bodyCost false T+2 = cost30d T := by
  unfold bodyCost cost30d; split_ifs <;> simp_all

theorem wrap_class_cycles (ordinal : Nat) :
    (if (chainClass ordinal).val = wrapClass then 1 else 0) = wrapCycles ordinal := by
  have base : proofBase % 8 = 0 := by decide
  unfold chainClass wrapClass wrapCycles recordBase recordBytes
  simp only
  split_ifs <;> omega

theorem record_data_cycles (ordinal : Nat) :
    recordDataCost ordinal+5+wrapCycles ordinal = recordCycles ordinal := by
  have := nonce_cost_cycles (recordBase ordinal)
  have := body_cost_big (leafDestination ordinal 0)
  have := body_cost_big (leafDestination ordinal 1)
  have := body_cost_big (leafDestination ordinal 2)
  have := body_cost_big (quadDestination ordinal 0)
  have := body_cost_big (quadDestination ordinal 1)
  have := body_cost_big (quadDestination ordinal 2)
  have := body_cost_big (quad2Destination ordinal 0)
  have := body_cost_big (quad2Destination ordinal 1)
  have := body_cost_big (quad2Destination ordinal 2)
  have := body_cost_big (siblingDestination ordinal 0)
  have := body_cost_small (siblingDestination ordinal 1)
  have := body_cost_small (siblingDestination ordinal 2)
  have := body_cost_small (siblingDestination ordinal 3)
  have := body_cost_small (siblingDestination ordinal 4)
  have := body_cost_small (siblingDestination ordinal 5)
  have := body_cost_small (siblingDestination ordinal 6)
  have := body_cost_small (siblingDestination ordinal 7)
  have := body_cost_small (siblingDestination ordinal 8)
  have := body_cost_small (siblingDestination ordinal 9)
  simp only [recordDataCost, leafPartCost, quadPartCost, quad2PartCost, lowerCost, siblingCost, siblingBig,
    recordCycles]
  simp
  omega

theorem record_cost_final (ordinal : Nat) (final : Bool) :
    recordCost ordinal final = recordCycles ordinal-wrapCycles ordinal+(if final then 1 else wrapCycles ordinal) := by
  have cyc := record_data_cycles ordinal
  have w := wrap_class_cycles ordinal
  unfold recordCost latchCost
  cases final <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega

theorem final_wrap (size : Nat) (positive : 0 < size) :
    wrapCycles (size-1)+finalCycles size = 1 := by
  unfold wrapCycles finalCycles; split_ifs <;> omega

theorem records_cost_cycles (size : Nat) : ∀ count ordinal, ordinal+count ≤ size →
    recordsCost size ordinal count+recordsCycles ordinal =
      recordsCycles (ordinal+count)+(if 0<count ∧ ordinal+count=size then finalCycles size else 0) := by
  intro count
  induction count with
  | zero => intro ordinal _; simp [recordsCost]
  | succ count ih =>
    intro ordinal limit
    have rest := ih (ordinal+1) (by omega)
    have cyc := record_cost_final ordinal (decide (ordinal+1=size))
    have le : wrapCycles ordinal ≤ recordCycles ordinal := by
      have := record_cycles_pos ordinal; unfold wrapCycles at *; split_ifs <;> omega
    have step : recordsCycles (ordinal+1) = recordsCycles ordinal+recordCycles ordinal := rfl
    have shift : ordinal+1+count = ordinal+(count+1) := by omega
    rw [shift] at rest
    simp only [recordsCost]
    by_cases last : ordinal+1 = size
    · have zero : count = 0 := by omega
      subst zero
      subst last
      have fw := final_wrap (ordinal+1) (by omega)
      simp only [decide_true, if_true] at cyc
      simp [recordsCost, step]
      simp at fw
      omega
    · have dl : decide (ordinal+1=size) = false := decide_eq_false last
      rw [dl] at cyc ⊢
      simp only [Bool.false_eq_true, if_false] at cyc
      by_cases ends : 0 < count ∧ ordinal+1+count = size
      · rw [if_pos ⟨by omega, by omega⟩]
        rw [if_pos ⟨ends.1, by omega⟩] at rest
        omega
      · rw [if_neg (by omega)]
        rw [if_neg (by omega)] at rest
        omega

theorem records_cost_total (size : Nat) (positive : 0 < size) :
    recordsCost size 0 size = recordsCycles size+finalCycles size := by
  have total := records_cost_cycles size size 0 (by omega)
  rw [if_pos ⟨positive, by omega⟩] at total
  simp only [recordsCycles, Nat.zero_add, Nat.add_zero] at total
  omega

end TwoPermutationPrototype.QuadOpening
