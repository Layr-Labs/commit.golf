import CommitGolfCandidate.TwoPermutationPackedOpeningLowerRun

namespace TwoPermutationPrototype.PackedOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64
open Opening (OpeningLayout proofBase sortedIndex SameOpeningInput trapdoorBase)

/-- Bit 2 of the record base: records alternate between doubleword and word alignment. -/
def oddOf (state : MachineState) : Bool := decide ((state.getReg .x21).toNat / 4 % 2 = 1)

def recordData (state : MachineState) :=
  compactLower (oddOf (nonceBlock state)) (dispatchStep (oddOf (nonceBlock state)) (nonceBlock state))

/-- Nonce copy and dispatch (15) plus the class's block. -/
def bodyCost (ordinal : Nat) : Nat := if ordinal % 2 = 1 then 374 else 288

theorem oddOf_record (s : MachineState) (ordinal : Nat) (bounded : ordinal < LENGTH)
    (dest : s.getReg .x21 = BitVec.ofNat 64 (recordBase ordinal)) :
    oddOf s = decide (ordinal % 2 = 1) := by
  have pa : proofBase % 8 = 0 := by decide
  have endFit := all_record_ends_fit ordinal bounded
  have ram : MEMORY_BYTES < 2^64 := by decide
  have fit : recordBase ordinal < 2^64 := by
    have : recordBase ordinal ≤ recordBase (ordinal+1) := by unfold recordBase recordBytes; omega
    omega
  unfold oddOf
  rw [dest, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  have key : recordBase ordinal / 4 % 2 = ordinal % 2 := by
    unfold recordBase recordBytes
    omega
  rw [key]

structure RecordData (state after : MachineState) (index : Index) (ordinal : Nat) : Prop where
  run : RunsOpeningBlock state after (bodyCost ordinal)
  cursor : LowerCursor after index ordinal 16
  register : ∀ reg, reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x21 → reg ≠ .x31 →
    after.getReg reg = state.getReg reg
  input : ∀ address < proofBase,
    after.getMem (BitVec.ofNat 64 address) = state.getMem (BitVec.ofNat 64 address)
  frame : ∀ address < 2^64, address < recordBase ordinal ∨ recordBase (ordinal+1) ≤ address →
    after.getByte (BitVec.ofNat 64 address) = state.getByte (BitVec.ofNat 64 address)
  nonce : ∀ byte < 16, after.getByte (BitVec.ofNat 64 (recordBase ordinal+byte)) =
    state.getByte (BitVec.ofNat 64 (nonceAddress index+byte))
  sibling : ∀ level < 16, ∀ byte < siblingWidth level,
    after.getByte (BitVec.ofNat 64 (siblingDestination ordinal level+byte)) =
      state.getByte (BitVec.ofNat 64 (siblingAddress index level+byte))

theorem execute_record_data (s : Submission) (layout : OpeningLayout s)
    (trapdoor : BitVec (8*s.sizes.trapdoor)) (positions : Positions)
    (state : MachineState) (ordinal : Nat) (present : ordinal < positions.card)
    (ready : RecordStart s trapdoor positions state ordinal) :
    RecordData state (recordData state) (sortedIndex positions ordinal present) ordinal := by
  let index := sortedIndex positions ordinal present
  let middle := nonceBlock state
  let final := recordData state
  have card : positions.card ≤ LENGTH := by simpa [Index] using Finset.card_le_univ positions
  have n := execute_ordinal_nonce s layout trapdoor positions state ordinal present ready
  have hodd : oddOf middle = decide (ordinal % 2 = 1) := oddOf_record middle ordinal (by omega) n.next.dest
  have parity : ordinal % 2 = if (oddOf middle) then 1 else 0 := by
    rw [hodd]
    by_cases h : ordinal % 2 = 1 <;> simp [h] <;> omega
  obtain ⟨dRun, dStart, dReg, dMem⟩ := execute_dispatch (oddOf middle) middle index ordinal (by omega) parity n.next
  obtain ⟨lowRun, lowNext, lowRegister, lowInput, lowFrame, lowFields⟩ :=
    execute_compact (oddOf middle) (dispatchStep (oddOf middle) middle) index ordinal (by omega) parity dStart
  have cost : 12 + 3 + compactTotal (oddOf middle) = bodyCost ordinal := by
    rw [hodd]
    unfold bodyCost compactTotal
    by_cases h : ordinal % 2 = 1 <;> simp [h]
  have dByte (address : BitVec 64) : (dispatchStep (oddOf middle) middle).getByte address = middle.getByte address := by
    simp only [MachineState.getByte, MachineState.getMem, dMem]
  have dMem' (address : BitVec 64) : (dispatchStep (oddOf middle) middle).getMem address = middle.getMem address := by
    simp only [MachineState.getMem, dMem]
  have ⟨_, _, _, nonceFit⟩ := all_nonce_copies_fit index ordinal (by omega)
  have ram : MEMORY_BYTES < 2^64 := by decide
  have start : siblingDestination ordinal 0 = recordBase ordinal+16 := rfl
  have whole : RunsOpeningBlock state final (bodyCost ordinal) := by
    rw [← cost]
    change RunsOpeningBlock state (compactLower (oddOf middle) (dispatchStep (oddOf middle) middle)) _
    exact (n.run.next dRun).next lowRun
  have lowNext' : LowerCursor final index ordinal 16 := by
    change LowerCursor (compactLower (oddOf middle) (dispatchStep (oddOf middle) middle)) index ordinal 16
    exact lowNext
  refine ⟨whole, lowNext',
    fun r a b c d => (lowRegister r a b c d).trans ((dReg r d).trans (n.register r a b c d)),
    fun address valid => (lowInput address valid).trans ((dMem' _).trans (n.input address valid)), ?_, ?_, ?_⟩
  · intro address fit outside
    have tail := lowFrame address fit
    rw [start, record_end] at tail
    have later : recordBase ordinal+16 ≤ recordBase (ordinal+1) := by
      unfold recordBase recordBytes
      omega
    exact (tail (outside.imp (by omega) id)).trans ((dByte _).trans
      (field_outside n.bytes address fit (by omega) (outside.imp id (by omega))))
  · intro byte inside
    have stable := lowFrame (recordBase ordinal+byte) (by omega) (Or.inl (by rw [start]; omega))
    exact stable.trans ((dByte _).trans (n.bytes.copied byte inside))
  · intro level levelBound byte inside
    have sibling := lowFields level levelBound byte inside
    have before : siblingAddress index level+byte < recordBase ordinal := by
      have nodeBound := Opening.lower_swap_bound index level
      have heapEnd := Opening.heap_before_nonces
      have nonceEnd := Opening.nonces_end_at_indices
      have indicesEnd := Opening.indices_before_records
      have roomy : siblingWidth level ≤ 32 := by unfold siblingWidth; split <;> decide
      unfold siblingAddress recordBase
      omega
    exact sibling.trans ((dByte _).trans (field_outside n.bytes _ (by omega) (by omega) (Or.inl before)))

end TwoPermutationPrototype.PackedOpening
