import CommitGolfCandidate.TwoPermutationPackedOpeningCompact
import CommitGolfCandidate.TwoPermutationOpeningRecordStart

namespace TwoPermutationPrototype.PackedOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64
open Opening (OpeningLayout SameOpeningInput sortedIndex trapdoorBase indicesBase nonceBase proofBase lowerNode)

structure RecordStart (s : Submission) (trapdoor : BitVec (8*s.sizes.trapdoor))
    (positions : Positions) (state : MachineState) (ordinal : Nat) : Prop where
  pc : state.pc = 0x1034
  heap : state.getReg .x9 = BitVec.ofNat 64 trapdoorBase
  index : state.getReg .x8 = BitVec.ofNat 64 (indicesBase+8*ordinal)
  nonce : state.getReg .x22 = BitVec.ofNat 64 nonceBase
  dest : state.getReg .x21 = BitVec.ofNat 64 (recordBase ordinal)
  leaves : state.getReg .x19 = BitVec.ofNat 64 LENGTH
  input : SameOpeningInput (s.initialState .opening (trapdoor, positions)) state

/-- The 16-byte nonce goes to the four-byte aligned record start with four LW/SW pairs. -/
def nonceWs : List Width := [.w, .w, .w, .w]

set_option maxRecDepth 8192 in
theorem nonce_code : CodeAt CopySite.nonce.start (chunkInstrs 0 nonceWs ++ [.JAL .x0 (BitVec.ofNat 21 5904)]) := by
  decide +kernel

def nonceBlock (state : MachineState) : MachineState :=
  chunkField nonceWs 5904 (nonceSetup state)

structure NonceTrace (state : MachineState) (index : Index) (ordinal : Nat) : Prop where
  run : RunsOpeningBlock state (nonceBlock state) 12
  next : CompactStart (nonceBlock state) index ordinal
  bytes : ByteCopy state (nonceBlock state) (nonceAddress index) (recordBase ordinal) 16
  register : ∀ reg, reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x21 → reg ≠ .x31 →
    (nonceBlock state).getReg reg = state.getReg reg
  input : ∀ address < proofBase,
    (nonceBlock state).getMem (BitVec.ofNat 64 address) = state.getMem (BitVec.ofNat 64 address)

theorem execute_ordinal_nonce (s : Submission) (layout : OpeningLayout s)
    (trapdoor : BitVec (8*s.sizes.trapdoor)) (positions : Positions)
    (state : MachineState) (ordinal : Nat) (present : ordinal < positions.card)
    (ready : RecordStart s trapdoor positions state ordinal) :
    NonceTrace state (sortedIndex positions ordinal present) ordinal := by
  let index := sortedIndex positions ordinal present
  let prepared := nonceSetup state
  let done := nonceBlock state
  have cardinal : positions.card ≤ LENGTH := by simpa [Index] using Finset.card_le_univ positions
  have below : indicesBase+8*ordinal < proofBase := by
    have geometry := Opening.indices_before_records
    omega
  have above : trapdoorBase ≤ indicesBase+8*ordinal := by unfold indicesBase; omega
  have readIndex : state.getMem (state.getReg .x8) = BitVec.ofNat 64 index.val := by
    rw [ready.index, ready.input _ above below (by have indicesAligned : Opening.indicesBase % 8 = 0 := (by decide); omega)]
    exact Opening.input_index s layout trapdoor positions ordinal present
  have inputSafe : accessValid (state.getReg .x8) 8 = true := by
    rw [ready.index]
    apply Opening.aligned_access
    · have aligned : indicesBase % 8 = 0 := by decide
      omega
    · have ram := packed_proof_memory
      have slots := Opening.indices_before_records
      omega
  have setup := nonce_setup_post state
  have landscape := all_nonce_copies_fit index ordinal (by omega)
  have sourceAligned : nonceAddress index % 8 = 0 := by
    unfold nonceAddress Opening.nonceBase; have : trapdoorBase % 8 = 0 := by decide
    omega
  have destAligned : recordBase ordinal % 4 = 0 := by
    unfold recordBase recordBytes; have : proofBase % 8 = 0 := by decide
    omega
  obtain ⟨fieldRun, fieldPC, fieldRegs, fieldBytes, fieldBefore⟩ :=
    chunk_field_copy nonceWs 5904 CopySite.nonce.start prepared (nonceAddress index) (recordBase ordinal) 4
      (by rw [setup.1, ready.pc]; rfl) (by decide) nonce_code (fun _ => rfl)
      (physical_nonce_source state index ready.nonce readIndex)
      ((setup.2.2.2.2 .x21 (by decide) (by decide)).trans ready.dest) (by decide) sourceAligned destAligned
      (by decide) (by simpa [chunkBytes, nonceWs, Width.bytes] using landscape.2.2.1)
      (by have := landscape.2.2.1; omega) (by simpa [chunkBytes, nonceWs, Width.bytes] using landscape.2.2.2)
      (by omega)
  have kept (reg : Reg) (a : reg ≠ .x6) (b : reg ≠ .x7) (c : reg ≠ .x21) (d : reg ≠ .x31) :
      done.getReg reg = state.getReg reg :=
    (fieldRegs reg d).trans (setup.2.2.2.2 reg a b)
  have startRun : RunsOpeningBlock state prepared 3 :=
    fun fuel coins => execute_nonce_setup state ready.pc inputSafe fuel coins
  refine ⟨startRun.next fieldRun,
    ⟨?_, (kept .x9 (by decide) (by decide) (by decide) (by decide)).trans ready.heap, ?_, ?_, ?_⟩,
    fieldBytes.move rfl rfl, kept, ?_⟩
  · change (chunkField nonceWs 5904 prepared).pc = _
    rw [fieldPC, setup.1, ready.pc]; rfl
  · change (chunkField nonceWs 5904 prepared).getReg .x6 = _
    rw [fieldRegs .x6 (by decide), setup.2.2.2.1, readIndex]
  · change (chunkField nonceWs 5904 prepared).getReg .x19 = _
    rw [fieldRegs .x19 (by decide), setup.2.2.2.2 .x19 (by decide) (by decide), ready.leaves]
  · change (chunkField nonceWs 5904 prepared).getReg .x21 = _
    rw [fieldRegs .x21 (by decide), setup.2.2.2.2 .x21 (by decide) (by decide), ready.dest]
  · intro address below
    have separate : proofBase ≤ recordBase ordinal := by unfold recordBase; omega
    have stable := fieldBefore proofBase address below separate (by decide)
    have reads : prepared.mem = state.mem := setup.2.1
    change (chunkField nonceWs _ prepared).getMem _ = _
    simpa only [MachineState.getMem, reads] using stable

end TwoPermutationPrototype.PackedOpening
