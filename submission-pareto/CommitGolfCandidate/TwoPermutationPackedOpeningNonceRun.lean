import CommitGolfCandidate.TwoPermutationPackedOpeningCompact4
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

set_option maxRecDepth 16384 in
theorem nonce_jump_code :
    (openingImage.code[16]?).bind Opening.decodeBase = some (.JAL .x0 (BitVec.ofNat 21 12188)) := by
  decide +kernel

/-- Nonce setup, then a jump to the class dispatch; the nonce itself is copied in the class block. -/
def nonceBlock (state : MachineState) : MachineState :=
  execInstrBr (nonceSetup state) (.JAL .x0 (BitVec.ofNat 21 12188))

structure NonceTrace (state : MachineState) (index : Index) (ordinal : Nat) : Prop where
  run : RunsOpeningBlock state (nonceBlock state) 4
  next : CompactStart (nonceBlock state) index ordinal
  register : ∀ reg, reg ≠ .x6 → reg ≠ .x7 → (nonceBlock state).getReg reg = state.getReg reg
  memory : (nonceBlock state).mem = state.mem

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
  have startRun : RunsOpeningBlock state prepared 3 :=
    fun fuel coins => execute_nonce_setup state ready.pc inputSafe fuel coins
  have ppc : prepared.pc = BitVec.ofNat 64 (4096+4*16) := by rw [setup.1, ready.pc]; rfl
  have jumpRun : RunsOpeningBlock prepared done 1 := by
    intro fuel coins
    have f := compact_fetch prepared 16 _ (by decide) ppc nonce_jump_code
    rw [Nat.add_comm, execute_ordinary_step _ _ _ _ _ _ f rfl]
    rfl
  have dReg (reg : Reg) : done.getReg reg = prepared.getReg reg := by
    change (execInstrBr prepared (.JAL .x0 _)).getReg reg = _
    simp only [execInstrBr, MachineState.getReg_setPC]
    rfl
  have kept (reg : Reg) (a : reg ≠ .x6) (b : reg ≠ .x7) : done.getReg reg = state.getReg reg :=
    (dReg reg).trans (setup.2.2.2.2 reg a b)
  refine ⟨startRun.next jumpRun, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, kept, ?_⟩
  · have : done.pc = prepared.pc + signExtend21 (BitVec.ofNat 21 12188) := rfl
    rw [this, ppc]
    decide
  · exact (dReg .x7).trans (physical_nonce_source state index ready.nonce readIndex)
  · exact (kept .x9 (by decide) (by decide)).trans ready.heap
  · rw [dReg .x6, setup.2.2.2.1, readIndex]
  · exact (kept .x19 (by decide) (by decide)).trans ready.leaves
  · exact (kept .x21 (by decide) (by decide)).trans ready.dest
  · have : done.mem = prepared.mem := rfl
    rw [this, setup.2.1]

end TwoPermutationPrototype.PackedOpening
