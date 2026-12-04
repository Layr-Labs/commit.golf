import CommitGolfCandidate.QuadOpeningQuad2Part
import CommitGolfCandidate.QOpeningRecordStart

namespace TwoPermutationPrototype.QuadOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64
open QOpening (OpeningLayout SameOpeningInput sortedIndex trapdoorBase indicesBase nonceBase proofBase)

structure RecordStart (s : Submission) (trapdoor : BitVec (8*s.sizes.trapdoor))
    (positions : Positions) (state : MachineState) (ordinal : Nat) : Prop where
  pc : state.pc = 0x10ac
  heap : state.getReg .x9 = BitVec.ofNat 64 trapdoorBase
  index : state.getReg .x8 = BitVec.ofNat 64 (indicesBase+8*ordinal)
  nonce : state.getReg .x22 = BitVec.ofNat 64 nonceBase
  dest : state.getReg .x21 = BitVec.ofNat 64 (recordBase ordinal)
  leaves : state.getReg .x19 = BitVec.ofNat 64 (32*LENGTH)
  groups : state.getReg .x24 = BitVec.ofNat 64 QOpening.groupBase
  quads : state.getReg .x28 = BitVec.ofNat 64 quadBase
  quad2s : state.getReg .x29 = BitVec.ofNat 64 quad2Base
  input : SameOpeningInput (s.initialState .opening (trapdoor, positions)) state
  path : state.getReg .x14 = BitVec.ofNat 64 (blockPtr (recordBase ordinal))
  scale : state.getReg .x1 = 368

def nonceCopy (state : MachineState) : MachineState :=
  nonceAdvance (copyState .nonce (nonceSetup state))

def nonceBlock (state : MachineState) : MachineState :=
  quad2Part (quadPart (leafPart (nonceCopy state)))

structure NonceTrace (state : MachineState) (index : Index) (ordinal : Nat) : Prop where
  run : RunsSlack state (nonceBlock state)
    (3+siteCost .nonce (recordBase ordinal)+1+leafPartCost ordinal+quadPartCost ordinal+quad2PartCost ordinal)
  next : LowerCursor (nonceBlock state) index ordinal 0
  nonce : ∀ byte < 16, (nonceBlock state).getByte (BitVec.ofNat 64 (recordBase ordinal+byte)) =
    state.getByte (BitVec.ofNat 64 (nonceAddress index+byte))
  leaf : ∀ j < 3, ∀ byte < 32,
    (nonceBlock state).getByte (BitVec.ofNat 64 (leafDestination ordinal j+byte)) =
      state.getByte (BitVec.ofNat 64 (leafAddress index j+byte))
  quad : ∀ j < 3, ∀ byte < 32,
    (nonceBlock state).getByte (BitVec.ofNat 64 (quadDestination ordinal j+byte)) =
      state.getByte (BitVec.ofNat 64 (quadAddress index j+byte))
  quad2 : ∀ j < 3, ∀ byte < 32,
    (nonceBlock state).getByte (BitVec.ofNat 64 (quad2Destination ordinal j+byte)) =
      state.getByte (BitVec.ofNat 64 (quad2Address index j+byte))
  frame : ∀ address < 2^64, address < recordBase ordinal ∨ siblingDestination ordinal 0 ≤ address →
    (nonceBlock state).getByte (BitVec.ofNat 64 address) = state.getByte (BitVec.ofNat 64 address)
  register : ∀ reg, reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x21 → reg ≠ .x30 →
    reg ≠ .x31 → (nonceBlock state).getReg reg = state.getReg reg
  input : ∀ address < proofBase,
    (nonceBlock state).getMem (BitVec.ofNat 64 address) = state.getMem (BitVec.ofNat 64 address)

private theorem nonce_copy_outside {before after : MachineState} {source dest size : Nat}
    (copy : ByteCopy before after source dest size) (address : Nat)
    (fit : address < 2^64) (endFit : dest+size ≤ 2^64)
    (outside : address < dest ∨ dest+size ≤ address) :
    after.getByte (BitVec.ofNat 64 address) = before.getByte (BitVec.ofNat 64 address) := by
  apply copy.frame
  intro i inside equal
  have same := QOpening.nat_address_injective fit (by omega) equal
  omega

theorem execute_ordinal_nonce (s : Submission) (layout : OpeningLayout s)
    (trapdoor : BitVec (8*s.sizes.trapdoor)) (positions : Positions)
    (state : MachineState) (ordinal : Nat) (present : ordinal < positions.card)
    (ready : RecordStart s trapdoor positions state ordinal) :
    NonceTrace state (sortedIndex positions ordinal present) ordinal := by
  let index := sortedIndex positions ordinal present
  let prepared := nonceSetup state
  let copied := copyState .nonce prepared
  let middle := nonceCopy state
  have cardinal : positions.card ≤ LENGTH := by simpa [Index] using Finset.card_le_univ positions
  have below : indicesBase+8*ordinal < proofBase := by
    have geometry := QOpening.indices_before_records
    omega
  have above : trapdoorBase ≤ indicesBase+8*ordinal := by unfold indicesBase; omega
  have readIndex : state.getMem (state.getReg .x8) = BitVec.ofNat 64 index.val := by
    rw [ready.index, ready.input _ above below]
    exact QOpening.input_index s layout trapdoor positions ordinal present
  have inputSafe : accessValid (state.getReg .x8) 8 = true := by
    rw [ready.index]
    apply QOpening.aligned_access
    · have aligned : indicesBase % 8 = 0 := by decide
      omega
    · have ram := packed_proof_memory
      have slots := QOpening.indices_before_records
      omega
  have setup := nonce_setup_post state
  have advance := nonce_advance_post copied
  have landscape := all_nonce_copies_fit index ordinal (by omega)
  have nonceAligned : nonceAddress index % 8 = 0 := by
    have base : nonceBase % 8 = 0 := by decide
    unfold nonceAddress; omega
  have field : FieldInputs .nonce prepared (nonceAddress index) (recordBase ordinal) :=
    ⟨by rw [setup.1, ready.pc]; rfl, physical_nonce_source state index ready.nonce readIndex,
      (setup.2.2.2.2 .x21 (by decide) (by decide)).trans ready.dest,
      landscape.2.2.1, landscape.2.2.2, landscape.1, landscape.2.1, fun _ => nonceAligned,
      fun _ _ => by
        obtain ⟨B, j', e, hj, al, hit⟩ := block_hit .nonce (recordBase ordinal) 0
          (record_base_even ordinal) (by decide) (by decide)
        exact ⟨B, j', ((setup.2.2.2.2 .x14 (by decide) (by decide)).trans ready.path).trans e, hj,
          by simpa using al, hit⟩⟩
  have advancePC : copied.pc = 0x10f8 := field.final_pc
  have kept (reg : Reg) (a : reg ≠ .x6) (b : reg ≠ .x7) (l : reg ≠ .x10) (c : reg ≠ .x21) (d : reg ≠ .x31)
      (m : reg ≠ .x11) :
      middle.getReg reg = state.getReg reg :=
    (advance.2.2.2 reg c).trans
      ((copy_register .nonce prepared reg d (Or.inr l) m).trans (setup.2.2.2.2 reg a b))
  have startRun : RunsOpeningBlock state prepared 3 :=
    fun fuel coins => execute_nonce_setup state ready.pc inputSafe fuel coins
  have endRun : RunsOpeningBlock copied middle 1 :=
    fun fuel coins => execute_nonce_advance copied advancePC fuel coins
  have nonceBytes : ByteCopy state middle (nonceAddress index) (recordBase ordinal) 16 :=
    field.bytes.move setup.2.1.symm advance.2.1
  have middleInput : ∀ address < proofBase,
      middle.getMem (BitVec.ofNat 64 address) = state.getMem (BitVec.ofNat 64 address) := by
    intro address below
    have separate : proofBase ≤ recordBase ordinal := by unfold recordBase; omega
    have stable := field.words_before proofBase address below separate (by decide)
    have saved : middle.mem = copied.mem := advance.2.1
    have reads : prepared.mem = state.mem := setup.2.1
    change middle.getMem _ = _
    simpa only [MachineState.getMem, saved, reads] using stable
  have entry : LeafEntry middle index ordinal := by
    refine ⟨?_, (kept .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ready.heap,
      (kept .x28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ready.quads,
      (kept .x29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ready.quad2s,
      (kept .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ready.groups,
      (kept .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ready.leaves, ?_, ?_,
      (kept .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ready.path,
      (kept .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ready.scale⟩
    · change (nonceAdvance copied).pc = _
      rw [advance.1, advancePC]
      rfl
    · change (nonceAdvance copied).getReg .x6 = _
      rw [advance.2.2.2 .x6 (by decide), copy_register .nonce prepared .x6 (by decide) (Or.inr (by decide)) (by decide),
        setup.2.2.2.1, readIndex]
    · change (nonceAdvance copied).getReg .x21 = _
      rw [advance.2.2.1, copy_register .nonce prepared .x21 (by decide) (Or.inr (by decide)) (by decide),
        setup.2.2.2.2 .x21 (by decide) (by decide), ready.dest]
      exact (BitVec.ofNat_add (n := 64) (recordBase ordinal) 16).symm
  have leaves := execute_leaf_part middle index ordinal (by omega) entry
  have quads := execute_quad_part (leafPart middle) index ordinal (by omega) leaves.next
  have quad2s := execute_quad2_part (quadPart (leafPart middle)) index ordinal (by omega) quads.next
  have ram : MEMORY_BYTES < 2^64 := by decide
  have endFit : siblingDestination ordinal 0 = recordBase ordinal+304 := rfl
  have quadStart : quadDestination ordinal 0 = recordBase ordinal+112 := rfl
  have quad2Start : quad2Destination ordinal 0 = recordBase ordinal+208 := rfl
  have fitNonce := landscape.2.2.2
  have pr : proofBase ≤ recordBase ordinal := by unfold recordBase; omega
  refine ⟨((((startRun.next field.run).next endRun).nextSlack leaves.run).next quads.run).next quad2s.run,
    quad2s.next, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro byte inside
    exact (quad2s.frame _ (by omega) (Or.inl (by omega))).trans
      ((quads.frame _ (by omega) (Or.inl (by omega))).trans
      ((leaves.frame _ (by omega) (Or.inl (by omega))).trans (nonceBytes.copied byte inside)))
  · intro j valid byte inside
    have fit := all_leaf_copies_fit index ordinal j (by omega) valid
    have inside' : leafDestination ordinal j+byte < quadDestination ordinal 0 := by
      rw [quadStart]; unfold leafDestination leafOffset; omega
    exact (quad2s.frame _ (by omega) (Or.inl (by omega))).trans
      ((quads.frame _ (by omega) (Or.inl inside')).trans ((leaves.leaf j valid byte inside).trans
      (nonce_copy_outside nonceBytes _ (by omega) (by omega) (Or.inl (by omega)))))
  · intro j valid byte inside
    have fit := all_quad_copies_fit index ordinal j (by omega) valid
    have inside' : quadDestination ordinal j+byte < quad2Destination ordinal 0 := by
      rw [quad2Start]; unfold quadDestination quadOffset; omega
    exact (quad2s.frame _ (by omega) (Or.inl inside')).trans ((quads.quad j valid byte inside).trans
      ((leaves.frame _ (by omega) (Or.inl (by omega))).trans
      (nonce_copy_outside nonceBytes _ (by omega) (by omega) (Or.inl (by omega)))))
  · intro j valid byte inside
    have fit := all_quad2_copies_fit index ordinal j (by omega) valid
    exact (quad2s.quad j valid byte inside).trans
      ((quads.frame _ (by omega) (Or.inl (by omega))).trans
      ((leaves.frame _ (by omega) (Or.inl (by omega))).trans
      (nonce_copy_outside nonceBytes _ (by omega) (by omega) (Or.inl (by omega)))))
  · intro address fit outside
    rw [endFit] at outside
    exact (quad2s.frame address fit (outside.imp (fun h => by omega) (fun h => by rw [endFit]; omega))).trans
      ((quads.frame address fit (outside.imp (fun h => by omega) (fun h => by rw [quad2Start]; omega))).trans
      ((leaves.frame address fit (outside.imp (fun h => by omega) (fun h => by rw [quadStart]; omega))).trans
      (nonce_copy_outside nonceBytes address fit (by omega) (outside.imp id (fun h => by omega)))))
  · intro reg a b c d e f g
    exact (quad2s.register reg a b c d e f g).trans ((quads.register reg a b c d e f g).trans
      ((leaves.register reg a b c d e f g).trans (kept reg a b c e g d)))
  · intro address below
    exact (quad2s.input address below).trans ((quads.input address below).trans
      ((leaves.input address below).trans (middleInput address below)))

end TwoPermutationPrototype.QuadOpening
