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

/-! ### Entering the record chain

Word 43 (`jalr x0,88(x14)`) lands on word 22 of the record's path block, which jumps to the
record's chain. -/

def trampolineJump (b : Nat) : Instr := .JAL .x0 (BitVec.ofNat 21 (4*at4 nonceWord b-4*(blockWord b+22)))

def trampolineAt (pc : Word) : Instr :=
  if pc = BitVec.ofNat 64 (4096+4*(blockWord 0+22)) then trampolineJump 0
  else if pc = BitVec.ofNat 64 (4096+4*(blockWord 1+22)) then trampolineJump 1
  else if pc = BitVec.ofNat 64 (4096+4*(blockWord 2+22)) then trampolineJump 2
  else trampolineJump 3

def chainEnter (s : MachineState) : MachineState := execInstrBr s (.JALR .x0 .x14 88)

def chainEntry (s : MachineState) : MachineState :=
  execInstrBr (chainEnter s) (trampolineAt (chainEnter s).pc)

set_option maxRecDepth 100000 in
theorem trampoline_facts : ∀ b : Fin 4,
    Decodes (blockWord b+22) (trampolineJump b) ∧ blockWord b+22 < 3086 ∧
    trampolineAt (BitVec.ofNat 64 (4096+4*(blockWord b+22))) = trampolineJump b ∧
    BitVec.ofNat 64 (4096+4*(blockWord b+22)) +
      signExtend21 (BitVec.ofNat 21 (4*at4 nonceWord b-4*(blockWord b+22))) =
      BitVec.ofNat 64 (4096+4*at4 nonceWord b) := by decide

set_option maxRecDepth 10000 in
theorem enter_decode : Decodes 43 (.JALR .x0 .x14 88) := by decide

structure ChainJump (s t : MachineState) (cost : Nat) : Prop where
  run : RunsOpeningBlock s t cost
  mem : t.mem = s.mem
  regs : ∀ r, t.getReg r = s.getReg r

theorem execute_chain_entry (s : MachineState) (ordinal : Nat)
    (pc0 : s.pc = BitVec.ofNat 64 (4096+4*43))
    (path : s.getReg .x14 = BitVec.ofNat 64 (blockPtr (recordBase ordinal))) :
    ChainJump s (chainEntry s) 2 ∧
      (chainEntry s).pc = BitVec.ofNat 64 (4096+4*at4 nonceWord (chainClass ordinal)) := by
  let b := chainClass ordinal
  have facts := trampoline_facts b
  have even := record_base_even ordinal
  have r1 := run_step s 43 _ (by decide) pc0 enter_decode rfl rfl
  have epc : (chainEnter s).pc = BitVec.ofNat 64 (4096+4*(blockWord b+22)) := by
    show (s.getReg .x14 + signExtend12 88) &&& ~~~1#64 = _
    have s88 : signExtend12 (88 : BitVec 12) = BitVec.ofNat 64 88 := by decide
    rw [path, s88, ← BitVec.ofNat_add]
    have e : blockPtr (recordBase ordinal)+88 = 4096+4*(blockWord b+22) := by
      unfold blockPtr blockWord tableWord
      show _ = 4096+4*(943+64*(recordBase ordinal % 8 / 2)+22)
      omega
    rw [e]
    apply mask_even
    · unfold blockWord tableWord; have := b.isLt; omega
    · omega
  have r2 := run_step (chainEnter s) (blockWord b+22) _ facts.2.1 epc facts.1 rfl rfl
  have same : chainEntry s = execInstrBr (chainEnter s) (trampolineJump b) := by
    unfold chainEntry; rw [epc, facts.2.2.1]
  have regs : ∀ r, (chainEntry s).getReg r = s.getReg r := by
    intro r
    rw [same]; rfl
  have mem : (chainEntry s).mem = s.mem := by
    rw [same]; rfl
  refine ⟨⟨by rw [same]; exact r1.next r2, mem, regs⟩, ?_⟩
  rw [same]
  show (chainEnter s).pc + signExtend21 _ = _
  rw [epc]
  exact facts.2.2.2


set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem nonce_layout : ∀ b : Fin 4,
    NonceAt (at4 nonceWord b+3) ((2*b.val) % 8) ∧
    at4 nonceWord b+3+nonceCost (2*b.val) = at4 nonceAdvanceWord b ∧
    at4 nonceAdvanceWord b+1 = at4 leafGroupWord b := by decide

def nonceCopy (state : MachineState) : MachineState :=
  nonceAdvance (nonceState (nonceSetup (chainEntry state)))

def nonceBlock (state : MachineState) : MachineState :=
  quad2Part (quadPart (leafPart (nonceCopy state)))

structure NonceTrace (state : MachineState) (index : Index) (ordinal : Nat) : Prop where
  run : RunsSlack state (nonceBlock state)
    (2+3+nonceCost (recordBase ordinal)+1+leafPartCost ordinal+quadPartCost ordinal+quad2PartCost ordinal)
  next : ChainCursor (nonceBlock state) index ordinal 0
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
  let cls := chainClass ordinal
  let entered := chainEntry state
  let prepared := nonceSetup entered
  let copied := nonceState prepared
  let middle := nonceCopy state
  have jump := execute_chain_entry state ordinal ready.pc ready.path
  have jr := jump.1.regs
  have jm : entered.mem = state.mem := jump.1.mem
  have cardinal : positions.card ≤ LENGTH := by simpa [Index] using Finset.card_le_univ positions
  have below : indicesBase+8*ordinal < proofBase := by
    have geometry := QOpening.indices_before_records
    omega
  have above : trapdoorBase ≤ indicesBase+8*ordinal := by unfold indicesBase; omega
  have readIndex : entered.getMem (entered.getReg .x8) = BitVec.ofNat 64 index.val := by
    rw [jr, show entered.getMem = state.getMem from by
      funext x; simp only [MachineState.getMem, jm], ready.index, ready.input _ above below]
    exact QOpening.input_index s layout trapdoor positions ordinal present
  have inputSafe : accessValid (entered.getReg .x8) 8 = true := by
    rw [jr, ready.index]
    apply QOpening.aligned_access
    · have aligned : indicesBase % 8 = 0 := by decide
      omega
    · have ram := packed_proof_memory
      have slots := QOpening.indices_before_records
      omega
  have setup := nonce_setup_post entered
  have advance := nonce_advance_post copied
  have landscape := all_nonce_copies_fit index ordinal (by omega)
  have nonceAligned : nonceAddress index % 8 = 0 := by
    have base : nonceBase % 8 = 0 := by decide
    unfold nonceAddress; omega
  have lay := nonce_layout cls
  have cmod : (2*cls.val) % 8 = recordBase ordinal % 8 := by
    have := record_class_mod ordinal 0; simpa using this
  have costEq : nonceCost (recordBase ordinal) = nonceCost (2*cls.val) := by
    unfold nonceCost; rw [cmod]
  have ram : MEMORY_BYTES < 2^64 := by decide
  have before : prepared.pc = BitVec.ofNat 64 (4096+4*(at4 nonceWord cls+3)) := by
    rw [setup.1, jump.2]
    change BitVec.ofNat 64 _+BitVec.ofNat 64 12 = _
    rw [← BitVec.ofNat_add]
    congr 1
  have body := nonce_body_done (at4 nonceWord cls+3) prepared (nonceAddress index) (recordBase ordinal)
    (by rw [costEq, lay.2.1]; exact (nonce_words_small cls).2.le)
    before (physical_nonce_source entered index ((jr .x22).trans ready.nonce) readIndex)
    ((setup.2.2.2.2 .x21 (by decide) (by decide)).trans ((jr .x21).trans ready.dest))
    nonceAligned landscape.2.1 (by omega) (by rw [← cmod]; exact lay.1) landscape.2.2.1 landscape.2.2.2
  have advancePC : copied.pc = BitVec.ofNat 64 (4096+4*at4 nonceAdvanceWord cls) := by
    rw [body.pc, costEq, lay.2.1]
  have kept (reg : Reg) (a : reg ≠ .x6) (b : reg ≠ .x7) (l : reg ≠ .x10) (c : reg ≠ .x21) (d : reg ≠ .x31)
      (m : reg ≠ .x11) :
      middle.getReg reg = state.getReg reg :=
    (advance.2.2.2 reg c).trans
      ((body.post.regs reg d m).trans ((setup.2.2.2.2 reg a b).trans (jr reg)))
  have startRun : RunsOpeningBlock entered prepared 3 :=
    fun fuel coins => execute_nonce_setup entered cls jump.2 inputSafe fuel coins
  have endRun : RunsOpeningBlock copied middle 1 :=
    fun fuel coins => execute_nonce_advance copied cls advancePC fuel coins
  have nonceBytes : ByteCopy state middle (nonceAddress index) (recordBase ordinal) 16 :=
    body.post.bytes.move (setup.2.1.trans jm).symm advance.2.1
  have middleInput : ∀ address < proofBase,
      middle.getMem (BitVec.ofNat 64 address) = state.getMem (BitVec.ofNat 64 address) := by
    intro address below
    have separate : proofBase ≤ recordBase ordinal := by unfold recordBase; omega
    have aligned : proofBase % 8 = 0 := by decide
    have stable := body.post.below (BitVec.ofNat 64 address) (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have : proofBase < 2^64 := (by decide); omega)]
      have : recordBase ordinal % 8 ≤ 6 := by omega
      have e := record_base_even ordinal
      have : proofBase+8 ≤ recordBase ordinal ∨ recordBase ordinal = proofBase := by
        unfold recordBase recordBytes; rcases Nat.eq_zero_or_pos ordinal with h | h
        · right; subst h; omega
        · left; have : 606 ≤ 606*ordinal := by omega
          omega
      omega)
    have saved : middle.mem = copied.mem := advance.2.1
    have reads : prepared.mem = state.mem := setup.2.1.trans jm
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
      rw [advance.1, advancePC, ← lay.2.2]
      change BitVec.ofNat 64 _+BitVec.ofNat 64 4 = _
      rw [← BitVec.ofNat_add]
      congr 1
    · change (nonceAdvance copied).getReg .x6 = _
      rw [advance.2.2.2 .x6 (by decide), body.post.regs .x6 (by decide) (by decide),
        setup.2.2.2.1, readIndex]
    · change (nonceAdvance copied).getReg .x21 = _
      rw [advance.2.2.1, body.post.regs .x21 (by decide) (by decide),
        setup.2.2.2.2 .x21 (by decide) (by decide), jr, ready.dest]
      exact (BitVec.ofNat_add (n := 64) (recordBase ordinal) 16).symm
  have leaves := execute_leaf_part middle index ordinal (by omega) entry
  have quads := execute_quad_part (leafPart middle) index ordinal (by omega) leaves.next
  have quad2s := execute_quad2_part (quadPart (leafPart middle)) index ordinal (by omega) quads.next
  have endFit : siblingDestination ordinal 0 = recordBase ordinal+304 := rfl
  have quadStart : quadDestination ordinal 0 = recordBase ordinal+112 := rfl
  have quad2Start : quad2Destination ordinal 0 = recordBase ordinal+208 := rfl
  have fitNonce := landscape.2.2.2
  have pr : proofBase ≤ recordBase ordinal := by unfold recordBase; omega
  refine ⟨(((((jump.1.run.next startRun).next body.run).next endRun).nextSlack leaves.run).next quads.run).next quad2s.run,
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
