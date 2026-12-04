import CommitGolfCandidate.QuadOpeningRecordsAPI
import CommitGolfCandidate.QuadOpeningRecordTail
import CommitGolfCandidate.QuadOpeningSetup
import CommitGolfCandidate.QOpeningRecordGroups

namespace TwoPermutationPrototype.QuadOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64
open QOpening (OpeningLayout sortedIndex SameOpeningInput trapdoorBase indicesBase nonceBase proofBase markBase RecordMarks groupsBefore machineMarks nat_address_injective)

attribute [local simp] QOpening.getReg_setReg QOpening.getReg_setMem MachineState.getReg_setPC

@[local simp] private theorem reg_zero (state : MachineState) : state.getReg .x0 = 0#64 := rfl

attribute [local irreducible] execute recordData

private theorem after_latch_memory (marked : MachineState) (ordinal : Nat) (final : Bool) :
    (afterLatch marked ordinal final).mem = marked.mem := by
  unfold afterLatch; split_ifs <;> rfl

private theorem after_latch_register (marked : MachineState) (ordinal : Nat) (final : Bool) (r : Reg) :
    (afterLatch marked ordinal final).getReg r = marked.getReg r := by
  unfold afterLatch; split_ifs <;> rfl

theorem next_class (ordinal : Nat) :
    (chainClass (ordinal+1)).val = ((chainClass ordinal).val+3)%4 := by
  have base : proofBase % 8 = 0 := by decide
  unfold chainClass recordBase recordBytes
  simp only
  omega

/-- The record tail's successor: the cap preparation after the last record, otherwise the next
record's chain. -/
private theorem run_latch (marked : MachineState) (ordinal : Nat) (last : Prop) [Decidable last]
    (pc : marked.pc = if last then BitVec.ofNat 64 (4096+4*stubWord (chainClass ordinal))
      else BitVec.ofNat 64 (4096+4*(chainHead (chainClass ordinal) 10+6))) :
    RunsOpeningBlock marked (afterLatch marked ordinal (decide last)) (latchCost ordinal (decide last)) ∧
      (afterLatch marked ordinal (decide last)).pc =
        if last then 0x1be8 else BitVec.ofNat 64 (4096+4*at4 nonceWord (chainClass (ordinal+1))) := by
  let b := chainClass ordinal
  have facts := tail_facts b
  have nc := next_class ordinal
  by_cases h : last
  · have bit : decide last = true := decide_eq_true h
    rw [bit, ite_eq_left h]
    have stubPC : marked.pc = BitVec.ofNat 64 (4096+4*stubWord b) := pc.trans (ite_eq_left h)
    refine ⟨?_, rfl⟩
    exact execute_jump marked (stubWord b) (stubJump b) 0x1be8 facts.2.1 stubPC facts.2.2.2.1 facts.2.2.2.2.1
  · have bit : decide last = false := decide_eq_false h
    rw [bit, ite_eq_right h]
    have fallPC : marked.pc = BitVec.ofNat 64 (4096+4*(chainHead b 10+6)) := pc.trans (ite_eq_right h)
    by_cases wrap : b.val = wrapClass
    · have w := wrap_facts
      have bEq : b = ⟨wrapClass, by decide⟩ := Fin.ext wrap
      have wrapPC : marked.pc = BitVec.ofNat 64 (4096+4*(chainHead wrapClass 10+6)) := by
        rw [fallPC, bEq]
      have zero : (chainClass (ordinal+1)) = 0 := by
        apply Fin.ext; rw [nc]; change (b.val+3)%4 = 0; rw [wrap]; decide
      have wrap' : (chainClass ordinal).val = wrapClass := wrap
      unfold afterLatch latchCost
      simp only [Bool.false_eq_true, if_false, wrap', if_true]
      refine ⟨execute_jump marked _ wrapJump _ w.2.1 wrapPC w.1 w.2.2, ?_⟩
      rw [zero]; rfl
    · have wrap' : ¬ (chainClass ordinal).val = wrapClass := wrap
      unfold afterLatch latchCost
      simp only [Bool.false_eq_true, if_false, wrap']
      refine ⟨fun fuel coins => by simp [Execution.charge], ?_⟩
      rw [fallPC, facts.2.2.2.2.2 wrap, nc]

private theorem execute_record_with_data (s : Submission)
    (trapdoor : BitVec (8*s.sizes.trapdoor)) (positions : Positions)
    (state prepared : MachineState) (ordinal : Nat) (present : ordinal < positions.card)
    (boundary : RecordBoundary s trapdoor positions state ordinal)
    (data : RecordData state prepared (sortedIndex positions ordinal present) ordinal) :
    OneRecord s trapdoor positions state
      (afterLatch (recordTailPrefix (chainClass ordinal) prepared 6) ordinal (decide (ordinal+1=positions.card)))
        ordinal present := by
  have selReg (r : Reg) : state.getReg r = state.getReg r := rfl
  have selMem (a : Word) : state.getMem a = state.getMem a := rfl
  have selByte (a : Word) : state.getByte a = state.getByte a := rfl
  let index := sortedIndex positions ordinal present
  let b := chainClass ordinal
  let marked := recordTailPrefix b prepared 6
  let done := afterLatch marked ordinal (decide (ordinal+1=positions.card))
  let group := Sampling.capGroup index
  let markAddr := markBase+8*group
  have card : positions.card ≤ LENGTH := by simpa [Index] using Finset.card_le_univ positions
  have pc : prepared.pc = BitVec.ofNat 64 (4096+4*chainHead b 10) := data.cursor.pc
  have groupBound : group < 512 := (lower_cap_range index).2
  have markFit : markAddr < trapdoorBase := by
    have room := QOpening.marks_before_trapdoor
    unfold markAddr
    omega
  have address : QOpening.recordMarkAddress prepared = BitVec.ofNat 64 markAddr :=
    QOpening.record_mark_address prepared group
      (((data.register .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (selReg .x26)).trans boundary.marks)
      data.cursor.node
  have safe : accessValid (QOpening.recordMarkAddress prepared) 8 = true := by
    rw [address]
    apply QOpening.aligned_access
    · have aligned : markBase % 8 = 0 := by decide
      unfold markAddr
      omega
    · have room : trapdoorBase+8 ≤ MEMORY_BYTES := by decide
      omega
  have post := record_tail_post b prepared pc
  have left : prepared.getReg .x18 = BitVec.ofNat 64 (indicesBase+8*positions.card) :=
    ((data.register .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (selReg .x18)).trans boundary.left
  have pointer := ((data.register .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (selReg .x8)).trans boundary.index
  have nowEnd : prepared.getReg .x8 + 8#64 = prepared.getReg .x18 ↔ ordinal+1=positions.card := by
    have bound : indicesBase+8*LENGTH+8 < 2^64 := by
      norm_num [indicesBase, trapdoorBase, QOpening.trapdoorBytes, LENGTH, LOG_LENGTH]
    rw [pointer, left, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    constructor
    · intro z
      have eq := nat_address_injective (by omega) (by omega) z
      omega
    · intro z
      rw [← z]
      congr 1 <;> omega
  have markPC : marked.pc = if ordinal+1=positions.card then BitVec.ofNat 64 (4096+4*stubWord b)
      else BitVec.ofNat 64 (4096+4*(chainHead b 10+6)) := by
    rw [post.2.2.2.2.2]
    by_cases h : ordinal+1=positions.card
    · rw [if_pos (nowEnd.mpr h), if_pos h]
    · rw [if_neg (fun z => h (nowEnd.mp z)), if_neg h]
  have doneMem : done.mem = marked.mem := after_latch_memory marked _ _
  have doneReg (r : Reg) : done.getReg r = marked.getReg r := after_latch_register marked _ _ r
  have saved (r : Reg) (a : r ≠ .x6) (b' : r ≠ .x7) (c : r ≠ .x21) (d : r ≠ .x31)
      (e : r ≠ .x8) (_f : r ≠ .x18) (g : r ≠ .x10) (h : r ≠ .x11) (i : r ≠ .x30) (_j : r ≠ .x14) :
      done.getReg r = state.getReg r :=
    (doneReg r).trans ((post.2.2.2.2.1 r b' e c).trans (data.register r a b' g h c i d))
  have one : prepared.getReg .x23 = 1#64 :=
    ((data.register .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (selReg .x23)).trans boundary.one
  have store : done.mem = (prepared.setMem (BitVec.ofNat 64 markAddr) 1#64).mem :=
    (doneMem.trans post.1).trans (by rw [address, one])
  have stableWord (query : Word) (neq : query ≠ BitVec.ofNat 64 markAddr) :
      done.getMem query = prepared.getMem query := by
    have same := congrFun store query
    exact same.trans (MachineState.getMem_setMem_ne neq)
  have fit64 : MEMORY_BYTES+8 ≤ 2^64 := by decide
  have stableByte (query : Nat) (fit : query < MEMORY_BYTES) (above : trapdoorBase ≤ query) :
      done.getByte (BitVec.ofNat 64 query) = prepared.getByte (BitVec.ofNat 64 query) := by
    have different : alignToDword (BitVec.ofNat 64 query) ≠ BitVec.ofNat 64 markAddr := by
      intro same
      have aligned := aligned_dword_above trapdoorBase query (by decide) above (by omega)
      rw [same, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : markAddr < 2^64)] at aligned
      omega
    simp only [MachineState.getByte, stableWord _ different]
  have markRun : RunsOpeningBlock prepared marked 6 := fun fuel coins =>
    execute_record_tail b prepared pc fuel coins safe
  have latch := @run_latch marked ordinal (ordinal+1=positions.card) inferInstance markPC
  have nextPC : done.pc = (if ordinal+1=positions.card then 0x1be8
      else BitVec.ofNat 64 (4096+4*at4 nonceWord (chainClass (ordinal+1)))) := latch.2
  refine ⟨?_, ⟨nextPC,
    (saved .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans boundary.heap,
    ?_, (saved .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans boundary.nonce,
    ?_, (saved .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans boundary.leaves,
    ?_, (doneReg .x18).trans (post.2.2.1.trans left),
    (saved .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans boundary.marks,
    (saved .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans boundary.one,
    (saved .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans boundary.capHeap,
    (saved .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans boundary.capLeaves,
    (saved .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans boundary.proofBegin,
    (saved .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans boundary.groups,
    (saved .x28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans boundary.quads,
    (saved .x29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans boundary.quad2s,
    (saved .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans boundary.split,
    (saved .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans boundary.scale⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have tail : RunsOpeningBlock prepared done (6+latchCost ordinal (decide (ordinal+1=positions.card))) :=
      markRun.next latch.1
    have whole := data.run.nextExact tail
    change RunsSlack state done (recordCost ordinal (decide (ordinal+1=positions.card)))
    unfold recordCost
    rw [Nat.add_assoc]
    exact whole
  · have bump := congrArg (fun a : Word => a+8#64) pointer
    apply (doneReg .x8).trans (post.2.1.trans (bump.trans _))
    rw [← BitVec.ofNat_add]
    congr 1
  · have e : recordBase ordinal + 606 = recordBase (ordinal+1) := by
      unfold recordBase recordBytes; ring
    rw [doneReg .x21, post.2.2.2.1, data.cursor.dest, ← BitVec.ofNat_add, e]
  · intro query above below
    have limit : proofBase < 2^64 := by decide
    have neq : BitVec.ofNat 64 query ≠ BitVec.ofNat 64 markAddr := by
      intro same
      have eq := nat_address_injective (by omega) (by omega) same
      omega
    exact (stableWord _ neq).trans (((data.input _ below).trans (selMem _)).trans (boundary.input _ above below))
  · intro node bounded
    change machineMarks done node = if node=group then 1 else machineMarks state node
    by_cases same : node = group
    · subst node
      rw [ite_eq_left rfl]
      exact (congrFun store (BitVec.ofNat 64 markAddr)).trans MachineState.getMem_setMem_eq
    · have fit := QOpening.marks_before_trapdoor
      have heapFit : trapdoorBase < 2^64 := by decide
      have different : BitVec.ofNat 64 (markBase+8*node) ≠ BitVec.ofNat 64 markAddr := by
        intro sameAddr
        have eq := nat_address_injective (by omega) (by omega) sameAddr
        unfold markAddr at eq
        apply same
        omega
      have valid : markBase+8*node < proofBase := by
        have afterHeap : trapdoorBase ≤ proofBase := by decide
        omega
      rw [ite_eq_right same]
      exact (stableWord _ different).trans ((data.input _ valid).trans (selMem _))
  · intro query fit above outside
    exact (stableByte query fit above).trans ((data.frame query (by omega) outside).trans (selByte _))
  · intro b inside
    have fits := all_record_ends_fit ordinal (by omega)
    have mem : MEMORY_BYTES+8 ≤ 2^64 := by decide
    have low : trapdoorBase ≤ proofBase := by decide
    have targetFit : recordBase ordinal+b < MEMORY_BYTES := by unfold recordBase recordBytes at *; omega
    exact (stableByte _ (by omega) (by unfold recordBase; omega)).trans ((data.nonce b inside).trans (selByte _))
  · intro j valid b inside
    have fits := (all_leaf_copies_fit index ordinal j (by omega) valid).2.2.2.1
    have mem : MEMORY_BYTES+8 ≤ 2^64 := by decide
    have low : trapdoorBase ≤ proofBase := by decide
    exact (stableByte _ (by omega) (by unfold leafDestination recordBase; omega)).trans ((data.leaf j valid b inside).trans (selByte _))
  · intro j valid b inside
    have fits := (all_quad_copies_fit index ordinal j (by omega) valid).2.2.2.1
    have mem : MEMORY_BYTES+8 ≤ 2^64 := by decide
    have low : trapdoorBase ≤ proofBase := by decide
    exact (stableByte _ (by omega) (by unfold quadDestination recordBase; omega)).trans ((data.quad j valid b inside).trans (selByte _))
  · intro j valid b inside
    have fits := (all_quad2_copies_fit index ordinal j (by omega) valid).2.2.2.1
    have mem : MEMORY_BYTES+8 ≤ 2^64 := by decide
    have low : trapdoorBase ≤ proofBase := by decide
    exact (stableByte _ (by omega) (by unfold quad2Destination recordBase; omega)).trans ((data.quad2 j valid b inside).trans (selByte _))
  · intro l hl b inside
    have fits := (all_sibling_copies_fit index ordinal l (by omega) hl).2.2.2
    have mem : MEMORY_BYTES+8 ≤ 2^64 := by decide
    have low : trapdoorBase ≤ proofBase := by decide
    exact (stableByte _ (by omega) (by unfold siblingDestination recordBase; omega)).trans ((data.sibling l hl b inside).trans (selByte _))

theorem execute_record (s : Submission) (layout : OpeningLayout s)
    (trapdoor : BitVec (8*s.sizes.trapdoor)) (positions : Positions)
    (state : MachineState) (ordinal : Nat) (present : ordinal < positions.card)
    (boundary : RecordBoundary s trapdoor positions state ordinal) :
    OneRecord s trapdoor positions state (runRecord state ordinal (decide (ordinal+1=positions.card))) ordinal present :=
  execute_record_with_data s trapdoor positions state (recordData state)
    ordinal present boundary
    (execute_record_data s layout trapdoor positions state ordinal present (boundary.start present))

end TwoPermutationPrototype.QuadOpening
