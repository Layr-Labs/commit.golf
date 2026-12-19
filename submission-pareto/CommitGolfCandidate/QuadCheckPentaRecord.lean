import CommitGolfCandidate.QuadCheckPentaLoop
import CommitGolfCandidate.QuadCheckPentaRecordCode
import CommitGolfCandidate.QuadRecordLeafBlock
import CommitGolfCandidate.QuadRecordLeafMeaning
import CommitGolfCandidate.K1CheckARun

/-! One complete K1 penta record: rank dispatcher (word 22 -> 4926..4930), either the K1 A-leaf
routine (4931..4997) or the salt-first record leaf (23..59), eleven 5-ary levels (367..442),
commitment comparison (443..457), rejecting branch (458) or record latch (459, 269..272). -/
namespace TwoPermutationPrototype.Quad.Checker
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open TwoPermutationPrototype.Quad (PentaPath PentaOpening PentaOpeningV pentaSlot)
open TwoPermutationPrototype.Quad.RecordLeaf
open TwoPermutationPrototype.Checker (beginRecord honestIndex check_recorded_bind check_recorded_map
  aligned_digest_frame aligned_buffer_frame buffer_window checker_value_data)
open TwoPermutationPrototype.Packed (copy_field_execute)
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-- The record's first sibling word (eight-aligned, after the salt and the virtual index). -/
def siblingWord (ordinal : Nat) : Nat := 1350566927+291*ordinal

theorem sibling_word_bytes (ordinal : Nat) : 8*siblingWord ordinal=checkProofByte ordinal+24 := by
  unfold siblingWord checkProofByte; omega

/-- The record's virtual index as stored in the loader. -/
def recordVirt (input : CheckInput) (ordinal : Nat) : Nat :=
  (memoryView (loaderReference.initialState .check input) (siblingWord ordinal-1)).toNat

structure RecordOutcome where
  state : MachineState
  steps : Nat
  cycles : Nat
  rows : List PublicRow
  accepted : Bool

noncomputable def k1RawLeaf (oracle : Oracle) (ordinal : Nat) (index : Index) (s : MachineState) :
    MachineState × List PublicRow :=
  if isAHead index then
    let res := (checkEvaluation oracle (recordRows (aLeafQueries (aEntry s) (checkSourceWord ordinal) index))).1
    (res.1.setPC 0x10e8, res.2)
  else
    rawLeaf oracle ordinal index (sfPre s)

def k1LeafNonce (index : Index) (s : MachineState) : Words 2 :=
  if isAHead index then checkerNonce (aStaged (aEntry s)) else checkerNonce (staged (sfPre s))

def k1LeafSteps (index : Index) : Nat := if isAHead index then 70 else 41
def k1LeafCycles (index : Index) : Nat := if isAHead index then 87 else 58

noncomputable def recordOutcome (oracle : Oracle) (ordinal : Nat) (index : Index) (s : MachineState) :
    RecordOutcome := by
  classical
  let raw := k1RawLeaf oracle ordinal index s
  let e := entryState raw.1
  let levels := levelsRun oracle 18 e
  let branch := branchState (compareState levels.1)
  let baseSteps := k1LeafSteps index + 8 + 74 * 18 + 15 + 1
  let baseCycles := k1LeafCycles index + 8 + 1782 + 15 + 1
  exact if (compareState levels.1).getReg .x31=0#64 then
      ⟨latchState branch, baseSteps + 5, baseCycles + 5, raw.2++levels.2, true⟩
    else ⟨branch, baseSteps, baseCycles, raw.2++levels.2, false⟩

structure RecordFacts (oracle : Oracle) (input : CheckInput) (ordinal : Nat)
    (present : ordinal < input.positions.card) (before : MachineState) (out : RecordOutcome) : Prop where
  steps : out.steps≤2048
  run : ∀ fuel,
    let tail := checkEvaluation oracle (recordRows (execute packedImage fuel out.state false))
    checkEvaluation oracle (recordRows (execute packedImage (out.steps+fuel) before false)) =
      ((tail.1.1.charge out.cycles 20,out.rows++tail.1.2),20+tail.2)
  rejected : out.accepted=false → out.state.pc=0x15b0
  cursor : out.accepted=true → RecordCursor input (ordinal+1) out.state
  frame : out.accepted=true → RecordInputFrame input (ordinal+1) out.state
  opening : out.accepted=true →
    let index := honestIndex input.positions ordinal present
    PentaOpeningV oracle index.val (input.values index) input.commitment out.rows (recordVirt input ordinal)
  honest : ∀ message salts, input=honestCheckInput oracle message input.positions salts → out.accepted=true

attribute [local irreducible] execute readBuffer checkEvaluation recordRows levelsRun entryState compareState
  branchState latchState

private theorem nonce_stage_run (input : CheckInput) (ordinal : Nat) (h : ordinal < input.positions.card)
    (s : MachineState) (fits : ProofWithin input) (cursor : RecordCursor input ordinal s) (fuel : Nat) :
    execute packedImage (16+fuel) (beginRecord s 6) false =
      (do let result ← execute packedImage fuel (staged s) false; return result.charge 16 0) :=
  copy_field_execute (fieldCode .nonce) _ _ _ (stage_ready input ordinal h s fits cursor) fuel false

private theorem sf_cursor (input : CheckInput) (ordinal : Nat) (s : MachineState)
    (c : RecordCursor input ordinal s) : RecordCursor input ordinal (sfPre s) := by
  have keep (r : Reg) (a : r ≠ .x7) (b : r ≠ .x29) (d : r ≠ .x6) := sf_pre_register s r a b d
  exact ⟨(sf_pre_pc s).trans c.pc, (keep .x8 (by decide) (by decide) (by decide)).trans c.index,
    (keep .x19 (by decide) (by decide) (by decide)).trans c.value,
    (keep .x21 (by decide) (by decide) (by decide)).trans c.proof,
    (keep .x18 (by decide) (by decide) (by decide)).trans c.remaining,
    (keep .x3 (by decide) (by decide) (by decide)).trans c.tag,
    (keep .x9 (by decide) (by decide) (by decide)).trans c.commitment,
    (keep .x20 (by decide) (by decide) (by decide)).trans c.challengeLength,
    (keep .x22 (by decide) (by decide) (by decide)).trans c.proofEnd,
    (keep .x23 (by decide) (by decide) (by decide)).trans c.digest,
    (keep .x24 (by decide) (by decide) (by decide)).trans c.pair,
    (keep .x25 (by decide) (by decide) (by decide)).trans c.capRoots,
    (keep .x26 (by decide) (by decide) (by decide)).trans c.marks,
    (keep .x27 (by decide) (by decide) (by decide)).trans c.capCount,
    (keep .x5 (by decide) (by decide) (by decide)).trans c.selector,
    (keep .x4 (by decide) (by decide) (by decide)).trans c.nonceScratch⟩

private theorem sf_frame (input : CheckInput) (ordinal : Nat) (s : MachineState)
    (f : RecordInputFrame input ordinal s) : RecordInputFrame input ordinal (sfPre s) := by
  intro w wb used
  exact (congrFun (sf_pre_mem s) (wordAddress w)).trans (f w wb used)

private theorem a_ready_of_cursor (input : CheckInput) (ordinal : Nat) (present : ordinal < input.positions.card)
    (s : MachineState) (fits : ProofWithin input) (cursor : RecordCursor input ordinal s)
    (framed : RecordInputFrame input ordinal s)
    (ahead : isAHead (honestIndex input.positions ordinal present).val = true) :
    AReady (aEntry s) (checkSourceWord ordinal) (checkProofByte ordinal)
      (honestIndex input.positions ordinal present).val := by
  let idx := (honestIndex input.positions ordinal present).val
  have entryPC : s.pc = 0x1058 := cursor.pc.trans (ite_eq_right (by omega))
  have loaded := loaded_index input ordinal present s cursor framed
  have rk0 : machineRank idx.val = 0 := (machine_rank_ahead idx).mpr ahead
  have r7 : (dispatched s).getReg .x7 = 0 := by
    rw [dispatched_rank s idx.val idx.isLt loaded, rk0]; rfl
  obtain ⟨epc, _, ex6, ekeep⟩ := a_entry_post s entryPC r7
  obtain ⟨aligned, _, _, room, _⟩ := quad_record_geometry input ordinal present fits
  have card := checker_positions_bound input
  refine ⟨epc, (ekeep .x19 (by decide) (by decide) (by decide)).trans cursor.value,
    (ekeep .x21 (by decide) (by decide) (by decide)).trans cursor.proof,
    (ekeep .x4 (by decide) (by decide) (by decide)).trans cursor.nonceScratch,
    (ekeep .x23 (by decide) (by decide) (by decide)).trans cursor.digest,
    (ekeep .x5 (by decide) (by decide) (by decide)).trans cursor.selector,
    (ekeep .x3 (by decide) (by decide) (by decide)).trans cursor.tag,
    ex6.trans loaded, ahead, ?_, ?_, ?_, ?_, aligned⟩
  · unfold checkSourceWord; omega
  · unfold checkSourceWord; omega
  · unfold checkProofByte; omega
  · omega

theorem raw_digest_rows (oracle : Oracle) (ordinal : Nat) (index : Index) (s : MachineState) :
    let message := window (memoryView (staged s)) (checkSourceWord ordinal+5)
    let nonce := checkerNonce (staged s)
    let a := pinnedFirstRow oracle.permutation index message
    let b := pinnedSecondRow oracle.permutation index nonce a.2 message
    (rawLeaf oracle ordinal index s).2=[.permutation a.1 a.2,.permutation b.1 b.2] ∧
      readBuffer (rawLeaf oracle ordinal index s).1 12288 32=outputDigest b.2 := by
  unfold rawLeaf
  rw [checker_leaf_rows]
  exact ⟨rfl,checker_leaf_digest _ _ _ _⟩

private structure K1LeafFacts (oracle : Oracle) (input : CheckInput) (ordinal : Nat)
    (present : ordinal < input.positions.card) (s : MachineState) : Prop where
  pc : (k1RawLeaf oracle ordinal (honestIndex input.positions ordinal present).val s).1.pc = 0x10e8
  node : (k1RawLeaf oracle ordinal (honestIndex input.positions ordinal present).val s).1.getReg .x6 =
      BitVec.ofNat 64 (honestIndex input.positions ordinal present).val.val
  size : (k1RawLeaf oracle ordinal (honestIndex input.positions ordinal present).val s).1.getReg .x11 = 200
  prim : (k1RawLeaf oracle ordinal (honestIndex input.positions ordinal present).val s).1.getReg .x13 = 1
  keep : ∀ reg : Reg, reg≠.x6 → reg≠.x7 → reg≠.x29 → reg≠.x28 → reg≠.x10 → reg≠.x11 → reg≠.x13 → reg≠.x12 → reg≠.x31 →
      (k1RawLeaf oracle ordinal (honestIndex input.positions ordinal present).val s).1.getReg reg = s.getReg reg
  frame : ∀ word < 2^33, (word<checkSourceWord ordinal ∨ checkSourceWord ordinal+26≤word) → 1625≤word →
      memoryView (k1RawLeaf oracle ordinal (honestIndex input.positions ordinal present).val s).1 word = memoryView s word
  meaning :
      let item := honestIndex input.positions ordinal present
      let idx := item.val
      let a := pinnedFirstRow oracle.permutation idx (entryWords (input.values item))
      let b := pinnedSecondRow oracle.permutation idx (k1LeafNonce idx s) a.2 (entryWords (input.values item))
      (k1RawLeaf oracle ordinal idx s).2 = [.permutation a.1 a.2, .permutation b.1 b.2] ∧
      readBuffer (k1RawLeaf oracle ordinal idx s).1 12288 32 = outputDigest b.2
  honestNonce : ∀ message salts, input = honestCheckInput oracle message input.positions salts →
      k1LeafNonce (honestIndex input.positions ordinal present).val s =
        saltWords (salts (honestIndex input.positions ordinal present).val)
  leafRun : ∀ more,
      let idx := (honestIndex input.positions ordinal present).val
      let raw := k1RawLeaf oracle ordinal idx s
      let e := entryState raw.1
      let tail := checkEvaluation oracle (recordRows (execute packedImage more e false))
      checkEvaluation oracle (recordRows (execute packedImage (k1LeafSteps idx + 8 + more) s false)) =
        ((tail.1.1.charge (k1LeafCycles idx + 8) 2, raw.2++tail.1.2), 2+tail.2)

attribute [local irreducible] aSecondReply aStaged aEntry sfPre

private theorem setPC_mem (s : MachineState) (pc : Word) : (s.setPC pc).mem = s.mem := by
  cases s; rfl

private theorem viewEq (a b : MachineState) (same : a.mem = b.mem) (w : Nat) :
    memoryView a w = memoryView b w := by
  simp only [memoryView, MachineState.getMem, same]

private theorem k1_leaf_facts_a (oracle : Oracle) (input : CheckInput) (ordinal : Nat)
    (present : ordinal < input.positions.card) (s : MachineState) (fits : ProofWithin input)
    (cursor : RecordCursor input ordinal s) (framed : RecordInputFrame input ordinal s)
    (ahead : isAHead (honestIndex input.positions ordinal present).val = true) :
    K1LeafFacts oracle input ordinal present s := by
  let item := honestIndex input.positions ordinal present
  let idx := item.val
  let raw := k1RawLeaf oracle ordinal idx s
  let e := entryState raw.1
  have card := checker_positions_bound input
  have entryPC : s.pc=0x1058 := cursor.pc.trans (ite_eq_right (by omega))
  have access : accessValid (s.getReg .x8) 8=true := by
    rw [cursor.index]; apply word_access; unfold checkIndexWord; omega
  have loaded := loaded_index input ordinal present s cursor framed
  have viewEq (a b : MachineState) (same : a.mem=b.mem) (w : Nat) : memoryView a w=memoryView b w := by
    simp only [memoryView,MachineState.getMem,same]
  have rk0 : machineRank idx.val = 0 := (machine_rank_ahead idx).mpr ahead
  have r7 : (dispatched s).getReg .x7 = 0 := by
    rw [dispatched_rank s idx.val idx.isLt loaded, rk0]; rfl
  obtain ⟨epc, emem, ex6, ekeep⟩ := a_entry_post s entryPC r7
  have aReady := a_ready_of_cursor input ordinal present s fits cursor framed ahead
  have rowsEq := a_leaf_rows oracle (aEntry s) (checkSourceWord ordinal) idx
  let a1 := (pinnedFirstRow oracle.permutation idx (window (memoryView (aEntry s)) (checkSourceWord ordinal+5))).2
  let b1 := (pinnedSecondRow oracle.permutation idx (checkerNonce (aStaged (aEntry s))) a1
      (window (memoryView (aEntry s)) (checkSourceWord ordinal+5))).2
  let sec := aSecondReply (aEntry s) a1 b1
  let rlist : List PublicRow :=
    [.permutation (pinnedFirstRow oracle.permutation idx (window (memoryView (aEntry s)) (checkSourceWord ordinal+5))).1 a1,
     .permutation (pinnedSecondRow oracle.permutation idx (checkerNonce (aStaged (aEntry s))) a1
      (window (memoryView (aEntry s)) (checkSourceWord ordinal+5))).1 b1]
  have rawDef : raw = (sec.setPC 0x10e8, rlist) := by
    dsimp only [raw]; unfold k1RawLeaf; rw [if_pos ahead, rowsEq]
  have msgEq : window (memoryView (aEntry s)) (checkSourceWord ordinal+5) = entryWords (input.values item) := by
    have stable : readBuffer (aEntry s) (8 * (checkSourceWord ordinal + 5)) (8 * 32) =
        readBuffer s (8 * (checkSourceWord ordinal + 5)) (8 * 32) :=
      read_buffer_memory_congr _ _ emem _ _
    exact checker_value_data (fun _ => input.values item) item.val
      (stable.trans (record_input_value input ordinal present s framed))
  have nonceEq : k1LeafNonce idx s = checkerNonce (aStaged (aEntry s)) := by
    unfold k1LeafNonce; rw [if_pos ahead]
  refine ⟨by change raw.1.pc = _; rw [rawDef]; rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change raw.1.getReg .x6 = _; rw [rawDef]; simp only [MachineState.getReg_setPC]
    exact (a_second_register a1 b1 .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ex6.trans loaded)
  · change raw.1.getReg .x11 = _; rw [rawDef]; simp only [MachineState.getReg_setPC]
    exact a_second_x11 aReady a1 b1
  · change raw.1.getReg .x13 = _; rw [rawDef]; simp only [MachineState.getReg_setPC]
    exact a_second_x13 aReady a1 b1
  · intro r h6 h7 h29 h28 h10 h11 h13 h12 h31
    change raw.1.getReg r = _; rw [rawDef]; simp only [MachineState.getReg_setPC]
    exact (a_second_register a1 b1 r h28 h10 h11 h13 h31 h12).trans (ekeep r h6 h7 h29)
  · intro w wb _ wge
    change memoryView raw.1 w = _; rw [rawDef]
    have step1 : memoryView (sec.setPC 0x10e8) w = memoryView sec w := viewEq (sec.setPC 0x10e8) sec (setPC_mem sec 0x10e8) w
    have step2 : memoryView sec w = memoryView (aEntry s) w := a_second_frame aReady a1 b1 w wb (Or.inr (by omega))
    exact step1.trans (step2.trans (viewEq (aEntry s) s emem w))
  · change raw.2 = _ ∧ readBuffer raw.1 12288 32 = _
    rw [rawDef, nonceEq]
    rw [read_buffer_memory_congr (sec.setPC 0x10e8) sec (setPC_mem sec 0x10e8)]
    have dig : readBuffer sec 12288 32 = outputDigest b1 := a_second_digest a1 b1
    rw [dig]
    dsimp only [rlist, a1, b1]
    rw [msgEq]
    exact ⟨rfl, rfl⟩
  · intro message salts canonical
    change k1LeafNonce idx s = _
    rw [nonceEq]
    have stagedPtr : (aStaged (aEntry s)).getReg .x4 = wordAddress 1534 := by
      rw [a_staged_register .x4 (by decide) (by decide) (by decide) (by decide) (by decide), aReady.scratch]; rfl
    have loaded' : RecordInputFrame (honestCheckInput oracle message input.positions salts) ordinal s :=
      Eq.mp (congrArg (fun data => RecordInputFrame data ordinal s) canonical) framed
    have rawN := quad_record_nonce oracle message input.positions salts ordinal present s loaded'
    have copied := (a_staged_read aReady).trans ((read_buffer_memory_congr _ _ emem _ _).trans rawN)
    rw [checker_nonce_words _ 1534 stagedPtr, buffer_window (aStaged (aEntry s)) 1534 2]
    change (fun i : Fin 2 => (readBuffer (aStaged (aEntry s)) 12272 16).extractLsb' (64*i.val) 64) = _
    rw [copied]; rfl
  · intro more
    have stEq : k1LeafSteps idx = 70 := by unfold k1LeafSteps; rw [if_pos ahead]
    have cyEq : k1LeafCycles idx = 87 := by unfold k1LeafCycles; rw [if_pos ahead]
    change checkEvaluation oracle (recordRows (execute packedImage (k1LeafSteps idx + 8 + more) s false)) =
      let tail := checkEvaluation oracle (recordRows (execute packedImage more e false))
      ((tail.1.1.charge (k1LeafCycles idx + 8) 2, raw.2++tail.1.2), 2+tail.2)
    rw [stEq, cyEq, show 70 + 8 + more = 5 + (65 + (8 + more)) by omega,
      execute_a_dispatch s entryPC access r7]
    simp only [bind_pure_comp, check_recorded_map]
    rw [execute_a_leaf aReady, check_recorded_bind]
    simp only [bind_pure_comp, check_recorded_map]
    have stEq' : (checkEvaluation oracle (recordRows (aLeafQueries (aEntry s) (checkSourceWord ordinal) idx))).1.1 = sec :=
      congrArg (fun x => x.1.1) rowsEq
    have cntEq : (checkEvaluation oracle (recordRows (aLeafQueries (aEntry s) (checkSourceWord ordinal) idx))).2 = 2 :=
      congrArg Prod.snd rowsEq
    have rowsEq2 : (checkEvaluation oracle (recordRows (aLeafQueries (aEntry s) (checkSourceWord ordinal) idx))).1.2 = raw.2 := by
      rw [rawDef]; exact congrArg (fun x => x.1.2) rowsEq
    have eEq : entryState (sec.setPC 0x10e8) = e := by
      dsimp only [e]; rw [rawDef]
    let W := siblingWord ordinal - 3
    have secRec : sec.getReg .x21 = wordAddress W := by
      have k21 := (a_second_register a1 b1 .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((ekeep .x21 (by decide) (by decide) (by decide)).trans cursor.proof)
      rw [k21]; unfold wordAddress W siblingWord checkProofByte; congr 1; omega
    rw [stEq', cntEq, rowsEq2, execute_a_enter sec (a_second_pc aReady a1 b1) W secRec (by unfold W siblingWord; omega) more]
    simp only [bind_pure_comp, check_recorded_map, eEq]
    refine Prod.ext (Prod.ext ?_ rfl) (by omega)
    cases (checkEvaluation oracle (recordRows (execute packedImage more e false))).1.1
    simp [Execution.charge]; omega

private theorem k1_leaf_facts_sf (oracle : Oracle) (input : CheckInput) (ordinal : Nat)
    (present : ordinal < input.positions.card) (s : MachineState) (fits : ProofWithin input)
    (cursor : RecordCursor input ordinal s) (framed : RecordInputFrame input ordinal s)
    (ahead : ¬isAHead (honestIndex input.positions ordinal present).val = true) :
    K1LeafFacts oracle input ordinal present s := by
  let item := honestIndex input.positions ordinal present
  let idx := item.val
  let raw := k1RawLeaf oracle ordinal idx s
  let e := entryState raw.1
  have card := checker_positions_bound input
  have entryPC : s.pc=0x1058 := cursor.pc.trans (ite_eq_right (by omega))
  have access : accessValid (s.getReg .x8) 8=true := by
    rw [cursor.index]; apply word_access; unfold checkIndexWord; omega
  have loaded := loaded_index input ordinal present s cursor framed
  have viewEq (a b : MachineState) (same : a.mem=b.mem) (w : Nat) : memoryView a w=memoryView b w := by
    simp only [memoryView,MachineState.getMem,same]
  have notA : isAHead idx = false := Bool.eq_false_iff.mpr ahead
  have rkNz : machineRank idx.val ≠ 0 := mt (machine_rank_ahead idx).mp ahead
  have r7 : (dispatched s).getReg .x7 ≠ 0 := by
    rw [dispatched_rank s idx.val idx.isLt loaded]
    intro h
    have hv := congrArg BitVec.toNat h
    have mr : machineRank idx.val < 11 := Nat.mod_lt _ (by decide)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hv
    exact rkNz hv
  have sfC := sf_cursor input ordinal s cursor
  have sfF := sf_frame input ordinal s framed
  have rawDef : raw = rawLeaf oracle ordinal idx (sfPre s) := by
    dsimp only [raw]; unfold k1RawLeaf; rw [if_neg ahead]
  have nonceEq : k1LeafNonce idx s = checkerNonce (staged (sfPre s)) := by
    unfold k1LeafNonce; rw [if_neg ahead]
  obtain ⟨rawPc, rawNode, rawKept, rawFrame⟩ := raw_view oracle input ordinal present (sfPre s) fits sfC sfF notA
  have readyLeaf := leaf_ready input ordinal present (sfPre s) fits sfC sfF notA
  have rawSize : raw.1.getReg .x11 = 200 ∧ raw.1.getReg .x13 = 1 := by
    rw [rawDef]; unfold rawLeaf; rw [checker_leaf_rows]
    exact ⟨(checker_leaf_preserved_register _ _ _ _ .x11 (by decide) (by decide) (by decide)).trans readyLeaf.size,
      (checker_leaf_preserved_register _ _ _ _ .x13 (by decide) (by decide) (by decide)).trans readyLeaf.primitive⟩
  have meaning := raw_digest_rows oracle ordinal idx (sfPre s)
  have values := staged_entry_words input ordinal present (sfPre s) fits sfC sfF
  dsimp only at meaning
  rw [values] at meaning
  have rawPc' : raw.1.pc = 0x10e8 := by change raw.1.pc = _; rw [rawDef]; exact rawPc
  have rawNode' : raw.1.getReg .x6 = BitVec.ofNat 64 idx.val := by
    change raw.1.getReg .x6 = _; rw [rawDef]; exact rawNode
  refine ⟨rawPc', rawNode', rawSize.1, rawSize.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro r h6 h7 h29 h28 h10 h11 h13 h12 h31
    change raw.1.getReg r = _; rw [rawDef]
    exact (rawKept r h6 h28 h10 h11 h13 h12 h31).trans (sf_pre_register s r h7 h29 h6)
  · intro w wb out1 wge
    change memoryView raw.1 w = _; rw [rawDef]
    exact (rawFrame w wb out1 (Or.inr (by omega))).trans (viewEq _ _ (sf_pre_mem s) w)
  · change raw.2 = _ ∧ readBuffer raw.1 12288 32 = _; rw [rawDef, nonceEq]; exact meaning
  · intro message salts canonical
    change k1LeafNonce idx s = _; rw [nonceEq]
    exact staged_honest_nonce_words oracle input ordinal present (sfPre s) fits sfC sfF message salts canonical
  · intro more
    have stEq : k1LeafSteps idx = 41 := by unfold k1LeafSteps; rw [if_neg ahead]
    have cyEq : k1LeafCycles idx = 58 := by unfold k1LeafCycles; rw [if_neg ahead]
    have counted : (checkEvaluation oracle (recordRows (leafQueries (staged (sfPre s)) (checkSourceWord ordinal) idx))).2 = 2 := by
      rw [checker_leaf_rows]
    change checkEvaluation oracle (recordRows (execute packedImage (k1LeafSteps idx + 8 + more) s false)) =
      let tail := checkEvaluation oracle (recordRows (execute packedImage more e false))
      ((tail.1.1.charge (k1LeafCycles idx + 8) 2, raw.2++tail.1.2), 2+tail.2)
    rw [stEq, cyEq, show 41 + 8 + more = 11 + (16 + (14 + (8 + more))) by omega,
      execute_sf_setup s entryPC access r7]
    simp only [bind_pure_comp, check_recorded_map]
    rw [nonce_stage_run input ordinal present (sfPre s) fits sfC]
    simp only [bind_pure_comp, check_recorded_map]
    rw [execute_checker_leaf readyLeaf, check_recorded_bind]
    simp only [bind_pure_comp, check_recorded_map]
    have r1Eq : (checkEvaluation oracle (recordRows (leafQueries (staged (sfPre s)) (checkSourceWord ordinal) idx))).1 = raw := by
      rw [rawDef]; rfl
    let W := siblingWord ordinal - 3
    have rawRec : raw.1.getReg .x21 = wordAddress W := by
      have k21 : raw.1.getReg .x21 = s.getReg .x21 := by
        change raw.1.getReg .x21 = _; rw [rawDef]
        exact (rawKept .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          (sf_pre_register s .x21 (by decide) (by decide) (by decide))
      rw [k21, cursor.proof]; unfold wordAddress W siblingWord checkProofByte; congr 1; omega
    rw [r1Eq, counted, execute_entry raw.1 rawPc' W rawRec (by unfold W siblingWord; omega)]
    simp only [bind_pure_comp, check_recorded_map]
    dsimp only [e]
    refine Prod.ext (Prod.ext ?_ rfl) (by omega)
    cases (checkEvaluation oracle (recordRows (execute packedImage more (entryState raw.1) false))).1.1
    simp [Execution.charge]; omega

private theorem k1_leaf_facts (oracle : Oracle) (input : CheckInput) (ordinal : Nat)
    (present : ordinal < input.positions.card) (s : MachineState) (fits : ProofWithin input)
    (cursor : RecordCursor input ordinal s) (framed : RecordInputFrame input ordinal s) :
    K1LeafFacts oracle input ordinal present s := by
  by_cases ahead : isAHead (honestIndex input.positions ordinal present).val = true
  · exact k1_leaf_facts_a oracle input ordinal present s fits cursor framed ahead
  · exact k1_leaf_facts_sf oracle input ordinal present s fits cursor framed ahead

attribute [local irreducible] k1RawLeaf k1LeafNonce

theorem record_facts (oracle : Oracle) (input : CheckInput) (ordinal : Nat) (present : ordinal < input.positions.card)
    (s : MachineState) (fits : ProofWithin input) (cursor : RecordCursor input ordinal s)
    (framed : RecordInputFrame input ordinal s) :
    RecordFacts oracle input ordinal present s
      (recordOutcome oracle ordinal (honestIndex input.positions ordinal present).val s) := by
  let item := honestIndex input.positions ordinal present
  let idx := item.val
  let raw := k1RawLeaf oracle ordinal idx s
  let e := entryState raw.1
  let levels := levelsRun oracle 18 e
  let cmp := compareState levels.1
  let branch := branchState cmp
  have card := checker_positions_bound input
  have indexBound : idx.val<16777216 := idx.isLt
  have geometry := quad_record_geometry input ordinal present fits
  obtain ⟨rawPc, rawNode, raw11, raw13, rawKeep, rawFrame, meaning, honestNonce, leafRun⟩ :=
    k1_leaf_facts oracle input ordinal present s fits cursor framed
  let W := siblingWord ordinal - 3
  have Wbytes : 8*W = checkProofByte ordinal := by unfold W siblingWord checkProofByte; omega
  have rawRec : raw.1.getReg .x21 = wordAddress W := by
    rw [rawKeep .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      cursor.proof]
    unfold wordAddress; rw [Wbytes]
  have entry := entry_post raw.1 rawPc (by
    rw [rawKeep .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      cursor.pair])
    W rawRec
  obtain ⟨ePc0, e210, e100, e290, e60, eKeep0, eMem0⟩ := entry
  have ePc : e.pc = BitVec.ofNat 64 (4096+4*369) := ePc0
  have e21 : e.getReg .x21 = wordAddress (W+3) := e210
  have e10 : e.getReg .x10 = wordAddress 1600 := e100
  have e29 : e.getReg .x29 = BitVec.ofNat 64 18 := e290
  have eKeep (r : Reg) (a : r ≠ .x6) (b : r ≠ .x10) (c : r ≠ .x21) (d : r ≠ .x29) : e.getReg r = raw.1.getReg r := eKeep0 r a b c d
  have eMem : e.mem = raw.1.mem := eMem0
  have virtWord : memoryView raw.1 (W+2) = memoryView (loaderReference.initialState .check input) (siblingWord ordinal - 1) := by
    rw [rawFrame (W+2) (by unfold W siblingWord; omega) (Or.inr (by unfold W siblingWord checkSourceWord; omega))
      (by unfold W siblingWord; omega)]
    rw [show W+2 = siblingWord ordinal - 1 by unfold W siblingWord; omega]
    exact framed _ (by unfold siblingWord; omega) (Or.inr (Or.inr (by unfold siblingWord checkSourceWord; omega)))
  let v := recordVirt input ordinal
  have e6 : e.getReg .x6 = BitVec.ofNat 64 v := by
    rw [e60, virtWord]; unfold v recordVirt; simp
  have vb : v < 2^64 := by unfold v recordVirt; exact BitVec.isLt _
  let P0 := siblingWord ordinal
  have P0bytes := sibling_word_bytes ordinal
  have far : 1625 ≤ P0 := by unfold P0 siblingWord; omega
  have room : P0 + 16*18 ≤ 2^33 := by unfold P0 siblingWord; omega
  have readyLoop : LevelReady e (v/5^0) (P0+16*0) 18 := by
    have k (r : Reg) (a : r≠.x10) (b : r≠.x21) (c : r≠.x29) (d : r≠.x6) (f : r≠.x28) (g : r≠.x11)
        (h : r≠.x13) (i : r≠.x12) (j : r≠.x31) (l : r≠.x7) : e.getReg r=s.getReg r :=
      (eKeep r d a b c).trans (rawKeep r d l c f a g h i j)
    refine ⟨ePc,?_,by simp; omega,e10,?_,?_,by omega,by omega,?_,?_,?_,e29,by decide,by decide⟩
    · rw [e6,pow_zero,Nat.div_one]
    · rw [k .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide),cursor.digest]
    · rw [e21]; unfold P0 W siblingWord; congr 1; omega
    · rw [k .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide),cursor.selector]
    · rw [eKeep .x11 (by decide) (by decide) (by decide) (by decide)]; exact raw11
    · rw [eKeep .x13 (by decide) (by decide) (by decide) (by decide)]; exact raw13
  have loop := loop_facts oracle v P0 vb far room 18 0 e (by decide) (fun _ => readyLoop)
    (fun h => absurd h (by decide))
  have lvPc : levels.1.pc=BitVec.ofNat 64 (4096+4*443) := loop.pc (by decide)
  have lvKeep (r : Reg) (a : r≠.x6) (b : r≠.x7) (c : r≠.x12) (d : r≠.x21) (f : r≠.x28) (g : r≠.x29)
      (h : r≠.x30) (i : r≠.x31) (j : r≠.x10) (l : r≠.x11) (m : r≠.x13) : levels.1.getReg r=s.getReg r :=
    (loop.saved r a b c d f g h i).trans ((eKeep r a j d g).trans (rawKeep r a b g f j l m c i))
  have lv23 : levels.1.getReg .x23=wordAddress 1536 :=
    (lvKeep .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans cursor.digest
  have lv9 : levels.1.getReg .x9=wordAddress 536871424 :=
    (lvKeep .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans (cursor.commitment.trans rfl)
  have cmpPost := compare_post levels.1 lv23 lv9
  have cmpPc : cmp.pc=BitVec.ofNat 64 (4096+4*458) := by
    refine (compare_state_pc levels.1).trans ?_
    rw [lvPc,←BitVec.ofNat_add]
  have cmpKeep (r : Reg) (a : r≠.x29) (b : r≠.x30) (c : r≠.x31) : cmp.getReg r=levels.1.getReg r :=
    compare_state_reg levels.1 r a b c
  have backFrame (w : Nat) (wb : w<2^33) (out1 : w<checkSourceWord ordinal ∨ checkSourceWord ordinal+26≤w)
      (out2 : 1625≤w) : memoryView levels.1 w=memoryView s w :=
    (loop.frame w wb (by omega) (by omega)).trans ((viewEq _ _ eMem w).trans (rawFrame w wb out1 (by omega)))
  have commitmentWords : readBuffer levels.1 (8*536871424) 32=input.commitment := by
    refine (aligned_digest_frame s levels.1 536871424 (fun offset bounded =>
      backFrame _ (by omega) (Or.inl (by unfold checkSourceWord; omega)) (by omega))).trans ?_
    exact record_input_root input ordinal s framed
  have startDigest : readBuffer e 12288 32=outputDigest
      (pinnedSecondRow oracle.permutation idx (k1LeafNonce idx s)
        (pinnedFirstRow oracle.permutation idx (entryWords (input.values item))).2 (entryWords (input.values item))).2 :=
    (read_buffer_memory_congr _ _ eMem _ _).trans meaning.2
  have outcomeAccept (yes : cmp.getReg .x31=0#64) :
      recordOutcome oracle ordinal idx s =
        ⟨latchState branch, k1LeafSteps idx + 8 + 74 * 18 + 15 + 1 + 5,
         k1LeafCycles idx + 8 + 1782 + 15 + 1 + 5, raw.2++levels.2, true⟩ := by
    unfold recordOutcome; rw [if_pos yes]
  have outcomeReject (no : ¬cmp.getReg .x31=0#64) :
      recordOutcome oracle ordinal idx s =
        ⟨branch, k1LeafSteps idx + 8 + 74 * 18 + 15 + 1,
         k1LeafCycles idx + 8 + 1782 + 15 + 1, raw.2++levels.2, false⟩ := by
    unfold recordOutcome; rw [if_neg no]
  have honestRoot (message : Message) (salts : CompleteSaltTape)
      (canonical : input=honestCheckInput oracle message input.positions salts) :
      readBuffer levels.1 12288 32=input.commitment := by
    let leaves := Honest.honestLeaves oracle message salts
    let penta := Honest.honestPenta oracle
    have loaded' : RecordInputFrame (honestCheckInput oracle message input.positions salts) ordinal s :=
      Eq.mp (congrArg (fun data => RecordInputFrame data ordinal s) canonical) framed
    have digest := meaning.2
    rw [honestNonce message salts canonical,
      canonical_entry_value oracle input message salts item canonical] at digest
    have leafDigest : readBuffer e 12288 32=pentaNode penta leaves 0 (idx.val/placeValue 0) := by
      apply (read_buffer_memory_congr _ _ eMem _ _).trans
      refine digest.trans ((honest_row_digest oracle message salts idx).trans ?_)
      simp only [placeValue,Nat.div_one,pentaNode,dif_pos idx.isLt]
      rfl
    have vHonest : v=virtIndex idx.val := by
      have r := quad_record_virt oracle message input.positions salts ordinal present s loaded'
      have w : memoryView s (siblingWord ordinal-1)=BitVec.ofNat 64 (virtIndex idx.val) := by
        rw [← TwoPermutationPrototype.RV64.read_word, show 8*(siblingWord ordinal-1)=checkProofByte ordinal+16 by
          unfold siblingWord checkProofByte; omega]
        exact r
      have f := framed (siblingWord ordinal-1) (by unfold siblingWord; omega)
        (Or.inr (Or.inr (by unfold siblingWord checkSourceWord; omega)))
      unfold v recordVirt
      rw [← f, w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans (virt_index_lt _) (by decide))]
    have climb : ∀ lvl, 0≤lvl → lvl<0+18 →
        (oracle.permutation (pentaInput (loopChild e v P0 lvl (pentaNode penta leaves lvl (idx.val/placeValue lvl))))).extractLsb' 0 256=
          pentaNode penta leaves (lvl+1) (idx.val/placeValue (lvl+1)) := by
      intro lvl _ deep
      let m := idx.val/placeValue (lvl+1)
      have digit : v/5^lvl%5=hybridSlot idx.val lvl := by rw [vHonest]; exact virt_index_digit _ _ deep
      have children : loopChild e v P0 lvl (pentaNode penta leaves lvl (idx.val/placeValue lvl))=pentaGroup penta leaves lvl m := by
        funext t
        unfold loopChild
        split
        · rename_i same
          rw [← group_own penta leaves idx.val lvl]
          congr 1
          exact (Fin.ext (same.trans digit)).symm
        · rename_i other
          have hd := Nat.mod_lt (v/5^lvl) (show 0<5 by decide)
          have j4 : (t.val+4-v/5^lvl%5)%5<4 := by
            have := t.isLt; omega
          have frame : readBuffer e (8*(P0+16*lvl)+32*((t.val+4-v/5^lvl%5)%5)) 32=
              readBuffer s (checkProofByte ordinal+(24+128*lvl+32*((t.val+4-v/5^lvl%5)%5))) 32 := by
            rw [show 8*(P0+16*lvl)+32*((t.val+4-v/5^lvl%5)%5)=
              8*(P0+16*lvl+4*((t.val+4-v/5^lvl%5)%5)) by omega,
              show checkProofByte ordinal+(24+128*lvl+32*((t.val+4-v/5^lvl%5)%5))=
              8*(P0+16*lvl+4*((t.val+4-v/5^lvl%5)%5)) by omega]
            apply aligned_digest_frame s e
            intro offset bounded
            exact (viewEq _ _ eMem _).trans (rawFrame _ (by omega)
              (Or.inr (by unfold checkSourceWord P0 siblingWord at *; omega)) (by unfold P0 siblingWord at *; omega))
          have sib := quad_record_sibling oracle message input.positions salts ordinal lvl _ present deep j4 s loaded'
          rw [frame,sib]
          congr 1
          apply Fin.ext
          unfold pentaRot
          dsimp only
          rw [← digit]
          have := t.isLt
          omega
      rw [children]
      have count := place_div_lt_count idx.val idx.isLt (lvl+1)
      rw [penta_node_succ penta leaves lvl m count]
      rfl
    have final : readBuffer levels.1 12288 32=pentaNode penta leaves (0+18) (idx.val/placeValue (0+18)) :=
      loop.honest (fun lvl => pentaNode penta leaves lvl (idx.val/placeValue lvl)) climb leafDigest
    refine final.trans ?_
    rw [show 0+18=PENTA_LEVELS from rfl,place_root idx.val idx.isLt,canonical]
    rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · by_cases yes : cmp.getReg .x31=0#64
    · rw [outcomeAccept yes]; dsimp only; unfold k1LeafSteps; split <;> omega
    · rw [outcomeReject yes]; dsimp only; unfold k1LeafSteps; split <;> omega
  · intro fuel
    have common : ∀ more,
        checkEvaluation oracle (recordRows (execute packedImage (k1LeafSteps idx + 8 + 74*18 + 15 + 1 + more) s false)) =
          let tail := checkEvaluation oracle (recordRows (execute packedImage more branch false))
          ((tail.1.1.charge (k1LeafCycles idx + 8 + 1782 + 15 + 1) 20, (raw.2++levels.2)++tail.1.2), 20+tail.2) := by
      intro more
      rw [show k1LeafSteps idx + 8 + 74*18 + 15 + 1 + more = k1LeafSteps idx + 8 + (74*18 + (15 + (1 + more))) by omega,
        leafRun]
      dsimp only
      erw [loop.run]
      erw [execute_compare levels.1 lvPc lv23 lv9]
      simp only [bind_pure_comp, check_recorded_map]
      erw [execute_branch cmp cmpPc]
      simp only [bind_pure_comp, check_recorded_map]
      dsimp only [raw, levels, branch, idx, item]
      refine Prod.ext (Prod.ext ?_ (by simp [List.append_assoc])) (by omega)
      cases (checkEvaluation oracle (recordRows (execute packedImage more (branchState cmp) false))).1.1
      simp [Execution.charge]; omega
    by_cases yes : cmp.getReg .x31=0#64
    · rw [outcomeAccept yes]
      have bpc : branch.pc=BitVec.ofNat 64 (4096+4*459) := branch_fall cmp cmpPc yes
      dsimp only
      rw [show k1LeafSteps idx + 8 + 74 * 18 + 15 + 1 + 5 + fuel =
          k1LeafSteps idx + 8 + 74*18 + 15 + 1 + (5+fuel) by omega, common]
      dsimp only
      erw [execute_latch branch bpc]
      simp only [bind_pure_comp,check_recorded_map]
      refine Prod.ext (Prod.ext ?_ (by simp [List.append_assoc])) (by omega)
      cases (checkEvaluation oracle (recordRows (execute packedImage fuel (latchState branch) false))).1.1
      simp [Execution.charge]; omega
    · rw [outcomeReject yes]
      dsimp only
      exact common fuel
  · intro rejected
    by_cases yes : cmp.getReg .x31=0#64
    · rw [outcomeAccept yes] at rejected; cases rejected
    · rw [outcomeReject yes]
      exact branch_taken cmp cmpPc yes
  · intro accepted
    by_cases yes : cmp.getReg .x31=0#64
    swap
    · rw [outcomeReject yes] at accepted; cases accepted
    rw [outcomeAccept yes]
    have bpc : branch.pc=BitVec.ofNat 64 (4096+4*459) := branch_fall cmp cmpPc yes
    have bKeep (r : Reg) (a : r≠.x6) (b : r≠.x7) (c : r≠.x12) (d : r≠.x21) (f : r≠.x28) (g : r≠.x29)
        (h : r≠.x30) (i : r≠.x31) (j : r≠.x10) (l : r≠.x11) (m : r≠.x13) : branch.getReg r=s.getReg r :=
      (branch_reg cmp r).trans ((cmpKeep r g h i).trans (lvKeep r a b c d f g h i j l m))
    have rem : branch.getReg .x18=BitVec.ofNat 64 (input.positions.card-ordinal) :=
      (bKeep .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans cursor.remaining
    have L := latch_post branch bpc (input.positions.card-ordinal) (by omega) (by omega) rem
    obtain ⟨lpc,l18,l8,l19,lKeep,_⟩ := L
    have keepAll (r : Reg) (a : r≠.x6) (b : r≠.x7) (c : r≠.x12) (d : r≠.x21) (f : r≠.x28) (g : r≠.x29)
        (h : r≠.x30) (i : r≠.x31) (j : r≠.x10) (l : r≠.x11) (m : r≠.x13) (n : r≠.x8) (o : r≠.x18) (p : r≠.x19) :
        (latchState branch).getReg r=s.getReg r :=
      (lKeep r n o p).trans (bKeep r a b c d f g h i j l m)
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [lpc]
      by_cases last : ordinal+1=input.positions.card
      · rw [if_pos (by omega),if_pos last]
      · rw [if_neg (by omega),if_neg last]
    · rw [l8,bKeep .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide),cursor.index]
      unfold wordAddress checkIndexWord
      rw [show (8 : Word)=BitVec.ofNat 64 8 from rfl,←BitVec.ofNat_add]
      congr 1
    · rw [l19,bKeep .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide),cursor.value]
      unfold wordAddress checkSourceWord
      rw [show (256 : Word)=BitVec.ofNat 64 256 from rfl,←BitVec.ofNat_add]
      congr 1
    · rw [lKeep .x21 (by decide) (by decide) (by decide),branch_reg,cmpKeep .x21 (by decide) (by decide) (by decide),
        loop.cursor]
      unfold wordAddress
      apply congrArg (BitVec.ofNat 64)
      dsimp only [P0]; unfold siblingWord checkProofByte; omega
    · rw [l18,show input.positions.card-ordinal-1=input.positions.card-(ordinal+1) by omega]
    all_goals first
      | exact (keepAll _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans cursor.tag
      | exact (keepAll _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans cursor.commitment
      | exact (keepAll _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans cursor.challengeLength
      | exact (keepAll _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans cursor.proofEnd
      | exact (keepAll _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans cursor.digest
      | exact (keepAll _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans cursor.pair
      | exact (keepAll _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans cursor.capRoots
      | exact (keepAll _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans cursor.marks
      | exact (keepAll _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans cursor.capCount
      | exact (keepAll _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans cursor.selector
      | exact (keepAll _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans cursor.nonceScratch
  · intro accepted
    by_cases yes : cmp.getReg .x31=0#64
    swap
    · rw [outcomeReject yes] at accepted; cases accepted
    rw [outcomeAccept yes]
    have bpc : branch.pc=BitVec.ofNat 64 (4096+4*459) := branch_fall cmp cmpPc yes
    have rem : branch.getReg .x18=BitVec.ofNat 64 (input.positions.card-ordinal) := by
      rw [branch_reg,cmpKeep .x18 (by decide) (by decide) (by decide)]
      exact (lvKeep .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans cursor.remaining
    have lmem := (latch_post branch bpc (input.positions.card-ordinal) (by omega) (by omega) rem).2.2.2.2.2
    apply record_input_frame_step input ordinal s _ framed
    intro w wb used
    obtain ⟨out1,out2⟩ := record_input_address_after input ordinal w used
    rw [viewEq _ _ lmem,viewEq _ _ (branch_mem cmp),viewEq _ _ cmpPost.2]
    exact backFrame w wb out1 out2
  · intro accepted
    by_cases yes : cmp.getReg .x31=0#64
    swap
    · rw [outcomeReject yes] at accepted; cases accepted
    rw [outcomeAccept yes]
    have equalRoot := (cmpPost.1.mp yes).trans commitmentWords
    have path := loop.path
    rw [startDigest,equalRoot] at path
    refine ⟨⟨k1LeafNonce idx s,?_,?_,path.mono (fun _ h => List.mem_append_right _ h)⟩⟩
    · apply List.mem_append_left
      rw [show raw.2=_ from meaning.1]
      exact List.mem_cons_self
    · apply List.mem_append_left
      rw [show raw.2=_ from meaning.1]
      exact List.mem_cons_of_mem _ List.mem_cons_self
  · intro message salts canonical
    have equal : cmp.getReg .x31=0#64 :=
      cmpPost.1.mpr ((honestRoot message salts canonical).trans commitmentWords.symm)
    rw [outcomeAccept equal]

end TwoPermutationPrototype.Quad.Checker
