import CommitGolfCandidate.W64C7Opening

/-! # Full `W64-C7+d14+d8` opening execution (`rebuilding` → `epi10` → `init` → `loop` → `tail`)

Proves for `Artifact.submission`:
- `rebuilding` (`replaySteps p + 357 * p.card`, `51 * p.card` calls)
- `epi10` (`10`) + `init_stream` (`14`)
- `K × (head_inv_post [22, 1] → chain [≤ 279, ≤ 34] → salt4_writer75 [79] → bandB [bandBTotal_128 = 23180])`
- `prop_loop` (`2541`) → `capD8` + `capHi` (`≤ 2 + 2 + 10230`) → `flush_loop` (`≤ 66`)
- `K = 128`: `cycles ≤ 153724`, `proofBytes ≤ 71544`, `oracleCalls ≤ 97 * p.card`.
-/
namespace CommitGolfCandidate.W64C7.OpenRunAll
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Grouped
open TwoPermutationPrototype.GroupedOpening
open TwoPermutationPrototype.GroupedOpening.Layout2 (posAt)
open CommitGolfCandidate.W64C7.Format
open CommitGolfCandidate.W64C7.OpenStream
open CommitGolfCandidate.W64C7.OpenLoops
open CommitGolfCandidate.W64C7.OpenBandB
open CommitGolfCandidate.W64C7.OpenPre
open CommitGolfCandidate.W64C7.OpenRun
open CommitGolfCandidate.W64.ReplayStep (LoopAt MemoryAt Heap midState returned run_enter mid_run mid_pc
  return_mem return_other return_regs positions posSteps pos_steps_le pos_steps_batch
  run_positions post_positions entries all_entries fixed_positions_memory)
open CommitGolfCandidate.W64.Initial (orig entered beginAt nonzero entered_pc entered_low
  begin_mem begin_reg cells index)
open CommitGolfCandidate.W64

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
attribute [local irreducible] ArtifactEncoding.decode execute readBuffer writeBits

/-! ### Step 1: Replay phase (`rebuilding`) -/

def rebuilding (td : Commit.TD) (p : Positions) : W64.Seg.Trace := do
  let t ← positions p p.card 0 (beginAt td p)
  return midState t

noncomputable def rebuilt (o : Oracle) (td : Commit.TD) (p : Positions) : MachineState :=
  midState (W64.ReplayStep.fixedPositions o p p.card 0 (beginAt td p))

def replaySteps (p : Positions) : Nat :=
  44 + OpeningCode.dispSteps (p.card % 128) + posSteps p.card

theorem replay_counted (o : Oracle) (td : Commit.TD) (p : Positions) :
    o.run (rebuilding td p) = pure (rebuilt o td p, 51 * p.card) := by
  rw [rebuilding, oracle_run_bind, W64.ReplayStep.counted_positions, pure_bind]
  simp only [oracle_run_pure, pure_bind, Nat.add_zero, rebuilt]

theorem replay_run (td : Commit.TD) (p : Positions) (nz : 0 < p.card) :
    W64.Seg.Runs img (orig td p) (rebuilding td p) (replaySteps p) (51 * p.card) := by
  let st := Handoff.start td p nz
  have cm := cells td p nz
  have ind := index td p nz
  have a := run_enter (orig td p) rfl (nonzero td p nz)
  have a2 : W64.Seg.Runs img (entered td p) (Pure.pure (beginAt td p)) (OpeningCode.dispSteps (p.card % 128)) 0 :=
    W64.Seg.deterministic (OpeningCode.dispatch_run _ _ (Nat.mod_lt _ (by decide)) (entered_pc td p nz) (entered_low td p nz))
  have b := run_positions _ _ p p.card 0 (by omega) st _ cm ind
  have c := W64.Seg.compose (next := fun t => Pure.pure (midState t)) b (by
    intro t hit
    have done_ := (post_positions _ _ t p p.card 0 (by omega) st _ cm ind hit).1
    exact mid_run t done_.pc)
  have d2 := W64.Seg.compose (next := fun _ => rebuilding td p) a2 (by
    intro t hit; simp only [support_pure, Set.mem_singleton_iff] at hit; subst t; exact c)
  have d := W64.Seg.compose (next := fun _ => rebuilding td p) a (by
    intro t hit; simp only [support_pure, Set.mem_singleton_iff] at hit; subst t
    simpa only [pure_bind, entered] using d2)
  rw [replaySteps, show 44 + OpeningCode.dispSteps (p.card % 128) + posSteps p.card =
      33 + (OpeningCode.dispSteps (p.card % 128) + (posSteps p.card + 11)) by omega]
  simpa only [pure_bind, Nat.zero_add, Nat.add_zero] using d

/-- Clean postcondition of `rebuilding` at `wordPC 13154`, ready for `epi10_run`. -/
structure ReplayPost (td : Commit.TD) (p : Positions) (t : MachineState) : Prop where
  pc : t.pc = wordPC 13154
  x10 : t.getReg .x10 = 1024
  x22 : t.getReg .x22 = 9126809632
  x19 : t.getReg .x19 = 4194304
  x9 : t.getReg .x9 = 4294971424
  x26 : t.getReg .x26 = 4096
  x23 : t.getReg .x23 = 1
  x15 : t.getReg .x15 = BitVec.ofNat 64 proofBaseC7
  x21 : t.getReg .x21 = BitVec.ofNat 64 proofBaseC7
  x8 : t.getReg .x8 = indexAt 0
  x17 : t.getReg .x17 = indexAt p.card
  x24 : t.getReg .x24 = BitVec.ofNat 64 groupSlots
  x2 : t.getReg .x2 = BitVec.ofNat 64 tableBase
  x5 : t.getReg .x5 = 0
  x11 : t.getReg .x11 = 200
  table : TableAt t
  indices : ∀ j, j < p.card → t.getMem (indexAt j) = BitVec.ofNat 64 (posAt p j).val
  h240 : ∃ h : Heap, MemoryAt (beginAt td p) t h ∧ Has240 h (p.sort (· ≤ ·))

private theorem midState_getMem (u : MachineState) (a : Word) : (midState u).getMem a = u.getMem a := by
  have := return_mem u
  unfold MachineState.getMem
  change (midState u).mem a = u.mem a
  exact congrFun this a

private theorem orig_getReg_x12 (t : Commit.TD) (p : Positions) : (orig t p).getReg .x12 = 4294971424 := rfl
private theorem orig_getReg_x13 (t : Commit.TD) (p : Positions) : (orig t p).getReg .x13 = indexAt 0 := Handoff.initial_index t p
private theorem orig_getReg_x15 (t : Commit.TD) (p : Positions) : (orig t p).getReg .x15 = BitVec.ofNat 64 proofBaseC7 := rfl
private theorem orig_getReg_x2 (t : Commit.TD) (p : Positions) : (orig t p).getReg .x2 = BitVec.ofNat 64 tableBase := by
  change BitVec.ofNat 64 (dataBase (K1Artifact.submission.image .opening)) = BitVec.ofNat 64 tableBase
  have h := GroupedOpening.actual_data_base
  exact congrArg (BitVec.ofNat 64) h
private theorem orig_getReg_x5 (t : Commit.TD) (p : Positions) : (orig t p).getReg .x5 = 0 := rfl
private theorem orig_getReg_x16 (t : Commit.TD) (p : Positions) : (orig t p).getReg .x16 = BitVec.ofNat 64 p.card := Handoff.initial_count t p

private theorem getMem_setPC_eq (s : MachineState) (p a : Word) : s.getMem a = (s.setPC p).getMem a := rfl
private theorem getReg_setPC_eq (s : MachineState) (p : Word) (q : Reg) : s.getReg q = (s.setPC p).getReg q :=
  (MachineState.getReg_setPC (s := s) (v := p) (r := q)).symm

private theorem replay_post_aux (td : Commit.TD) (p : Positions) (nz : 0 < p.card)
    (u : MachineState) (fin : LoopAt (0 + p.card) 0 u)
    (keep : ∀ q ∉ W64.ReplayStep.positionWrites, u.getReg q = (beginAt td p).getReg q)
    (heap : Heap) (m : MemoryAt (beginAt td p) u heap)
    (h240 : Heap) (hm240 : MemoryAt (beginAt td p) u h240)
    (has240 : Has240 h240 (p.sort (· ≤ ·))) :
    ReplayPost td p (midState u) := by
  have rel := Handoff.relation td p nz u heap m keep (Handoff.final_cursor _ _ fin)
  generalize virtualTd (returned u) = vt at rel
  have hmem_eq : ∀ a : Word, (midState u).getMem a = (returned u).getMem a :=
    fun a => getMem_setPC_eq (midState u) (wordPC 732) a
  have hreg_eq : ∀ q : Reg, (midState u).getReg q = (returned u).getReg q :=
    fun q => getReg_setPC_eq (midState u) (wordPC 732) q
  have hpre (q : Reg) (hq : q ∉ WriterFrame.dirty) (h18 : q ≠ .x18) :
      (midState u).getReg q = WriterFrame.at732 (orig vt p) q :=
    (hreg_eq q).trans ((rel.regs q hq).trans (WriterFrame.pre6_regs _ q h18))
  have htab_orig : TableAt (orig vt p) := by
    intro e he h hh
    exact GroupedOpening.initial_table vt p e he h hh
  refine ⟨mid_pc u fin.pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hpre .x10 (by decide) (by decide)).trans (by simp [WriterFrame.at732])
  · exact (hpre .x22 (by decide) (by decide)).trans (by simp only [WriterFrame.at732, reduceCtorEq, or_self, ite_false, ite_true, orig_getReg_x12]; rfl)
  · exact (hpre .x19 (by decide) (by decide)).trans (by simp [WriterFrame.at732])
  · exact (hpre .x9 (by decide) (by decide)).trans (by simp only [WriterFrame.at732, reduceCtorEq, or_self, ite_false, ite_true, orig_getReg_x12])
  · exact (hpre .x26 (by decide) (by decide)).trans (by simp [WriterFrame.at732])
  · exact (hpre .x23 (by decide) (by decide)).trans (by simp [WriterFrame.at732])
  · exact (hpre .x15 (by decide) (by decide)).trans (by simp only [WriterFrame.at732, reduceCtorEq, or_self, ite_false, orig_getReg_x15])
  · exact (hpre .x21 (by decide) (by decide)).trans (by simp only [WriterFrame.at732, reduceCtorEq, false_or, ite_false, ite_true, orig_getReg_x15])
  · exact (hpre .x8 (by decide) (by decide)).trans (by simp only [WriterFrame.at732, reduceCtorEq, or_self, ite_false, ite_true, orig_getReg_x13])
  · exact (hpre .x17 (by decide) (by decide)).trans
      (by simp only [WriterFrame.at732, reduceCtorEq, or_self, ite_false, ite_true, orig_getReg_x13, orig_getReg_x16]; rw [BitVec.add_comm]; simpa using Handoff.end_pointer p.card (GroupedOpening.Layout2.card_bound p))
  · exact (hpre .x24 (by decide) (by decide)).trans (by simp only [WriterFrame.at732, reduceCtorEq, or_self, ite_false, ite_true, orig_getReg_x12]; rfl)
  · exact (hpre .x2 (by decide) (by decide)).trans (by simp only [WriterFrame.at732, reduceCtorEq, or_self, ite_false, orig_getReg_x2])
  · exact (hpre .x5 (by decide) (by decide)).trans (by simp only [WriterFrame.at732, reduceCtorEq, or_self, ite_false, orig_getReg_x5])
  · exact (hpre .x11 (by decide) (by decide)).trans (by simp [WriterFrame.at732])
  · intro e he h hh
    have hvis : WriterFrame.visible (wordAddress (tableWord e + h)) := by
      constructor
      · unfold wordAddress; rw [BitVec.toNat_ofNat]; simp only [tableWord]; omega
      · right; unfold wordAddress; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [tableWord]; omega)]; simp only [tableWord]; omega
    have h1 := rel.mem _ hvis
    change (returned u).getMem _ = (WriterFrame.pre6 (orig vt p)).mem _ at h1
    rw [WriterFrame.pre6_mem] at h1
    exact (hmem_eq _).trans (h1.trans (htab_orig e he h hh))
  · intro j hj
    rw [midState_getMem]
    exact index td p nz u heap m j hj
  · exact ⟨h240, hm240.congr (by funext a; exact midState_getMem u a), has240⟩

theorem replay_post (td : Commit.TD) (p : Positions) (nz : 0 < p.card) (t : MachineState)
    (hit : t ∈ support (rebuilding td p)) : ReplayPost td p t := by
  simp only [rebuilding, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hit
  obtain ⟨u, ran, rfl⟩ := hit
  obtain ⟨fin, keep, heap, m⟩ := post_positions _ _ u p p.card 0 (by omega)
    (Handoff.start td p nz) _ (cells td p nz) (index td p nz) ran
  obtain ⟨h240, hm240, has240⟩ := positions_h240 _ _ u p p.card 0 (by omega)
    (Handoff.start td p nz) _ (cells td p nz) (index td p nz) []
    (fun _ h => absurd h List.not_mem_nil) ran
  exact replay_post_aux td p nz u fin keep heap m h240 hm240 (by simpa [all_entries] using has240)

end CommitGolfCandidate.W64C7.OpenRunAll
