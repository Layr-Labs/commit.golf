import CommitGolfCandidate.GradedReference.C9CUpper
import CommitGolfCandidate.GradedReference.C8Cert

/-! # C9: the whole commitment execution and `CommitFacts`

The candidate's commit image runs the leader's setup, its 2,048 leaf blocks, the leader's exit into
the parent phase, the leader's hybrid lower parents (nodes 2^24−1 … 2^23), the candidate's upper phase
(`upper_runs`: the leader's lanes with the changed dispatch, and the hardened heights 9..16), and the
leader's 11-instruction root epilogue. The leader's leaf, lower and root theorems are reused unchanged;
the leaf, exit and hybrid-entry lemmas are the verbatim copies of `C9CLead`.

* `parent_phase9`: the parent phase, 60,338,929 steps, 179,881,450 cycles, 17,077,503 calls;
* `commit_execution9`: for every initial commit state, the execution with 278,463,244 + `fuel` steps
  equals `commitTrace9`, which always returns a successful execution charged 1,270,420,997 cycles and
  84,186,367 public oracle calls (whatever the private coins and the oracle answers);
* `commitFacts`: the official commit premise `C8.CommitFacts GradedReferenceImage.submission 1270420997`. -/

namespace GradedParent.C9
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp GradedTwoPermutation GradedTwoPermutation.RV64

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
attribute [local irreducible] execute packedWideCommitImage

/-- The parent phase: the leader's hybrid lower parents, then the candidate's upper phase. -/
def parentPhase9 (s : MachineState) : OracleComp World MachineState := do
  let lower ← hybridLowerP 256 (C9Lead.hybridStart s)
  upper9 (lower.setPC 4180)

theorem parent_phase9 (state : MachineState) (fuel : Nat) (regs : ParentRegsP state (2 ^ 24 - 1))
    (pc : state.pc = 217572) (output : state.getReg .x8 = 4294971392) :
    execute packedWideCommitImage (60338929 + fuel) state true =
      (do let next ← parentPhase9 state
          let result ← execute packedWideCommitImage fuel next true
          return result.charge 179881450 17077503) := by
  have start : (C9Lead.hybridStart state).pc = 217580 := by change state.pc + 4 + 4 = _; rw [pc]; rfl
  have regs' := C9Lead.hybrid_start_regsP state _ regs
  rw [show 60338929 + fuel = 2 + (lowerCost 3 256 + (1 + (35172591 + fuel))) by
      change 60338929 + fuel = 2 + (25166335 + (1 + (35172591 + fuel))); omega,
    C9Lead.hybrid_start_run state pc,
    lower_runP packedWideCommitImage C9Lead.fixedLowerCode 256 _ _ (by decide) regs' (fun _ => start)
      (C9Lead.hybrid_threshold state output)]
  simp only [parentPhase9, bind_assoc]
  apply bind_congr_of_forall_mem_support
  intro mid hit
  have post := lower_postP 256 _ (fun _ => start) regs' hit
  have cutRegs := regs_of_cut mid post.1
  have next : ParentRegs (mid.setPC 4180) 8388607 := ⟨cutRegs.source, cutRegs.target, cutRegs.selector,
    cutRegs.size, cutRegs.primitive, cutRegs.heap⟩
  rw [C9Lead.hybrid_skip_run mid (post.2.1 (by decide)), (upper_runs _ rfl next).1 fuel]
  simp [Execution.charge, lowerCost, fullSpan, ← Nat.add_assoc]

theorem parent_phase9_post (state : MachineState) (regs : ParentRegsP state (2 ^ 24 - 1))
    (pc : state.pc = 217572) {out : MachineState} (hit : out ∈ support (parentPhase9 state)) :
    ParentRegs out 0 ∧ out.pc = 1052336 ∧ out.getReg .x8 = state.getReg .x8 := by
  simp only [parentPhase9, mem_support_bind_iff] at hit
  obtain ⟨mid, path, tail⟩ := hit
  have start : (C9Lead.hybridStart state).pc = 217580 := by change state.pc + 4 + 4 = _; rw [pc]; rfl
  have post := lower_postP 256 _ (fun _ => start) (C9Lead.hybrid_start_regsP state _ regs) path
  have cutRegs := regs_of_cut mid post.1
  have nr : ParentRegs (mid.setPC 4180) 8388607 :=
    ⟨cutRegs.source, cutRegs.target, cutRegs.selector, cutRegs.size, cutRegs.primitive, cutRegs.heap⟩
  obtain ⟨r0, rpc, r8⟩ := (upper_runs _ rfl nr).2 out tail
  exact ⟨r0, rpc, r8.trans post.2.2⟩

/-- The candidate's commit as an oracle computation with private coins. -/
def commitTrace9 (initial : MachineState) : OracleComp World Execution := do
  let leaves ← C3P.C9Lead.leafPhaseP 2048 0 (C3P.C9Lead.firstState initial)
  let parents ← parentPhase9 (C3P.C9Lead.exitState leaves)
  return ⟨.success, rootPrefix parents 10, 1270420997, 84186367⟩

theorem commit_execution9 (initial : MachineState) (entry : CommitEntry initial)
    (x5 : initial.getReg .x5 = 0) (fuel : Nat) :
    execute packedWideCommitImage (278463244 + fuel) initial true = commitTrace9 initial := by
  obtain ⟨regs0, x21, x8, x9, x19⟩ := C3P.C9Lead.first_regs initial entry x5
  have inv0 : C3P.C9Lead.LoopRegs (C3P.C9Lead.firstState initial) 0 4294971392 4294971424 536870912 :=
    ⟨regs0, x21, x8, x9, x19⟩
  rw [show 278463244 + fuel = 12 + (C3P.C9Lead.blocksSteps 2048 + (5 + (60338929 + (11 + fuel)))) by
      unfold C3P.C9Lead.blocksSteps; omega,
    C3P.C9Lead.setup_run initial entry, C3P.C9Lead.blocks_run _ _ _ 2048 0 _ (by omega) inv0]
  simp only [commitTrace9, bind_assoc, pure_bind]
  apply bind_congr_of_forall_mem_support
  intro leaves reached
  obtain ⟨lpc, l5, l21, l8, l9, l19⟩ := C3P.C9Lead.blocks_post _ _ _ 2048 0 _ (by omega) (by omega) inv0 leaves reached
  obtain ⟨pregs, ppc, p8⟩ := C3P.C9Lead.exit_regs leaves l5 l21 l8 l9 l19
  rw [C3P.C9Lead.exit_run leaves lpc, parent_phase9 (C3P.C9Lead.exitState leaves) _ pregs ppc (p8.trans l8)]
  simp only [bind_assoc, pure_bind]
  apply bind_congr_of_forall_mem_support
  intro parents hit
  obtain ⟨fregs, rpc, r8⟩ := parent_phase9_post (C3P.C9Lead.exitState leaves) pregs ppc hit
  have r9 : parents.getReg .x9 = 4294971424 := by rw [fregs.heap]; rfl
  rw [execute_packed_root parents rpc r9 (r8.trans (p8.trans l8))]
  simp only [pure_bind, Execution.charge]
  unfold C3P.C9Lead.blocksCycles
  norm_num

theorem commit_trace9_resources (initial : MachineState) (r : Execution)
    (h : r ∈ support (commitTrace9 initial)) :
    r.exit = .success ∧ r.cycles = 1270420997 ∧ r.oracleCalls = 84186367 := by
  unfold commitTrace9 at h
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨_, _, _, _, rfl⟩ := h
  exact ⟨rfl, rfl, rfl⟩

/-- What the commit run needs from a submission (the leader's `PairedCommitLayout`, at our fuel). -/
structure Layout9 (s : Submission) : Prop where
  image : s.image .commit = packedWideCommitImage
  fuel : 278463244 ≤ s.steps .commit
  message : s.layout.message = 4096
  commitment : s.layout.commitment = 4294971392
  trapdoor : s.layout.trapdoor = 4294971424

theorem cstep_count : GradedReferenceImage.submission.steps .commit = 1073807360 := rfl

theorem layout9 : Layout9 GradedReferenceImage.submission :=
  ⟨packed_manifest_image.symm, by rw [cstep_count]; omega, rfl, rfl, rfl⟩

theorem commit_entry9 (s : Submission) (lay : Layout9 s) (msg : Message) :
    CommitEntry (s.initialState .commit msg) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change BitVec.ofNat 64 s.layout.message = _; rw [lay.message]; rfl
  · change BitVec.ofNat 64 s.layout.commitment = _; rw [lay.commitment]; rfl
  · change BitVec.ofNat 64 s.layout.trapdoor = _; rw [lay.trapdoor]; rfl

/-- Every commitment execution of a submission with this layout, for every message, private coin
draw and oracle answer, is the successful 278,463,244-step trace. -/
theorem commit_run9 (s : Submission) (lay : Layout9 s) (msg : Message) :
    s.run .commit msg = commitTrace9 (s.initialState .commit msg) := by
  change execute (s.image .commit) (s.steps .commit) (s.initialState .commit msg) true = _
  rw [lay.image, show s.steps .commit = 278463244 + (s.steps .commit - 278463244) by have := lay.fuel; omega]
  exact commit_execution9 _ (commit_entry9 s lay msg) rfl _

theorem commit_budget9 : 84186367 ≤ COMMIT_BUDGET := show 84186367 ≤ 100 * 2 ^ 24 by norm_num

/-- **`CommitFacts` for the frozen commit image**: success, at most 1,270,420,997 cycles, and within
the official commit call budget. -/
theorem commitFacts : C8.CommitFacts GradedReferenceImage.submission 1270420997 := by
  intro msg result reach
  rw [commit_run9 _ layout9] at reach
  obtain ⟨e, c, q⟩ := commit_trace9_resources _ result reach
  exact ⟨e, c.le, q ▸ commit_budget9⟩

end GradedParent.C9
