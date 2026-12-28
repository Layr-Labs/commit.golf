import CommitGolfCandidate.CommitProof
import CommitGolfCandidate.FastCommit.Main
import CommitGolfCandidate.OpeningProof
import CommitGolfCandidate.CheckProof
import CommitGolfCandidate.HidingProof

/-! Complete security, completeness, resource, and termination bridge assembling all 9 fields
of `CommitGolf.Certificate submission 65207 3556837847 565000` for our Pareto candidate. -/

namespace CommitGolfCandidate
open CommitGolf CommitGolf.Riscv OracleComp MeasureTheory

local instance securityBridgeDiscreteSpace {α : Type} : MeasurableSpace α := ⊤

/-! ### Support & Probability Helpers -/

private theorem sb_prEvent_eq_one_of_support {α : Type} (mx : ProbComp α) (p : α → Prop)
    (h : ∀ x ∈ support mx, p x) : prEvent (p <$> mx) = 1 := by
  have hcongr : prEvent (p <$> mx) = Pr{let _ ← mx}[True] :=
    prEvent_congr_of_support mx p (fun _ => True) fun x hx => ⟨fun _ => trivial, fun _ => h x hx⟩
  rw [hcongr]
  have hadd := prEvent_true_add_prFail mx
  rw [OracleComp.prFail_eq_zero, add_zero] at hadd
  exact hadd

private theorem sb_honestMachine_support (oracle : Oracle) (message : Message) (positions : Positions)
    (r : MachineResult × Nat)
    (hr : r ∈ support (oracle.run (submission.honestMachine message positions))) :
    r.1.success = true ∧
    r.1.commitCycles = 3556837847 ∧
    (positions.card = BATCH → r.1.openingCycles ≤ 565000) := by
  obtain ⟨execFn, hcommit_run, hcommit_spec⟩ := commit_run_exists oracle message
  unfold Submission.honestMachine at hr
  rw [oracle_run_bind, hcommit_run] at hr
  simp only [mem_support_bind_iff, support_map, Set.mem_image] at hr
  obtain ⟨p0, ⟨raw, _, rfl⟩, p1, htail, hfin⟩ := hr
  simp only [support_pure, Set.mem_singleton_iff] at hfin
  obtain ⟨hce_exit, hce_cyc, _, hce_hon⟩ := hcommit_spec raw
  obtain ⟨oe, hoe_run, _, _, hoe_suc, _, hoe_cyc⟩ :=
    opening_honest_eq oracle.compression oracle.permutation message (extractSalts raw) (execFn raw).state positions hce_hon
  have htrap_eq : (submission.readCommit (execFn raw)).2 =
      readBuffer (execFn raw).state COMMIT_TRAP_BASE submission.sizes.trapdoor := rfl
  rw [htrap_eq, oracle_run_bind, hoe_run, oracle_run_pure] at htail
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, oracle_run_pure] at htail
  obtain ⟨q0, hq0, q1, hq1, htail_eq⟩ := htail
  subst hq0; subst hq1; subst htail_eq; subst hfin
  exact ⟨by simp [hce_exit, hoe_suc], hce_cyc, hoe_cyc⟩

private theorem sb_honest_support (oracle : Oracle) (message : Message) (positions : Positions)
    (r : Scheme.HonestResult)
    (hr : r ∈ support (submission.scheme.honest oracle message positions)) :
    r.accepted = true ∧
    r.commitCalls ≤ COMMIT_BUDGET ∧
    r.openCalls ≤ OPEN_BUDGET positions.card ∧
    r.checkCalls ≤ CHECK_BUDGET positions.card ∧
    (positions.card = BATCH → r.proofBytes ≤ 65207) := by
  obtain ⟨execFn, hcommit_run, hcommit_spec⟩ := commit_run_exists oracle message
  let fCommit : BitVec (8 * COMMIT_SALT_BYTES) → (Commitment × submission.scheme.Trapdoor) × Nat :=
    fun raw => (submission.readCommit (execFn raw), 268442197)
  have hcommit_sch : oracle.run (submission.scheme.commit message) =
      fCommit <$> ($ᵗ BitVec (8 * COMMIT_SALT_BYTES)) := by
    change oracle.run (submission.readCommit <$> submission.run .commit message) = _
    rw [oracle_run_map, hcommit_run, Functor.map_map]
    rfl
  unfold Scheme.honest at hr
  rw [hcommit_sch, bind_map_left, mem_support_bind_iff] at hr
  obtain ⟨raw, _, htail⟩ := hr
  obtain ⟨_, _, _, hce_hon⟩ := hcommit_spec raw
  obtain ⟨oe, hoe_run, _, _, _, hoe_proof, _⟩ :=
    opening_honest_eq oracle.compression oracle.permutation message (extractSalts raw) (execFn raw).state positions hce_hon
  have hrt_eq : (submission.readCommit (execFn raw)).1 = specRoot oracle.compression oracle.permutation message (extractSalts raw) :=
    hce_hon.1
  have hopen_run : oracle.run (submission.scheme.opening (submission.readCommit (execFn raw)).2 positions) =
      pure (submission.readProof oe, 0) := by
    change oracle.run (submission.readProof <$> submission.run .opening ((submission.readCommit (execFn raw)).2, positions)) = _
    rw [oracle_run_map,
      show (submission.readCommit (execFn raw)).2 =
        readBuffer (execFn raw).state COMMIT_TRAP_BASE submission.sizes.trapdoor from rfl,
      hoe_run, oracle_run_pure, map_pure]
  dsimp only [fCommit] at htail
  rw [hopen_run, pure_bind, support_pure, Set.mem_singleton_iff] at htail
  subst htail
  have hchk := check_scheme_eval oracle (submission.readCommit (execFn raw)).1 positions (message.restrict positions) (submission.readProof oe)
  have hcomp : specCheckEval oracle.compression oracle.permutation (submission.readCommit (execFn raw)).1 positions (message.restrict positions) (submission.readProof oe) = true := by
    rw [hrt_eq, hoe_proof]
    exact spec_completeness oracle.compression oracle.permutation message (extractSalts raw) positions
  have hcb_le : 268442197 ≤ COMMIT_BUDGET := by decide
  refine ⟨hchk.1.trans hcomp, hcb_le, Nat.zero_le _, hchk.2, fun hbatch => ?_⟩
  rw [hoe_proof]
  unfold specOpen
  dsimp only
  let sorted := positions.sort (· ≤ ·)
  let active0 := sorted.map Fin.val
  have hlen_s : sorted.length = BATCH := by simpa [sorted, Finset.length_sort] using hbatch
  have hlen_a : active0.length = BATCH := by simp [active0, hlen_s]
  have hsort_a : active0.Pairwise (· < ·) := by
    have hle : active0.Pairwise (· ≤ ·) := List.pairwise_map.mpr (Finset.pairwise_sort positions _)
    have hnd : active0.Nodup := (Finset.sort_nodup positions _).map (fun a b h => Fin.ext h)
    exact List.Pairwise.imp (fun h => lt_of_le_of_ne h.1 h.2) (hle.and hnd)
  have hlt_a : ∀ u ∈ active0, u < 2 ^ DEPTH := fun u hu => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu; exact i.isLt
  have hsplit_le : mLow0 active0 + mLow5 active0 ≤ (collectSiblings
      (treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message (extractSalts raw)))
      (cap4Node oracle.permutation (treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message (extractSalts raw)) CAP_START))
      active0).1.length := by
    rw [collectSiblings_low_length]; unfold mLow; omega
  rw [specEncodeProof_length _ _ _ _ _ hsplit_le, List.length_map, hlen_s, collectSiblings_low_length, collectSiblings_cap_length,
    show mLow active0 - mLow0 active0 - mLow5 active0 = mLow6 active0 by unfold mLow; omega]
  exact expectedProofLen_le_65207 hsort_a hlt_a hlen_a

/-! ### 1–7. Machine Success, Termination, Completeness, Honest Budgets, Proof Size, Prover Cycles -/

theorem pareto_machine_success : submission.MachineSuccess := by
  intro oracle message positions
  exact sb_prEvent_eq_one_of_support _ _ fun r hr => (sb_honestMachine_support oracle message positions r hr).1

theorem pareto_termination : submission.Termination := by
  intro oracle program input
  cases program with
  | commit =>
    obtain ⟨execFn, hrun, hspec⟩ := commit_run_exists oracle input
    apply sb_prEvent_eq_one_of_support
    intro r hr
    rw [hrun, support_map] at hr
    obtain ⟨raw, _, rfl⟩ := hr
    rw [(hspec raw).1]; decide
  | opening =>
    rcases input with ⟨td, pos⟩
    obtain ⟨exec, hrun, hexit, _, _, _, _, _⟩ := opening_exec_spec td pos
    apply sb_prEvent_eq_one_of_support
    intro r hr
    rw [hrun, oracle_run_pure, support_pure, Set.mem_singleton_iff] at hr
    rw [hr, hexit]; decide
  | check =>
    exact check_termination oracle input

theorem pareto_completeness : submission.scheme.Completeness := by
  intro oracle message positions
  exact sb_prEvent_eq_one_of_support _ _ fun r hr => (sb_honest_support oracle message positions r hr).1

theorem pareto_honest_budgets : submission.scheme.HonestBudgets := by
  intro oracle message positions
  exact sb_prEvent_eq_one_of_support _ _ fun r hr =>
    let h := sb_honest_support oracle message positions r hr
    ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem pareto_proof_size : submission.scheme.ProofSize 65207 := by
  intro oracle message positions hbatch
  exact sb_prEvent_eq_one_of_support _ _ fun r hr =>
    (sb_honest_support oracle message positions r hr).2.2.2.2 hbatch

theorem pareto_prover_cycles : submission.ProverCycles 3556837847 565000 := by
  intro oracle message positions hbatch
  exact sb_prEvent_eq_one_of_support _ _ fun r hr =>
    let h := sb_honestMachine_support oracle message positions r hr
    ⟨le_of_eq h.2.1, h.2.2 hbatch⟩

/-! ### 8. Position Binding (`≤ q / 2^120`) -/

theorem pareto_binding : submission.scheme.Binding := by
  intro adversary q hq1
  have hbreaks_iff : ∀ (π : Oracle) (claim : Scheme.Claim),
      submission.scheme.Breaks π claim ↔ SpecBreaks π claim := fun π claim => by
    unfold Scheme.Breaks SpecBreaks
    rw [(check_scheme_eval π claim.root claim.positions₀ claim.values₀ claim.proof₀).1,
        (check_scheme_eval π claim.root claim.positions₁ claim.values₁ claim.proof₁).1]
  simp_rw [hbreaks_iff]
  exact spec_binding_theorem adversary q hq1

/-! ### 9. Two-Message Statistical Hiding (`HIDING_ERROR`) -/

private theorem sb_fixed_oracle_run_bind (oracle : Oracle) {α β : Type}
    (comp : OracleComp World α) (next : α → OracleComp World β) :
    fixedOracleRun oracle (comp >>= next) =
      (fixedOracleRun oracle comp >>= fun v => fixedOracleRun oracle (next v)) := by
  simp only [fixedOracleRun, oracle_run_bind, map_bind, map_pure, bind_map_left]
  simp only [map_eq_bind_pure_comp]
  apply bind_congr; intro x; cases x
  apply bind_congr; intro y; cases y
  rfl

private theorem sb_hiding_dist_eq {AdversaryState Output : Type} {openingSize : Nat}
    (adversary : Hiding.HidingAdversary AdversaryState Output openingSize)
    (selectSecond : Bool) :
    𝒟[Hiding.runHiding (Hiding.hidingExperiment submission.scheme adversary selectSecond)] =
      𝒟[specRunHiding adversary selectSecond] := by
  have hrun_eq : Hiding.runHiding (Hiding.hidingExperiment submission.scheme adversary selectSecond) =
      (do let oracle ← Oracle.sample
          fixedOracleRun oracle (Hiding.hidingExperiment submission.scheme adversary selectSecond)) := by
    unfold Hiding.runHiding fixedOracleRun
    congr 1; funext oracle
    rw [map_eq_bind_pure_comp]; rfl
  rw [hrun_eq]
  unfold specRunHiding
  apply _root_.evalDist_bind_congr; intro oracle
  unfold Hiding.hidingExperiment specHidingFixed
  simp only [sb_fixed_oracle_run_bind]
  apply _root_.evalDist_bind_congr; intro challenge
  set message := if selectSecond then challenge.message₁ else challenge.message₀
  obtain ⟨execFn, hcommit_run, hcommit_spec⟩ := commit_run_exists oracle message
  let fCommit : BitVec (8 * COMMIT_SALT_BYTES) → Commitment × submission.scheme.Trapdoor :=
    fun raw => submission.readCommit (execFn raw)
  have hcommit_fixed : fixedOracleRun oracle (submission.scheme.commit message) =
      fCommit <$> ($ᵗ BitVec (8 * COMMIT_SALT_BYTES)) := by
    simp only [fixedOracleRun, Submission.scheme, oracle_run_map, hcommit_run, Functor.map_map]
    rfl
  rw [hcommit_fixed, bind_map_left]
  dsimp only [fCommit]
  have hopen_step : ∀ raw : BitVec (8 * COMMIT_SALT_BYTES),
      (do let pf ← fixedOracleRun oracle (submission.scheme.opening (submission.readCommit (execFn raw)).2 challenge.positions)
          fixedOracleRun oracle (adversary.observe challenge.aux (submission.readCommit (execFn raw)).1 pf)) =
      (let (rt, pf) := specCommitOpen oracle.compression oracle.permutation message (extractSalts raw) challenge.positions
       fixedOracleRun oracle (adversary.observe challenge.aux rt pf)) := by
    intro raw
    obtain ⟨_, _, _, hhon⟩ := hcommit_spec raw
    obtain ⟨oe, hoe_run, _, _, _, hoe_proof, _⟩ :=
      opening_honest_eq oracle.compression oracle.permutation message (extractSalts raw) (execFn raw).state challenge.positions hhon
    have hrt : (submission.readCommit (execFn raw)).1 = specRoot oracle.compression oracle.permutation message (extractSalts raw) :=
      hhon.1
    have htd : (submission.readCommit (execFn raw)).2 =
        readBuffer (execFn raw).state COMMIT_TRAP_BASE submission.sizes.trapdoor := rfl
    have hopen_fixed : fixedOracleRun oracle (submission.scheme.opening (submission.readCommit (execFn raw)).2 challenge.positions) =
        pure (specOpen oracle.compression oracle.permutation message (extractSalts raw) challenge.positions) := by
      rw [htd]
      simp only [fixedOracleRun, Submission.scheme, hoe_run, oracle_run_pure, map_pure, hoe_proof]
    rw [hopen_fixed, pure_bind, hrt]
    rfl
  simp_rw [hopen_step]
  exact commit_salts_uniform (fun salts =>
    let (rt, pf) := specCommitOpen oracle.compression oracle.permutation message salts challenge.positions
    fixedOracleRun oracle (adversary.observe challenge.aux rt pf))

theorem pareto_hiding : submission.scheme.Hiding HIDING_ERROR := by
  refine ⟨fun openingSize queryBudget => ?_, fun openingSize queryBudget _ AdversaryState Output adversary bounded => ?_⟩
  · unfold HIDING_ERROR
    exact le_min (by norm_num) (by positivity)
  · have h0 := sb_hiding_dist_eq adversary false
    have h1 := sb_hiding_dist_eq adversary true
    have hspec := spec_hiding_theorem adversary bounded
    simpa only [measureTVDist, h0, h1] using hspec

/-! ### Complete Pareto Certificate (`65207` B, `3556837847` commit cycles, `565000` opening cycles) -/

theorem pareto_certificate : CommitGolf.Certificate submission 65207 3556837847 565000 where
  admission := submission_admission
  machineSuccess := pareto_machine_success
  termination := pareto_termination
  completeness := pareto_completeness
  honestBudgets := pareto_honest_budgets
  proofSize := pareto_proof_size
  proverCycles := pareto_prover_cycles
  binding := pareto_binding
  hidingProperty := pareto_hiding

end CommitGolfCandidate
