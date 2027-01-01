import CommitGolfCandidate.W64C7CheckGrind

/-! # Final `Check.CheckContracts` assembly for `W64-C7+d14+d8`

Proves:
- `c7_check_terminates_core` (all 5 cases: `proofLen > PROOF_CAP`, `proofLen < 488 * k`,
  `k = 0`, `k ≥ 1 ∧ proofLen ≠ 72160`, `k ≥ 1 ∧ proofLen = 72160`)
- `c7_check_accepted_spec_core` (same split)
- `c7_honest_accepts_empty` (`p.card = 0`)
- `c7_check_contracts_of_nonempty_honest` (packages `Check.CheckContracts` once
  `p.card ≥ 1` honest acceptance is supplied). -/
namespace CommitGolfCandidate.W64C7.CheckFinal
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec GradedParent
open GradedTwoPermutation.Checker (checkObservation check_record_erase check_public_only PublicOnly)
open GradedTwoPermutation.Sampling GradedTwoPermutation.RV64
open CommitGolfCandidate.W64C7.Format CommitGolfCandidate.W64C7.FormatReal
open CommitGolfCandidate.W64C7.CheckCode CommitGolfCandidate.W64C7.CheckBits
open CommitGolfCandidate.W64C7.CheckHard CommitGolfCandidate.W64C7.CheckRec
open CommitGolfCandidate.W64C7.CheckTop CommitGolfCandidate.W64C7.CheckContractsProof
open CommitGolfCandidate.W64C7.CheckMain CommitGolfCandidate.W64C7.CheckGrind

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
attribute [local irreducible] execute readBuffer ArtifactEncoding.decode
  Artifact.commitCode Artifact.openingCode Artifact.checkCode
  Artifact.commitData Artifact.openingData Artifact.checkData

private theorem proof_cap_eq : Artifact.submission.sizes.proof = PROOF_CAP := rfl

private theorem run_check_eq_execute (input : CheckInput)
    (hpl_le : input.proof.length ≤ PROOF_CAP) :
    Artifact.submission.run .check input =
      execute cimg CHECK_STEPS (Artifact.submission.initialState .check input) false := by
  have hsz : input.proof.length ≤ Artifact.submission.sizes.proof := by
    rwa [proof_cap_eq]
  simp only [Submission.run, hsz, decide_true, ite_true]
  change execute (Artifact.submission.image .check) (Artifact.submission.steps .check)
      (Artifact.submission.initialState .check input) false = _
  rfl

private theorem publicOnly_oracle_run {α : Type} (oracle : Oracle) {program : OracleComp World α}
    (hpub : PublicOnly program) :
    oracle.run program = pure (checkEvaluation oracle program) := by
  induction hpub with
  | pure value =>
    simp [oracle_run_pure, check_evaluation_pure]
  | query query next _ ih =>
    have hq : oracle.run (World.query (Sum.inr query)) =
        pure (oracle.answer (m := Id) query, 1) := by
      cases query with
      | inl x => rfl
      | inr q' => cases q' <;> rfl
    rw [oracle_run_bind]
    change (do let (ans, c1) ← oracle.run (World.query (Sum.inr query))
               let (v, c2) ← oracle.run (next ans)
               pure (v, c1 + c2)) = _
    rw [hq, pure_bind]
    dsimp only
    rw [ih, pure_bind]
    simp only [check_evaluation_public_bind]

private theorem oracle_run_eq_checkEval (oracle : Oracle) (input : CheckInput)
    (z : Execution × Nat)
    (hz : z ∈ support (oracle.run (Artifact.submission.run .check input))) :
    z = checkEvaluation oracle (Artifact.submission.run .check input) := by
  have hpub := check_public_only Artifact.submission input
  rw [publicOnly_oracle_run oracle hpub, support_pure, Set.mem_singleton_iff] at hz
  exact hz

theorem c7_check_exec_sound (oracle : Oracle) (input : CheckInput)
    (hpl_le : input.proof.length ≤ PROOF_CAP) :
    ∃ (ex : Execution) (rows : List PublicRow),
      checkObservation Artifact.submission oracle input = ((ex, rows), ex.oracleCalls) ∧
      ex.exit ≠ .unfinished ∧
      ex.oracleCalls ≤ 2 ^ 31 ∧
      (ex.exit = .success →
        ∀ index : {i // i ∈ input.positions},
          Check.C7Opening oracle index.val (input.values index) input.commitment rows) := by
  unfold checkObservation
  rw [run_check_eq_execute input hpl_le]
  by_cases hlt : input.proof.length < 488 * input.positions.card
  · obtain ⟨ex, hev, hf, _, ho⟩ := check_reject_sound oracle input hpl_le hlt
    exact ⟨ex, [], by rw [ho]; exact hev, by rw [hf]; nofun, by omega,
      fun h => by rw [hf] at h; cases h⟩
  · have hge : 488 * input.positions.card ≤ input.proof.length := Nat.le_of_not_lt hlt
    by_cases hz : input.positions.card = 0
    · obtain ⟨ex, hev, hf, _, ho⟩ := check_empty_sound oracle input hpl_le hz
      exact ⟨ex, [], by rw [ho]; exact hev,
        by rw [hf]; split <;> nofun, by omega,
        fun _ index => False.elim (by
          have := Finset.card_pos.mpr ⟨index.val, index.property⟩
          omega)⟩
    · have hpos : 1 ≤ input.positions.card := Nat.pos_of_ne_zero hz
      by_cases hgr : input.proof.length = 72160
      · exact check_main_nonempty_grind oracle input hpl_le hge hpos hgr
      · exact check_main_nonempty_not_grind oracle input hpl_le hge hpos hgr

theorem c7_check_terminates_core (oracle : Oracle) (input : CheckInput) :
    ∀ z ∈ support (oracle.run (Artifact.submission.run .check input)),
      z.1.exit ≠ .unfinished := by
  intro z hz
  by_cases hpl_le : input.proof.length ≤ PROOF_CAP
  · have hzeq := oracle_run_eq_checkEval oracle input z hz
    subst hzeq
    obtain ⟨ex, rows, hev, hfin, _, _⟩ := c7_check_exec_sound oracle input hpl_le
    have herase := check_record_erase oracle (Artifact.submission.run .check input)
    change ((checkObservation Artifact.submission oracle input).1.1,
            (checkObservation Artifact.submission oracle input).2) = _ at herase
    rw [hev] at herase
    have heq_ex : (checkEvaluation oracle (Artifact.submission.run .check input)).1 = ex :=
      congrArg Prod.fst herase.symm
    rwa [heq_ex]
  · have hsz : ¬ input.proof.length ≤ Artifact.submission.sizes.proof := by
      rwa [proof_cap_eq]
    simp only [Submission.run, hsz, decide_false, Bool.false_eq_true, ite_false,
      oracle_run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; nofun

theorem c7_check_accepted_spec_core (oracle : Oracle) (input : CheckInput)
    (hacc : (checkObservation Artifact.submission oracle input).1.1.exit = .success) :
    (checkObservation Artifact.submission oracle input).2 ≤ 2 ^ 31 ∧
    ∀ index : {i // i ∈ input.positions},
      Check.C7Opening oracle index.val (input.values index) input.commitment
        (checkObservation Artifact.submission oracle input).1.2 := by
  by_cases hpl_le : input.proof.length ≤ PROOF_CAP
  · obtain ⟨ex, rows, hev, _, hoc, hopen⟩ := c7_check_exec_sound oracle input hpl_le
    rw [hev] at hacc ⊢
    exact ⟨hoc, hopen hacc⟩
  · have hsz : ¬ input.proof.length ≤ Artifact.submission.sizes.proof := by
      rwa [proof_cap_eq]
    unfold checkObservation at hacc
    simp only [Submission.run, hsz, decide_false, Bool.false_eq_true, ite_false,
      record_rows_pure] at hacc
    cases hacc

theorem c7_honest_accepts_empty (oracle : Oracle) (m : Message) (p : Positions)
    (c : Commitment × Commit.TD) (pf : Proof)
    (hpf : pf ∈ support (fixedOracleRun oracle (Artifact.submission.scheme.opening c.2 p)))
    (hz : p.card = 0) :
    ∀ z ∈ support (oracle.run (Artifact.submission.scheme.check c.1 p (m.restrict p) pf)),
      z.1 = true ∧ z.2 ≤ CHECK_BUDGET p.card := by
  rw [OpenLaw.c7_opening_fixed oracle c.2 p, support_pure, Set.mem_singleton_iff] at hpf
  subst hpf
  have hp_nil : OpenFixed.c7ProofOf oracle c.2 p = [] := by unfold OpenFixed.c7ProofOf; simp [hz]
  rw [hp_nil]
  intro z hz_run
  have hpl_le : ([] : Proof).length ≤ PROOF_CAP := by simp
  obtain ⟨ex, hev, hf, _, ho⟩ :=
    check_empty_sound oracle ⟨c.1, p, m.restrict p, []⟩ hpl_le hz
  simp only [List.length_nil, ↓reduceIte] at hf
  have herase := check_record_erase oracle
    (Artifact.submission.run .check ⟨c.1, p, m.restrict p, []⟩)
  rw [run_check_eq_execute ⟨c.1, p, m.restrict p, []⟩ hpl_le] at herase
  change ((checkEvaluation oracle (recordRows (execute cimg CHECK_STEPS
    (Artifact.submission.initialState .check ⟨c.1, p, m.restrict p, []⟩) false))).1.1,
    (checkEvaluation oracle (recordRows (execute cimg CHECK_STEPS
    (Artifact.submission.initialState .check ⟨c.1, p, m.restrict p, []⟩) false))).2) = _ at herase
  rw [hev] at herase
  have hrun_eq : checkEvaluation oracle
      (Artifact.submission.run .check ⟨c.1, p, m.restrict p, []⟩) = (ex, 0) := by
    rw [run_check_eq_execute _ hpl_le]; exact herase.symm
  have hpub := check_public_only Artifact.submission ⟨c.1, p, m.restrict p, []⟩
  have hlift_pub : ∀ {α : Type} {prog : OracleComp World α}, PublicOnly prog →
      (liftM (simulateQ checkHandler prog) : OracleComp World α) = prog := by
    intro α prog hp
    induction hp with
    | pure v => simp [simulateQ_pure]
    | query q nxt _ ih =>
      simp only [simulateQ_bind, simulateQ_query, checkHandler, liftM_bind]
      congr 1; funext ans; exact ih ans
  have hchk_eq : (liftM (Artifact.submission.scheme.check c.1 p (m.restrict p) []) : OracleComp World Bool) =
      (do let result ← Artifact.submission.run .check ⟨c.1, p, m.restrict p, []⟩
          pure (result.exit == .success)) := by
    change (liftM ((fun x => x.exit == .success) <$> simulateQ checkHandler
      (Artifact.submission.run .check ⟨c.1, p, m.restrict p, []⟩)) : OracleComp World Bool) = _
    rw [show (fun x => x.exit == .success) <$> simulateQ checkHandler
      (Artifact.submission.run .check ⟨c.1, p, m.restrict p, []⟩) =
      (do let x ← simulateQ checkHandler (Artifact.submission.run .check ⟨c.1, p, m.restrict p, []⟩)
          pure (x.exit == .success)) from by rw [map_eq_bind_pure_comp]; rfl]
    simp only [liftM_bind, liftM_pure]
    rw [hlift_pub hpub]
  rw [hchk_eq, oracle_run_bind, publicOnly_oracle_run oracle hpub, pure_bind,
      show checkEvaluation oracle (Artifact.submission.run .check ⟨c.1, p, m.restrict p, []⟩) = (ex, 0) from hrun_eq] at hz_run
  dsimp only at hz_run
  rw [oracle_run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hz_run
  subst hz_run
  simp [hf, CHECK_BUDGET, hz]

theorem c7_check_contracts_of_nonempty_honest
    (hhonest_ne : ∀ (oracle : Oracle) (m : Message) (p : Positions)
      (c : Commitment × Commit.TD) (pf : Proof),
      1 ≤ p.card →
      c ∈ support (fixedOracleRun oracle (Artifact.submission.scheme.commit m)) →
      pf ∈ support (fixedOracleRun oracle (Artifact.submission.scheme.opening c.2 p)) →
      ∀ z ∈ support (oracle.run (Artifact.submission.scheme.check c.1 p (m.restrict p) pf)),
        z.1 = true ∧ z.2 ≤ CHECK_BUDGET p.card) :
    Check.CheckContracts where
  terminates := c7_check_terminates_core
  accepted_spec := c7_check_accepted_spec_core
  honest_accepts := fun oracle m p c pf hc hpf z hz => by
    by_cases h0 : p.card = 0
    · exact c7_honest_accepts_empty oracle m p c pf hpf h0 z hz
    · exact hhonest_ne oracle m p c pf (Nat.pos_of_ne_zero h0) hc hpf z hz

end CommitGolfCandidate.W64C7.CheckFinal
