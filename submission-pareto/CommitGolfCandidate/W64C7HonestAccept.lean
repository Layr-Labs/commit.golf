import CommitGolfCandidate.W64C7HonestLoop
import CommitGolfCandidate.W64C7HonestMain
import CommitGolfCandidate.W64C7HonestUnpack
import CommitGolfCandidate.W64C7HonestRecord

namespace CommitGolfCandidate.W64C7.Honest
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

theorem c7_honest_accepts_nonempty (oracle : Oracle) (m : Message) (p : Positions)
    (c : Commitment × Commit.TD) (pf : Proof) (hpos : 1 ≤ p.card)
    (hc : c ∈ support (fixedOracleRun oracle (Artifact.submission.scheme.commit m)))
    (hpf : pf ∈ support (fixedOracleRun oracle (Artifact.submission.scheme.opening c.2 p))) :
    ∀ z ∈ support (oracle.run (Artifact.submission.scheme.check c.1 p (m.restrict p) pf)),
      z.1 = true ∧ z.2 ≤ CHECK_BUDGET p.card := by
  have hl : LoopLaw := loop HonestUnpack.contents HonestRecord.leaf_to_group_run
  obtain ⟨hpl_le, ex, rows, hev, hf, ho⟩ := check_main_accept hl oracle m p c pf hpos hc hpf
  intro z hz_run
  have herase := check_record_erase oracle
    (Artifact.submission.run .check ⟨c.1, p, m.restrict p, pf⟩)
  rw [run_check_eq_execute ⟨c.1, p, m.restrict p, pf⟩ hpl_le] at herase
  change ((checkEvaluation oracle (recordRows (execute cimg CHECK_STEPS
    (Artifact.submission.initialState .check ⟨c.1, p, m.restrict p, pf⟩) false))).1.1,
    (checkEvaluation oracle (recordRows (execute cimg CHECK_STEPS
    (Artifact.submission.initialState .check ⟨c.1, p, m.restrict p, pf⟩) false))).2) = _ at herase
  rw [hev] at herase
  have hrun_eq : checkEvaluation oracle
      (Artifact.submission.run .check ⟨c.1, p, m.restrict p, pf⟩) = (ex, ex.oracleCalls) := by
    rw [run_check_eq_execute _ hpl_le]; exact herase.symm
  have hpub := check_public_only Artifact.submission ⟨c.1, p, m.restrict p, pf⟩
  have hlift_pub : ∀ {α : Type} {prog : OracleComp World α}, PublicOnly prog →
      (liftM (simulateQ checkHandler prog) : OracleComp World α) = prog := by
    intro α prog hp
    induction hp with
    | pure v => simp [simulateQ_pure]
    | query q nxt _ ih =>
      simp only [simulateQ_bind, simulateQ_query, checkHandler, liftM_bind]
      congr 1; funext ans; exact ih ans
  have hchk_eq : (liftM (Artifact.submission.scheme.check c.1 p (m.restrict p) pf) : OracleComp World Bool) =
      (do let result ← Artifact.submission.run .check ⟨c.1, p, m.restrict p, pf⟩
          pure (result.exit == .success)) := by
    change (liftM ((fun x => x.exit == .success) <$> simulateQ checkHandler
      (Artifact.submission.run .check ⟨c.1, p, m.restrict p, pf⟩)) : OracleComp World Bool) = _
    rw [show (fun x => x.exit == .success) <$> simulateQ checkHandler
      (Artifact.submission.run .check ⟨c.1, p, m.restrict p, pf⟩) =
      (do let x ← simulateQ checkHandler (Artifact.submission.run .check ⟨c.1, p, m.restrict p, pf⟩)
          pure (x.exit == .success)) from by rw [map_eq_bind_pure_comp]; rfl]
    simp only [liftM_bind, liftM_pure]
    rw [hlift_pub hpub]
  rw [hchk_eq, oracle_run_bind, publicOnly_oracle_run oracle hpub, pure_bind,
      show checkEvaluation oracle (Artifact.submission.run .check ⟨c.1, p, m.restrict p, pf⟩) = (ex, ex.oracleCalls) from hrun_eq] at hz_run
  dsimp only at hz_run
  rw [oracle_run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hz_run
  subst hz_run
  simpa [hf, CHECK_BUDGET] using ho

end CommitGolfCandidate.W64C7.Honest
