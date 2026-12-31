import CommitGolfCandidate.W64C7Admission
import CommitGolfCandidate.W64C7Commit
import CommitGolfCandidate.W64C7OpeningLaw
import CommitGolfCandidate.W64C7Check

/-! # Final certificate assembly for `W64-C7+d14+d8`

Assembles `Certificate Artifact.submission 71544 504046439 153724` from:
- `W64C7.admission` (`W64C7Admission.lean`)
- `W64C7.Commit.resources` (`cycles = 504046439`, `oracleCalls = 43593471 ≤ COMMIT_BUDGET`)
- `W64C7.OpenLaw.c7_opening_resources` (`cycles ≤ 153724`, `proofBytes ≤ 71544`, `calls ≤ 97 * k ≤ OPEN_BUDGET k`)
- `W64C7.OpenLaw.c7_hiding` (`Artifact.submission.scheme.Hiding HIDING_ERROR`)
- `W64C7.Check.{c7_check_terminates, c7_check_honest_accepts, c7_check_budget, c7_binding}`

-/
namespace CommitGolfCandidate.W64C7.Laws

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate.W64C7

set_option Elab.async false
set_option autoImplicit false
attribute [local irreducible] ArtifactEncoding.decode execute Commit.c7Terminal Commit.c7Output

abbrev PROOF_BYTES : Nat := 71544
abbrev COMMIT_CYCLES : Nat := 504046439
abbrev OPENING_CYCLES : Nat := 153724

theorem c7_commit_budget_ok : 43593471 ≤ COMMIT_BUDGET := by
  decide

/-- Every oracle run of `execute img fuel s allowRandom` reports cost equal to
`z.oracleCalls - s_init` (exact `z.oracleCalls` starting from `0`). -/
private theorem execute_oracle_run_calls (oracle : Oracle) (img : Image) (fuel : Nat)
    (s : MachineState) (allowRandom : Bool) (z : Execution) (c : Nat)
    (h : (z, c) ∈ support (oracle.run (execute img fuel s allowRandom))) :
    c = z.oracleCalls := by
  induction fuel generalizing s z c with
  | zero =>
    simp only [execute, oracle_run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | succ n ih =>
    unfold execute at h
    cases hf : fetch img s with
    | none =>
      rw [hf] at h
      simp only [oracle_run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
    | some inst =>
      rw [hf] at h
      by_cases hec : inst = .base .ECALL
      · subst hec
        dsimp only at h
        by_cases hx0 : s.getReg .x5 = 0
        · rw [if_pos hx0] at h
          cases hoi : oracleInput s with
          | none =>
            rw [hoi] at h
            simp only [oracle_run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩; rfl
          | some inp =>
            rw [hoi] at h
            simp only [oracle_run_bind, mem_support_bind_iff] at h
            obtain ⟨⟨ans, c1⟩, hq, ⟨_, _⟩, hrest, hfin⟩ := h
            simp only [oracle_run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hfin
            obtain ⟨rfl, rfl⟩ := hfin
            obtain ⟨⟨z', c2⟩, hrest', ⟨_, _⟩, hpur, hfin2⟩ := hrest
            simp only [oracle_run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hpur hfin2
            obtain ⟨rfl, rfl⟩ := hpur
            obtain ⟨rfl, rfl⟩ := hfin2
            have hc1 : c1 = 1 := by
              have hq' : oracle.run (World.query (Sum.inr inp)) =
                  pure (oracle.answer (m := Id) inp, 1) := by
                cases inp with
                | inl x => rfl
                | inr q' => cases q' <;> rfl
              change (ans, c1) ∈ support (oracle.run (World.query (Sum.inr inp))) at hq
              rw [hq', support_pure, Set.mem_singleton_iff] at hq
              exact congrArg Prod.snd hq
            have hih := ih _ _ _ hrest'
            cases z'; simp only [Execution.charge] at hih ⊢; omega
        · rw [if_neg hx0] at h
          by_cases hx1 : s.getReg .x5 = 1
          · rw [if_pos hx1] at h
            simp only [oracle_run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩; rfl
          · rw [if_neg hx1] at h
            by_cases hr : (allowRandom && decide (s.getReg .x5 = 2) && randomArgumentsValid s) = true
            · rw [if_pos hr] at h
              simp only [oracle_run_bind, mem_support_bind_iff] at h
              obtain ⟨⟨ans, c1⟩, hq, ⟨_, _⟩, hrest, hfin⟩ := h
              simp only [oracle_run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hfin
              obtain ⟨rfl, rfl⟩ := hfin
              obtain ⟨⟨z', c2⟩, hrest', ⟨_, _⟩, hpur, hfin2⟩ := hrest
              simp only [oracle_run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hpur hfin2
              obtain ⟨rfl, rfl⟩ := hpur
              obtain ⟨rfl, rfl⟩ := hfin2
              have hc1 : c1 = 0 := by
                have hcoin : ∀ (m : Nat) (x : BitVec m × Nat),
                    x ∈ support (oracle.run (liftM ($ᵗ BitVec m : ProbComp (BitVec m)))) → x.2 = 0 := by
                  intro m x hx
                  rw [oracle_run_coins] at hx
                  rw [support_map] at hx
                  obtain ⟨_, _, rfl⟩ := hx; rfl
                exact hcoin _ _ hq
              have hih := ih _ _ _ hrest'
              cases z'; simp only [Execution.charge] at hih ⊢; omega
            · rw [if_neg hr] at h
              simp only [oracle_run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩; rfl
      · cases inst with
        | base b =>
          cases b <;> first
            | exact absurd rfl hec
            | (dsimp only at h
               cases ho : ordinaryStep s _ with
               | none =>
                 rw [ho] at h
                 simp only [oracle_run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
                 rcases h with ⟨rfl, rfl⟩; rfl
               | some next =>
                 rw [ho] at h
                 simp only [oracle_run_bind, mem_support_bind_iff, oracle_run_pure, support_pure,
                   Set.mem_singleton_iff, Prod.mk.injEq] at h
                 obtain ⟨⟨z', c1⟩, hrest, _, hres_eq, hzeq, hceq⟩ := h
                 subst hres_eq; subst hzeq; subst hceq
                 have hih := ih _ _ _ hrest
                 cases z'; simp only [Execution.charge] at hih ⊢; omega)
        | _ =>
          dsimp only at h
          cases ho : ordinaryStep s _ with
          | none =>
            rw [ho] at h
            simp only [oracle_run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩; rfl
          | some next =>
            rw [ho] at h
            simp only [oracle_run_bind, mem_support_bind_iff, oracle_run_pure, support_pure,
              Set.mem_singleton_iff, Prod.mk.injEq] at h
            obtain ⟨⟨z', c1⟩, hrest, _, hres_eq, hzeq, hceq⟩ := h
            subst hres_eq; subst hzeq; subst hceq
            have hih := ih _ _ _ hrest
            cases z'; simp only [Execution.charge] at hih ⊢; omega

private theorem c7_honest_machine_resources (oracle : Oracle) (m : Message) (p : Positions)
    (r : MachineResult) (hr : r ∈ support (Artifact.submission.honestMachine m p)) :
    r.success = true ∧ (p.card = BATCH → r.commitCycles ≤ COMMIT_CYCLES ∧ r.openingCycles ≤ OPENING_CYCLES) := by
  simp only [Submission.honestMachine, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
  obtain ⟨cm, hcm, op, hop, rfl⟩ := hr
  have hc := Commit.resources m cm hcm
  have ho := OpenLaw.c7_opening_resources (Artifact.submission.readCommit cm).2 p op hop
  refine ⟨?_, fun hb => ⟨by rw [hc.2.1], (ho.2.2.1 hb).1⟩⟩
  simp only [hc.1, beq_self_eq_true, ho.2.1, Bool.and_true]

theorem c7_machine_success : Artifact.submission.MachineSuccess := by
  intro oracle m p
  apply (OracleComp.prEvent_eq_one_iff _ _).mpr
  intro r hr
  exact (c7_honest_machine_resources oracle m p r.1
    (writer_support (oracle.world.withAddCost Oracle.callCost) _ r hr)).1

theorem c7_prover_cycles : Artifact.submission.ProverCycles COMMIT_CYCLES OPENING_CYCLES := by
  intro oracle m p hbatch
  apply (OracleComp.prEvent_eq_one_iff _ _).mpr
  intro r hr
  exact (c7_honest_machine_resources oracle m p r.1
    (writer_support (oracle.world.withAddCost Oracle.callCost) _ r hr)).2 hbatch

theorem c7_proof_size : Artifact.submission.scheme.ProofSize PROOF_BYTES := by
  intro oracle m p hbatch
  apply (OracleComp.prEvent_eq_one_iff _ _).mpr
  intro r hr
  simp only [Scheme.honest, mem_support_bind_iff] at hr
  obtain ⟨⟨⟨root, td⟩, ccalls⟩, hcm, pf, hpf, rest⟩ := hr
  have hpf' : pf.1 ∈ support (Artifact.submission.scheme.opening td p) :=
    writer_support (oracle.world.withAddCost Oracle.callCost) _ pf hpf
  change pf.1 ∈ support (Artifact.submission.readProof <$> Artifact.submission.run .opening (td, p)) at hpf'
  obtain ⟨op, hop, hpf_eq⟩ := by simpa only [support_map, Set.mem_image] using hpf'
  have ho := OpenLaw.c7_opening_resources td p op hop
  simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at rest
  obtain ⟨_, _, rfl⟩ := rest
  rw [← hpf_eq]
  exact (ho.2.2.1 hbatch).2

theorem c7_termination (cc : Check.CheckContracts) : Artifact.submission.Termination := by
  intro oracle prog inp
  apply (OracleComp.prEvent_eq_one_iff _ _).mpr
  intro r hr
  cases prog with
  | commit =>
    have hc := Commit.resources inp r.1
      (writer_support (oracle.world.withAddCost Oracle.callCost) _ r hr)
    rw [hc.1]; decide
  | opening =>
    have ho := OpenLaw.c7_opening_resources inp.1 inp.2 r.1
      (writer_support (oracle.world.withAddCost Oracle.callCost) _ r hr)
    rw [ho.1]; decide
  | check =>
    exact cc.terminates oracle inp r hr

private theorem oracle_run_liftM_public {α : Type} (oracle : Oracle) (prog : OracleComp PublicSpec α) :
    oracle.run (liftM prog : OracleComp World α) = pure (oracle.eval prog) := by
  induction prog using OracleComp.inductionOn with
  | pure a =>
    change (pure (a, 0) : ProbComp (α × Nat)) = pure (a, 0)
    rfl
  | query_bind q k ih =>
    have hq : oracle.run (liftM (liftM (OracleSpec.query q) : OracleComp PublicSpec (PublicSpec.Range q)) : OracleComp World (PublicSpec.Range q)) =
        pure (oracle.answer (m := Id) q, 1) := by
      cases q with
      | inl x => rfl
      | inr q' => cases q' <;> rfl
    have hstep : oracle.run (liftM ((liftM (OracleSpec.query q) : OracleComp PublicSpec _) >>= k) : OracleComp World α) =
        (do
          let (ans, c1) ← oracle.run (liftM (liftM (OracleSpec.query q) : OracleComp PublicSpec (PublicSpec.Range q)) : OracleComp World (PublicSpec.Range q))
          let (val, c2) ← oracle.run (liftM (k ans) : OracleComp World α)
          pure (val, c1 + c2)) := by
      rw [liftM_bind, oracle_run_bind]
    have hev : oracle.eval ((liftM (OracleSpec.query q) : OracleComp PublicSpec _) >>= k) =
        ((oracle.eval (k (oracle.answer (m := Id) q))).1,
         1 + (oracle.eval (k (oracle.answer (m := Id) q))).2) := by
      cases q with
      | inl x => rfl
      | inr q' => cases q' <;> rfl
    rw [hstep, hq, pure_bind]
    dsimp only
    rw [ih (oracle.answer (m := Id) q), pure_bind, hev]

private theorem oracle_eval_mem_support_run {α : Type} (oracle : Oracle) (prog : OracleComp PublicSpec α) :
    oracle.eval prog ∈ support (oracle.run (liftM prog : OracleComp World α)) := by
  rw [oracle_run_liftM_public]; exact Set.mem_singleton _

theorem c7_completeness (cc : Check.CheckContracts) : Artifact.submission.scheme.Completeness := by
  intro oracle m p
  apply (OracleComp.prEvent_eq_one_iff _ _).mpr
  intro r hr
  simp only [Scheme.honest, mem_support_bind_iff] at hr
  obtain ⟨⟨⟨root, td⟩, ccalls⟩, hcm, ⟨pf, ocalls⟩, hpf, rest⟩ := hr
  simp only [support_pure, Set.mem_singleton_iff] at rest
  subst rest
  have hcm' : (root, td) ∈ support (fixedOracleRun oracle (Artifact.submission.scheme.commit m)) := by
    change (root, td) ∈ support (Prod.fst <$> oracle.run (Artifact.submission.scheme.commit m))
    rw [support_map]; exact Set.mem_image_of_mem Prod.fst hcm
  have hpf' : pf ∈ support (fixedOracleRun oracle (Artifact.submission.scheme.opening td p)) := by
    change pf ∈ support (Prod.fst <$> oracle.run (Artifact.submission.scheme.opening td p))
    rw [support_map]; exact Set.mem_image_of_mem Prod.fst hpf
  exact Check.c7_check_honest_accepts cc oracle m p (root, td) pf hcm' hpf' _
    (oracle_eval_mem_support_run oracle _)

private theorem c7_commit_calls_eq (oracle : Oracle) (m : Message)
    (out : Commitment × Commit.TD) (ccalls : Nat)
    (hcm : (out, ccalls) ∈ support (oracle.run (Artifact.submission.scheme.commit m))) :
    ccalls = 43593471 := by
  change (out, ccalls) ∈ support (oracle.run (Artifact.submission.readCommit <$> Artifact.submission.run .commit m)) at hcm
  rw [oracle_run_map, Commit.counted oracle m, support_map] at hcm
  obtain ⟨⟨_, kc⟩, hk, heq⟩ := hcm
  rw [mem_support_bind_iff] at hk
  obtain ⟨_, _, hk'⟩ := hk
  rw [support_pure, Set.mem_singleton_iff] at hk'
  exact (congrArg Prod.snd heq).symm.trans (congrArg Prod.snd hk')

private theorem open_budget_ge_97 (k : Nat) : 97 * k ≤ OPEN_BUDGET k := by
  unfold OPEN_BUDGET; omega

private theorem submission_opening_calls_eq (s : Submission) (oracle : Oracle)
    (inp : Input s.sizes .opening) (op : Execution) (c' : Nat)
    (hop : (op, c') ∈ support (oracle.run (s.run .opening inp))) :
    c' = op.oracleCalls :=
  execute_oracle_run_calls oracle (s.image .opening) (s.steps .opening)
    (s.initialState .opening inp) true op c' hop

private theorem submission_opening_calls_map (s : Submission) (oracle : Oracle)
    (td : BitVec (8 * s.sizes.trapdoor)) (p : Positions) (pf : Proof) (ocalls : Nat)
    (hpf : (pf, ocalls) ∈ support (oracle.run (s.scheme.opening td p))) :
    ∃ op : Execution, op ∈ support (s.run .opening (td, p)) ∧
      ocalls = op.oracleCalls := by
  change (pf, ocalls) ∈ support (oracle.run (s.readProof <$> s.run .opening (td, p))) at hpf
  rw [oracle_run_map, support_map] at hpf
  obtain ⟨⟨op, c'⟩, hop, heq⟩ := hpf
  refine ⟨op, writer_support (oracle.world.withAddCost Oracle.callCost) _ (op, c') hop, ?_⟩
  exact (congrArg Prod.snd heq).symm.trans (submission_opening_calls_eq s oracle (td, p) op c' hop)

private theorem c7_opening_calls_le (oracle : Oracle) (td : Commit.TD) (p : Positions)
    (pf : Proof) (ocalls : Nat)
    (hpf : (pf, ocalls) ∈ support (oracle.run (Artifact.submission.scheme.opening td p))) :
    ocalls ≤ OPEN_BUDGET p.card := by
  obtain ⟨op, hmem, hceq⟩ := submission_opening_calls_map Artifact.submission oracle td p pf ocalls hpf
  have hcalls : op.oracleCalls ≤ 97 * p.card :=
    (OpenLaw.c7_opening_resources td p op hmem).2.2.2
  rw [hceq]
  exact le_trans hcalls (open_budget_ge_97 p.card)

theorem c7_honest_budgets (cc : Check.CheckContracts) : Artifact.submission.scheme.HonestBudgets := by
  intro oracle m p
  apply (OracleComp.prEvent_eq_one_iff _ _).mpr
  intro r hr
  simp only [Scheme.honest, mem_support_bind_iff] at hr
  obtain ⟨⟨⟨root, td⟩, ccalls⟩, hcm, ⟨pf, ocalls⟩, hpf, rest⟩ := hr
  simp only [support_pure, Set.mem_singleton_iff] at rest
  subst rest
  have hcc : ccalls = 43593471 := c7_commit_calls_eq oracle m (root, td) ccalls hcm
  have hoc : ocalls ≤ OPEN_BUDGET p.card := c7_opening_calls_le oracle td p pf ocalls hpf
  have hcm' : (root, td) ∈ support (fixedOracleRun oracle (Artifact.submission.scheme.commit m)) := by
    change (root, td) ∈ support (Prod.fst <$> oracle.run (Artifact.submission.scheme.commit m))
    rw [support_map]; exact Set.mem_image_of_mem Prod.fst hcm
  have hpf' : pf ∈ support (fixedOracleRun oracle (Artifact.submission.scheme.opening td p)) := by
    change pf ∈ support (Prod.fst <$> oracle.run (Artifact.submission.scheme.opening td p))
    rw [support_map]; exact Set.mem_image_of_mem Prod.fst hpf
  have hchk := Check.c7_check_budget cc oracle m p (root, td) pf hcm' hpf' _
    (oracle_eval_mem_support_run oracle _)
  exact ⟨by rw [hcc]; exact c7_commit_budget_ok, hoc, hchk⟩

theorem c7_certificate (cc : Check.CheckContracts) :
    Certificate Artifact.submission PROOF_BYTES COMMIT_CYCLES OPENING_CYCLES where
  admission := admission
  machineSuccess := c7_machine_success
  termination := c7_termination cc
  completeness := c7_completeness cc
  honestBudgets := c7_honest_budgets cc
  proofSize := c7_proof_size
  proverCycles := c7_prover_cycles
  binding := Check.c7_binding cc
  hidingProperty := OpenLaw.c7_hiding

end CommitGolfCandidate.W64C7.Laws
