import CommitGolfCandidate.GradedFusion.FusionOpenSeed
import CommitGolfCandidate.Machine
import CommitGolfCandidate.F64Charges

namespace GradedFusion.Opening
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate CommitGolfCandidate.F64
open CommitGolfCandidate.F64.GradedRebuild (trialOpening)
open TwoPermutationPrototype.RV64.C3P (cpc)
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 20000
attribute [local irreducible] execute readBuffer ArtifactEncoding.decode

/-- Relate a candidate result to the graded execution from a simulated entry.
    The published first word costs one cycle before reaching the common writer. -/
theorem spliceSupport (o : Oracle) (initial restored seed : MachineState) (steps cy q tail : Nat)
    (preRun : DetRun o trialOpening initial steps restored cy q) (pc : restored.pc = cpc 1)
    (first : execute referenceOpening (1+tail) seed true =
      (do let e ← execute referenceOpening tail restored true; pure (e.charge 1 0)))
    (p : Execution × Nat) (hit : p ∈ support (o.run (execute trialOpening (steps+tail) initial true))) :
    ∃ e : Execution, e.charge 1 0 ∈ support (execute referenceOpening (1+tail) seed true) ∧ p.1=e.charge cy q := by
  rw [preRun tail,support_map] at hit
  obtain ⟨t,ht,rfl⟩ := hit
  have reachable : t.1 ∈ support (execute trialOpening tail restored true) :=
    writer_support (o.world.withAddCost Oracle.callCost) _ t ht
  rw [writerContinuation tail restored pc true] at reachable
  refine ⟨t.1,?_,rfl⟩
  rw [first,mem_support_bind_iff]
  exact ⟨t.1,reachable,by simp only [support_pure,Set.mem_singleton_iff]⟩

private theorem fixedMap {α β : Type} (o : Oracle) (f : α → β) (p : OracleComp World α) :
    fixedOracleRun o (f <$> p) = (fun q => f q.1) <$> o.run p := by
  rw [fixed_oracle_run_map,fixedOracleRun,Functor.map_map]

private theorem sameProof (x y : Submission) (a : x.layout.proof=y.layout.proof)
    (b : x.sizes.proof=y.sizes.proof) (e : Execution) : x.readProof e = y.readProof e := by
  simp only [Submission.readProof,Submission.openingSucceeded,a,b] <;> rfl

theorem spliceProof (o : Oracle) (initial restored seed : MachineState) (steps cy q tail : Nat)
    (preRun : DetRun o trialOpening initial steps restored cy q) (pc : restored.pc = cpc 1)
    (first : execute referenceOpening (1+tail) seed true =
      (do let e ← execute referenceOpening tail restored true; pure (e.charge 1 0))) :
    fixedOracleRun o (CommitGolf.Artifact.submission.readProof <$> execute trialOpening (steps+tail) initial true) =
      fixedOracleRun o (GradedReferenceImage.submission.readProof <$> execute referenceOpening (1+tail) seed true) := by
  rw [fixedMap,fixedMap,preRun tail,first,runCharge,Functor.map_map,Functor.map_map,writerContinuation tail restored pc true]
  apply congrArg (· <$> o.run (execute referenceOpening tail restored true))
  funext ⟨e,z⟩
  exact sameProof CommitGolf.Artifact.submission GradedReferenceImage.submission rfl rfl e

end GradedFusion.Opening
