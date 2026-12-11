import CommitGolfCandidate.GradedFusion.FusionCommitRun
import CommitGolfCandidate.GradedFusion.FusionLoaded
import CommitGolfCandidate.GradedReference.C9HCommit

namespace GradedFusion.Honest
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate.F64 GradedFusion.Opening GradedParent GradedParent.C9
open GradedTwoPermutation GradedTwoPermutation.Sampling GradedTwoPermutation.RV64
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
attribute [local irreducible] execute readBuffer ArtifactEncoding.decode List.range List.mapM

theorem publicUpper (oracle : Oracle) (s : MachineState) : RP oracle (upperTrace s) := by
  unfold upperTrace
  exact rp_bind (rp_traceC ..) (fun c => rp_bind (rp_bind (rp_laneC oracle c _) (fun z => rp_hC oracle z))
    (fun _ => rp_bind (rp_hPhase ..) (fun _ => rp_bind (rp_traceC ..)
      (fun f => rp_bind (rp_laneC oracle f _) (fun z => rp_endC oracle z)))))

noncomputable def endState (o : Oracle) (m : Message) (w : List (List PairWord)) :=
  rootPrefix (checkEvaluation o (upperTrace (upperState o m w))).1 10

private theorem measuredResult (s : MachineState) : totalResult s =
    (⟨.success,rootPrefix s 10,1263938827,84186367⟩ : Execution) := rfl

private theorem publicResult (o : Oracle) (p : OracleComp World MachineState) (count : Nat)
    (run : RunPublic o p count) :
    Prod.fst <$> ((fun v : MachineState × Nat => (totalResult v.1,83623936+v.2)) <$> o.run p) =
      (pure (totalResult (checkEvaluation o p).1) : ProbComp Execution) := by
  rw [run,map_pure,map_pure]

theorem fixedCommit (o : Oracle) (msg : Message) :
    GradedParent.fixedOracleRun o (CommitGolf.Artifact.submission.run .commit msg) =
      (pairDraws >>= fun w => pure (⟨.success,endState o msg w,1263938827,84186367⟩ : Execution)) := by
  unfold GradedParent.fixedOracleRun
  rw [commitRun,map_bind]
  apply bind_congr; intro w
  obtain ⟨count,run⟩ := publicUpper o (upperState o msg w)
  unfold endState
  exact (publicResult o _ count run).trans
    (congrArg (fun e : Execution => (pure e : ProbComp Execution)) (measuredResult _))

theorem distribution (o : Oracle) (msg : Message) :
    GradedParent.fixedOracleRun o (CommitGolf.Artifact.submission.scheme.commit msg) =
      (pairDraws >>= fun w => pure ((readBuffer (endState o msg w) rootBase 32,storedTD (endState o msg w)) :
        Commitment × CommitGolf.Artifact.submission.scheme.Trapdoor)) := by
  change GradedParent.fixedOracleRun o (CommitGolf.Artifact.submission.readCommit <$> CommitGolf.Artifact.submission.run .commit msg) = _
  rw [fixed_oracle_run_map,fixedCommit,map_bind]
  apply bind_congr; intro w; rw [map_pure]; rfl

end GradedFusion.Honest
