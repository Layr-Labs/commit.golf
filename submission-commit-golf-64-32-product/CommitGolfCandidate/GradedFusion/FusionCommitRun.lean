import CommitGolfCandidate.GradedFusion.FusionGradedUpper
import CommitGolfCandidate.CountingCoins

namespace GradedFusion
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate CommitGolfCandidate.F64
open TwoPermutationPrototype.Sampling
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
attribute [local irreducible] execute ArtifactEncoding.decode List.range List.mapM

private def upperResult (t : MachineState) : Execution :=
  ⟨.success,GradedTwoPermutation.RV64.rootPrefix t 10,6077675,562431⟩

def totalResult (final : MachineState) : Execution :=
  ⟨.success,GradedTwoPermutation.RV64.rootPrefix final 10,1263938827,84186367⟩

private theorem upMap (o : Oracle) (s : MachineState) (regs : GradedParent.C9.ReadyX s 262143 65536)
    (out : s.getReg .x8=4294971392) (fuel : Nat) :
    o.run (execute trialCommit (2140658+fuel) s true) =
      (fun p : MachineState × Nat => (upperResult p.1,p.2)) <$> o.run (upperTrace s) := by
  have mapped : (do let final ← upperTrace s; pure (upperResult final)) = upperResult <$> upperTrace s := by
    rw [map_eq_bind_pure_comp]; rfl
  have physical : execute trialCommit (2140658+fuel) s true = upperResult <$> upperTrace s :=
    (upperFinish s regs out fuel).trans mapped
  exact (congrArg o.run physical).trans (oracle_run_map o upperResult (upperTrace s))

private theorem sumCharge (t : MachineState) (a b c u v q : Nat) (cy : a+b=c) (calls : u+v=q) :
    (⟨.success,t,b,v⟩ : Execution).charge a u = ⟨.success,t,c,q⟩ := by
  change (⟨.success,t,a+b,u+v⟩ : Execution) = _
  rw [cy,calls]

private theorem upperCharge (p : MachineState × Nat) :
    ((upperResult p.1).charge 1257861152 83623936,83623936+p.2) = (totalResult p.1,83623936+p.2) :=
  congrArg (fun e : Execution => (e,83623936+p.2))
    (sumCharge (GradedTwoPermutation.RV64.rootPrefix p.1 10) 1257861152 6077675 1263938827
      83623936 562431 84186367 (by decide +kernel) (by decide +kernel))

private theorem afterCut (o : Oracle) (s : MachineState) (regs : GradedParent.C9.ReadyX s 262143 65536)
    (out : s.getReg .x8=4294971392) (fuel : Nat) :
    (fun p : Execution × Nat => (p.1.charge 1257861152 83623936,83623936+p.2)) <$>
        o.run (execute trialCommit (2140658+fuel) s true) =
      (fun p : MachineState × Nat => (totalResult p.1,83623936+p.2)) <$> o.run (upperTrace s) := by
  rw [upMap o s regs out fuel,Functor.map_map]
  exact congrArg (· <$> o.run (upperTrace s)) (funext upperCharge)

attribute [local irreducible] upperState upperTrace totalResult

private theorem allFuel (o : Oracle) (msg : Message) (fuel : Nat) :
    o.run (execute trialCommit (271981074+fuel) (CommitGolf.Artifact.submission.initialState .commit msg) true) =
      (pairDraws >>= fun w => (fun p : MachineState × Nat => (totalResult p.1,83623936+p.2)) <$>
        o.run (upperTrace (upperState o msg w))) := by
  rw [show 271981074+fuel = 269840416+(2140658+fuel) by omega,upperEntryRun]
  apply bind_congr_of_forall_mem_support; intro w hw
  obtain ⟨regs,out⟩ := gradedReady o msg w (pairDraws_good w hw)
  exact afterCut o _ regs out fuel

private theorem asRun (s : Submission) (msg : Message) : s.run .commit msg =
    execute (s.image .commit) (s.steps .commit) (s.initialState .commit msg) true := rfl

private theorem remainingFuel : CommitGolf.Artifact.submission.steps .commit = 271981074+801826286 := by
  change (1073807360:Nat)=_; norm_num

theorem commitRun (o : Oracle) (msg : Message) :
    o.run (CommitGolf.Artifact.submission.run .commit msg) =
      (pairDraws >>= fun w => (fun p : MachineState × Nat => (totalResult p.1,83623936+p.2)) <$>
        o.run (upperTrace (upperState o msg w))) := by
  exact (congrArg o.run (asRun CommitGolf.Artifact.submission msg)).trans
    ((congrArg (fun fuel => o.run (execute trialCommit fuel (CommitGolf.Artifact.submission.initialState .commit msg) true))
        remainingFuel).trans (allFuel o msg 801826286))

private theorem countCommit (s : Submission) (o : Oracle) (msg : Message) (p : Execution × Nat)
    (hit : p ∈ support (o.run (s.run .commit msg))) : p.1.oracleCalls = p.2 := by
  rw [asRun] at hit
  exact execute_counted_with_coins o _ _ _ _ p hit

private theorem fields (t : MachineState) : (totalResult t).exit=.success ∧
    (totalResult t).cycles=1263938827 ∧ (totalResult t).oracleCalls=84186367 := by
  unfold totalResult; exact ⟨rfl,rfl,rfl⟩

/-- Every message, all private randomness and every fixed public oracle reach a
    successful HALT at exactly the claimed commitment price. -/
theorem commitResources (o : Oracle) (msg : Message) (p : Execution × Nat)
    (hit : p ∈ support (o.run (CommitGolf.Artifact.submission.run .commit msg))) :
    p.1.exit=.success ∧ p.1.cycles=1263938827 ∧ p.1.oracleCalls=84186367 ∧ p.2=84186367 := by
  have counted := countCommit CommitGolf.Artifact.submission o msg p hit
  rw [commitRun] at hit
  simp only [mem_support_bind_iff,support_map,Set.mem_image] at hit
  obtain ⟨_,_,⟨t,z⟩,_,eq⟩ := hit
  have fst := congrArg Prod.fst eq
  change totalResult t = p.1 at fst
  rw [←counted,←fst]
  obtain ⟨a,b,c⟩ := fields t
  exact ⟨a,b,c,c⟩

end GradedFusion
