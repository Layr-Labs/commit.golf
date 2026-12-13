import CommitGolfCandidate.GradedFusion.FusionSetup
import CommitGolfCandidate.GradedFusion.FusionInduction

namespace GradedFusion
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate CommitGolfCandidate.F64
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.RV64.C3P
open TwoPermutationPrototype.Sampling
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
attribute [local irreducible] execute ArtifactEncoding.decode List.range List.mapM

/-- Execution of the frozen image from the benchmark's ABI to the completed
    level-six roots. The continuation can inspect every register and memory byte. -/
theorem bottomRun (o : Oracle) (msg : Message) (fuel : Nat) :
    o.run (execute trialCommit (269783087+fuel) (CommitGolf.Artifact.submission.initialState .commit msg) true) =
      (pairDraws >>= fun w =>
        (fun p : Execution × Nat => (p.1.charge 1257803823 83623936, 83623936+p.2)) <$>
          o.run (execute trialCommit fuel (BBottom.bottomState o msg w) true)) := by
  rw [show 269783087+fuel = 20+(Loop.remSteps 2048+fuel) by simp [Loop.remSteps, ← Nat.add_assoc],
    trialSetup o msg _,
    ← show atBlock 0 (BBottom.setupState msg) = BBottom.setupState msg by simp [atBlock],
    Loop.macro_loop_run o (macroRun o) (fun m hm s inv ws hn => (BBottom.macroStep_regs o m hm s inv ws hn).1)
      2048 0 rfl (by decide) (BBottom.setupState msg) (BBottom.setup_regs msg) (by change (BBottom.setupState msg).getReg .x19=0; rfl) (by intro h; omega) fuel, map_bind]
  unfold pairDraws
  apply bind_congr; intro w
  rw [Functor.map_map]
  change _ <$> o.run (execute trialCommit fuel (BBottom.bottomState o msg w) true) = _
  apply congrArg (· <$> o.run (execute trialCommit fuel (BBottom.bottomState o msg w) true))
  funext ⟨⟨ex,st,cy,q⟩,z⟩
  simp [Execution.charge,Loop.remCycles,← Nat.add_assoc]

/-- This is the memory of the very state in `bottomRun`: all 262,144 level-six
    roots, every one of the 16,777,216 permutation replies, and the zero ranges. -/
theorem bottomContents (o : Oracle) (msg : Message) (w : List (List PairWord)) (good : GoodDraws w) :
    BottomPost .B referenceB o msg (pairedSaltTape w.flatten) (BBottom.bottomState o msg w) :=
  BBottom.bottomLawB.post o msg w good

end GradedFusion
