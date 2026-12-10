import CommitGolfCandidate.W64CommitDelivery
import CommitGolfCandidate.W64CommitPhysical

namespace CommitGolfCandidate.W64.Commit
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open Grouped (Key chainSalts wordPC)
open Seg
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 5000
set_option pp.maxSteps 150
set_option maxHeartbeats 200000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode QuartetCommit.physicalHeap
attribute [local irreducible] Outer.outer Outer.fixedOuter Upper.levels Upper.finalState Grouped.readyState rootPrefix

local instance {α : Type} : MeasurableSpace α := ⊤

theorem law : CommitLaw stash := by
  refine ⟨fun o m k => (physical o m k).2,?_,resources⟩
  intro o m
  change fixedOracleRun o (actual.readCommit <$> actual.run .commit m)=ᵈ _
  rw [fixed_oracle_run_map];unfold fixedOracleRun;rw [counted]
  simp only [map_bind,map_pure]
  apply EvalDistEq.bind_right;intro k
  have result : actual.readCommit (output (terminal o m k))=(root o m k,stash o m k) :=
    Prod.ext (physical o m k).1 rfl
  change Pure.pure (actual.readCommit (output (terminal o m k))) =ᵈ _
  rw [result];rfl

end CommitGolfCandidate.W64.Commit
