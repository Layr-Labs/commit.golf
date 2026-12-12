import CommitGolfCandidate.F64BCommitRun
import CommitGolfCandidate.F64BUpper
import CommitGolfCandidate.F64Draws
import CommitGolfCandidate.C3PTranscript

namespace CommitGolfCandidate.F64.BCommit
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.Sampling
open TwoPermutationPrototype.RV64.C3P (flatten_get)
open TwoPermutationPrototype.PackedOpening (mapM_support flat_map_const_length)
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option autoImplicit false
attribute [local irreducible] execute readBuffer

attribute [local irreducible] BUpper.upperDet BUpper.upperEndState List.range List.mapM

variable (bottom : BottomLaw .B referenceB machineB)

noncomputable def fromBottom : CommitLaw referenceB machineB 1261265435 83886079 where
  finish := finishB bottom
  dist := fun o msg => by
    change CommitGolfCandidate.fixedOracleRun o (commitOutput machineB <$> machineB.run .commit msg) =ᵈ _
    rw [CommitGolfCandidate.fixed_oracle_run_map]
    unfold CommitGolfCandidate.fixedOracleRun
    rw [commitRunB bottom o msg, map_bind, map_bind]
    simp only [map_pure]
    have flat := map_tiles_flatten (m := ProbComp) (List.range 2048) (List.range 4096)
      ($ᵗ PairWord : ProbComp PairWord)
    have hflat : (pairDraws >>= fun w =>
        (pure (commitOutput machineB (finishB bottom o msg (pairedSaltTape w.flatten))) : ProbComp _)) =
      (((List.range 2048).flatMap fun _ => List.range 4096).mapM (fun _ => ($ᵗ PairWord : ProbComp PairWord)) >>=
        fun words => pure (commitOutput machineB (finishB bottom o msg (pairedSaltTape words)))) := by
      unfold pairDraws
      rw [← flat, bind_assoc]
      simp only [pure_bind]
    rw [hflat]
    exact paired_salt_draws_uniform _ (by rw [flat_map_const_length]; simp; rfl)
      (fun salts => pure (commitOutput machineB (finishB bottom o msg salts)))
  resources := fun o msg p hp => by
    rw [commitRunB bottom o msg] at hp
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
    obtain ⟨w, _, rfl⟩ := hp
    exact ⟨rfl, rfl, rfl⟩
  root := fun o msg salts => by
    have bp := bottom.post o msg (unpairDraws salts) (good_unpairDraws salts)
    rw [pairedSaltTape_unpairDraws] at bp
    exact (BUpper.upperEnd_facts o msg salts _ bp).1
  stored := fun o msg salts => by
    have bp := bottom.post o msg (unpairDraws salts) (good_unpairDraws salts)
    rw [pairedSaltTape_unpairDraws] at bp
    exact (BUpper.upperEnd_facts o msg salts _ bp).2

end CommitGolfCandidate.F64.BCommit
