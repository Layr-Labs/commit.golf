import CommitGolfCandidate.F64BIdentity
import CommitGolfCandidate.F64BUpper
import CommitGolfCandidate.F64Draws
import CommitGolfCandidate.C3PTranscript

namespace CommitGolfCandidate.F64.BCommit
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.Sampling
open TwoPermutationPrototype.RV64.C3P (flatten_get)
open TwoPermutationPrototype.PackedOpening (mapM_support flat_map_const_length)
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 160000
set_option autoImplicit false
attribute [local irreducible] execute readBuffer

attribute [local irreducible] BUpper.upperDet BUpper.upperEndState List.range List.mapM pairDraws

variable (bottom : BottomLaw .B referenceB machineB)

noncomputable def finishW (o : Oracle) (msg : Message) (w : List (List PairWord)) : Execution :=
  ⟨.success, BUpper.upperEndState o (bottom.state o msg w), 1261265435, 83886079⟩

noncomputable def finishB (o : Oracle) (msg : Message) (salts : CompleteSaltTape) : Execution :=
  finishW bottom o msg (unpairDraws salts)

private theorem commitExecution (s : Submission) (m : Message) :
    s.run .commit m = execute (s.image .commit) (s.steps .commit) (s.initialState .commit m) true := rfl

private theorem machineFuel : machineB.steps .commit = Rung.B.cutSteps + (1573391 + 802397662) := rfl

private theorem machineImage : machineB.image .commit = BUpper.commitImg := rfl

private theorem upperResult (o : Oracle) (m : Message) (words : List (List PairWord)) (shape : GoodDraws words) :
    o.run (execute (machineB.image .commit) (1573391 + 802397662) (bottom.state o m words) true) =
      pure (⟨.success, BUpper.upperEndState o (bottom.state o m words), 3408392, 262143⟩, 262143) := by
  rw [machineImage]
  exact BUpper.runUpperPhase o m (pairedSaltTape words.flatten) _ (bottom.post o m words shape) 802397662

private theorem finishOnWords (o : Oracle) (m : Message) (words : List (List PairWord)) (shape : GoodDraws words) :
    finishB bottom o m (pairedSaltTape words.flatten) =
      ⟨.success, BUpper.upperEndState o (bottom.state o m words), 1261265435, 83886079⟩ := by
  unfold finishB
  rw [unpairDraws_pairedSaltTape words shape] <;> rfl

private theorem chargedResult (x : ProbComp (Execution × Nat)) (t : MachineState) (out : Execution)
    (a b u v total count : Nat)
    (prices : a+b=total) (calls : u+v=count) (independent : v+u=count)
    (run : x = pure (⟨.success, t, b, v⟩, v))
    (value : out = ⟨.success, t, total, count⟩) :
    (do let (e,n) ← x; pure (e.charge a u, n+u)) = pure (out, count) := by
  rw [run, pure_bind, value]
  simp only [Execution.charge, prices, calls, independent]

private theorem priceEq : Rung.B.cutCycles + 3408392 = 1261265435 := by
  norm_num [Rung.cutCycles, Rung.setup]

private theorem countEq : cutCalls + 262143 = 83886079 := by norm_num [cutCalls]

private theorem afterCut (o : Oracle) (m : Message) (words : List (List PairWord)) (shape : GoodDraws words) :
    (do let (e,n) ← o.run (execute (machineB.image .commit) (1573391 + 802397662)
                        (bottom.state o m words) true)
        pure (e.charge Rung.B.cutCycles cutCalls, n+cutCalls)) =
      pure (finishB bottom o m (pairedSaltTape words.flatten), 83886079) :=
  chargedResult _ (BUpper.upperEndState o (bottom.state o m words))
    (finishB bottom o m (pairedSaltTape words.flatten)) Rung.B.cutCycles 3408392 cutCalls 262143 1261265435 83886079
    priceEq countEq ((Nat.add_comm ..).trans countEq) (upperResult bottom o m words shape)
    (finishOnWords bottom o m words shape)

theorem commitRunB (o : Oracle) (msg : Message) :
    o.run (machineB.run .commit msg) =
      (pairDraws >>= fun w => pure (finishB bottom o msg (pairedSaltTape w.flatten), 83886079)) := by
  rw [commitExecution, machineFuel, bottom.run o msg (1573391 + 802397662)]
  apply bind_congr_of_forall_mem_support
  intro words reached
  exact afterCut bottom o msg words (pairDraws_good words reached)

end CommitGolfCandidate.F64.BCommit
