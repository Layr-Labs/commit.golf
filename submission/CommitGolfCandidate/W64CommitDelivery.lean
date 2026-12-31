import CommitGolfCandidate.W64CommitTrace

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
attribute [local irreducible] Outer.outer Outer.fixedOuter Block.louter Block.fixedLOuter Upper.levels Upper.finalState Grouped.readyState rootPrefix

attribute [local irreducible] body output terminal
def commitTrace (m : Message) : OracleComp World Execution := do
  let k ← liftM ($ᵗ Key : ProbComp Key)
  let s ← body m k
  return output s

private theorem charge_body (segment : OracleComp World Execution) (tr : Trace)
    (rest : MachineState → OracleComp World Execution)
    (price : segment=(do let t ← tr; let z ← rest t; return z.charge (198601389+7*43470847) 43470847))
    (ends : ∀ t∈support tr, rest t=Pure.pure ⟨.success,rootPrefix t 10,11,0⟩) :
    (do let z ← segment; return z.charge 41 0)=(do let s ← tr; return output s) := by
  rw [price]
  simp only [bind_assoc,pure_bind]
  apply bind_congr_of_forall_mem_support
  intro t hit
  simp only [ends t hit,pure_bind,output,Execution.charge]

private theorem finish_body (m : Message) (k : Key) (extra : Nat) :
    (do let z ← execute Group.img (198601389+(11+extra)) (start m k) true
        return z.charge 41 0) = (do let s ← body m k; return output s) := by
  apply charge_body _ (body m k) (fun s => execute Group.img (11+extra) s true) (body_run m k (11+extra))
  intro s hit
  have ⟨r,pc⟩:=body_post m k s hit
  exact execute_root_copy s pc r.heap r.out extra

private theorem from_loaded (m : Message) (extra : Nat) :
    execute Group.img (38+(198601389+(11+extra))) (loaded m) true=commitTrace m := by
  rw [Setup.setup_run (loaded m) (abi m)]
  unfold commitTrace
  exact bind_congr (fun k => finish_body m k extra)

private theorem commit_run_eq (p : Submission) (m : Message) :
    p.run .commit m=execute (p.image .commit) (p.steps .commit) (p.initialState .commit m) true := rfl

theorem delivered (m : Message) : Artifact.submission.run .commit m=commitTrace m := by
  let extra : Nat := 1073807360-(38+198601389+11)
  have load := congrArg (fun s => execute Group.img (Artifact.submission.steps .commit) s true) (initial_eq m)
  have fuel : Artifact.submission.steps .commit=38+(198601389+(11+extra)) := by decide
  have next := congrArg (fun n => execute Group.img n (loaded m) true) fuel
  exact (commit_run_eq Artifact.submission m).trans (load.trans (next.trans (from_loaded m extra)))

theorem resources (m : Message) (z : Execution) (hit : z∈support (Artifact.submission.run .commit m)) :
    z.exit=.success ∧ z.cycles=502897370 ∧ z.oracleCalls=43470847 := by
  rw [delivered] at hit
  simp only [commitTrace,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hit
  obtain ⟨k,_,s,_,rfl⟩:=hit
  unfold output;exact ⟨rfl,rfl,rfl⟩

theorem counted (o : Oracle) (m : Message) : o.run (Artifact.submission.run .commit m)=
    (do let k ← $ᵗ Key;return (output (terminal o m k),43470847)) := by
  rw [delivered,commitTrace,oracle_run_coins_bind]
  apply bind_congr;intro k
  rw [oracle_run_bind,counted_body,pure_bind]
  simp only [oracle_run_pure,pure_bind,Nat.add_zero]

end CommitGolfCandidate.W64.Commit
