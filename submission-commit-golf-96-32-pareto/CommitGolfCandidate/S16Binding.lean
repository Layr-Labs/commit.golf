import CommitGolfCandidate.S16Path
import CommitGolfCandidate.Stage3cReplayBound
import CommitGolf.Artifact
namespace CommitGolfCandidate.S16
open CommitGolf OracleComp Chained Chained.Replay

def leftClaim (c : Scheme.Claim) : CheckInput := ⟨c.root,c.positions₀,c.values₀,c.proof₀⟩
def rightClaim (c : Scheme.Claim) : CheckInput := ⟨c.root,c.positions₁,c.values₁,c.proof₁⟩

structure PathEvidence (H : Compression) (x : CheckInput) (i : Index) (p : i∈x.positions)
    (rows : List PublicRow) where
  path : S16.Witness
  value : path.value=x.values ⟨i,p⟩
  root : digestAt H i path top=x.commitment
  stored : ∀ a∈pathInputs H i path top, PublicRow.compression a (H a)∈rows

structure CheckReplay (machine : Scheme) where
  run : CheckInput → OracleComp World Unit
  cost : ∀ x, PublicQueryBound (run x) (2^31)
  sound : ∀ o x, (o.eval (machine.check x.commitment x.positions x.values x.proof)).1=true →
    ∀ r∈support (fixedOracleRun o (recordRows (run x))), ∀ i (p : i∈x.positions),
      Nonempty (PathEvidence o.compression x i p r.2)

/-- The two checks get a combined reserve of 2^32 public queries. Different
entries at the same index and root give a collision in two full 256-bit outputs. -/
theorem binding {machine : Scheme} (spec : CheckReplay machine) : machine.Binding := by
  apply binding_of_replay
  let pair (c : Scheme.Claim) := spec.run (leftClaim c) >>= fun _ => spec.run (rightClaim c)
  refine ⟨pair,?_,?_⟩
  · intro c
    exact (public_query_bound_bind (spec.cost (leftClaim c)) (fun _=>spec.cost (rightClaim c))).mono
      (by decide : 2^31+2^31≤2^32)
  · intro o c breaks result reach
    obtain ⟨⟨i,li,ri,diff⟩,leftOK,rightOK⟩:=breaks
    change result∈support (fixedOracleRun o (recordRows (spec.run (leftClaim c) >>= fun _=>spec.run (rightClaim c)))) at reach
    rw [record_rows_bind,fixed_oracle_run_bind,mem_support_bind_iff] at reach
    obtain ⟨a,ha,rest⟩:=reach
    rw [fixed_oracle_run_bind,mem_support_bind_iff] at rest
    obtain ⟨b,hb,ret⟩:=rest
    rw [fixed_oracle_run_pure,support_pure,Set.mem_singleton_iff] at ret
    subst result
    obtain ⟨l⟩:=spec.sound o (leftClaim c) leftOK a ha i li
    obtain ⟨r⟩:=spec.sound o (rightClaim c) rightOK b hb i ri
    have different : l.path.value≠r.path.value := by rw [l.value,r.value];exact diff
    obtain ⟨u,hu,v,hv,ne,eq⟩:=extract_collision o.compression i l.path r.path different top (l.root.trans r.root.symm)
    intro trace records
    right
    intro good
    obtain ⟨u',ui,uo⟩:=records _ (List.mem_append_left b.2 (l.stored _ hu))
    obtain ⟨v',vi,vo⟩:=records _ (List.mem_append_right a.2 (r.stored _ hv))
    exact ne (ui.symm.trans ((congrArg trace.input (good.outputs (uo.trans (eq.trans vo.symm)))).trans vi))
end CommitGolfCandidate.S16
