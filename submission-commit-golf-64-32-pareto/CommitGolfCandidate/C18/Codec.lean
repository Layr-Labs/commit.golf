import CommitGolfCandidate.C18.Machines
import CommitGolfCandidate.C18.Resources
import CommitGolfCandidate.Wave1B.BinarySpec

/-! Exact length of Wave 1B's fixed-width proof encoder (`4096 + 560 * k` bytes for `k ≠ 1`, `75776` at `BATCH = 128`).
Transfers the length bound to `Scheme.ProofSize` via transcript refinement alone. -/
namespace GradedTwoPermutation.Sampling.C18
open CommitGolf OracleComp GradedParent GradedTwoPermutation.Sampling.Wave1B
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option autoImplicit false

theorem builder_size (c : Compression) (p : Positions) (s : OpenedSalts p)
    (v : DigestTape) (h : p.card = BATCH) : (binBuilder c p s v).2.length ≤ 75776 := by
  change (binProof (binHeap c v) p s).length ≤ 75776
  rw [binProof_length, h]
  decide

section
local instance {α : Type} : MeasurableSpace α := ⊤
theorem length_event (s : Scheme) (o : Oracle) (m : Message) (p : Positions) :
    (fun r : Scheme.HonestResult => r.proofBytes ≤ 75776) <$> s.honest o m p =
      (fun v : Commitment × Proof => v.2.length ≤ 75776) <$>
        fixedOracleRun o (executableTranscript s m p) := by
  simp only [Scheme.honest, executableTranscript, fixed_oracle_run_bind,
    fixed_oracle_run_pure, map_bind, map_pure]
  simp only [fixedOracleRun, bind_map_left]

set_option linter.constructorNameAsVariable false in
theorem proof_size_from_view (s : Scheme) (h : TranscriptRefinesView s (honestView binBuilder)) :
    s.ProofSize 75776 := by
  intro o m p k
  rw [length_event, (h o m p).prEvent_eq]
  apply (OracleComp.prEvent_eq_one_iff _ _).mpr
  intro v hv
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hv
  obtain ⟨salts, _, rfl⟩ := hv
  rw [view_eq]
  exact builder_size _ _ _ _ k
end

end GradedTwoPermutation.Sampling.C18
