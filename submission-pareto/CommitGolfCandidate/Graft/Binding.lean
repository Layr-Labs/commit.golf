import CommitGolfCandidate.Graft.LeafRows

/-! Graft binding composition: an accepted checker trace whose openings consist of one recorded
two-permutation leaf evaluation (`LeafTrace`) and the unchanged graded path gives `Scheme.Binding`.
Mirrors `C18/Conflict.lean` (from `Opening` on) and `C18/Binding.lean`; the leaf bound is
`graft_replay_budget`, with no premise. What remains for a submission is `GraftAcceptedTrace`,
i.e. the refinement proof of the grafted checker image. -/
namespace GradedTwoPermutation.Sampling.C18
open CommitGolf CommitGolf.Riscv OracleComp GradedParent GradedParent.ShortTree
open GradedTwoPermutation.Checker GradedTwoPermutation.RV64
open GradedParent.C2.T GradedParent.C2.T.Rows
open CommitGolfCandidate.Graft
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

def GraftEvidence (rs : List PublicRow) := GradedTreeWitness rs ∨ GraftLeafEvent rs

theorem graft_event_mono {rs us : List PublicRow} (inc : ∀ x ∈ rs, x ∈ us)
    (h : GraftEvidence rs) : GraftEvidence us := by
  rcases h with h | h
  · exact Or.inl (tree_mono inc h)
  · exact Or.inr (h.mono inc)

/-- An accepted opening: salt (16 B) and pointer (8 B) in the low 192 bits of `salt`, the two
recorded permutation rows of the leaf, and the graded path from the 256-bit leaf digest. -/
structure GraftOpening (i : Index) (e : Entry) (root : Commitment)
    (rs : List PublicRow) where
  salt : BitVec 256
  leafDigest : BitVec 256
  leaf : LeafTrace rs salt e leafDigest
  path : Path (GradedStep rs) (LENGTH + i.val) 0 LOG_LENGTH leafDigest root

theorem graft_conflict (i : Index) (root : Commitment)
    (a b : Entry) (ne : a ≠ b) (rs us : List PublicRow)
    (l : GraftOpening i a root rs) (r : GraftOpening i b root us) : GraftEvidence (rs ++ us) := by
  have inc₀ : ∀ v ∈ rs, v ∈ rs ++ us := fun _ h => List.mem_append_left _ h
  have inc₁ : ∀ v ∈ us, v ∈ rs ++ us := fun _ h => List.mem_append_right _ h
  rcases path_compare (rs ++ us) (GradedStep (rs ++ us)) (graded_local_compare _)
      (l.path.mono_step (fun _ _ _ _ s => gradedStep_mono inc₀ s))
      (r.path.mono_step (fun _ _ _ _ s => gradedStep_mono inc₁ s)) with hit | same
  · exact Or.inl hit
  · exact Or.inr ⟨l.salt, r.salt, a, b, l.leafDigest, l.leaf.mono inc₀,
      same ▸ r.leaf.mono inc₁, ne⟩

def GraftAcceptedTrace (s : Submission) : Prop :=
  ∀ (oracle : Oracle) (x : CheckInput), let obs := checkObservation s oracle x
    obs.1.1.exit = .success → obs.2 ≤ 2^31 ∧
      ∀ i : {i // i ∈ x.positions},
        Nonempty (GraftOpening i.val (x.values i) x.commitment obs.1.2)

theorem graft_extracts (s : Submission) (spec : GraftAcceptedTrace s)
    (o : Oracle) (claim : Scheme.Claim) (br : s.scheme.Breaks o claim) :
    ∀ result ∈ support (fixedOracleRun o (recordRows (checkerReplay_R32 s claim))),
      GraftEvidence result.2 := by
  obtain ⟨⟨i,ma,mb,n⟩,a,b⟩ := br
  obtain ⟨fa,pa⟩ := spec o (leftCheck claim) (checked_acceptance s o (leftCheck claim) a)
  obtain ⟨fb,pb⟩ := spec o (rightCheck claim) (checked_acceptance s o (rightCheck claim) b)
  rw [checker_replay_recorded_R32 s o claim fa fb]
  intro result found
  simp only [support_pure, Set.mem_singleton_iff] at found
  subst result
  exact (pa ⟨i,ma⟩).elim fun l => (pb ⟨i,mb⟩).elim fun r =>
    graft_conflict i claim.root _ _ n _ _ l r

def graftReplay (s : Submission) (spec : GraftAcceptedTrace s) :
    BindingReplayEvidenceR s.scheme GraftEvidence (2^32) :=
  ⟨checkerReplay_R32 s, checker_replay_bounded_R32 s, graft_extracts s spec⟩

/-- **Binding of the graft**, from the checker trace alone (no leaf premise). -/
theorem graft_binding (s : Submission) (trace : GraftAcceptedTrace s) : s.scheme.Binding :=
  scheme_binding_of_replay_with_R s.scheme (graftReplay s trace)
    (fun inc h => graft_event_mono inc h) graft_replay_budget

end GradedTwoPermutation.Sampling.C18
