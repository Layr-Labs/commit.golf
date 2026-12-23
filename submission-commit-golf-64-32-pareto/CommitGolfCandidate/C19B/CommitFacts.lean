import CommitGolfCandidate.C19B.Commit
import CommitGolfCandidate.C18.Machines

namespace C19B.Prover
open CommitGolf CommitGolf.Riscv GradedParent.C18Machine OracleComp
set_option autoImplicit false

theorem universal_commit {s : Submission} {im : Image}
    (imEq : s.image .commit = im) (fuel : 1201329237 ≤ s.steps .commit)
    (run : ∀ m : Message, ∀ f, 1201329237 ≤ f → ∀ r ∈ support
      (execute im f (s.initialState .commit m) true),
      r.exit = .success ∧ r.cycles = 1201329237 ∧ r.oracleCalls = 67108863) :
    CommitFacts s 1201329237 := by
  intro m result hr
  have e : s.run .commit m = execute im (s.steps .commit) (s.initialState .commit m) true := by
    rw [← imEq]; rfl
  rw [e] at hr
  obtain ⟨exit, cycles, calls⟩ := run m _ fuel result hr
  exact ⟨exit, cycles.le, calls.le.trans (by decide)⟩

theorem commit : CommitFacts Artifact.submission 1201329237 :=
  universal_commit (im := img) rfl (by decide) commit_exact

end C19B.Prover
