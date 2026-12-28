import CommitGolf.Artifact
import CommitGolfCandidate.BankLayout

namespace TwoPermutationPrototype.Banks
open CommitGolf CommitGolf.ArtifactEncoding
set_option maxHeartbeats 0
set_option maxRecDepth 90000

def Good {n : Nat} (p : Packed n) (start : Nat) : Prop :=
  ∀ j : Fin n, p.get 8 j = octet (start + j.val)

theorem glue {m n i : Nat} {left : Packed m} {right : Packed n}
    (a : Good left i) (b : Good right (i + m)) : Good (.join left right) i := by
  intro j
  by_cases h : j.val < m
  · rw [get_join_left _ _ _ _ h]
    exact a ⟨j.val, h⟩
  · rw [get_join_right _ _ _ _ h, b]
    congr 1
    simp only [Fin.val_mk]; omega

end TwoPermutationPrototype.Banks
