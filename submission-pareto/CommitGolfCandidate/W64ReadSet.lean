import CommitGolfCandidate.W64Replay

namespace CommitGolfCandidate.W64.Replay
open CommitGolf CommitGolfCandidate TwoPermutationPrototype TwoPermutationPrototype.GroupedOpening
open TwoPermutationPrototype.Sampling

set_option autoImplicit false
set_option Elab.async false

private theorem pack_ext (s t : Nat → BitVec 256) (eqv : ∀ k < 8, s k=t k) : foldPack8 s=foldPack8 t := by
  unfold foldPack8
  rw [eqv 7 (by decide)]
  congr 1
  apply List.flatMap_congr
  intro k h
  rw [eqv k (by have := List.mem_range.mp h;omega)]

theorem record_ext (i : Index) (s t sh th : Nat → BitVec 256) (q : BitVec 256) (salt : BitVec 128)
    (mates : ∀ j ∈ ([1,2,3] : List Nat), s (i.val ^^^ j)=t (i.val ^^^ j))
    (retained : ∀ n, 0<n → n<131072 → sh n=th n)
    (rebuilt : ∀ n, Covered (groupOf i) n → sh n=th n) :
    physicalRecord s sh q i salt=physicalRecord t th q i salt := by
  have middle : ∀ l ∈ List.range 6,
      (if l=0 then q else sh (upperNode i l ^^^ 1)) = (if l=0 then q else th (upperNode i l ^^^ 1)) := by
    intro l member
    by_cases z : l=0
    · simp [z]
    simp only [z,ite_false]
    exact rebuilt _ (lower_sibling i l (by omega) (by have := List.mem_range.mp member;omega))
  have tail : ∀ k<8, sh (upperNode i (6+k) ^^^ 1)=th (upperNode i (6+k) ^^^ 1) := by
    intro k h
    have bounds := upper_sibling i (6+k) (by omega) (by omega)
    exact retained _ bounds.1 bounds.2
  unfold physicalRecord
  rw [pack_ext _ _ tail]
  have mateBytes := List.flatMap_congr
    (fun j (h : j ∈ ([1,2,3] : List Nat)) => congrArg digestBytes (mates j h))
  have sibBytes := List.flatMap_congr
    (fun l (h : l ∈ List.range 6) => congrArg (proofDigestBytes (2 ≤ l)) (middle l h))
  rw [mateBytes,sibBytes]

end CommitGolfCandidate.W64.Replay
