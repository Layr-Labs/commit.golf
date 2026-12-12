import CommitGolfCandidate.GradedReference.C8Spec
import CommitGolfCandidate.F64BReadSet
import CommitGolfCandidate.F64BReference

namespace GradedFusion.Honest
open CommitGolf CommitGolfCandidate.F64 GradedParent.C8
open GradedTwoPermutation.Sampling
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

/-- The hardened heights occur strictly above these subtrees. In particular,
    the 262,144 level-six roots computed by the fused loop use the same hashes. -/
theorem lowGradedHeap (f : Compression) (leaves : Index → BitVec 256) (n : Nat) (lo : 65536 ≤ n) :
    gradedHeap f leaves n = TwoPermutationPrototype.Hybrid.heap f leaves n := by
  by_cases branch : 0 < n ∧ n < LENGTH
  · rw [gradedHeap,dite_eq_left branch,ite_eq_right (by omega : ¬(256 ≤ n ∧ n < 65536)),
      TwoPermutationPrototype.Hybrid.heap_parent f leaves n branch,lowGradedHeap f leaves (2*n) (by omega),
      lowGradedHeap f leaves (2*n+1) (by omega)]
    rfl
  · rw [gradedHeap,dite_eq_right branch,TwoPermutationPrototype.Hybrid.heap,dite_eq_right branch]
termination_by 2*LENGTH-n
decreasing_by all_goals omega

private theorem positionReads (a b : Nat → BitVec 256) (reply : Index → Block) (inv : Block → Block)
    (ps : Positions) (agree : ∀ n, BReader.readable ps n → a n = b n)
    (i : Index) (mem : i ∈ ps) : tdPositionFields a reply inv i = tdPositionFields b reply inv i := by
  unfold tdPositionFields
  congr 1
  apply List.map_congr_left
  intro level h
  by_cases z : level=0
  · simp [z]
  · have hi : level < 16 := List.mem_range.mp h
    have known : BReader.readable ps (((LENGTH+i.val) / 2^level) ^^^ 1) :=
      BReader.sibling_readable ps i mem level (by omega) hi
    rw [ite_eq_right z,ite_eq_right z]
    exact congrArg (fun v => (levelWidth level,v)) (agree _ known)

/-- The graded encoder observes only upper nodes and low siblings of opened
    groups; unselected low slots are immaterial even when they contain scratch. -/
theorem proofReads (a b : Nat → BitVec 256) (reply : Index → Block) (inv : Block → Block)
    (ps : Positions) (agree : ∀ n, BReader.readable ps n → a n = b n) :
    tdProof a reply inv ps = tdProof b reply inv ps := by
  unfold tdProof
  split_ifs with h
  · rfl
  · congr 2
    · congr 1
      funext i
      exact positionReads a b reply inv ps agree i.val i.property
    · refine List.map_congr_left fun n hn => ?_
      obtain ⟨pos,hi⟩ := frontier_range (sortedGroups ps) 8 1 le_rfl (by decide) n hn
      rw [agree n (Or.inl ⟨pos,by omega⟩)]

end GradedFusion.Honest
