import CommitGolfCandidate.F64BReference
import CommitGolfCandidate.F64Boundary
import CommitGolfCandidate.TwoPermutationHybridHeapFacts

set_option Elab.async false
namespace CommitGolfCandidate.F64
open CommitGolf TwoPermutationPrototype TwoPermutationPrototype.Sampling
set_option maxHeartbeats 1200000

theorem lowProjection (H : Compression) (h j : Nat) (hlo : 1≤h) (hhi : h≤6)
    (hj : j<2^(24-h)) (a b : BitVec 256) :
    parent .B H h a b =
      Hybrid.normalize (2^(24-h)+j) (combine H a b) := by
  interval_cases h <;> norm_num at hj <;>
    first
    | rw [Hybrid.normalize,if_neg (by change ¬ _ < 8388608;omega)];rfl
    | rw [Hybrid.normalize,if_pos (by change _ < 8388608;omega),if_neg (by omega)];rfl
    | rw [Hybrid.normalize,if_pos (by change _ < 8388608;omega),if_pos (by omega)];rfl

theorem lowNodes {w o m salts} {td : BitVec w} (stored : Stored referenceB o m salts td)
    (h j : Nat) (bound : h≤6) (inside : j<2^(24-h)) :
    node (parent .B o.compression) (rawLeaf td) h j = heap referenceB o m salts (2^(24-h)+j) := by
  let leaves:=c3pFullLeafDigests o.compression (BiPermutation.equiv Block o.permutation) m salts
  change _ = Hybrid.heap o.compression leaves _
  induction h generalizing j with
  | zero =>
    let i : Index := ⟨j,inside⟩
    have e := Hybrid.heap_leaf o.compression leaves i
    exact (rebuiltLeaves stored i).trans e.symm
  | succ h ih =>
    have hh : h≤5 := by omega
    have pow : 2^(24-h) = 2*2^(24-(h+1)) := by interval_cases h <;> decide
    have npos : 0<2^(24-(h+1))+j := by positivity
    have nh : 2^(24-(h+1))+j<LENGTH := by
      change _ < 16777216
      interval_cases h <;> norm_num at * <;> omega
    rw [node, Hybrid.heap_parent o.compression leaves _ ⟨npos,nh⟩,
        ih (2*j) (by omega) (by omega),ih (2*j+1) (by omega) (by omega),
        lowProjection _ _ _ (by omega) bound inside]
    rw [pow]
    rw [show 2*(2^(24-(h+1))+j) = 2*2^(24-(h+1))+2*j by ring,
        show 2*2^(24-(h+1))+2*j+1 = 2*2^(24-(h+1))+(2*j+1) by omega]

end CommitGolfCandidate.F64
