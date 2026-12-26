import CommitGolfCandidate.W64Replay
import CommitGolfCandidate.QuartetWordBridge
import CommitGolfCandidate.GroupOpenModel

namespace CommitGolfCandidate.W64.Replay
open CommitGolf TwoPermutationPrototype TwoPermutationPrototype.GroupedOpening
open TwoPermutationPrototype.Sampling

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 400000

/-- A selected depth-21 pair has already been decoded from its adjacent reply slices. -/
def children (heap : Nat → BitVec 256) (n : Nat) := heap (2*n+1) ++ heap (2*n)
def parent (o : Oracle) (n : Nat) (left right : BitVec 256) := nodeKeep n (o.compression (right ++ left))

theorem physical_group (o : Oracle) (msg : Message) (salts : CompleteSaltTape) (i : Index)
    (mem : Nat → BitVec 256) (pairInput : Nat → BitVec 512)
    (ready : ∀ n, InRow (groupOf i) 32 n →
       pairInput n = children (QuartetCommit.physicalHeap o msg salts) n) :
    let heap := QuartetCommit.physicalHeap o msg salts
    holedGroup (fun n => TwoPermutationPrototype.RV64.projectReply (o.compression (pairInput n))) (parent o) (groupOf i) (pathOf i) mem =
      fun n => if Kept (groupOf i) (pathOf i) n then heap n else mem n := by
  intro heap
  have bound : i.val < 16777216 := i.isLt
  apply holed_group_eq _ _ _ _ _ _ (Nat.mod_lt _ (by decide))
  · intro n h _
    have h' := h
    unfold InRow groupOf at h'
    have u : n - 2097152 < 2097152 := by omega
    have atNode := QuartetCommit.physical_heap_level21 o msg salts (n-2097152) u
    have e : 2097152+(n-2097152)=n := by omega
    have l : 4194304+2*(n-2097152)=2*n := by omega
    have r : 4194304+(2*(n-2097152)+1)=2*n+1 := by omega
    rw [e,l,r] at atNode
    rw [ready n h]
    exact atNode.symm
  · intro n h
    unfold Kept InRow groupOf at h
    exact (QuartetCommit.physical_heap_parent o msg salts n (by omega) (by omega)).symm

/-- Installing the missing heap cells for several requests retains all other cells.
The right-hand side depends only on membership, so repeated groups cost cycles but give
the same contents. -/
theorem selected_rows {α : Type} (heap mem : Nat → α) (xs : List Index) (n : Nat) :
    xs.foldl (fun s i a => if Kept (groupOf i) (pathOf i) a then heap a else s a) mem n =
      if xs.any (fun i => decide (Kept (groupOf i) (pathOf i) n)) then heap n else mem n := by
  induction xs generalizing mem with
  | nil => rfl
  | cons i xs ih =>
    rw [List.foldl_cons, ih]
    simp only [List.any_cons]
    by_cases covered : Kept (groupOf i) (pathOf i) n <;> simp [covered]

end CommitGolfCandidate.W64.Replay
