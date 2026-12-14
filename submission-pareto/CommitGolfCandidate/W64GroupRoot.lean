import CommitGolfCandidate.W64Slots
import CommitGolfCandidate.W64Reconstruction

namespace CommitGolfCandidate.W64.Slots
open CommitGolf TwoPermutationPrototype TwoPermutationPrototype.Sampling
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 500000

/-- Translate the 63-node local heap to the canonical heap rooted at g. -/
def indexAt (g n : Nat) : Nat :=
  let width := if n < 2 then 1 else if n < 4 then 2 else if n < 8 then 4 else
    if n < 16 then 8 else if n < 32 then 16 else 32
  width*g+(n-width)

private theorem index_children (g n : Nat) (pos : 0<n) (small : n<32) :
    indexAt g (2*n)=2*indexAt g n ∧ indexAt g (2*n+1)=2*indexAt g n+1 := by
  unfold indexAt
  split_ifs <;> dsimp only <;> omega

theorem physical_root (o : Oracle) (msg : Message) (salts : CompleteSaltTape)
    (g : Nat) (lo : 65536 ≤ g) (hi : g < 131072) (mem : Nat → BitVec 256)
    (pairInput : Nat → BitVec 512)
    (pairs : ∀ n, 32 ≤ n → n < 64 →
      pairInput n = Replay.children (QuartetCommit.physicalHeap o msg salts) (indexAt g n)) :
    schedule.foldl (step (fun n => TwoPermutationPrototype.RV64.projectReply (o.compression (pairInput n)))
      (fun n => Replay.parent o (indexAt g n))) mem 0 = QuartetCommit.physicalHeap o msg salts g := by
  let heap := QuartetCommit.physicalHeap o msg salts
  have root : indexAt g 1 = g := by simp [indexAt]
  change _ = heap g
  conv_rhs => rw [← root]
  apply root_correct (fun n => heap (indexAt g n))
  · intro n a b
    have ix : indexAt g n = 32*g+(n-32) := by unfold indexAt;split_ifs <;> dsimp only <;> omega
    have left : 2097152 ≤ indexAt g n := by omega
    have right : indexAt g n < 4194304 := by omega
    let u := indexAt g n - 2097152
    have h := QuartetCommit.physical_heap_level21 o msg salts u (by dsimp [u];omega)
    have e : 2097152+u=indexAt g n := by dsimp [u];omega
    have l : 4194304+2*u=2*indexAt g n := by omega
    have r : 4194304+(2*u+1)=2*indexAt g n+1 := by omega
    rw [e,l,r] at h
    rw [pairs n a b]
    exact h.symm
  · intro n pos small
    obtain ⟨lc,rc⟩ := index_children g n pos small
    rw [lc,rc]
    apply (QuartetCommit.physical_heap_parent o msg salts (indexAt g n) _ _).symm
    all_goals unfold indexAt;split_ifs <;> dsimp only <;> omega

end CommitGolfCandidate.W64.Slots
