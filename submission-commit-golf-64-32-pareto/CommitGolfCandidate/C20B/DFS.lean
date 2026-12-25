import CommitGolfCandidate.C20B.Slot

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


theorem picked_leaf (g : List Nat) (n : Nat) : picked g n 0 = selectedNodes g n 0 := by
  unfold picked selectedNodes
  cases capIsMarked g (n/2) (0+1) <;> cases e : capIsMarked g n 0 <;> simp [capFrontierNodes,e]

theorem picked_branch (g : List Nat) (n d : Nat) :
    picked g n (d+1) =
      selectedNodes g n (d+1) ++ (picked g (2*n) d ++ picked g (2*n+1) d) := by
  unfold picked selectedNodes
  rw [show 2*n/2=n by omega,show (2*n+1)/2=n by omega]
  have cl : capIsMarked g n (d+1) = true → capIsMarked g (n/2) (d+1+1) = true := by
    rw [cap_marked_children g (n/2),Bool.or_eq_true]
    intro hm
    rcases (show n=2*(n/2) ∨ n=2*(n/2)+1 by omega) with h|h
    · left; rwa [← h]
    · right; rwa [← h]
  cases hm : capIsMarked g n (d+1)
  · cases capIsMarked g (n/2) (d+1+1) <;> simp [capFrontierNodes,hm]
  · rw [cl hm];simp [capFrontierNodes,hm]

theorem high_trans {s t v : MachineState} (h : high s t) (k : high t v) : high s v :=
  fun x l => (k x l).trans (h x l)

end C20B
