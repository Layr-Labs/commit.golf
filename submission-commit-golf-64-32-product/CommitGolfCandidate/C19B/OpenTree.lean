import CommitGolfCandidate.C19B.OpenPulse
import CommitGolfCandidate.C18.Codec

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! Relate the branchless unrolled scan to the canonical recursive frontier. -/
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18 GradedParent.C4

def picked (g : List Nat) (n d : Nat) : List Nat :=
  if capIsMarked g (n/2) (d+1) then capFrontierNodes g n d else []

theorem picked_zero (g : List Nat) (n : Nat) (b : lvl 0 n) :
    (picked g n 0).length = addSlot g n 0 ∧
    leaves16 (picked g n 0) = extra n (addSlot g n 0) := by
  have ge : 256 ≤ n := by unfold lvl at b; omega
  unfold picked addSlot extra
  cases capIsMarked g (n/2) (0+1) <;> cases hv : capIsMarked g n 0 <;>
    simp [capFrontierNodes,leaves16,hv,ge]

theorem picked_succ (g : List Nat) (d n : Nat) (lt : d+1 < 9) (b : lvl (d+1) n) :
    let l := picked g (2*n) d
    let r := picked g (2*n+1) d
    let h := picked g n (d+1)
    h.length = addSlot g n (d+1) + l.length + r.length ∧
      leaves16 h = extra n (addSlot g n (d+1)) + leaves16 l + leaves16 r := by
  dsimp only [picked]
  rw [show 2*n/2=n by omega,show (2*n+1)/2=n by omega]
  have cl : capIsMarked g n (d+1) = true → capIsMarked g (n/2) (d+1+1) = true := by
    rw [cap_marked_children g (n/2),Bool.or_eq_true]
    intro hm
    rcases (show n=2*(n/2) ∨ n=2*(n/2)+1 by omega) with h|h
    · left; rwa [← h]
    · right; rwa [← h]
  unfold extra addSlot
  by_cases h256 : 256 ≤ n
  · cases hm : capIsMarked g n (d+1)
    · cases hp : capIsMarked g (n/2) (d+1+1) <;>
        simp [capFrontierNodes,hm,leaves16,h256]
    · rw [cl hm]; simp [capFrontierNodes,hm,leaves16,h256]
  · cases hm : capIsMarked g n (d+1)
    · cases hp : capIsMarked g (n/2) (d+1+1) <;>
        simp [capFrontierNodes,hm,leaves16,h256]
    · rw [cl hm]; simp [capFrontierNodes,hm,leaves16,h256]

theorem child_bounds {d n : Nat} (lt : d+1 < 9) (b : lvl (d+1) n) :
    lvl d (2*n) ∧ lvl d (2*n+1) := by
  have e : 2^(9-d) = 2*2^(9-(d+1)) := by
    rw [show 9-d=9-(d+1)+1 by omega,pow_succ,Nat.mul_comm]
  unfold lvl at *; omega

end C19B.Op
