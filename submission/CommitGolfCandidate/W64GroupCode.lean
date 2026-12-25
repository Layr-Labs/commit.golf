import CommitGolfCandidate.W64CommonCode
import CommitGolfCandidate.W64Slots

namespace CommitGolfCandidate.W64.GroupCode
open CommitGolf CommitGolfCandidate.W64.Slots

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 600000

/-- There is no following pair of lanes after lane 63. -/
def bump (lane : Nat) : Nat := if lane=63 then 0 else lane%2

theorem bump_one (l : Nat) (nz : bump l ≠ 0) : bump l=1 := by
  by_cases h : l=63
  · simp [bump,h] at nz
  · simp only [bump,ite_eq_right h] at nz ⊢
    omega

def width (lane : Nat) := 196+bump lane
def startWord (lane : Nat) := 181072+196*lane+(lane/2-(if 64≤lane then 1 else 0))

def delivered (lane j : Nat) : BitVec 32 :=
  let n := startWord lane+j
  if h : n<261375 then Artifact.commitCode.get 32 ⟨n,h⟩ else 0

end CommitGolfCandidate.W64.GroupCode
