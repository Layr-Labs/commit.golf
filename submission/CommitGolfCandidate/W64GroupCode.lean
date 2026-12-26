import CommitGolfCandidate.W64CommonCode
import CommitGolfCandidate.W64Slots

namespace CommitGolfCandidate.W64.GroupCode
open CommitGolf CommitGolfCandidate.W64.Slots

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 600000

/-- Advance between lanes 2 and 3 modulo four. The window spans the tile boundary. -/
def bump (lane : Nat) : Nat := if lane%4=2 then 1 else 0

theorem bump_one (l : Nat) (nz : bump l ≠ 0) : bump l=1 := by
  unfold bump at *;split <;> simp_all

def width (lane : Nat) := 196+bump lane
def startWord (lane : Nat) := 181074+196*lane+(lane+1)/4

def delivered (lane j : Nat) : BitVec 32 :=
  let n := startWord lane+j
  if h : n<261375 then Artifact.commitCode.get 32 ⟨n,h⟩ else 0

end CommitGolfCandidate.W64.GroupCode
