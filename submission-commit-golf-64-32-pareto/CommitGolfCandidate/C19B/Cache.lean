import CommitGolf.Parameters

namespace C19B

/-! The last writes in a mirrored group leave one height-five node and the two
height-four children of the other node intact. Addresses here are absolute. -/
def twins (g : Nat) := 4848661168 + 92160*(g/2) + 576*(g%2)
def spare (g : Nat) := 4848661424 + 92160*(g/2) + 96*(g%2)
def rebuilt (g : Nat) := 2*(262144+g) + (1-g%2)
def retained (g : Nat) := 2*(262144+g) + g%2

def Hints (read tree : Nat → BitVec 256) (g : Nat) : Prop :=
  read (twins g) = tree (2*rebuilt g) ∧
  read (twins g+32) = tree (2*rebuilt g+1) ∧
  read (spare g) = tree (retained g)

end C19B
