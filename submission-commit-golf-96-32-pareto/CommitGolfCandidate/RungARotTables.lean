import CommitGolfCandidate.RungARotation
namespace CommitGolfCandidate.RungA.Rot
open R4 Kernel
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
def bulkAt (j : Nat) := ([131149, 131262, 131375, 131488, 131601, 131714, 131828, 131941, 132055, 132168, 132282, 132395, 132509, 132623, 132736, 132850, 132963, 133077, 133190, 133304, 133417, 133531, 133644, 133758, 133872, 133985, 134099, 134212, 134326, 134439, 134553, 134666, 134780, 134893, 135007, 135121, 135234, 135348, 135461, 135575, 135688, 135802, 135915, 136029, 136142, 136256, 136370, 136483, 136597, 136710, 136824, 136937, 137051, 137164, 137278, 137391, 137505, 137619, 137732, 137846, 137959, 138073, 138186, 138300, 138413, 138527, 138640] : List Nat)[j]?.getD 0
def lastAt (j : Nat) := ([138649, 138762, 138875, 138988, 139101, 139214, 139328, 139441, 139555, 139668, 139782, 139895, 140009, 140123, 140236, 140350, 140463, 140577, 140690, 140804, 140917, 141031, 141144, 141258, 141372, 141485, 141599, 141712, 141826, 141939, 142053, 142166, 142280, 142393, 142507, 142621, 142734, 142848, 142961, 143075, 143188, 143302, 143415, 143529, 143642, 143738] : List Nat)[j]?.getD 0
def codeAt (j : Nat) (ls : List Act) := programOps j (start j) ls
def Sites (p : Nat→Nat) (j : Nat) (ls : List Act) : Prop :=
    listed (p j) (codeAt j ls)=true ∧ p j+(codeAt j ls).length=p (j+1) ∧
    ready j (start j) ls=true ∧ arrived j (start j) ls=start (j+1)
instance (p : Nat→Nat) (j : Nat) (ls : List Act) : Decidable (Sites p j ls) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
end CommitGolfCandidate.RungA.Rot
