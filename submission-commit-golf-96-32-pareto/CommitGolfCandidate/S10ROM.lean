import CommitGolfCandidate.S10CapCode
set_option Elab.async false
namespace CommitGolfCandidate.S10
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
def scan (pc : Nat) : List Instr→Bool
  | []=>true
  | i::rest=>Machine.stands .opening pc i && scan (pc+1) rest
private theorem scanAppend (p : Nat) (xs ys : List Instr) (a : scan p xs) (b : scan (p+xs.length) ys) : scan p (xs++ys) := by
  induction xs generalizing p with
  | nil=>simpa using b
  | cons i xs ih=>
    obtain ⟨first,last⟩:=Bool.and_eq_true_iff.mp a
    apply Bool.and_eq_true_iff.mpr;refine ⟨first,ih (p+1) last ?_⟩
    rwa [show p+1+xs.length=p+(i::xs).length by simp;omega]
theorem scanSound (p : Nat) (xs : List Instr) (h : scan p xs) : Machine.Matches .opening p xs := by
  induction xs generalizing p with
  | nil=>intro j hj;cases hj
  | cons i xs ih=>
    obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp h
    intro j hj;cases j with
    | zero=>exact Machine.stood a
    | succ j=>
      have e:=ih (p+1) b j (by simpa using hj)
      exact (show p+1+j=p+(j+1) by omega) ▸ e

def rowSite (i : Nat) := ([21146, 21502, 21878, 22242, 22619, 22971, 23335, 23711, 24101, 24457, 24833, 25197, 25574, 25926, 26290, 26666, 27056, 27412, 27788, 28152, 28529, 28881, 29245, 29621, 30011, 30367, 30743, 31107, 31484, 31836, 32200, 32576, 32966, 33322, 33698, 34062, 34439, 34791, 35155, 35531, 35921, 36277, 36653, 37017, 37394, 37746, 38110, 38486, 38876, 39232, 39608, 39972, 40349, 40701, 41065, 41441, 41831, 42187, 42563, 42927, 43304, 43656, 44020, 44396, 44786] : List Nat)[i]?.getD 0
def capSite (i : Nat) := ([44792, 44802, 44825, 44846, 44869, 44892, 44913, 44936, 44957, 44980, 45003, 45024, 45047, 45068, 45091, 45114, 45135, 45158, 45179, 45202, 45225, 45246, 45269, 45292, 45313, 45336, 45357, 45380, 45403, 45424, 45447, 45468, 45491, 45514, 45535, 45560, 45581, 45604, 45627, 45648, 45671, 45692, 45715, 45738, 45759, 45782, 45805, 45826, 45849, 45870, 45893, 45916, 45937, 45960, 45981, 46004, 46027, 46048, 46071, 46092, 46115, 46138, 46159, 46182, 46204, 46214, 46237, 46258, 46281, 46304, 46327, 46350, 46371, 46394, 46417, 46438, 46461, 46482, 46505, 46528, 46549, 46572, 46593, 46616, 46639, 46660, 46683, 46706, 46727, 46750, 46771, 46794, 46817, 46838, 46861, 46882, 46905, 46928, 46949, 46972, 46993, 47016, 47039, 47060, 47083, 47106, 47129, 47152, 47173, 47196, 47219, 47240, 47263, 47284, 47307, 47330, 47351, 47374, 47395, 47418, 47441, 47462, 47485, 47506, 47529, 47552, 47573, 47596, 47618, 47628, 47651, 47672, 47695, 47718, 47739, 47762, 47783, 47806, 47829, 47850, 47875, 47896, 47919, 47942, 47963, 47986, 48007, 48030, 48053, 48074, 48097, 48120, 48141, 48164, 48185, 48208, 48231, 48252, 48275, 48296, 48319, 48342, 48363, 48386, 48407, 48430, 48453, 48474, 48497, 48518, 48541, 48565] : List Nat)[i]?.getD 0

def Group (pc : Nat→Nat) (f : Nat→List Instr) (extra i : Nat) : Prop :=
  scan (pc i) (f i) ∧ pc i+(f i).length=pc (i+1) ∧ clocks (f i)=(f i).length+extra
instance (pc f extra i) : Decidable (Group pc f extra i) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
theorem clocksAppend (xs ys : List Instr) : clocks (xs++ys)=clocks xs+clocks ys := by
  induction xs with
  | nil=>simp [clocks]
  | cons i xs ih=>simp only [List.cons_append,clocks,ih,Nat.add_assoc]

theorem groups (n : Nat) (pc : Nat→Nat) (f : Nat→List Instr) (extra : Nat) (ok : ∀ i<n, Group pc f extra i) :
    let ops:=(List.range n).flatMap f
    pc 0+ops.length=pc n ∧ clocks ops=ops.length+extra*n ∧ scan (pc 0) ops := by
  induction n with
  | zero=>exact ⟨rfl,rfl,rfl⟩
  | succ n ih=>
    obtain ⟨endAt,cost,code⟩:=ih (fun i h=>ok i (by omega))
    obtain ⟨more,last,delta⟩:=ok n (by omega)
    simp only [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,clocksAppend]
    refine ⟨by omega,by rw [Nat.mul_succ];omega,scanAppend _ _ _ code (by rw [endAt];exact more)⟩
end CommitGolfCandidate.S10
