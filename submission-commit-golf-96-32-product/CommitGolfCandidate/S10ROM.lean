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

def rowSite (i : Nat) := ([21279, 21592, 21975, 22358, 22742, 23125, 23508, 23891, 24275, 24646, 25017, 25398, 25782, 26165, 26548, 26919, 27303, 27662, 28045, 28428, 28812, 29195, 29576, 29959, 30331, 30702, 31085, 31456, 31840, 32223, 32582, 32965, 33348, 33661, 34044, 34427, 34811, 35194, 35577, 35960, 36344, 36715, 37086, 37467, 37851, 38234, 38617, 38988, 39372, 39731, 40114, 40497, 40881, 41264, 41645, 42028, 42400, 42771, 43154, 43525, 43909, 44292, 44651, 45034, 45417] : List Nat)[i]?.getD 0
def capSite (i : Nat) := ([46861, 46871, 46894, 46915, 46938, 46961, 46982, 47005, 47026, 47049, 47072, 47093, 47116, 47137, 47160, 47183, 47204, 47227, 47248, 47271, 47294, 47315, 47338, 47361, 47382, 47405, 47426, 47449, 47472, 47493, 47516, 47537, 47560, 47583, 47604, 47628, 47649, 47672, 47695, 47716, 47739, 47760, 47783, 47806, 47827, 47850, 47873, 47894, 47917, 47938, 47961, 47984, 48005, 48028, 48049, 48072, 48095, 48116, 48139, 48160, 48183, 48206, 48227, 48250, 48272, 48282, 48305, 48326, 48349, 48372, 48395, 48418, 48439, 48462, 48485, 48506, 48529, 48550, 48573, 48596, 48617, 48640, 48661, 48684, 48707, 48728, 48751, 48774, 48795, 48818, 48839, 48862, 48885, 48906, 48929, 48950, 48973, 48996, 49017, 49040, 49061, 49084, 49107, 49128, 49151, 49173, 49196, 49219, 49240, 49263, 49286, 49307, 49330, 49351, 49374, 49397, 49418, 49441, 49462, 49485, 49508, 49529, 49552, 49573, 49596, 49619, 49640, 49663, 49685, 49695, 49718, 49739, 49762, 49785, 49806, 49829, 49850, 49873, 49896, 49917, 49942, 49963, 49986, 50009, 50030, 50053, 50074, 50097, 50120, 50141, 50164, 50187, 50208, 50231, 50252, 50275, 50298, 50319, 50342, 50363, 50386, 50409, 50430, 50453, 50474, 50497, 50520, 50541, 50564, 50585, 50608, 50631] : List Nat)[i]?.getD 0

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
