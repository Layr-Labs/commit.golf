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
def capSite (i : Nat) := ([46860, 46870, 46893, 46914, 46937, 46960, 46981, 47004, 47025, 47048, 47071, 47092, 47115, 47136, 47159, 47182, 47203, 47226, 47247, 47270, 47293, 47314, 47337, 47360, 47381, 47404, 47425, 47448, 47471, 47492, 47515, 47536, 47559, 47582, 47603, 47626, 47647, 47670, 47693, 47714, 47737, 47758, 47781, 47804, 47825, 47848, 47871, 47892, 47915, 47936, 47959, 47982, 48003, 48026, 48047, 48070, 48093, 48114, 48137, 48158, 48181, 48204, 48225, 48248, 48270, 48280, 48303, 48324, 48347, 48370, 48392, 48415, 48436, 48459, 48482, 48503, 48526, 48547, 48570, 48593, 48614, 48637, 48658, 48681, 48704, 48726, 48749, 48772, 48793, 48816, 48837, 48860, 48883, 48904, 48927, 48948, 48971, 48994, 49015, 49038, 49059, 49082, 49105, 49126, 49149, 49170, 49193, 49216, 49237, 49260, 49283, 49304, 49327, 49348, 49371, 49394, 49415, 49438, 49459, 49482, 49505, 49526, 49549, 49570, 49593, 49616, 49637, 49660, 49683, 49693, 49716, 49737, 49760, 49783, 49804, 49827, 49848, 49871, 49894, 49915, 49939, 49960, 49983, 50006, 50027, 50050, 50071, 50094, 50117, 50138, 50161, 50184, 50205, 50228, 50249, 50272, 50295, 50316, 50339, 50360, 50383, 50406, 50427, 50450, 50471, 50494, 50517, 50538, 50561, 50582, 50605, 50628] : List Nat)[i]?.getD 0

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
