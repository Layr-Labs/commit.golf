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
def capSite (i : Nat) := ([46861, 46871, 46894, 46915, 46938, 46961, 46982, 47005, 47026, 47049, 47072, 47093, 47116, 47137, 47160, 47183, 47204, 47227, 47248, 47271, 47294, 47315, 47338, 47361, 47382, 47405, 47426, 47449, 47472, 47493, 47516, 47537, 47560, 47583, 47604, 47629, 47650, 47673, 47696, 47717, 47740, 47761, 47784, 47807, 47828, 47851, 47874, 47895, 47918, 47939, 47962, 47985, 48006, 48029, 48050, 48073, 48096, 48117, 48140, 48161, 48184, 48207, 48228, 48251, 48273, 48283, 48306, 48327, 48350, 48373, 48396, 48419, 48440, 48463, 48486, 48507, 48530, 48551, 48574, 48597, 48618, 48641, 48662, 48685, 48708, 48729, 48752, 48775, 48796, 48819, 48840, 48863, 48886, 48907, 48930, 48951, 48974, 48997, 49018, 49041, 49062, 49085, 49108, 49129, 49152, 49175, 49198, 49221, 49242, 49265, 49288, 49309, 49332, 49353, 49376, 49399, 49420, 49443, 49464, 49487, 49510, 49531, 49554, 49575, 49598, 49621, 49642, 49665, 49687, 49697, 49720, 49741, 49764, 49787, 49808, 49831, 49852, 49875, 49898, 49919, 49944, 49965, 49988, 50011, 50032, 50055, 50076, 50099, 50122, 50143, 50166, 50189, 50210, 50233, 50254, 50277, 50300, 50321, 50344, 50365, 50388, 50411, 50432, 50455, 50476, 50499, 50522, 50543, 50566, 50587, 50610, 50633] : List Nat)[i]?.getD 0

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
