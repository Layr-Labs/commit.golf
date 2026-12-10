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

def rowSite (i : Nat) := ([1036, 1382, 1798, 2214, 2630, 3046, 3449, 3865, 4281, 4684, 5100, 5516, 5932, 6335, 6751, 7154, 7570, 7960, 8376, 8792, 9208, 9624, 10040, 10456, 10859, 11262, 11678, 12094, 12497, 12913, 13329, 13745, 14159] : List Nat)[i]?.getD 0
def capSite (i : Nat) := ([14170, 14188, 14218, 14247, 14277, 14306, 14336, 14366, 14395, 14425, 14454, 14484, 14514, 14543, 14573, 14602, 14632, 14662, 14691, 14721, 14750, 14780, 14810, 14839, 14869, 14898, 14928, 14958, 14987, 15017, 15046, 15076, 15104, 15122, 15152, 15181, 15211, 15240, 15270, 15300, 15329, 15359, 15388, 15418, 15448, 15477, 15507, 15536, 15566, 15596, 15625, 15655, 15684, 15714, 15744, 15773, 15803, 15832, 15862, 15892, 15921, 15951, 15980, 16010, 16038, 16056, 16086, 16115, 16145, 16174, 16204, 16234, 16263, 16293, 16322, 16352, 16382, 16411, 16441, 16470, 16500, 16530, 16559, 16589, 16618, 16648, 16678, 16707, 16737, 16766, 16796, 16826, 16855, 16885, 16914, 16944, 16972, 16990, 17020, 17049, 17079, 17108, 17138, 17168, 17197, 17227, 17256, 17286, 17316, 17345, 17375, 17404, 17434, 17464, 17493, 17523, 17552, 17582, 17612, 17641, 17671, 17700, 17730, 17760, 17789, 17819, 17848, 17878, 17906, 17924, 17954, 17983, 18013, 18042, 18072, 18102, 18131, 18161, 18190, 18220, 18250, 18279, 18309, 18338, 18368, 18398, 18427, 18457, 18486, 18516, 18546, 18575, 18605, 18634, 18664, 18694, 18723, 18753, 18782, 18812, 18840, 18858, 18888, 18917, 18947, 18976, 19006, 19036, 19065, 19095, 19124, 19154] : List Nat)[i]?.getD 0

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
