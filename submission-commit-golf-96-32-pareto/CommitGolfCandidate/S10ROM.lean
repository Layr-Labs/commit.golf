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

def rowSite (i : Nat) := ([21147, 21472, 21867, 22262, 22646, 23041, 23436, 23831, 24225, 24620, 25015, 25410, 25806, 26201, 26596, 26989, 27385, 27756, 28151, 28546, 28942, 29337, 29730, 30125, 30521, 30916, 31311, 31706, 32090, 32483, 32878, 33273, 33669, 34052, 34435, 34830, 35224, 35619, 36014, 36409, 36805, 37200, 37595, 37988, 38384, 38779, 39174, 39569, 39965, 40348, 40741, 41124, 41520, 41915, 42310, 42705, 43101, 43494, 43889, 44272, 44668, 45051, 45446, 45829, 46224] : List Nat)[i]?.getD 0
def capSite (i : Nat) := ([47051, 47062, 47086, 47108, 47132, 47156, 47178, 47202, 47224, 47248, 47272, 47294, 47318, 47340, 47364, 47388, 47410, 47434, 47456, 47480, 47504, 47526, 47550, 47574, 47596, 47620, 47642, 47666, 47690, 47712, 47736, 47758, 47782, 47806, 47828, 47854, 47876, 47900, 47924, 47946, 47970, 47992, 48016, 48040, 48062, 48086, 48110, 48132, 48156, 48178, 48202, 48226, 48248, 48272, 48294, 48318, 48342, 48364, 48388, 48410, 48434, 48458, 48480, 48504, 48527, 48538, 48562, 48584, 48608, 48632, 48656, 48680, 48702, 48726, 48750, 48772, 48796, 48818, 48842, 48866, 48888, 48912, 48934, 48958, 48982, 49004, 49028, 49052, 49074, 49098, 49120, 49144, 49168, 49190, 49214, 49236, 49260, 49284, 49306, 49330, 49352, 49376, 49400, 49422, 49446, 49470, 49494, 49518, 49540, 49564, 49588, 49610, 49634, 49656, 49680, 49704, 49726, 49750, 49772, 49796, 49820, 49842, 49866, 49888, 49912, 49936, 49958, 49982, 50005, 50016, 50040, 50062, 50086, 50110, 50132, 50156, 50178, 50202, 50226, 50248, 50274, 50296, 50320, 50344, 50366, 50390, 50412, 50436, 50460, 50482, 50506, 50530, 50552, 50576, 50598, 50622, 50646, 50668, 50692, 50714, 50738, 50762, 50784, 50808, 50830, 50854, 50878, 50900, 50924, 50946, 50970, 50995] : List Nat)[i]?.getD 0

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
