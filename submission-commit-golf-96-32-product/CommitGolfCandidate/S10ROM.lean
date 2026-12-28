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

def rowSite (i : Nat) := ([21277, 21599, 21991, 22383, 22776, 23168, 23560, 23952, 24345, 24725, 25105, 25495, 25888, 26280, 26672, 27052, 27445, 27813, 28205, 28597, 28990, 29382, 29772, 30164, 30545, 30925, 31317, 31697, 32090, 32482, 32850, 33242, 33634, 33956, 34348, 34740, 35133, 35525, 35917, 36309, 36702, 37082, 37462, 37852, 38245, 38637, 39029, 39409, 39802, 40170, 40562, 40954, 41347, 41739, 42129, 42521, 42902, 43282, 43674, 44054, 44447, 44839, 45207, 45599, 45991] : List Nat)[i]?.getD 0
def capSite (i : Nat) := ([46989, 46999, 47022, 47043, 47066, 47089, 47110, 47133, 47154, 47177, 47200, 47221, 47244, 47265, 47288, 47311, 47332, 47355, 47376, 47399, 47422, 47443, 47466, 47489, 47510, 47533, 47554, 47577, 47600, 47621, 47644, 47665, 47688, 47711, 47732, 47757, 47778, 47801, 47824, 47845, 47868, 47889, 47912, 47935, 47956, 47979, 48002, 48023, 48046, 48067, 48090, 48113, 48134, 48157, 48178, 48201, 48224, 48245, 48268, 48289, 48312, 48335, 48356, 48379, 48401, 48411, 48434, 48455, 48478, 48501, 48524, 48547, 48568, 48591, 48614, 48635, 48658, 48679, 48702, 48725, 48746, 48769, 48790, 48813, 48836, 48857, 48880, 48903, 48924, 48947, 48968, 48991, 49014, 49035, 49058, 49079, 49102, 49125, 49146, 49169, 49190, 49213, 49236, 49257, 49280, 49303, 49326, 49349, 49370, 49393, 49416, 49437, 49460, 49481, 49504, 49527, 49548, 49571, 49592, 49615, 49638, 49659, 49682, 49703, 49726, 49749, 49770, 49793, 49815, 49825, 49848, 49869, 49892, 49915, 49936, 49959, 49980, 50003, 50026, 50047, 50072, 50093, 50116, 50139, 50160, 50183, 50204, 50227, 50250, 50271, 50294, 50317, 50338, 50361, 50382, 50405, 50428, 50449, 50472, 50493, 50516, 50539, 50560, 50583, 50604, 50627, 50650, 50671, 50694, 50715, 50738, 50762] : List Nat)[i]?.getD 0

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
