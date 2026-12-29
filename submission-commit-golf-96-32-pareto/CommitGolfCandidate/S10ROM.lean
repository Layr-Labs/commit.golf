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

def rowSite (i : Nat) := ([21146, 21466, 21844, 22220, 22599, 22977, 23341, 23719, 24109, 24429, 24807, 25183, 25562, 25940, 26304, 26682, 27072, 27392, 27770, 28146, 28525, 28903, 29267, 29645, 30035, 30355, 30733, 31109, 31488, 31866, 32230, 32608, 32998, 33318, 33696, 34072, 34451, 34829, 35193, 35571, 35961, 36281, 36659, 37035, 37414, 37792, 38156, 38534, 38924, 39244, 39622, 39998, 40377, 40755, 41119, 41497, 41887, 42207, 42585, 42961, 43340, 43718, 44082, 44460, 44850] : List Nat)[i]?.getD 0
def capSite (i : Nat) := ([44856, 44866, 44889, 44910, 44933, 44956, 44977, 45000, 45021, 45044, 45067, 45088, 45111, 45132, 45155, 45178, 45199, 45222, 45243, 45266, 45289, 45310, 45333, 45356, 45377, 45400, 45421, 45444, 45467, 45488, 45511, 45532, 45555, 45578, 45599, 45624, 45645, 45668, 45691, 45712, 45735, 45756, 45779, 45802, 45823, 45846, 45869, 45890, 45913, 45934, 45957, 45980, 46001, 46024, 46045, 46068, 46091, 46112, 46135, 46156, 46179, 46202, 46223, 46246, 46268, 46278, 46301, 46322, 46345, 46368, 46391, 46414, 46435, 46458, 46481, 46502, 46525, 46546, 46569, 46592, 46613, 46636, 46657, 46680, 46703, 46724, 46747, 46770, 46791, 46814, 46835, 46858, 46881, 46902, 46925, 46946, 46969, 46992, 47013, 47036, 47057, 47080, 47103, 47124, 47147, 47170, 47193, 47216, 47237, 47260, 47283, 47304, 47327, 47348, 47371, 47394, 47415, 47438, 47459, 47482, 47505, 47526, 47549, 47570, 47593, 47616, 47637, 47660, 47682, 47692, 47715, 47736, 47759, 47782, 47803, 47826, 47847, 47870, 47893, 47914, 47939, 47960, 47983, 48006, 48027, 48050, 48071, 48094, 48117, 48138, 48161, 48184, 48205, 48228, 48249, 48272, 48295, 48316, 48339, 48360, 48383, 48406, 48427, 48450, 48471, 48494, 48517, 48538, 48561, 48582, 48605, 48629] : List Nat)[i]?.getD 0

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
