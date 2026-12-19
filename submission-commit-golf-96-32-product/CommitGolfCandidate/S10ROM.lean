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

def rowSite (i : Nat) := ([20971, 21299, 21697, 22095, 22481, 22879, 23277, 23675, 24073, 24471, 24869, 25267, 25665, 26063, 26461, 26859, 27257, 27643, 28041, 28427, 28825, 29223, 29619, 30017, 30415, 30813, 31211, 31609, 32007, 32405, 32791, 33189, 33587, 33961, 34359, 34757, 35155, 35553, 35951, 36349, 36747, 37145, 37543, 37939, 38337, 38735, 39133, 39519, 39917, 40303, 40701, 41099, 41497, 41883, 42281, 42679, 43077, 43475, 43873, 44259, 44645, 45043, 45441, 45839, 46236] : List Nat)[i]?.getD 0
def capSite (i : Nat) := ([47093, 47104, 47128, 47150, 47174, 47196, 47220, 47244, 47266, 47290, 47312, 47336, 47360, 47382, 47406, 47428, 47452, 47476, 47498, 47522, 47544, 47568, 47592, 47614, 47638, 47660, 47684, 47708, 47730, 47754, 47776, 47800, 47823, 47834, 47858, 47882, 47906, 47928, 47952, 47976, 47998, 48022, 48044, 48068, 48092, 48114, 48138, 48160, 48184, 48208, 48230, 48254, 48276, 48300, 48324, 48346, 48370, 48392, 48416, 48440, 48462, 48486, 48508, 48532, 48555, 48566, 48590, 48612, 48636, 48658, 48684, 48708, 48730, 48754, 48776, 48800, 48824, 48846, 48870, 48892, 48916, 48940, 48962, 48986, 49008, 49032, 49056, 49078, 49102, 49124, 49148, 49172, 49194, 49218, 49240, 49264, 49287, 49298, 49322, 49344, 49368, 49390, 49414, 49438, 49460, 49486, 49508, 49532, 49556, 49578, 49602, 49624, 49648, 49672, 49694, 49718, 49740, 49764, 49788, 49810, 49834, 49856, 49880, 49904, 49926, 49950, 49972, 49996, 50019, 50030, 50054, 50076, 50100, 50122, 50146, 50170, 50192, 50216, 50238, 50262, 50288, 50310, 50334, 50356, 50380, 50404, 50426, 50450, 50472, 50496, 50520, 50542, 50566, 50588, 50612, 50636, 50658, 50682, 50704, 50728, 50751, 50762, 50786, 50808, 50832, 50854, 50878, 50902, 50924, 50948, 50970, 50995] : List Nat)[i]?.getD 0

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
