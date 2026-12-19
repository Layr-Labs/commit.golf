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

def rowSite (i : Nat) := ([19893, 20238, 20653, 21068, 21470, 21885, 22300, 22715, 23130, 23545, 23960, 24375, 24790, 25205, 25620, 26035, 26450, 26852, 27267, 27669, 28084, 28499, 28913, 29328, 29743, 30158, 30573, 30988, 31403, 31818, 32220, 32635, 33050, 33439, 33854, 34269, 34684, 35099, 35514, 35929, 36344, 36759, 37174, 37588, 38003, 38418, 38833, 39235, 39650, 40052, 40467, 40882, 41297, 41699, 42114, 42529, 42944, 43359, 43774, 44176, 44578, 44993, 45408, 45823, 46236] : List Nat)[i]?.getD 0
def capSite (i : Nat) := ([47093, 47106, 47131, 47155, 47180, 47204, 47229, 47254, 47278, 47303, 47327, 47352, 47377, 47401, 47426, 47450, 47475, 47500, 47524, 47549, 47573, 47598, 47623, 47647, 47672, 47696, 47721, 47746, 47770, 47795, 47819, 47844, 47867, 47880, 47905, 47931, 47956, 47980, 48005, 48030, 48054, 48079, 48103, 48128, 48153, 48177, 48202, 48226, 48251, 48276, 48300, 48325, 48349, 48374, 48399, 48423, 48448, 48472, 48497, 48522, 48546, 48571, 48595, 48620, 48643, 48656, 48681, 48705, 48730, 48754, 48781, 48806, 48830, 48855, 48879, 48904, 48929, 48953, 48978, 49002, 49027, 49052, 49076, 49101, 49125, 49150, 49175, 49199, 49224, 49248, 49273, 49298, 49322, 49347, 49371, 49396, 49419, 49432, 49457, 49481, 49506, 49530, 49555, 49580, 49604, 49631, 49655, 49680, 49705, 49729, 49754, 49778, 49803, 49828, 49852, 49877, 49901, 49926, 49951, 49975, 50000, 50024, 50049, 50074, 50098, 50123, 50147, 50172, 50195, 50208, 50233, 50257, 50282, 50306, 50331, 50356, 50380, 50405, 50429, 50454, 50481, 50505, 50530, 50554, 50579, 50604, 50628, 50653, 50677, 50702, 50727, 50751, 50776, 50800, 50825, 50850, 50874, 50899, 50923, 50948, 50971, 50984, 51009, 51033, 51058, 51082, 51107, 51132, 51156, 51181, 51205, 51231] : List Nat)[i]?.getD 0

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
