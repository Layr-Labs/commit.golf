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
def capSite (i : Nat) := ([45422, 45432, 45455, 45476, 45499, 45522, 45543, 45566, 45587, 45610, 45633, 45654, 45677, 45698, 45721, 45744, 45765, 45788, 45809, 45832, 45855, 45876, 45899, 45922, 45943, 45966, 45987, 46010, 46033, 46054, 46077, 46098, 46121, 46144, 46165, 46189, 46210, 46233, 46256, 46277, 46300, 46321, 46344, 46367, 46388, 46411, 46434, 46455, 46478, 46499, 46522, 46545, 46566, 46589, 46610, 46633, 46656, 46677, 46700, 46721, 46744, 46767, 46788, 46811, 46833, 46843, 46866, 46887, 46910, 46933, 46956, 46979, 47000, 47023, 47046, 47067, 47090, 47111, 47134, 47157, 47178, 47201, 47222, 47245, 47268, 47289, 47312, 47335, 47356, 47379, 47400, 47423, 47446, 47467, 47490, 47511, 47534, 47557, 47578, 47601, 47622, 47645, 47668, 47689, 47712, 47734, 47757, 47780, 47801, 47824, 47847, 47868, 47891, 47912, 47935, 47958, 47979, 48002, 48023, 48046, 48069, 48090, 48113, 48134, 48157, 48180, 48201, 48224, 48246, 48256, 48279, 48300, 48323, 48346, 48367, 48390, 48411, 48434, 48457, 48478, 48503, 48524, 48547, 48570, 48591, 48614, 48635, 48658, 48681, 48702, 48725, 48748, 48769, 48792, 48813, 48836, 48859, 48880, 48903, 48924, 48947, 48970, 48991, 49014, 49035, 49058, 49081, 49102, 49125, 49146, 49169, 49192] : List Nat)[i]?.getD 0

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
