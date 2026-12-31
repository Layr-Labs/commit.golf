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
def capSite (i : Nat) := ([45421, 45431, 45454, 45475, 45498, 45521, 45542, 45565, 45586, 45609, 45632, 45653, 45676, 45697, 45720, 45743, 45764, 45787, 45808, 45831, 45854, 45875, 45898, 45921, 45942, 45965, 45986, 46009, 46032, 46053, 46076, 46097, 46120, 46143, 46164, 46187, 46208, 46231, 46254, 46275, 46298, 46319, 46342, 46365, 46386, 46409, 46432, 46453, 46476, 46497, 46520, 46543, 46564, 46587, 46608, 46631, 46654, 46675, 46698, 46719, 46742, 46765, 46786, 46809, 46831, 46841, 46864, 46885, 46908, 46931, 46953, 46976, 46997, 47020, 47043, 47064, 47087, 47108, 47131, 47154, 47175, 47198, 47219, 47242, 47265, 47287, 47310, 47333, 47354, 47377, 47398, 47421, 47444, 47465, 47488, 47509, 47532, 47555, 47576, 47599, 47620, 47643, 47666, 47687, 47710, 47731, 47754, 47777, 47798, 47821, 47844, 47865, 47888, 47909, 47932, 47955, 47976, 47999, 48020, 48043, 48066, 48087, 48110, 48131, 48154, 48177, 48198, 48221, 48244, 48254, 48277, 48298, 48321, 48344, 48365, 48388, 48409, 48432, 48455, 48476, 48500, 48521, 48544, 48567, 48588, 48611, 48632, 48655, 48678, 48699, 48722, 48745, 48766, 48789, 48810, 48833, 48856, 48877, 48900, 48921, 48944, 48967, 48988, 49011, 49032, 49055, 49078, 49099, 49122, 49143, 49166, 49189] : List Nat)[i]?.getD 0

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
