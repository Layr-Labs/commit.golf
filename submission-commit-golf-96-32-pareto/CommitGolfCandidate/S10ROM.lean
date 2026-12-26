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

def rowSite (i : Nat) := ([21147, 21460, 21831, 22202, 22585, 22898, 23269, 23640, 24023, 24336, 24707, 25078, 25461, 25774, 26145, 26516, 26899, 27212, 27583, 27954, 28337, 28650, 29021, 29392, 29775, 30088, 30459, 30830, 31213, 31526, 31897, 32268, 32651, 32964, 33335, 33706, 34089, 34402, 34773, 35144, 35527, 35840, 36211, 36582, 36965, 37278, 37649, 38020, 38403, 38716, 39087, 39458, 39841, 40154, 40525, 40896, 41279, 41592, 41963, 42334, 42717, 43030, 43401, 43772, 44155] : List Nat)[i]?.getD 0
def capSite (i : Nat) := ([44161, 44172, 44196, 44218, 44242, 44266, 44288, 44312, 44334, 44358, 44382, 44404, 44428, 44450, 44474, 44498, 44520, 44544, 44566, 44590, 44614, 44636, 44660, 44684, 44706, 44730, 44752, 44776, 44800, 44822, 44846, 44868, 44892, 44916, 44938, 44964, 44986, 45010, 45034, 45056, 45080, 45102, 45126, 45150, 45172, 45196, 45220, 45242, 45266, 45288, 45312, 45336, 45358, 45382, 45404, 45428, 45452, 45474, 45498, 45520, 45544, 45568, 45590, 45614, 45637, 45648, 45672, 45694, 45718, 45742, 45766, 45790, 45812, 45836, 45860, 45882, 45906, 45928, 45952, 45976, 45998, 46022, 46044, 46068, 46092, 46114, 46138, 46162, 46184, 46208, 46230, 46254, 46278, 46300, 46324, 46346, 46370, 46394, 46416, 46440, 46462, 46486, 46510, 46532, 46556, 46580, 46604, 46628, 46650, 46674, 46698, 46720, 46744, 46766, 46790, 46814, 46836, 46860, 46882, 46906, 46930, 46952, 46976, 46998, 47022, 47046, 47068, 47092, 47115, 47126, 47150, 47172, 47196, 47220, 47242, 47266, 47288, 47312, 47336, 47358, 47384, 47406, 47430, 47454, 47476, 47500, 47522, 47546, 47570, 47592, 47616, 47640, 47662, 47686, 47708, 47732, 47756, 47778, 47802, 47824, 47848, 47872, 47894, 47918, 47940, 47964, 47988, 48010, 48034, 48056, 48080, 48105] : List Nat)[i]?.getD 0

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
