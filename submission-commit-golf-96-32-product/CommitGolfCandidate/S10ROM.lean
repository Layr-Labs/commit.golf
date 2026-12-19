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

def rowSite (i : Nat) := ([19829, 20175, 20591, 21007, 21410, 21826, 22242, 22658, 23074, 23490, 23906, 24322, 24738, 25154, 25570, 25986, 26402, 26805, 27221, 27624, 28040, 28456, 28871, 29287, 29703, 30119, 30535, 30951, 31367, 31783, 32186, 32602, 33018, 33408, 33824, 34240, 34656, 35072, 35488, 35904, 36320, 36736, 37152, 37567, 37983, 38399, 38815, 39218, 39634, 40037, 40453, 40869, 41285, 41688, 42104, 42520, 42936, 43352, 43768, 44171, 44574, 44990, 45406, 45822, 46236] : List Nat)[i]?.getD 0
def capSite (i : Nat) := ([46760, 46775, 46802, 46828, 46855, 46881, 46908, 46935, 46961, 46988, 47014, 47041, 47068, 47094, 47121, 47147, 47174, 47201, 47227, 47254, 47280, 47307, 47334, 47360, 47387, 47413, 47440, 47467, 47493, 47520, 47546, 47573, 47598, 47613, 47640, 47666, 47693, 47719, 47746, 47773, 47799, 47826, 47852, 47879, 47906, 47932, 47959, 47985, 48012, 48039, 48065, 48092, 48118, 48145, 48172, 48198, 48225, 48251, 48278, 48305, 48331, 48358, 48384, 48411, 48436, 48451, 48478, 48504, 48531, 48557, 48584, 48611, 48637, 48664, 48690, 48717, 48744, 48770, 48797, 48823, 48850, 48877, 48903, 48930, 48956, 48983, 49010, 49036, 49063, 49089, 49116, 49143, 49169, 49196, 49222, 49249, 49274, 49289, 49316, 49342, 49369, 49395, 49422, 49449, 49475, 49502, 49528, 49555, 49582, 49608, 49635, 49661, 49688, 49715, 49741, 49768, 49794, 49821, 49848, 49874, 49901, 49927, 49954, 49981, 50007, 50034, 50060, 50087, 50112, 50127, 50154, 50180, 50207, 50233, 50260, 50287, 50313, 50340, 50366, 50393, 50420, 50446, 50473, 50499, 50526, 50553, 50579, 50606, 50632, 50659, 50686, 50712, 50739, 50765, 50792, 50819, 50845, 50872, 50898, 50925, 50950, 50965, 50992, 51018, 51045, 51071, 51098, 51125, 51151, 51178, 51204, 51231] : List Nat)[i]?.getD 0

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
