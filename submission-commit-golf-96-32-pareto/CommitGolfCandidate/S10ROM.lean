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
def capSite (i : Nat) := ([46247, 46265, 46295, 46324, 46354, 46383, 46413, 46443, 46472, 46502, 46531, 46561, 46591, 46620, 46650, 46679, 46709, 46739, 46768, 46798, 46827, 46857, 46887, 46916, 46946, 46975, 47005, 47035, 47064, 47094, 47123, 47153, 47181, 47199, 47229, 47258, 47288, 47317, 47347, 47377, 47406, 47436, 47465, 47495, 47525, 47554, 47584, 47613, 47643, 47673, 47702, 47732, 47761, 47791, 47821, 47850, 47880, 47909, 47939, 47969, 47998, 48028, 48057, 48087, 48115, 48133, 48163, 48192, 48222, 48251, 48281, 48311, 48340, 48370, 48399, 48429, 48459, 48488, 48518, 48547, 48577, 48607, 48636, 48666, 48695, 48725, 48755, 48784, 48814, 48843, 48873, 48903, 48932, 48962, 48991, 49021, 49049, 49067, 49097, 49126, 49156, 49185, 49215, 49245, 49274, 49304, 49333, 49363, 49393, 49422, 49452, 49481, 49511, 49541, 49570, 49600, 49629, 49659, 49689, 49718, 49748, 49777, 49807, 49837, 49866, 49896, 49925, 49955, 49983, 50001, 50031, 50060, 50090, 50119, 50149, 50179, 50208, 50238, 50267, 50297, 50327, 50356, 50386, 50415, 50445, 50475, 50504, 50534, 50563, 50593, 50623, 50652, 50682, 50711, 50741, 50771, 50800, 50830, 50859, 50889, 50917, 50935, 50965, 50994, 51024, 51053, 51083, 51113, 51142, 51172, 51201, 51231] : List Nat)[i]?.getD 0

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
