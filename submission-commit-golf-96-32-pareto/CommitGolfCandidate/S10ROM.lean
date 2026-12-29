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

def rowSite (i : Nat) := ([21146, 21502, 21866, 22244, 22609, 22985, 23363, 23715, 24105, 24461, 24825, 25203, 25568, 25944, 26322, 26674, 27064, 27420, 27784, 28162, 28527, 28903, 29281, 29633, 30023, 30379, 30743, 31121, 31486, 31862, 32240, 32592, 32982, 33338, 33702, 34080, 34445, 34821, 35199, 35551, 35941, 36297, 36661, 37039, 37404, 37780, 38158, 38510, 38900, 39256, 39620, 39998, 40363, 40739, 41117, 41469, 41859, 42215, 42579, 42957, 43322, 43698, 44076, 44428, 44818] : List Nat)[i]?.getD 0
def capSite (i : Nat) := ([44824, 44834, 44857, 44878, 44901, 44924, 44945, 44968, 44989, 45012, 45035, 45056, 45079, 45100, 45123, 45146, 45167, 45190, 45211, 45234, 45257, 45278, 45301, 45324, 45345, 45368, 45389, 45412, 45435, 45456, 45479, 45500, 45523, 45546, 45567, 45592, 45613, 45636, 45659, 45680, 45703, 45724, 45747, 45770, 45791, 45814, 45837, 45858, 45881, 45902, 45925, 45948, 45969, 45992, 46013, 46036, 46059, 46080, 46103, 46124, 46147, 46170, 46191, 46214, 46236, 46246, 46269, 46290, 46313, 46336, 46359, 46382, 46403, 46426, 46449, 46470, 46493, 46514, 46537, 46560, 46581, 46604, 46625, 46648, 46671, 46692, 46715, 46738, 46759, 46782, 46803, 46826, 46849, 46870, 46893, 46914, 46937, 46960, 46981, 47004, 47025, 47048, 47071, 47092, 47115, 47138, 47161, 47184, 47205, 47228, 47251, 47272, 47295, 47316, 47339, 47362, 47383, 47406, 47427, 47450, 47473, 47494, 47517, 47538, 47561, 47584, 47605, 47628, 47650, 47660, 47683, 47704, 47727, 47750, 47771, 47794, 47815, 47838, 47861, 47882, 47907, 47928, 47951, 47974, 47995, 48018, 48039, 48062, 48085, 48106, 48129, 48152, 48173, 48196, 48217, 48240, 48263, 48284, 48307, 48328, 48351, 48374, 48395, 48418, 48439, 48462, 48485, 48506, 48529, 48550, 48573, 48597] : List Nat)[i]?.getD 0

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
