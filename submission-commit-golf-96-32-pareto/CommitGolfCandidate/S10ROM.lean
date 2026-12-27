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

def rowSite (i : Nat) := ([21147, 21472, 21855, 22236, 22620, 23003, 23372, 23755, 24150, 24475, 24858, 25239, 25623, 26006, 26375, 26758, 27153, 27478, 27861, 28242, 28626, 29009, 29378, 29761, 30156, 30481, 30864, 31245, 31629, 32012, 32381, 32764, 33159, 33484, 33867, 34248, 34632, 35015, 35384, 35767, 36162, 36487, 36870, 37251, 37635, 38018, 38387, 38770, 39165, 39490, 39873, 40254, 40638, 41021, 41390, 41773, 42168, 42493, 42876, 43257, 43641, 44024, 44393, 44776, 45171] : List Nat)[i]?.getD 0
def capSite (i : Nat) := ([45177, 45188, 45212, 45234, 45258, 45282, 45304, 45328, 45350, 45374, 45398, 45420, 45444, 45466, 45490, 45514, 45536, 45560, 45582, 45606, 45630, 45652, 45676, 45700, 45722, 45746, 45768, 45792, 45816, 45838, 45862, 45884, 45908, 45932, 45954, 45980, 46002, 46026, 46050, 46072, 46096, 46118, 46142, 46166, 46188, 46212, 46236, 46258, 46282, 46304, 46328, 46352, 46374, 46398, 46420, 46444, 46468, 46490, 46514, 46536, 46560, 46584, 46606, 46630, 46653, 46664, 46688, 46710, 46734, 46758, 46782, 46806, 46828, 46852, 46876, 46898, 46922, 46944, 46968, 46992, 47014, 47038, 47060, 47084, 47108, 47130, 47154, 47178, 47200, 47224, 47246, 47270, 47294, 47316, 47340, 47362, 47386, 47410, 47432, 47456, 47478, 47502, 47526, 47548, 47572, 47596, 47620, 47644, 47666, 47690, 47714, 47736, 47760, 47782, 47806, 47830, 47852, 47876, 47898, 47922, 47946, 47968, 47992, 48014, 48038, 48062, 48084, 48108, 48131, 48142, 48166, 48188, 48212, 48236, 48258, 48282, 48304, 48328, 48352, 48374, 48400, 48422, 48446, 48470, 48492, 48516, 48538, 48562, 48586, 48608, 48632, 48656, 48678, 48702, 48724, 48748, 48772, 48794, 48818, 48840, 48864, 48888, 48910, 48934, 48956, 48980, 49004, 49026, 49050, 49072, 49096, 49121] : List Nat)[i]?.getD 0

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
