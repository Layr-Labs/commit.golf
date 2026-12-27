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

def rowSite (i : Nat) := ([21147, 21472, 21867, 22262, 22658, 23053, 23448, 23843, 24239, 24622, 25005, 25398, 25794, 26189, 26584, 26967, 27363, 27734, 28129, 28524, 28920, 29315, 29708, 30103, 30487, 30870, 31265, 31648, 32044, 32439, 32810, 33205, 33600, 33925, 34320, 34715, 35111, 35506, 35901, 36296, 36692, 37075, 37458, 37851, 38247, 38642, 39037, 39420, 39816, 40187, 40582, 40977, 41373, 41768, 42161, 42556, 42940, 43323, 43718, 44101, 44497, 44892, 45263, 45658, 46053] : List Nat)[i]?.getD 0
def capSite (i : Nat) := ([47051, 47061, 47084, 47105, 47128, 47151, 47172, 47195, 47216, 47239, 47262, 47283, 47306, 47327, 47350, 47373, 47394, 47417, 47438, 47461, 47484, 47505, 47528, 47551, 47572, 47595, 47616, 47639, 47662, 47683, 47706, 47727, 47750, 47773, 47794, 47819, 47840, 47863, 47886, 47907, 47930, 47951, 47974, 47997, 48018, 48041, 48064, 48085, 48108, 48129, 48152, 48175, 48196, 48219, 48240, 48263, 48286, 48307, 48330, 48351, 48374, 48397, 48418, 48441, 48463, 48473, 48496, 48517, 48540, 48563, 48586, 48609, 48630, 48653, 48676, 48697, 48720, 48741, 48764, 48787, 48808, 48831, 48852, 48875, 48898, 48919, 48942, 48965, 48986, 49009, 49030, 49053, 49076, 49097, 49120, 49141, 49164, 49187, 49208, 49231, 49252, 49275, 49298, 49319, 49342, 49365, 49388, 49411, 49432, 49455, 49478, 49499, 49522, 49543, 49566, 49589, 49610, 49633, 49654, 49677, 49700, 49721, 49744, 49765, 49788, 49811, 49832, 49855, 49877, 49887, 49910, 49931, 49954, 49977, 49998, 50021, 50042, 50065, 50088, 50109, 50134, 50155, 50178, 50201, 50222, 50245, 50266, 50289, 50312, 50333, 50356, 50379, 50400, 50423, 50444, 50467, 50490, 50511, 50534, 50555, 50578, 50601, 50622, 50645, 50666, 50689, 50712, 50733, 50756, 50777, 50800, 50824] : List Nat)[i]?.getD 0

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
