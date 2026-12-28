import CommitGolf.Parameters
namespace CommitGolfCandidate.Chained.BinaryMachine
open CommitGolf

set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def rowBlock (j : Nat) : Nat := min 2 (j / 42)
abbrev rowHit (j : Nat) := j=41 ∨ j=83 ∨ j=127
def rowStride (j : Nat) := if j=127 then 4096 else 3840
def mark (p : Prop) [Decidable p] := if p then 1 else 0
def moves (k : Nat) :=
  mark ((k+1)%16=0) + mark (rowHit (k%128)) + mark ((k+1)%64=0)
def leadCount (j : Nat) := j / 16 + rowBlock j + j / 64

theorem moves_mod (k : Nat) : moves (k % 128) = moves k := by
  unfold moves
  rw [Nat.mod_mod,show (k%128+1)%16=(k+1)%16 by omega,show (k%128+1)%64=(k+1)%64 by omega]

/-- The last trip skips the jump. The three cursor moves still execute. -/
def tailCount (k : Nat) : Nat :=
  if (k + 1) % 128 = 0 then
    if k + 1 = LENGTH then 4 else 5
  else moves k

def controlPrefix (k : Nat) : Nat :=
  15 * (k / 128) + leadCount (k % 128) - (if k = LENGTH then 1 else 0)
def leafSteps (k n : Nat) : Nat := 12 * n + (controlPrefix (k + n) - controlPrefix k)
def leafCycles (k n : Nat) : Nat := 40 * n + (controlPrefix (k + n) - controlPrefix k)
def leafPC (k : Nat) : Nat := 4126 + (12 * (k % 128) + leadCount (k % 128))

theorem local_step (t : Nat) (ht : t < 127) :
    leadCount (t + 1) = leadCount t + moves t := by
  have closed : ∀ j : Fin 127, leadCount (j.val + 1) = leadCount j.val + moves j.val := by
    decide +kernel
  exact closed ⟨t,ht⟩

private theorem prefix_step (k : Nat) (hk : k < LENGTH) :
    controlPrefix (k + 1) = controlPrefix k + tailCount k := by
  have hk' : k < 16777216 := hk
  have notK : k ≠ LENGTH := Nat.ne_of_lt hk
  by_cases boundary : k % 128 = 127
  · have z : (k+1)%128=0:=by omega
    have q : (k+1)/128=k/128+1:=by omega
    rw [controlPrefix,controlPrefix,tailCount,z,if_pos rfl,q,boundary,if_neg notK,
        show leadCount 127=10 by decide,show leadCount 0=0 by decide]
    by_cases last:k+1=LENGTH <;> simp only [last,ite_true,ite_false] <;> omega
  · have lt : k % 128 < 127 := by omega
    have mod1 : (k + 1) % 128 = k % 128 + 1 := by omega
    have div0 : (k + 1) / 128 = k / 128 := by omega
    have notLast : k + 1 ≠ LENGTH := by change k+1≠16777216;omega
    have nz : (k+1)%128 ≠ 0 := by omega
    rw [controlPrefix,controlPrefix,tailCount,if_neg nz,if_neg notLast,if_neg notK,div0,mod1,
        local_step _ lt,moves_mod,Nat.sub_zero,Nat.sub_zero,Nat.add_assoc]

private theorem prefix_le (k n : Nat) (room : k + n ≤ LENGTH) :
    controlPrefix k ≤ controlPrefix (k + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, prefix_step _ (by omega)]
    exact (ih (by omega)).trans (Nat.le_add_right _ _)

def controls (k n : Nat) : Nat := controlPrefix (k + n) - controlPrefix k

theorem controls_succ (k n : Nat) (room : k + (n + 1) ≤ LENGTH) :
    controls k (n + 1) = tailCount k + controls (k + 1) n := by
  have inc := prefix_step k (by omega)
  have hi := prefix_le (k + 1) n (by omega)
  unfold controls
  rw [show k + (n + 1) = (k + 1) + n by omega]
  omega

theorem leaf_pc_slot (k : Nat) : leafPC k + 12 ≤ 5673 := by
  have h : ∀ j : Fin 128,4126 + (12*j.val+leadCount j.val)+12≤5673 := by decide +kernel
  exact h ⟨k%128,Nat.mod_lt _ (by decide)⟩

theorem leaf_totals :
    leafSteps 0 LENGTH = 203292671 ∧ leafCycles 0 LENGTH = 673054719 := by
  decide

end CommitGolfCandidate.Chained.BinaryMachine
