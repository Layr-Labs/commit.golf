import CommitGolfCandidate.C19B.Table

/-! Exact word access and periodicity of the three unrolled commit passes. -/
namespace C19B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000


namespace Prover
abbrev img := Artifact.submission.image .commit

def word (p : Nat) : BitVec 32 :=
  if h : p < 260868 then Artifact.commitCode.get 32 ⟨p,h⟩ else 0

def read (p : Nat) : Instr :=
  match decodeInstruction (word p) with
  | some (.base i) => i
  | _ => .NOP

theorem fetch_at {s : MachineState} {p : Nat} (h : At p s) (lt : p < 260868)
    (valid : read p ≠ .NOP) : fetch img s = some (.base (read p)) := by
  have look : (ArtifactEncoding.decode 32 Artifact.commitCode)[p]? = some (word p) := by
    simp only [ArtifactEncoding.decode,List.getElem?_ofFn,lt,↓reduceDIte,word]
  unfold At at h
  simp only [fetch,img,Artifact.submission,h,show 4096 ≤ 4096+4*p ∧ (4096+4*p)%4=0 by omega,
    show (4096+4*p-4096)/4=p by omega,look]
  unfold read at valid ⊢
  split at valid <;> simp_all

def tileOK (base size p : Nat) := decide (word p = word (base+(p-base)%size))
def repeatWords (base size p : Nat) : Nat → Bool
  | 0 => true
  | n+1 => tileOK base size p && repeatWords base size (p+1) n

theorem repeatWords_get {base size p n : Nat} (ok : repeatWords base size p n = true) :
    ∀ j, p ≤ j → j < p+n → word j = word (base+(j-base)%size) := by
  induction n generalizing p with
  | zero => intros; omega
  | succ n ih =>
    rw [repeatWords, Bool.and_eq_true] at ok
    intro j lo hi
    by_cases eq : j = p
    · subst j; exact of_decide_eq_true ok.1
    exact ih ok.2 j (by omega) (by omega)

theorem repeatWords_append {base size p m n : Nat} (h : repeatWords base size p m = true)
    (k : repeatWords base size (p+m) n = true) : repeatWords base size p (m+n) = true := by
  induction m generalizing p with
  | zero => simpa using k
  | succ m ih =>
    rw [repeatWords,Bool.and_eq_true] at h
    rw [Nat.succ_add,repeatWords,h.1,Bool.true_and]
    exact ih h.2 (by rw [show p+1+m=p+m.succ by omega]; exact k)

def Periodic (start len n : Nat) : Prop :=
  ∀ j, j ≤ n → ∀ i, i < len → read (start+len*j+i) = read (start+i)

theorem periodic {p len n : Nat} (h : repeatWords p len p (len*(n+1)) = true) :
    Periodic p len n := by
  intro j hj i hi
  have r := repeatWords_get h (p+len*j+i) (by omega) (by
    have := Nat.mul_le_mul_left len hj
    rw [Nat.mul_succ]; omega)
  rw [show p+len*j+i-p=i+len*j by omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi] at r
  unfold read; rw [r]

end Prover
end C19B
