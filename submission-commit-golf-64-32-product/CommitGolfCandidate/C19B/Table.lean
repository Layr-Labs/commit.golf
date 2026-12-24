import CommitGolfCandidate.C19B.Intervals
import CommitGolf.Artifact

/-! Local verification conditions for acyclic portions of the C18 checker. -/
namespace C19B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxRecDepth 8192

abbrev image := Artifact.submission.image .check
def At (p : Nat) (s : MachineState) : Prop := s.pc.toNat = 4096 + 4*p

def code (p : Nat) : Option Instruction :=
  if h : p < 14349 then decodeInstruction (Artifact.checkCode.get 32 ⟨p,h⟩) else none

def instr (p : Nat) : Option Instr := match code p with
  | some (.base i) => some i
  | _ => none

theorem fetched {s : MachineState} {p : Nat} {i : Instr} (hp : At p s)
    (hi : instr p = some i) : fetch image s = some (.base i) := by
  have hc : code p = some (.base i) := by
    unfold instr at hi
    split at hi
    · rename_i j e; cases hi; exact e
    · contradiction
  unfold code at hc
  split at hc
  · rename_i h
    unfold At at hp
    unfold fetch
    have look : (ArtifactEncoding.decode 32 Artifact.checkCode)[p]? =
        some (Artifact.checkCode.get 32 ⟨p,h⟩) := by
      simp only [ArtifactEncoding.decode, List.getElem?_ofFn, h, ↓reduceDIte]
    simp only [image, Artifact.submission, hp, show 4096 ≤ 4096+4*p ∧ (4096+4*p)%4=0 by omega,
      show (4096 + 4*p - 4096) / 4 = p by omega, look]
    exact hc
  · contradiction

structure Block where
  first : Nat
  stop : Nat
  keep : List Reg
  pre : Nat → AState
  weight : Nat → Nat

def Block.time (b : Block) (p : Nat) :=
  if b.stop = 5272 ∧ p ≤ 5249 then 5250 - p else b.stop - p

def edge (b : Block) (p fee : Nat) (q : Nat × AState) : Bool :=
  if q.1 = 5313 then decide (fee = 0) else
    decide (b.first ≤ q.1 ∧ q.1 ≤ b.stop ∧ b.time q.1 < b.time p ∧
      b.weight q.1 + fee ≤ b.weight p) && ale q.2 (b.pre q.1)

def validEff (b : Block) (p : Nat) (u : AStep) : Bool :=
  writeOK u.write && b.keep.all (fun r => decide (u.dest ≠ some r)) &&
    u.succs.all (edge b p 0)

def isCall : Instr → Bool | .ECALL => true | _ => false
def isByte : Instr → Bool | .SB .. => true | _ => false
def sbSafe (a : AState) (rs1 : Reg) (off : BitVec 12) : Bool :=
  writeOK (some (iAddC (rv a rs1) (sx12 off), 1))

def row (b : Block) (p : Nat) : Bool :=
  match instr p with
  | none => false
  | some i =>
    if isCall i then writeOK (some (rv (b.pre p) .x12,200)) && edge b p 1 (p+1,b.pre p)
    else match i with
    | .SB rs1 _ off => edge b p (if sbSafe (b.pre p) rs1 off then 0 else 1) (p+1,b.pre p)
    | _ => match absStep p (b.pre p) i with
      | some u => validEff b p u
      | none => false

def Valid (b : Block) : Prop :=
  b.stop ≤ 14349 ∧ b.weight b.stop = 0 ∧
  ∀ p, b.first ≤ p → p < b.stop → row b p = true

def rows (b : Block) (p : Nat) : Nat → Bool
  | 0 => true
  | n+1 => row b p && rows b (p+1) n

theorem rows_spec (b : Block) (p n : Nat) (h : rows b p n = true) :
    ∀ j, p ≤ j → j < p + n → row b j = true := by
  induction n generalizing p with
  | zero => intros; omega
  | succ n ih =>
    rw [rows, Bool.and_eq_true] at h
    intro j h₁ h₂
    by_cases e : p = j
    · exact e ▸ h.1
    · exact ih _ h.2 _ (by omega) (by omega)

theorem rows_join {b : Block} {p m n : Nat}
    (a : rows b p m = true) (d : rows b (p+m) n = true) :
    rows b p (m+n) = true := by
  induction m generalizing p with
  | zero => simpa using d
  | succ m ih =>
    rw [rows, Bool.and_eq_true] at a
    rw [Nat.succ_add, rows, a.1, Bool.true_and]
    exact ih a.2 (by rw [show p+1+m=p+m.succ by omega]; exact d)

end C19B
