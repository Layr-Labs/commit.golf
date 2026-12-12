import CommitGolfCandidate.GradedFusion.FusionPass
import CommitGolfCandidate.GradedFusion.FusionConfinement
import CommitGolfCandidate.GradedReference.Image

namespace GradedFusion.Upper
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open CommitGolfCandidate CommitGolfCandidate.F64
open TwoPermutationPrototype.RV64.C3P (cpc)
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

abbrev referenceCommit := GradedReferenceImage.submission.image .commit
def refWord (i : Nat) : BitVec 32 :=
  if h : i < 262071 then GradedReferenceImage.commitCode.get 32 ⟨i,h⟩ else 0

def unguarded (i : Nat) : Bool := decide ((40989 ≤ i ∧ i < 53280) ∨
  (258579 ≤ i ∧ i < 260095) ∨ (262060 ≤ i ∧ i ≤ 262071))
def guarded (i : Nat) : Bool := decide (260095 ≤ i ∧ i < 260771)
def inside (i : Nat) : Bool := unguarded i || guarded i
def atWord (f : Nat → Bool) (p : Word) : Bool :=
  decide (4096 ≤ p.toNat ∧ p.toNat%4=0) && f ((p.toNat-4096)/4)
def returnOK (p : Word) : Bool :=
  p == cpc 260063 || p == cpc 260070 || p == cpc 260077 || p == cpc 260084 || p == cpc 260091
def callsHard (i : Nat) : Bool := i==260062 || i==260069 || i==260076 || i==260083 || i==260090

def preservesLink : Instr → Bool
  | .ADDI r .. | .ANDI r .. | .LWU r .. => decide (r ≠ .x1)
  | .SH .. | .SW .. | .BNE .. | .ECALL => true
  | _ => false

def checkedOp (i : Nat) (op : Instr) : Bool :=
  if callsHard i then
    match op with
    | .JAL .x1 v => atWord inside (cpc i + signExtend21 v) && returnOK (cpc i+4)
    | _ => false
  else if i = 260770 then decide (op = .JALR .x0 .x1 0#12)
  else if guarded i then
    preservesLink op && admissibleEdge (atWord inside) (cpc i) op
  else admissibleEdge (atWord unguarded) (cpc i) op

def goodAt (i : Nat) : Bool :=
  trialWord i == refWord i && match TwoPermutationPrototype.RV64.Manifest.decodeBase (trialWord i) with
    | some op => checkedOp i op
    | none => false

def upperIndex (n : Nat) := if n < 12291 then 40989+n
  else if n < 14483 then 258579+(n-12291) else 262060+(n-14483)

def tileOK (n : Nat) := ∀ j : Fin 64, 64*n+j.val < 14494 → goodAt (upperIndex (64*n+j.val)) = true
instance (n : Nat) : Decidable (tileOK n) := by unfold tileOK; infer_instance

theorem indexCovers (i : Nat) (live : inside i=true) (bound : i<262071) :
    ∃ n < 14494, upperIndex n=i := by
  simp [inside,unguarded,guarded] at live
  rcases live with (a|b|c)|d
  · exact ⟨i-40989,by omega,by simp [upperIndex,show i-40989 < 12291 by omega] <;> omega⟩
  · refine ⟨12291+(i-258579),by omega,?_⟩
    simp [upperIndex,show ¬12291+(i-258579) < 12291 by omega,show 12291+(i-258579) < 14483 by omega] <;> omega
  · refine ⟨14483+(i-262060),by omega,?_⟩
    simp [upperIndex,show ¬14483+(i-262060)<12291 by omega,show ¬14483+(i-262060)<14483 by omega] <;> omega
  · refine ⟨12291+(i-258579),by omega,?_⟩
    simp [upperIndex,show ¬12291+(i-258579) < 12291 by omega,show 12291+(i-258579) < 14483 by omega] <;> omega

end GradedFusion.Upper
