import CommitGolfCandidate.GradedFusion.FusionOpenSites
import CommitGolfCandidate.GradedFusion.FusionWindow
import CommitGolfCandidate.GradedReference.Image

/- The candidate resumes the graded opener at word 1. Its trailing padding
   differs from the shorter graded image. Words 5,009–5,011 load HALT and exit. -/
namespace GradedFusion.Opening
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate CommitGolfCandidate.F64
open CommitGolfCandidate.F64.GradedRebuild (trialOpening openFetch trialOpenWord)
open TwoPermutationPrototype.RV64.C3P (cpc cpc_next)
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 35000
attribute [local irreducible] execute ArtifactEncoding.decode

abbrev referenceOpening := GradedReferenceImage.submission.image .opening
def writerRegion (p : Word) : Bool :=
  decide (4100 ≤ p.toNat ∧ p.toNat < 24136 ∧ p.toNat%4=0)

theorem indexOf {s : MachineState} (h : writerRegion s.pc = true) :
    ∃ i, 1 ≤ i ∧ i < 5010 ∧ s.pc = cpc i := by
  simp only [writerRegion,decide_eq_true_eq] at h
  refine ⟨(s.pc.toNat-4096)/4,by omega,by omega,?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [cpc,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem regionAt (i : Nat) (lo : 1 ≤ i) (hi : i < 5010) : writerRegion (cpc i) = true := by
  simp only [writerRegion,cpc,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 4096+4*i < 2^64 by omega),decide_eq_true_eq]
  omega

def referenceOpenWord (i : Nat) : BitVec 32 :=
  if h : i < 5012 then GradedReferenceImage.openingCode.get 32 ⟨i,h⟩ else 0

private theorem equalWords : ∀ i : Fin 5011, trialOpenWord (1+i.val) = referenceOpenWord (1+i.val) := by
  decide +kernel

private def edge (i : Nat) : Bool := match TwoPermutationPrototype.RV64.Manifest.decodeBase (trialOpenWord i) with
  | some op => admissibleEdge writerRegion (cpc i) op
  | none => false

private theorem allEdges : ∀ i : Fin 5008, edge (1+i.val) = true := by decide +kernel

theorem writerFetch (i : Nat) (lo : 1 ≤ i) (hi : i < 5012) (s : MachineState) (p : s.pc = cpc i) :
    fetch trialOpening s = fetch referenceOpening s := by
  have eq := equalWords ⟨i-1,by omega⟩
  rw [show 1+(i-1)=i by omega] at eq
  rw [openFetch (by omega) p, eq, referenceOpenWord,dite_eq_left hi]
  exact (BSites.fetchedAt GradedReferenceImage.openingCode referenceOpening rfl hi s p (by decide)).symm

theorem interior (i : Nat) (lo : 1 ≤ i) (hi : i < 5009) (s : MachineState) (p : s.pc = cpc i) :
    ∃ op, fetch trialOpening s = some (.base op) ∧ admissibleEdge writerRegion s.pc op = true := by
  have h := allEdges ⟨i-1,by omega⟩
  rw [show 1+(i-1) = i by omega,edge] at h
  cases d : TwoPermutationPrototype.RV64.Manifest.decodeBase (trialOpenWord i) with
  | none => simp [d] at h
  | some op =>
    refine ⟨op,?_,by rw [p]; simpa only [d] using h⟩
    rw [openFetch (by omega) p]
    unfold TwoPermutationPrototype.RV64.Manifest.decodeBase at d
    cases v : decodeInstruction (trialOpenWord i) with
    | none => simp [v] at d
    | some x => cases x <;> simp_all

theorem haltSetup : decodeInstruction (trialOpenWord 5009) = some (.base (.ADDI .x5 .x0 1)) := by decide +kernel
theorem haltValue : decodeInstruction (trialOpenWord 5010) = some (.base (.ADDI .x10 .x0 0)) := by decide +kernel
theorem haltWord : decodeInstruction (trialOpenWord 5011) = some (.base .ECALL) := by decide +kernel

end GradedFusion.Opening
