import CommitGolfCandidate.F64Edges
import CommitGolfCandidate.F64BTemplate

namespace CommitGolfCandidate.F64.BOpen
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 TwoPermutationPrototype.RV64
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
attribute [local irreducible] ArtifactEncoding.decode

def inside (p : Word) : Bool :=
  decide (4148 ≤ p.toNat ∧ p.toNat < 54884 ∧ p.toNat%4=0)

def old (i : Nat) := if h : i<12697 then F64BDonor.openingCode.get 32 ⟨i,h⟩ else 0
def newWord (i : Nat) := if h : i<12960 then F64BImage.openingCode.get 32 ⟨i,h⟩ else 0

def valid (n : Nat) : Bool :=
  let w:=old n
  w==newWord n && match Manifest.decodeBase w with
    | some op => admissibleEdge inside (BitVec.ofNat 64 (4096+4*n)) op
    | none => false

def tileOK (t : Nat) : Prop := ∀ j : Fin 128, let n:=13+128*t+j.val; n<12697 → valid n=true
instance (t : Nat) : Decidable (tileOK t) := by unfold tileOK;infer_instance

theorem indexOf {s : MachineState} (h : inside s.pc=true) :
    ∃ n, 13≤n ∧ n<12697 ∧ BSites.site n s := by
  simp only [inside,decide_eq_true_eq] at h
  refine ⟨(s.pc.toNat-4096)/4,by omega,by omega,?_⟩
  unfold BSites.site
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem fetchedOld {n : Nat} {s : MachineState} (hn : n<12697) (ip : BSites.site n s) :
    fetch (F64BDonor.submission.image .opening) s=decodeInstruction (old n) := by
  rw [old,dif_pos hn]
  have hc : (F64BDonor.submission.image .opening).code=ArtifactEncoding.decode 32 F64BDonor.openingCode := rfl
  exact BSites.fetchedAt F64BDonor.openingCode _ hc hn s ip (by decide)

theorem fetchedNew {n : Nat} {s : MachineState} (hn : n<12960) (ip : BSites.site n s) :
    fetch (F64BImage.submission.image .opening) s=decodeInstruction (newWord n) := by
  rw [newWord,dif_pos hn]
  have hc : (F64BImage.submission.image .opening).code=ArtifactEncoding.decode 32 F64BImage.openingCode := rfl
  exact BSites.fetchedAt F64BImage.openingCode _ hc hn s ip (by decide)

theorem application (verified : ∀ n,13≤n → n<12697 → valid n=true) :
    Locality (F64BDonor.submission.image .opening) (F64BImage.submission.image .opening) (fun pc=>inside pc=true) := by
  have info (s : MachineState) (h : inside s.pc=true) :
      ∃ op : Instr, fetch (F64BDonor.submission.image .opening) s=some (.base op) ∧
        fetch (F64BImage.submission.image .opening) s=some (.base op) ∧ admissibleEdge inside s.pc op=true := by
    obtain ⟨n,lo,hi,ip⟩:=indexOf h
    have v:=Bool.and_eq_true_iff.mp (verified n lo hi)
    have ew : old n=newWord n := eq_of_beq v.1
    have x:=v.2
    cases hd : Manifest.decodeBase (old n) with
    | none => simp [hd] at x
    | some op =>
      have code : decodeInstruction (old n)=some (.base op) := by
        unfold Manifest.decodeBase at hd
        cases z : decodeInstruction (old n) with
        | none => simp [z] at hd
        | some k => cases k <;> simp_all
      exact ⟨op,(fetchedOld hi ip).trans code,by rw [fetchedNew (by omega) ip,←ew,code],
        by change s.pc=BitVec.ofNat 64 (4096+4*n) at ip; rw [ip]; simpa only [hd] using x⟩
  constructor
  · intro s hs;obtain ⟨_,a,b,_⟩:=info s hs;exact a.trans b.symm
  · intro s i t hs hf step
    obtain ⟨op,a,_,v⟩:=info s hs
    have h:=Option.some.inj (hf.symm.trans a)
    subst i;exact edge_ordinary v step
  · intro s hs hf
    obtain ⟨op,a,_,v⟩:=info s hs
    rw [hf] at a;cases a;exact v

end CommitGolfCandidate.F64.BOpen
