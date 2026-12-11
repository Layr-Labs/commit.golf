import CommitGolfCandidate.GradedFusion.FusionControl

namespace GradedFusion.Upper
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open CommitGolfCandidate CommitGolfCandidate.F64
open TwoPermutationPrototype.RV64.C3P (cpc)
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
attribute [local irreducible] execute ArtifactEncoding.decode

def Live (s : MachineState) := atWord unguarded s.pc = true ∨
  atWord inside s.pc = true ∧ returnOK (s.getReg .x1) = true

theorem freeInside (p : Word) (free : atWord unguarded p = true) : atWord inside p = true := by
  simpa [atWord,inside,Bool.and_eq_true] using
    (show (4096 ≤ p.toNat ∧ p.toNat%4=0) ∧ (unguarded ((p.toNat-4096)/4)=true ∨ guarded ((p.toNat-4096)/4)=true) from
      ⟨(Bool.and_eq_true_iff.mp free).1 |> of_decide_eq_true, Or.inl (Bool.and_eq_true_iff.mp free).2⟩)

theorem atIndex (s : MachineState) (live : Live s) :
    ∃ i, inside i=true ∧ i ≤ 262071 ∧ s.pc = cpc i := by
  have situated : atWord inside s.pc=true := live.elim (freeInside _) And.left
  obtain ⟨align,region⟩ := Bool.and_eq_true_iff.mp situated
  have a : 4096 ≤ s.pc.toNat ∧ s.pc.toNat%4=0 := of_decide_eq_true align
  let i := (s.pc.toNat-4096)/4
  have b : i ≤ 262071 := by
    change inside i = true at region
    simp [inside,unguarded,guarded] at region
    omega
  refine ⟨i,region,b,?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [cpc,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  dsimp [i]; omega

theorem pcGuard (i : Nat) (bound : i ≤ 262071) (g : guarded i=true) :
    atWord unguarded (cpc i) = false := by
  simp [guarded] at g
  simp [atWord,unguarded,cpc,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 4096+4*i < 2^64 by omega)] <;> omega

theorem hasReturn {s : MachineState} {i : Nat} (live : Live s) (p : s.pc = cpc i)
    (bound : i ≤ 262071) (g : guarded i=true) : returnOK (s.getReg .x1)=true := by
  rcases live with free | known
  · rw [p,pcGuard i bound g] at free; contradiction
  · exact known.2

theorem evidence (checked : ∀ n, n<14494 → goodAt (upperIndex n)=true) (s : MachineState) (i : Nat) (p : s.pc=cpc i) (live : inside i=true) (bound : i<262071) :
    ∃ op, fetch trialCommit s = some (.base op) ∧ fetch referenceCommit s = some (.base op) ∧ checkedOp i op = true := by
  obtain ⟨n,hn,eq⟩ := indexCovers i live bound
  have good := checked n hn
  rw [eq,goodAt] at good
  obtain ⟨word,check⟩ := Bool.and_eq_true_iff.mp good
  have same := eq_of_beq word
  cases d : TwoPermutationPrototype.RV64.Manifest.decodeBase (trialWord i) with
  | none => simp [d] at check
  | some op =>
    have decoded : decodeInstruction (trialWord i) = some (.base op) := by
      unfold TwoPermutationPrototype.RV64.Manifest.decodeBase at d
      cases v : decodeInstruction (trialWord i) with
      | none => simp [v] at d
      | some x => cases x <;> simp_all
    refine ⟨op,(trialFetch bound p).trans decoded,?_,by simpa only [d] using check⟩
    rw [BSites.fetchedAt GradedReferenceImage.commitCode referenceCommit rfl bound s p (by decide),←decoded,same,
      refWord,dite_eq_left bound]

theorem beyond (im : Image) (len : im.code.length=262071) (s : MachineState) (pc : s.pc=cpc 262071) :
    fetch im s = none := by
  have a : s.pc.toNat = 1052380 := by rw [pc]; rfl
  rw [fetch,a,ite_eq_left (by decide)]
  change (match im.code[262071]? with | some w => decodeInstruction w | none => none) = none
  rw [List.getElem?_eq_none (by omega : im.code.length ≤ 262071)]

theorem beyondTrial (s : MachineState) (p : s.pc=cpc 262071) : fetch trialCommit s = none := by
  apply beyond _ _ s p
  exact ArtifactEncoding.length_decode 32 CommitGolf.Artifact.commitCode

theorem beyondRef (s : MachineState) (p : s.pc=cpc 262071) : fetch referenceCommit s = none := by
  apply beyond _ _ s p
  exact ArtifactEncoding.length_decode 32 GradedReferenceImage.commitCode

theorem stepState {s t : MachineState} {op : Instr}
    (step : ordinaryStep s (.base op)=some t) : t=execInstrBr s op := by
  cases op <;> simp only [ordinaryStep] at step <;> first | contradiction | (split at step <;> simp_all)

theorem linkUnchanged {s t : MachineState} {op : Instr}
    (keep : preservesLink op=true) (step : ordinaryStep s (.base op)=some t) :
    t.getReg .x1 = s.getReg .x1 := by
  have eq := stepState step
  subst t
  cases op <;> simp only [preservesLink,decide_eq_true_eq] at keep <;> try contradiction
  all_goals first | rfl |
    (simp only [execInstrBr,MachineState.getReg_setPC,TwoPermutationPrototype.Opening.getReg_setReg,
      keep,false_and,ite_false]) |
    (simp only [execInstrBr]; split <;> rfl)
  all_goals split <;> rfl

theorem return_target (s : MachineState) (r : returnOK (s.getReg .x1)=true) :
    atWord unguarded (((s.getReg .x1 + signExtend12 (0#12)) &&& ~~~(1#64))) = true := by
  simp [returnOK] at r
  rcases r with (((a|a)|a)|a)|a <;> rw [a] <;> decide +kernel

end GradedFusion.Upper
