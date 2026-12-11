import CommitGolfCandidate.GradedFusion.FusionUpperSites

namespace GradedFusion.Upper
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open CommitGolfCandidate CommitGolfCandidate.F64
open TwoPermutationPrototype.RV64.C3P (cpc)
set_option Elab.async false
set_option maxHeartbeats 200000
set_option maxRecDepth 20000
attribute [local irreducible] execute ArtifactEncoding.decode

attribute [local irreducible] CommitGolf.Artifact.submission GradedReferenceImage.submission trialWord refWord

private theorem ruleStep {i : Nat} {s t : MachineState} {op : Instr}
    (hs : Live s) (bnd : i ≤ 262071) (p : s.pc = cpc i) (ok : checkedOp i op = true)
    (st : ordinaryStep s (.base op) = some t) : Live t := by
  delta checkedOp at ok
  by_cases hc : callsHard i = true
  · rw [ite_eq_left hc] at ok
    split at ok <;> try contradiction
    rename_i imm
    have v := Bool.and_eq_true_iff.mp ok
    rw [stepState st]
    apply Or.inr
    change atWord inside (s.pc + signExtend21 imm) = true ∧ returnOK (s.pc+4) = true
    rw [p]; exact v
  · rw [ite_eq_right hc] at ok
    by_cases hr : i=260770
    · rw [ite_eq_left hr] at ok
      have inst : op = .JALR .x0 .x1 0#12 := of_decide_eq_true ok
      subst op
      have g : guarded i=true := hr ▸ (by decide : guarded 260770=true)
      have ret := hasReturn hs p bnd g
      rw [stepState st]
      exact Or.inl (return_target s ret)
    · rw [ite_eq_right hr] at ok
      by_cases hg : guarded i=true
      · rw [ite_eq_left hg] at ok
        obtain ⟨keep,edge⟩ := Bool.and_eq_true_iff.mp ok
        apply Or.inr
        constructor
        · apply edge_ordinary (P:=atWord inside) (op:=op) _ st
          simpa only [p] using edge
        · rw [linkUnchanged keep st]; exact hasReturn hs p bnd hg
      · rw [ite_eq_right hg] at ok
        apply Or.inl
        apply edge_ordinary (P:=atWord unguarded) (op:=op) _ st
        simpa only [p] using ok

private theorem ruleCall {i : Nat} {s t : MachineState} (hs : Live s) (bnd : i ≤ 262071)
    (p : s.pc=cpc i) (ok : checkedOp i .ECALL = true) (next : t.pc=s.pc+4)
    (keep : t.getReg .x1 = s.getReg .x1) : Live t := by
  delta checkedOp at ok
  by_cases hc : callsHard i=true
  · simp [hc] at ok
  · rw [ite_eq_right hc] at ok
    by_cases hr : i=260770
    · simp [hr] at ok
    · rw [ite_eq_right hr] at ok
      by_cases hg : guarded i=true
      · rw [ite_eq_left hg] at ok
        apply Or.inr
        constructor
        · rw [next,p]; exact (Bool.and_eq_true_iff.mp ok).2
        · rw [keep]; exact hasReturn hs p bnd hg
      · rw [ite_eq_right hg] at ok; apply Or.inl; rw [next,p]; exact ok

theorem upperConfined (checked : ∀ n, n<14494 → goodAt (upperIndex n)=true) : Confined trialCommit referenceCommit Live := by
  constructor
  · intro s hs
    obtain ⟨i,live,bnd,p⟩ := atIndex s hs
    by_cases last : i=262071
    · subst i; exact (beyondTrial s p).trans (beyondRef s p).symm
    · obtain ⟨op,a,b,_⟩ := evidence checked s i p live (by omega)
      exact a.trans b.symm
  · intro s instr t hs hf st
    obtain ⟨i,live,bnd,p⟩ := atIndex s hs
    by_cases last : i=262071
    · subst i
      have impossible : (none : Option Instruction) = some instr := (beyondTrial s p).symm.trans hf
      cases impossible
    obtain ⟨op,a,_,ok⟩ := evidence checked s i p live (by omega)
    have e : instr = .base op := Option.some.inj (hf.symm.trans a)
    exact ruleStep hs bnd p ok (e ▸ st)
  · intro s hs hf t next regs
    obtain ⟨i,live,bnd,p⟩ := atIndex s hs
    by_cases last : i=262071
    · subst i
      have impossible : (none : Option Instruction) = some (.base .ECALL) := (beyondTrial s p).symm.trans hf
      cases impossible
    obtain ⟨op,a,_,ok⟩ := evidence checked s i p live (by omega)
    have e : op = .ECALL := Instruction.base.inj (Option.some.inj (a.symm.trans hf))
    exact ruleCall hs bnd p (e ▸ ok) next (regs .x1)

theorem upperContinuation (checked : ∀ n, n<14494 → goodAt (upperIndex n)=true) (fuel : Nat) (s : MachineState) (p : s.pc = cpc 40995) (coins : Bool) :
    execute trialCommit fuel s coins = execute referenceCommit fuel s coins := by
  have initial : atWord unguarded s.pc = true := by rw [p]; decide +kernel
  exact (upperConfined checked).run coins fuel s (show Live s from Or.inl initial)

end GradedFusion.Upper
