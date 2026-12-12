import CommitGolfCandidate.GradedFusion.FusionWriterSites

namespace GradedFusion.Opening
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate CommitGolfCandidate.F64
open CommitGolfCandidate.F64.GradedRebuild (trialOpening openFetch trialOpenWord)
open TwoPermutationPrototype.RV64.C3P (cpc cpc_next)
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 35000
attribute [local irreducible] execute ArtifactEncoding.decode

def writerLive (s : MachineState) : Prop := writerRegion s.pc = true ∨
  (s.pc = cpc 5010 ∨ s.pc = cpc 5011) ∧ s.getReg .x5 = 1

theorem writerLiveEq (coins : Bool) : ∀ n (s : MachineState), writerLive s →
    execute trialOpening n s coins = execute referenceOpening n s coins := by
  intro n
  induction n with
  | zero => intro s _; simp only [execute]
  | succ n ih =>
    intro s live
    rcases live with reg | ⟨p,halt⟩
    · obtain ⟨i,lo,hi,p⟩ := indexOf reg
      have same := writerFetch i lo (by omega) s p
      by_cases last : i=5009
      · subst i
        let t := execInstrBr s (.ADDI .x5 .x0 1)
        have hf := (openFetch (by decide) p).trans haltSetup
        have st : ordinaryStep s (.base (.ADDI .x5 .x0 1)) = some t := rfl
        have next : writerLive t := Or.inr ⟨Or.inl (by change s.pc + 4 = _; rw [p]; rfl),rfl⟩
        rw [execute_ordinary_step _ _ _ _ _ _ hf st,execute_ordinary_step _ _ _ _ _ _ (same.symm.trans hf) st,ih _ next]
      · obtain ⟨op,enc,allowed⟩ := interior i lo (by omega) s p
        apply stepEq _ _ _ n coins same
        · intro code t f ht
          rw [enc] at f; cases f
          exact ih t (Or.inl (edge_ordinary allowed ht))
        · intro t h
          apply ih t (Or.inl ?_)
          rw [h,p,cpc_next]; exact regionAt _ (by omega) (by omega)
    · rcases p with p | p
      · have same := writerFetch _ (by decide) (by decide) s p
        let t := execInstrBr s (.ADDI .x10 .x0 0)
        have hf := (openFetch (by decide) p).trans haltValue
        have st : ordinaryStep s (.base (.ADDI .x10 .x0 0)) = some t := rfl
        have next : writerLive t := Or.inr ⟨Or.inr (by change s.pc+4=_; rw [p]; rfl),halt⟩
        rw [execute_ordinary_step _ _ _ _ _ _ hf st,execute_ordinary_step _ _ _ _ _ _ (same.symm.trans hf) st,ih _ next]
      · have same := writerFetch _ (by decide) (by decide) s p
        have hf := (openFetch (by decide) p).trans haltWord
        simp only [execute,←same,hf,halt,ite_eq_right (by decide : (1 : Word) ≠ 0),ite_true]

theorem writerContinuation (fuel : Nat) (s : MachineState) (p : s.pc = cpc 1) (coins : Bool) :
    execute trialOpening fuel s coins = execute referenceOpening fuel s coins :=
  writerLiveEq coins fuel s (Or.inl (p ▸ regionAt 1 (by decide) (by decide)))

end GradedFusion.Opening
