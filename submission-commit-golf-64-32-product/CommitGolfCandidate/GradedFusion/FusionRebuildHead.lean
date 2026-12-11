import CommitGolfCandidate.GradedFusion.FusionOpenSites
import CommitGolfCandidate.F64OpenProgram
import CommitGolfCandidate.F64Straight

namespace CommitGolfCandidate.F64.GradedRebuild
open CommitGolfCandidate.F64.OpenProgram
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype.RV64.C3P (cpc)
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 1600000
attribute [local irreducible] execute readBuffer writeBits

theorem startB (o : Oracle) (ps : Positions) (s : MachineState) (entry : RebuildEntry .B ps s) :
    let t:=Straight.states s (header .B) 10
    DetRun o (CommitGolf.Artifact.submission.image .opening) s 10 t 10 0 ∧ t.pc=pc 12707 ∧ t.mem=s.mem ∧
    t.getReg .x14=8187289632 ∧ t.getReg .x17=BitVec.ofNat 64 ps.card ∧ t.getReg .x5=0 ∧
    t.getReg .x13=0 ∧ t.getReg .x11=64 ∧ t.getReg .x30=200 ∧ t.getReg .x31=4831843072 := by
  intro t
  have source:=entry.idx
  have count:=entry.count
  have start : s.pc=pc 12697 :=entry.next
  have fetched : ∀ j (h : j<(header .B).length),
      fetch (CommitGolf.Artifact.submission.image .opening) (Straight.states s (header .B) j)=some (.base (header .B)[j]) := by
    intro j h
    change j<10 at h
    have ip : (Straight.states s (header .B) j).pc=pc (12697+j) := by
      interval_cases j <;> simp [Straight.states,header,idxReg,execInstrBr,pc] at * <;> rw [start] <;> rfl
    have atOp:=trialFetchB j (by omega) _ ip
    interval_cases j <;> exact atOp
  have run := Straight.linear o (CommitGolf.Artifact.submission.image .opening) s (header .B) fetched (by
    intro j hj;change j<10 at hj;interval_cases j <;> rfl)
  refine ⟨run,?_,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · change s.pc+4+4+4+4+4+4+4+4+4+4=pc 12707
    rw [start];rfl
  all_goals simp only [t,Straight.states,header,idxReg,List.take,List.foldl,execInstrBr,
    TwoPermutationPrototype.Opening.getReg_setReg,MachineState.getReg_setPC,reduceCtorEq,
    false_and,true_and,ne_eq,not_false_eq_true,ite_true,ite_false,and_self,entry.count,show signExtend12 0 = 0#64 by rfl,BitVec.add_zero] <;>
    first | exact source | exact count | rfl

end CommitGolfCandidate.F64.GradedRebuild
