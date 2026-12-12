import CommitGolfCandidate.GradedFusion.FusionMacro
import CommitGolfCandidate.F64BBottomLaw

namespace GradedFusion
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate CommitGolfCandidate.F64
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.RV64.C3P
open TwoPermutationPrototype.Sampling
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
attribute [local irreducible] execute ArtifactEncoding.decode List.range List.mapM

private theorem firstWord : decodeInstruction (trialWord 0) = some (.base (.JAL .x0 41088)) := by decide +kernel

theorem setupDet (o : Oracle) (s : MachineState) (pc : s.pc = cpc 0) :
    DetRun o trialCommit s 20 (Entry.runOpsC (s.setPC (cpc 10272)) Entry.ops) 20 0 := by
  let t := s.setPC (cpc 10272)
  have jump : DetRun o trialCommit s 1 t 1 0 := by
    apply DetRun.step1 (instr := .base (.JAL .x0 41088))
    · exact (trialFetch (by decide) pc).trans firstWord
    · change some (s.setPC (s.pc + signExtend21 41088)) = some t
      rw [pc]; rfl
  have old : DetRun o donorCommit t 19 (Entry.runOpsC t Entry.ops) 19 0 :=
    DetRun.ofSegment o (Entry.executeHeader donorCommit 10272 t rfl BEntry.headerSource)
  have header : DetRun o trialCommit t 19 (Entry.runOpsC t Entry.ops) 19 0 := by
    apply detFromCut
    rw [← headerCut 10272 19 (by decide) (by decide) t rfl]
    exact detCut old
  exact jump.trans header

private theorem initialCongr (x y : Submission) (msg : Message)
    (l : x.layout = y.layout) (z : x.sizes = y.sizes)
    (d : (x.image .commit).data = (y.image .commit).data) :
    x.initialState .commit msg = y.initialState .commit msg := by
  cases x with
  | mk sx lx fx tx =>
    cases y with
    | mk sy ly fy ty =>
      change lx = ly at l
      change sx = sy at z
      subst ly; subst sy
      change (fx .commit).data = (fy .commit).data at d
      simp only [Submission.initialState, Submission.inputBuffers, Riscv.dataBase, d] <;> rfl

private theorem initialEq (msg : Message) :
    CommitGolf.Artifact.submission.initialState .commit msg = machineB.initialState .commit msg := by
  apply initialCongr
  · exact Eq.trans (rfl : CommitGolf.Artifact.submission.layout = ⟨4096,4294971392,4294971424,8187289632,8321507424,12616474720⟩) rfl
  · exact Eq.trans (rfl : CommitGolf.Artifact.submission.sizes = ⟨3892318208,8388615680⟩) rfl
  · change ArtifactEncoding.decode 8 CommitGolf.Artifact.commitData = ArtifactEncoding.decode 8 F64BImage.commitData
    rfl

theorem trialSetup (o : Oracle) (msg : Message) :
    DetRun o trialCommit (CommitGolf.Artifact.submission.initialState .commit msg) 20 (BBottom.setupState msg) 20 0 := by
  exact Eq.mpr (congrArg (fun s => DetRun o trialCommit s 20 (BBottom.setupState msg) 20 0) (initialEq msg))
    (setupDet o (machineB.initialState .commit msg) rfl)

end GradedFusion
