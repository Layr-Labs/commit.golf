import CommitGolfCandidate.GradedFusion.FusionOpenSeed
import CommitGolfCandidate.GradedReference.C8Load

namespace GradedFusion.Opening
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate CommitGolfCandidate.F64
open CommitGolfCandidate.F64.GradedRebuild (trialOpening)
open TwoPermutationPrototype.RV64.C3P (cpc)
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 20000
attribute [local irreducible] execute readBuffer ArtifactEncoding.decode

theorem seedSim (o : Oracle) (td : TD) (P : Positions) (t : MachineState)
    (ok : Rebuilt .B (parent .B o.compression) P (savedState (init td P)) t) :
    GradedParent.C7.Sim (writerSeed (writerState t)) (GradedParent.C8.oa0 (virtualTD t) P) := by
  have old := GradedParent.C8.osim0 (virtualTD t) P
  exact ⟨fun r => (seedRegs o td P t ok r).trans (old.1 r),
    fun w hw => (seedMemory o td P t ok w hw).trans (old.2 w hw)⟩

theorem referenceWord (o : Oracle) (td : TD) (P : Positions) (t : MachineState)
    (ok : Rebuilt .B (parent .B o.compression) P (savedState (init td P)) t)
    (w : Nat) (hw : w<2^33) : GradedTwoPermutation.RV64.memoryView (GradedParent.C8.ost0 (virtualTD t) P) w =
      TwoPermutationPrototype.RV64.memoryView t w := by
  have mem : (writerSeed (writerState t)).mem = t.mem := rfl
  have ref := seedMemory o td P t ok w hw
  exact ref.symm.trans (congrFun (TwoPermutationPrototype.RV64.C3Leaves.memoryView_congr mem) w)

end GradedFusion.Opening
