import CommitGolfCandidate.GradedFusion.FusionOpener
import CommitGolfCandidate.GradedFusion.FusionVirtualTools
import CommitGolfCandidate.GradedReference.Image

namespace GradedFusion.Opening
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open CommitGolfCandidate CommitGolfCandidate.F64 TwoPermutationPrototype.RV64
open TwoPermutationPrototype.PackedOpening
open TwoPermutationPrototype.PackedOpening.Prepass
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 18000
attribute [local irreducible] execute readBuffer ArtifactEncoding.decode

def virtualTD (t : MachineState) : TD := trapdoorOf CommitGolf.Artifact.submission t
abbrev referenceInit (td : TD) (ps : Positions) := GradedReferenceImage.submission.initialState .opening (td,ps)

private theorem startupByData (z : Sizes) (l : Layout) (a b : Program → Image)
    (ka kb : Program → Nat) (d : (a .opening).data = (b .opening).data)
    (td : BitVec (8*z.trapdoor)) (ps : Positions) :
    (⟨z,l,a,ka⟩ : Submission).initialState .opening (td,ps) =
      (⟨z,l,b,kb⟩ : Submission).initialState .opening (td,ps) := by
  simp only [Submission.initialState,Submission.inputBuffers,Riscv.dataBase,d] <;> rfl

theorem sameInitial (td : TD) (ps : Positions) : init td ps = referenceInit td ps := by
  have d : (CommitGolf.Artifact.submission.image .opening).data = (GradedReferenceImage.submission.image .opening).data := by
    change ArtifactEncoding.decode 8 CommitGolf.Artifact.openingData = ArtifactEncoding.decode 8 GradedReferenceImage.openingData
    rfl
  exact startupByData CommitGolf.Artifact.submission.sizes CommitGolf.Artifact.submission.layout _ _
    CommitGolf.Artifact.submission.steps GradedReferenceImage.submission.steps d td ps

/-- Every aligned word the RV64 can address matches a freshly loaded graded
    opening on the repaired trapdoor. This includes the sorted indices, scratch
    space, and the proof output area, for every legal nonempty batch. -/
theorem virtualWriterMemory (o : Oracle) (td : TD) (ps : Positions) (t : MachineState)
    (fixed : Rebuilt .B (parent .B o.compression) ps (savedState (init td ps)) t) :
    ∀ w < 2^33, memoryView (writerState t) w = memoryView (donorHead (referenceInit (virtualTD t) ps)) w := by
  let S := CommitGolf.Artifact.submission
  have layout : TwoPermutationPrototype.Opening.OpeningLayout S := ⟨rfl,rfl,rfl,rfl⟩
  intro w bounded
  rw [← sameInitial]
  have post : memoryView (writerState t) w = memoryView t w := congrFun (C3Leaves.memoryView_congr (writerMemory t)) w
  have head : memoryView (donorHead (init (virtualTD t) ps)) w = memoryView (init (virtualTD t) ps) w := rfl
  rw [post,head]
  by_cases isTD : TDw ≤ w ∧ w+1 ≤ TDw+TwoPermutationPrototype.Opening.trapdoorBytes/8
  · exact (opening_input_word S layout t ps w isTD.1 isTD.2).symm
  · have outside : 8*w+8 ≤ tdBase ∨ tdBase+tdBytes ≤ 8*w := by
      change ¬(536871428≤w ∧ w+1≤536871428+3892318208/8) at isTD
      unfold tdBase tdBytes; omega
    have pre : memoryView (savedState (init td ps)) w = memoryView (init td ps) w :=
      congrFun (C3Leaves.memoryView_congr (savedRegisters _).2.1) w
    exact (GradedMemory.framedWord fixed w bounded outside).trans
      (pre.trans (GradedMemory.outsideWord S layout td (virtualTD t) ps w bounded outside))

private theorem setRegRegs (s t : MachineState) (r : Reg) (v : Word) (h : s.regs = t.regs) :
    (s.setReg r v).regs = (t.setReg r v).regs := by
  cases r <;> simp only [MachineState.setReg,h]

private theorem startupRegs (s : Submission) (a b : BitVec (8*s.sizes.trapdoor)) (ps : Positions) :
    (s.initialState .opening (a,ps)).regs = (s.initialState .opening (b,ps)).regs := by
  simp only [Submission.initialState,inputCount,inputProofLength]
  repeat' apply setRegRegs
  rfl

private theorem headUsesRegs (s t : MachineState) (h : s.regs=t.regs) (r : Reg) :
    (donorHead s).getReg r = (donorHead t).getReg r := by
  have allRegs (v : Reg) : s.getReg v = t.getReg v := by
    cases v <;> simp only [MachineState.getReg,h]
  simp only [donorHead,mov,execInstrBr,MachineState.getReg_setPC,
    TwoPermutationPrototype.Opening.getReg_setReg,allRegs]

private theorem headRegIndependent (s : Submission) (a b : BitVec (8*s.sizes.trapdoor)) (ps : Positions) (r : Reg) :
    (donorHead (s.initialState .opening (a,ps))).getReg r =
      (donorHead (s.initialState .opening (b,ps))).getReg r := by
  exact headUsesRegs _ _ (startupRegs s a b ps) r

theorem virtualWriterRegs (o : Oracle) (td : TD) (ps : Positions) (t : MachineState)
    (fixed : Rebuilt .B (parent .B o.compression) ps (savedState (init td ps)) t) :
    ∀ r, (writerState t).getReg r = (donorHead (referenceInit (virtualTD t) ps)).getReg r := by
  intro r
  calc
    _ = (donorHead (init td ps)).getReg r := restoredABI td ps o t fixed r
    _ = (donorHead (init (virtualTD t) ps)).getReg r :=
      headRegIndependent CommitGolf.Artifact.submission td (virtualTD t) ps r
    _ = _ := congrArg (fun st => (donorHead st).getReg r) (sameInitial (virtualTD t) ps)

end GradedFusion.Opening
