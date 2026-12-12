import CommitGolfCandidate.F64DonorEmpty

namespace CommitGolfCandidate.F64.BOpening
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.PackedOpening
open TwoPermutationPrototype.PackedOpening.Prepass TwoPermutationPrototype.PackedCertificate
open TwoPermutationPrototype.RV64.C3P (pInput pLeaves replyW)
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 130000
set_option pp.maxSteps 900
set_option autoImplicit false
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode setupPrefix proofFromTrapdoor trapdoorOf honestYs

theorem startPC (s : Submission) (td : s.scheme.Trapdoor) (ps : Positions) :
    (s.initialState .opening (td,ps)).pc = 4096 := rfl

theorem runAt (s : Submission) (td : s.scheme.Trapdoor) (ps : Positions)
    (im : Image) (fuel : Nat) (st : MachineState)
    (imageEq : s.image .opening=im) (fuelEq : s.steps .opening=fuel)
    (initEq : s.initialState .opening (td,ps)=st) :
    s.run .opening (td,ps)=execute im fuel st true := by
  rw [openingExecution, imageEq, fuelEq, initEq]

theorem emptyPrograms (td : donorB.scheme.Trapdoor) (ps : Positions) (empty : ps.card=0) :
    machineB.run .opening (td, ps) = donorB.run .opening (td, ps) := by
  let init := donorB.initialState .opening (td,ps)
  have hx16 : init.getReg .x16 = 0#64 :=
    (initialOpeningCount donorB td ps).trans (congrArg (BitVec.ofNat 64) empty)
  have newRun := runAt machineB td ps (F64BImage.submission.image .opening) (3+17179934717) init
    rfl rfl (initOpenEq td ps)
  have oldRun := runAt donorB td ps openingImage (3+17179934717) init delivered_opening_image rfl rfl
  exact newRun.trans ((BOpen.emptyEq init (startPC donorB td ps) hx16 17179934717).trans oldRun.symm)

end CommitGolfCandidate.F64.BOpening
