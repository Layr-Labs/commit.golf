import CommitGolfCandidate.F64BEmptyImage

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

theorem sameSuccess (s : Submission) (c op : Image) (e : Execution) :
    (program s c op).openingSucceeded e = s.openingSucceeded e := rfl

theorem sameProof (s : Submission) (c op : Image) (e : Execution) :
    (program s c op).readProof e = s.readProof e := rfl

theorem emptyRun (o : Oracle) (td : donorB.scheme.Trapdoor) (ps : Positions) (empty : ps.card = 0) :
    ∃ res : Execution,
      fixedOracleRun o (machineB.run .opening (td, ps)) = pure res ∧
      res.exit = .success ∧ machineB.openingSucceeded res = true ∧
      res.oracleCalls = publicCalls ps ∧ machineB.readProof res = [] := by
  obtain ⟨res, h, ex, suc, count, wire⟩ := oldEmpty donorB paired_opening_abi o td ps empty
  exact ⟨res, (congrArg (fixedOracleRun o) (emptyPrograms td ps empty)).trans h, ex,
    (sameSuccess donorB (F64BImage.submission.image .commit) (F64BImage.submission.image .opening) res).trans suc,
    count, (sameProof donorB (F64BImage.submission.image .commit) (F64BImage.submission.image .opening) res).trans wire⟩

end CommitGolfCandidate.F64.BOpening
