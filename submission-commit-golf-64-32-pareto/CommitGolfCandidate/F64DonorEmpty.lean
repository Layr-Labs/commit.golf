import CommitGolfCandidate.F64BOpenInput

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

theorem openingExecution (s : Submission) (td : s.scheme.Trapdoor) (ps : Positions) :
    s.run .opening (td,ps) = execute (s.image .opening) (s.steps .opening) (s.initialState .opening (td,ps)) true := rfl

theorem initialOpeningCount (s : Submission) (td : s.scheme.Trapdoor) (ps : Positions) :
    (s.initialState .opening (td,ps)).getReg .x16 = BitVec.ofNat 64 ps.card := rfl

private theorem emptyBytes (s : Submission) (td : BitVec (8*s.sizes.trapdoor)) :
    Hybrid.wireProof ∅ (proofFromTrapdoor (s:=s) td ∅) = [] := by
  simp [Hybrid.wireProof, BATCH, proofFromTrapdoor, TwoPermutationPrototype.Sampling.frontierProof, Opening.openingNodes]

theorem oldEmpty (s : Submission) (abi : OpeningABI s) (o : Oracle)
    (td : s.scheme.Trapdoor) (ps : Positions) (empty : ps.card=0) :
    ∃ e : Execution, fixedOracleRun o (s.run .opening (td,ps)) = pure e ∧ e.exit=.success ∧
      s.openingSucceeded e=true ∧ e.oracleCalls=publicCalls ps ∧ s.readProof e=[] := by
  obtain ⟨e, run, wire⟩ := opening_physical_empty s abi td ps empty
  refine ⟨e, ?_, wire.exit, wire.success, ?_, ?_⟩
  · rw [run, fixed_oracle_run_pure]
  · rw [wire.calls, publicCalls, empty, Nat.mul_zero]
  · refine wire.bytes.trans ?_
    have he := Finset.card_eq_zero.mp empty
    subst ps
    exact emptyBytes s td

end CommitGolfCandidate.F64.BOpening
