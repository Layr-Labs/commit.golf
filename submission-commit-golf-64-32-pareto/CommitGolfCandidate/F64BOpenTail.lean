import CommitGolfCandidate.F64BOpenInput

namespace CommitGolfCandidate.F64.BOpening
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.PackedOpening
open TwoPermutationPrototype.PackedOpening.Prepass TwoPermutationPrototype.PackedCertificate
open TwoPermutationPrototype.RV64.C3P (pInput pLeaves replyW)
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option autoImplicit false
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode

theorem accountRebuild {im : Image} (rebuild : RebuildLaw .B im)
    (o : Oracle) (ps : Positions) (pre : MachineState) (entry : RebuildEntry .B ps pre) (fuel : Nat) :
    fixedOracleRun o (execute im ((11+249*ps.card)+fuel) pre true) =
      (fun e : Execution => e.charge (11+686*ps.card) (62*ps.card)) <$>
        fixedOracleRun o (execute im fuel (rebuild.finish o ps pre) true) := by
  unfold fixedOracleRun
  rw [rebuild.run o ps pre fuel entry, map_bind]
  simp only [map_pure, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]

theorem initialCount (s : Submission) (td : s.scheme.Trapdoor) (ps : Positions) :
    (s.initialState .opening (td,ps)).getReg .x16 = BitVec.ofNat 64 ps.card := rfl

theorem donorTail (s : Submission) (abi : OpeningABI s) (o : Oracle)
    (td : BitVec (8*s.sizes.trapdoor)) (ps : Positions) (pos : 0<ps.card) (post : MachineState)
    (fixed : Rebuilt .B (parent .B o.compression) ps
      ((setupPrefix (s.initialState .opening (td,ps)) 12).setPC (pc 12697)) post) :
    ∃ P : MachineState,
      fixedOracleRun o (prePass ps.card (preIdx ps) (ghost post)) = pure P ∧
      PreEnd (setupPrefix (s.initialState .opening (trapdoorOf s post, ps)) 12) ps.card (preIdx ps)
        (honestYs o (memoryView (setupPrefix (s.initialState .opening (trapdoorOf s post, ps)) 12)) (preIdx ps)) P ∧
      ∃ final : MachineState,
        (∀ surplus coins, execute openingImage (restSteps ps (proofFromTrapdoor (s:=s) (trapdoorOf s P) ps).length + surplus) P coins =
          pure ⟨.success, final, restCost ps (proofFromTrapdoor (s:=s) (trapdoorOf s P) ps).length, 0⟩) ∧
        RestWire s (trapdoorOf s P) ps final := by
  have gr := ghostReady s abi.toOpeningLayout td ps pos (parent .B o.compression) post fixed
  obtain ⟨P, pFixed, pEnded⟩ := prepass_fixed o (ghost post) ps.card (preIdx ps) gr
  have vEnd := transferEnd s abi.toOpeningLayout td ps pos (parent .B o.compression) post P fixed _ pEnded
  rw [transferHonestYs s abi.toOpeningLayout td ps pos _ post fixed o] at vEnd
  exact ⟨P, pFixed, vEnd, opening_rest_run (execute_records_from_step execute_record) s abi
    (trapdoorOf s P) ps pos P
    (prepass_boundary s abi (trapdoorOf s post) ps pos _ P vEnd)
    (prepass_marks s abi.toOpeningLayout abi.image (trapdoorOf s post) ps pos _ P vEnd)
    (prepass_pad s abi (trapdoorOf s post) ps pos _ P vEnd)
    (prepass_count s (trapdoorOf s post) ps pos _ P vEnd)⟩

end CommitGolfCandidate.F64.BOpening
