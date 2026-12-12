import CommitGolfCandidate.GradedFusion.FusionEmptyRun

namespace GradedFusion.Opening
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate CommitGolfCandidate.F64
open CommitGolfCandidate.F64.GradedRebuild (trialOpening openFetch trialOpenWord)
open TwoPermutationPrototype.RV64.C3P (cpc)
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 20000
attribute [local irreducible] execute readBuffer ArtifactEncoding.decode

private theorem zeroProof (s : Submission) (e : Execution) (len : e.state.getReg .x11 = 0) : s.readProof e=[] := by
  unfold Submission.readProof
  rw [len]
  split <;> rfl

private theorem fixedEmpty (s : Submission) (o : Oracle) (p : OracleComp World Execution) (t : MachineState)
    (len : t.getReg .x11 = 0) (run : o.run p = pure (⟨.success,t,14,0⟩,0)) :
    fixedOracleRun o (s.readProof <$> p) = pure [] := by
  rw [fixed_oracle_run_map,fixedOracleRun,run,map_pure,map_pure]
  exact congrArg (fun v : Proof => (Pure.pure v : ProbComp Proof))
    (zeroProof s (⟨.success,t,14,0⟩ : Execution) len)

private theorem allFuel (reader : Submission) (o : Oracle) (s : MachineState) (p : s.pc = cpc 0)
    (z : s.getReg .x16 = 0) (budget : Nat) (room : 14 ≤ budget) :
    fixedOracleRun o (reader.readProof <$> execute trialOpening budget s true) = pure [] := by
  obtain ⟨t,len,run⟩ := emptyMachine o s p z (budget-14)
  rw [show 14+(budget-14)=budget by omega] at run
  exact fixedEmpty reader o _ t len run

private theorem startingPC (s : Submission) (td : BitVec (8*s.sizes.trapdoor)) (P : Positions) :
    (s.initialState .opening (td,P)).pc = cpc 0 := rfl

private theorem startingCount (s : Submission) (td : BitVec (8*s.sizes.trapdoor)) (P : Positions) :
    (s.initialState .opening (td,P)).getReg .x16 = BitVec.ofNat 64 P.card := rfl

private theorem emptyFor (reader : Submission) (img : reader.image .opening = trialOpening)
    (room : 14 ≤ reader.steps .opening) (o : Oracle) (td : BitVec (8*reader.sizes.trapdoor))
    (P : Positions) (zero : P.card=0) : fixedOracleRun o (reader.scheme.opening td P) = pure [] := by
  have reg : (reader.initialState .opening (td,P)).getReg .x16 = 0 := by
    rw [startingCount,zero]; rfl
  change fixedOracleRun o (reader.readProof <$> execute (reader.image .opening) (reader.steps .opening)
    (reader.initialState .opening (td,P)) true) = _
  rw [img]
  exact allFuel reader o _ (startingPC reader td P) reg _ room

theorem emptyProof (o : Oracle) (td : TD) (P : Positions) (zero : P.card=0) :
    fixedOracleRun o (CommitGolf.Artifact.submission.scheme.opening td P) = pure [] :=
  emptyFor CommitGolf.Artifact.submission rfl (by change 14 ≤ 17179934720; decide) o td P zero

end GradedFusion.Opening
