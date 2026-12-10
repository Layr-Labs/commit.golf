import CommitGolfCandidate.F64BOpenNonempty

namespace CommitGolfCandidate.F64.BOpening
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.PackedOpening TwoPermutationPrototype.Sampling
open TwoPermutationPrototype.PackedOpening.Prepass TwoPermutationPrototype.PackedCertificate
open TwoPermutationPrototype.RV64.C3P (pInput pLeaves replyW)
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 240000
set_option pp.maxSteps 900
set_option autoImplicit false
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode setupPrefix proofFromTrapdoor trapdoorOf honestYs

private structure Result (o : Oracle) (td : machineB.scheme.Trapdoor) (ps : Positions) (e : Execution) : Prop where
  run : fixedOracleRun o (machineB.run .opening (td,ps)) = pure e
  exit : e.exit = .success
  success : machineB.openingSucceeded e = true
  calls : e.oracleCalls = publicCalls ps
  batch : ps.card=BATCH → e.cycles ≤ 179802 ∧ (machineB.readProof e).length ≤ 67489
  proof : ∀ m salts, Stored referenceB o m salts td → machineB.readProof e = (view referenceB o m ps salts).2

private theorem emptyView (o : Oracle) (m : Message) (salts : CompleteSaltTape) :
    (view referenceB o m ∅ salts).2 = [] := by
  simp [view, referenceB, c3pHonestView, Hybrid.wireBuilder, Hybrid.wireProof, Hybrid.builder, frontierProof, BATCH]

private theorem resultExists (rebuild : RebuildLaw .B (F64BImage.submission.image .opening))
    (o : Oracle) (td : machineB.scheme.Trapdoor) (ps : Positions) : ∃ e, Result o td ps e := by
  by_cases empty : ps.card=0
  · obtain ⟨e,run,ex,suc,calls,bytes⟩ := emptyRun o td ps empty
    refine ⟨e, run, ex, suc, calls, ?_, ?_⟩
    · intro batch; have size : ps.card=128 := batch; omega
    · intro m salts _
      have he := Finset.card_eq_zero.mp empty
      exact bytes.trans ((congrArg (fun pos => (view referenceB o m pos salts).2) he).trans (emptyView o m salts)).symm
  · have pos := Nat.pos_of_ne_zero empty
    obtain ⟨post,P,e,run,rebuilt,vEnd,ex,suc,calls,batch,bytes⟩ := nonemptyRun rebuild o td ps pos
    refine ⟨e, run, ex, suc, calls, batch, ?_⟩
    intro m salts stored
    apply bytes.trans
    have storedPre : Stored referenceB o m salts
        (readBuffer ((setupPrefix (donorB.initialState .opening (td,ps)) 12).setPC (pc 12697)) tdBase tdBytes) := by
      rw [inputTrapdoorEq td ps pos]; exact stored
    have nodes : ∀ n, BReader.readable ps n →
        readBuffer post (8 * treeWord n) 32 = Hybrid.heap o.compression (pLeaves o m salts) n := by
      intro n hn
      have eq := repairedNodes storedPre rebuilt n hn
      rw [show 8*treeWord n = tdBase+32*n by unfold tdBase treeWord; omega]
      exact eq
    have reps := repliesWords storedPre rebuilt
    simp only [trapdoorOf] at vEnd
    obtain ⟨tI,tM,tS⟩ := trapdoorPrime donorB paired_opening_abi o m salts post ps nodes reps pos P vEnd
    change Hybrid.wireProof ps (proofFromTrapdoor (s:=donorB) (trapdoorOf donorB P) ps) =
      Hybrid.wireProof ps (Hybrid.builder o.compression ps (fun i => salts i.val) (pLeaves o m salts)).2
    exact congrArg (Hybrid.wireProof ps)
      (BReader.proof_from_trapdoor_on donorB (trapdoorOf donorB P) ps o.compression (pLeaves o m salts) salts tI tM tS)

private theorem valueInSupport {α : Type} (o : Oracle) (x : OracleComp World α) (p : α × Nat) (a : α)
    (inRun : p ∈ support (o.run x)) (fixed : fixedOracleRun o x = pure a) : p.1 = a := by
  have h : p.1 ∈ support (fixedOracleRun o x) := by
    unfold fixedOracleRun
    rw [support_map]
    exact ⟨p,inRun,rfl⟩
  rwa [fixed, support_pure, Set.mem_singleton_iff] at h

noncomputable def fromRebuild (rebuild : RebuildLaw .B (F64BImage.submission.image .opening)) :
    OpeningLaw referenceB machineB 179802 67489 where
  finish o td ps := (resultExists rebuild o td ps).choose
  run o td ps := (resultExists rebuild o td ps).choose_spec.run
  resources o td ps p hp := by
    obtain ⟨e, facts⟩ := resultExists rebuild o td ps
    have eq := valueInSupport o _ p e hp facts.run
    rw [eq]
    exact ⟨facts.exit, facts.success, facts.calls, facts.batch⟩
  wire o m salts td ps stored := (resultExists rebuild o td ps).choose_spec.proof m salts stored

end CommitGolfCandidate.F64.BOpening
