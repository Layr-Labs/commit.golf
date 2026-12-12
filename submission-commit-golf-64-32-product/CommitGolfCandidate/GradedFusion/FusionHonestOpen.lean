import CommitGolfCandidate.GradedFusion.FusionReader
import CommitGolfCandidate.GradedFusion.FusionLowMeaning
import CommitGolfCandidate.GradedFusion.FusionLoaded
import CommitGolfCandidate.GradedFusion.FusionSeedSim
import CommitGolfCandidate.GradedFusion.FusionSplice
import CommitGolfCandidate.GradedFusion.FusionSeedProof
import CommitGolfCandidate.GradedFusion.FusionCanon

namespace GradedFusion.Honest
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate.F64 GradedFusion.Opening GradedParent.C9 GradedTwoPermutation.RV64
open TwoPermutationPrototype.Sampling (PairWord pairedSaltTape)
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 20000
attribute [local irreducible] execute readBuffer ArtifactEncoding.decode

theorem observedNodes (o : Oracle) (msg : Message) (w : List (List PairWord)) (R : MachineState)
    (high : ∀ n, 0<n → n<524288 → readBuffer R (tdBase+32*n) 32 = realTree o msg w n)
    (reps : ∀ i : Index, readBuffer R (tdBase+replyOffset+200*i.val) 200 =
      reply o msg (pairedSaltTape w.flatten) i)
    (P : Positions) (t : MachineState)
    (fix : Rebuilt .B (parent .B o.compression) P (savedState (init (storedTD R) P)) t) :
    (∀ n, BReader.readable P n → mNode (GradedParent.C8.oM0 (virtualTD t) P) n = realTree o msg w n) ∧
      ∀ i : Index, mReply (GradedParent.C8.oM0 (virtualTD t) P) i = reply o msg (pairedSaltTape w.flatten) i := by
  let td := storedTD R
  have low (n : Nat) (lo : 2^19≤n) (_ : n<LENGTH) :
      heap referenceB o msg (pairedSaltTape w.flatten) n=realTree o msg w n :=
    gradedLowMatches o msg w n (by omega)
  obtain ⟨nodes,replies⟩ := loadedNodes o msg (pairedSaltTape w.flatten) R (realTree o msg w) high low reps P t fix
  constructor
  · intro n read
    exact (readerNode o td P t fix n (readableBound P n read)).trans (nodes n read)
  · intro i
    exact (readerReply o td P t fix i).trans (replies i)

private theorem honestFields (o : Oracle) (msg : Message) (w : List (List PairWord)) (P : Positions)
    (v : GradedParent.C8.TD) (pos : 0 < P.card)
    (reads : ∀ n, BReader.readable P n → mNode (GradedParent.C8.oM0 v P) n = realTree o msg w n)
    (reps : ∀ i : Index, mReply (GradedParent.C8.oM0 v P) i = reply o msg (pairedSaltTape w.flatten) i) :
    GradedParent.C8.Canon v P ∧
      GradedParent.C8.tdProof (mNode (GradedParent.C8.oM0 v P)) (mReply (GradedParent.C8.oM0 v P)) o.permutation.symm P =
        GradedParent.C8.c4Proof (realTree o msg w) P (fun i => (pairedSaltTape w.flatten) i.val) := by
  let salts := pairedSaltTape w.flatten
  let perm := GradedTwoPermutation.Sampling.BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation
  refine ⟨canon_of_readable v P o.compression perm msg salts reads pos,?_⟩
  refine (proofReads _ (realTree o msg w) _ _ P reads).trans ?_
  refine (congrArg (fun r => GradedParent.C8.tdProof (realTree o msg w) r o.permutation.symm P) (funext reps)).trans ?_
  exact GradedParent.C8.tdProof_honest o.compression perm msg salts (realTree o msg w) (reply o msg salts)
    ⟨fun _ _ _ => rfl,fun _ => rfl⟩ P

private theorem openingAsRun (s : Submission) (o : Oracle) (td : BitVec (8*s.sizes.trapdoor)) (P : Positions) :
    GradedParent.fixedOracleRun o (s.scheme.opening td P) = CommitGolfCandidate.fixedOracleRun o
      (s.readProof <$> execute (s.image .opening) (s.steps .opening) (s.initialState .opening (td,P)) true) := rfl

private theorem fromSeed (o : Oracle) (v : GradedParent.C8.TD) (P : Positions)
    (initial restored seed : MachineState) (budget ns cy q tail : Nat) (splitFuel : budget=ns+tail)
    (run : DetRun o GradedRebuild.trialOpening initial ns restored cy q)
    (pc : restored.pc = TwoPermutationPrototype.RV64.C3P.cpc 1)
    (first : execute referenceOpening (1+tail) seed true =
      (do let e ← execute referenceOpening tail restored true; pure (e.charge 1 0)))
    (sim : GradedParent.C7.Sim seed (GradedParent.C8.oa0 v P)) (entry : seed.pc.toNat=4096)
    (enough : GradedParent.C8.oCyc P ≤ 1+tail) (pos : 0 < P.card) (canon : GradedParent.C8.Canon v P) :
    CommitGolfCandidate.fixedOracleRun o (CommitGolf.Artifact.submission.readProof <$>
        execute GradedRebuild.trialOpening budget initial true) =
      pure (GradedParent.C8.tdProof (mNode (GradedParent.C8.oM0 v P)) (mReply (GradedParent.C8.oM0 v P)) o.permutation.symm P) := by
  refine (congrArg (fun n => CommitGolfCandidate.fixedOracleRun o
    (CommitGolf.Artifact.submission.readProof <$> execute GradedRebuild.trialOpening n initial true)) splitFuel).trans ?_
  refine (spliceProof o _ restored seed _ _ _ tail run pc first).trans ?_
  exact fusion_opening_tdProof o v P seed sim entry (1+tail) enough pos canon

private theorem fuelForBatch (n : Nat) (hn : n ≤ 16777216) (cost : Nat) (hc : cost ≤ 7000000000) :
    let tail := 17179934720-(40+249*n)
    17179934720=(40+249*n)+tail ∧ cost ≤ 1+tail := by intro tail; dsimp [tail]; omega

theorem honestNonempty (o : Oracle) (msg : Message) (w : List (List PairWord)) (R : MachineState)
    (high : ∀ n, 0<n → n<524288 → readBuffer R (tdBase+32*n) 32 = realTree o msg w n)
    (replies : ∀ i : Index, readBuffer R (tdBase+replyOffset+200*i.val) 200 =
      reply o msg (pairedSaltTape w.flatten) i)
    (P : Positions) (pos : 0<P.card) :
    let td := storedTD R
    GradedParent.fixedOracleRun o (CommitGolf.Artifact.submission.scheme.opening td P) =
      pure (GradedParent.C8.c4Proof (realTree o msg w) P (fun i => (pairedSaltTape w.flatten) i.val)) := by
  intro td
  obtain ⟨t,run,ok,pc,_,_⟩ := nonemptyPrefix o td P pos
  let tail := 17179934720-(40+249*P.card)
  obtain ⟨fuel,enough⟩ := fuelForBatch _ (GradedParent.C8.cardO_le P) _ (GradedParent.C8.oCyc_le P)
  obtain ⟨reads,reps⟩ := observedNodes o msg w R high replies P t ok
  obtain ⟨canon,bytes⟩ := honestFields o msg w P (virtualTD t) pos reads reps
  have runBytes := fromSeed o (virtualTD t) P (init td P) (writerState t) (writerSeed (writerState t))
    17179934720 _ _ _ tail fuel run pc (referenceFirst _ pc (writerPair o td P t ok) tail)
    (seedSim o td P t ok) rfl enough pos canon
  exact (openingAsRun CommitGolf.Artifact.submission o td P).trans
    (runBytes.trans (congrArg (fun proof : Proof => (pure proof : ProbComp Proof)) bytes))

end GradedFusion.Honest
