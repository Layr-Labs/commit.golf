import CommitGolfCandidate.ReconstructedYHidingDirect
import CommitGolfCandidate.ReconstructedHidingTranscript

/-! # From the Y honest view on widened salts to the direct 120-bit view

`yHonestView build` reads 128-bit salt tapes, but the commitment only ever widens 120-bit salts
(`HidingTape.widenTape`), and the Y leaf uses their low 120 bits. On widened tapes it is the direct
120-bit view `YHiding.honestView (yBuild build)`, whose builder widens the opened salts itself. -/

namespace CommitGolfCandidate.Reconstruction.HidingTable
open CommitGolf OracleComp TwoPermutationPrototype.Sampling HidingTape

/-- The 120-bit builder that widens the opened salts and then runs `build`. -/
def yBuild (build : TranscriptBuilder) : YHiding.TranscriptBuilder120 :=
  fun compress positions opened tape => build compress positions (fun i => (opened i).setWidth 128) tape

theorem y_view_widen (build : TranscriptBuilder) (compress : Compression) (p : BiPermutation Block)
    (message : Message) (positions : Positions) (salts : PrivateSalts) :
    yHonestView build compress p message positions (widenTape salts) =
      YHiding.honestView (yBuild build) compress p message positions salts := by
  have narrow (i : Index) : ((salts i).setWidth 128).setWidth 120 = salts i := by
    rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
  unfold yHonestView YHiding.honestView yBuild yFullLeafDigests YHiding.digest widenTape
  simp only [narrow]

theorem y_observe_widen {State Output : Type} {openingSize : Nat}
    (adversary : Hiding.HidingAdversary State Output openingSize) (build : TranscriptBuilder)
    (compress : Compression) (challenge : Hiding.HidingChallenge State openingSize) (which : Bool)
    (p : BiPermutation Block) (salts : PrivateSalts) :
    observeTranscriptView adversary (yHonestView build) compress challenge which p (widenTape salts) =
      YHiding.observeTranscriptView120 adversary (YHiding.honestView (yBuild build)) compress challenge
        which p salts := by
  unfold observeTranscriptView YHiding.observeTranscriptView120
  simp only [y_view_widen]

end CommitGolfCandidate.Reconstruction.HidingTable
