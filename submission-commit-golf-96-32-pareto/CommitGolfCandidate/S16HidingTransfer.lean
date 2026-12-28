import CommitGolfCandidate.S16HidingGame

/-! Using `S16Hiding.scheme_hiding` for a machine-derived scheme.

Hiding depends on a scheme only through the distribution of its public
transcript (commitment and proof, trapdoor discarded) under each fixed oracle.
A machine scheme whose transcript is equal in distribution to the abstract
scheme's therefore inherits `scheme_hiding` with the same error and the same
shared query budget. The transcript is `S16.transcript` and the hypothesis of
`machine_hiding_of_words` is `S16.TranscriptLaw`, both from `S16Model`: uniform
pair words, read as a salt tape whose two salts per pair share a midpoint,
followed by `S16.honestView`, the root of the pure tree and its opening.
Hypotheses are stated with `=ᵈ`, which needs no measurable structure on
`Commitment × Proof`. Nothing here is needed for `scheme_hiding` itself. The
opening may call the oracle. Only the law of the pair (commitment, proof) under
each fixed oracle enters. -/
namespace CommitGolfCandidate.S16Hiding
open CommitGolfCandidate.LateHiding

-- Observations retain the discrete measurable structure used by the contract.
local instance transferDiscreteSpace {α : Type} : MeasurableSpace α := ⊤
open CommitGolf OracleComp OracleSpec

attribute [local irreducible] List.finRange List.range

/-- `S16.transcript` with the committed pair taken apart by projections. -/
theorem transcript_eq (scheme : Scheme) (message : Message) (positions : Positions) :
    S16.transcript scheme message positions =
      (do let committed ← scheme.commit message
          let proof ← scheme.opening committed.2 positions
          pure (committed.1, proof)) := rfl

theorem experiment_transcript (scheme : Scheme) {State Output : Type} {openingSize : Nat}
    (adversary : Hiding.HidingAdversary State Output openingSize) (selectSecond : Bool) :
    Hiding.hidingExperiment scheme adversary selectSecond =
      (do let challenge ← adversary.choose
          let shown ← S16.transcript scheme
            (if selectSecond then challenge.message₁ else challenge.message₀) challenge.positions
          adversary.observe challenge.aux shown.1 shown.2) := by
  simp only [Hiding.hidingExperiment, transcript_eq, bind_assoc, pure_bind]

/-- Transcripts equal in distribution under every fixed oracle give hiding
experiments equal in distribution, for every adversary and either selector. -/
theorem experiment_distribution_congr (machine model : Scheme)
    (same : ∀ (oracle : Oracle) (message : Message) (positions : Positions),
      fixedOracleRun oracle (S16.transcript machine message positions) =ᵈ
        fixedOracleRun oracle (S16.transcript model message positions))
    {State Output : Type} {openingSize : Nat}
    (adversary : Hiding.HidingAdversary State Output openingSize) (selectSecond : Bool) :
    Hiding.runHiding (Hiding.hidingExperiment machine adversary selectSecond) =ᵈ
      Hiding.runHiding (Hiding.hidingExperiment model adversary selectSecond) := by
  rw [experiment_transcript, experiment_transcript, run_hiding_fixed, run_hiding_fixed]
  apply EvalDistEq.bind_right
  intro oracle
  rw [run_bind, run_bind]
  apply EvalDistEq.bind_right
  intro challenge
  rw [run_bind, run_bind]
  exact (same oracle _ _).bind_left _

/-- Hiding is a property of the transcript distribution under each fixed oracle. -/
theorem hiding_transfer (machine model : Scheme) (error : Nat → Nat → ℝ)
    (same : ∀ (oracle : Oracle) (message : Message) (positions : Positions),
      fixedOracleRun oracle (S16.transcript machine message positions) =ᵈ
        fixedOracleRun oracle (S16.transcript model message positions))
    (secure : model.Hiding error) : machine.Hiding error := by
  refine ⟨secure.1, ?_⟩
  intro openingSize queryBudget small State Output adversary bounded
  have result := secure.2 openingSize queryBudget small State Output adversary bounded
  have equal (selectSecond : Bool) :=
    (experiment_distribution_congr machine model same adversary selectSecond).evalDist_eq
      (α := Output)
  simpa only [measureTVDist, equal] using result

/-- `S16.honestView` written out: the root of the pure tree on the tape the pair
words give, and that tree's opening. -/
theorem honest_view_eq (oracle : Oracle) (message : Message) (words : S16.Words)
    (positions : Positions) :
    S16.honestView oracle message words positions =
      (Late.node (S16.tree oracle.compression message (unpackTape words)) S16.top 0,
        S16.opening (S16.tree oracle.compression message (unpackTape words))
          (unpackTape words) positions) := rfl

/-- The abstract transcript under a fixed oracle, exactly: the scheme's own coin
draws, then the pure one-pass tree and its opening. -/
theorem model_transcript_run (check : Late.Checker) (oracle : Oracle) (message : Message)
    (positions : Positions) :
    fixedOracleRun oracle (S16.transcript (S16.scheme check) message positions) =
      (fixedOracleRun oracle Late.sampleSalts >>= fun salt =>
        pure (Late.node (S16.tree oracle.compression message salt) S16.top 0,
          S16.opening (S16.tree oracle.compression message salt) salt positions)) := by
  rw [transcript_eq]
  simp only [S16.scheme, bind_assoc, pure_bind]
  rw [run_bind]
  apply bind_congr
  intro salt
  rw [run_tree]
  exact fixed_oracle_run_pure _ _

/-- The abstract transcript under a fixed oracle, in distribution: uniform pair
words, then `S16.honestView`. The abstract scheme satisfies `S16.TranscriptLaw`. -/
theorem model_transcript_words (check : Late.Checker) (oracle : Oracle)
    (message : Message) (positions : Positions) :
    fixedOracleRun oracle (S16.transcript (S16.scheme check) message positions) =ᵈ
      (($ᵗ S16.Words) >>= fun words =>
        (pure (S16.honestView oracle message words positions) : ProbComp (Commitment × Proof))) := by
  rw [model_transcript_run]
  have assoc : ∀ next : Late.SaltTape → ProbComp (Commitment × Proof),
      ((($ᵗ (PairIndex → Late.PairCoins)) >>= fun words =>
        (pure (unpackTape words) : ProbComp Late.SaltTape)) >>= next) =
      (($ᵗ (PairIndex → Late.PairCoins)) >>= fun words => next (unpackTape words)) := by
    intro next
    rw [bind_assoc]
    simp only [pure_bind]
  refine ((sample_salts_words oracle).bind_left _).trans ?_
  simp only [honest_view_eq]
  exact EvalDistEq.of_evalDist_eq (congrArg (fun computation => 𝒟[computation]) (assoc _))

theorem model_transcript_law (check : Late.Checker) : S16.TranscriptLaw (S16.scheme check) :=
  fun oracle message positions => model_transcript_words check oracle message positions

/-- Hiding for any scheme whose transcript is distributed as the abstract rot6
scheme's under every fixed oracle. -/
theorem machine_hiding (check : Late.Checker) (machine : Scheme)
    (same : ∀ (oracle : Oracle) (message : Message) (positions : Positions),
      fixedOracleRun oracle (S16.transcript machine message positions) =ᵈ
        fixedOracleRun oracle (S16.transcript (S16.scheme check) message positions)) :
    machine.Hiding HIDING_ERROR :=
  hiding_transfer machine (S16.scheme check) HIDING_ERROR same (S16Hiding.scheme_hiding check)

/-- **Hiding of a machine scheme with the rot6 transcript.** The hypothesis is
`S16.TranscriptLaw`: under every fixed oracle, for every message and position
set, the pair (root, proof) is distributed as uniform pair words pushed through
`S16.honestView`. No abstract scheme appears in it. This is how a machine
certificate consumes `scheme_hiding`. -/
theorem machine_hiding_of_words (machine : Scheme) (same : S16.TranscriptLaw machine) :
    machine.Hiding HIDING_ERROR :=
  machine_hiding machine.check machine (fun oracle message positions =>
    (same oracle message positions).trans
      (model_transcript_words machine.check oracle message positions).symm)

/-- The same, from a commit law and an opening law. Under every fixed oracle the
commitment is uniform pair words pushed through the root of `S16.honestView`,
and the opening of every trapdoor that the commitment can leave returns the
proof of `S16.honestView` on the same words. The opening may call the oracle and
the trapdoor may hold anything. Neither appears in the conclusion. -/
theorem machine_hiding_of_laws (machine : Scheme)
    (law : ∀ (oracle : Oracle) (message : Message) (positions : Positions),
      ∃ trapdoor : S16.Words → machine.Trapdoor,
        (fixedOracleRun oracle (machine.commit message) =ᵈ
          (($ᵗ S16.Words) >>= fun words =>
            (pure ((S16.honestView oracle message words positions).1, trapdoor words) :
              ProbComp (Commitment × machine.Trapdoor)))) ∧
        ∀ words : S16.Words,
          fixedOracleRun oracle (machine.opening (trapdoor words) positions) =ᵈ
            (pure (S16.honestView oracle message words positions).2 : ProbComp Proof)) :
    machine.Hiding HIDING_ERROR := by
  apply machine_hiding_of_words
  intro oracle message positions
  obtain ⟨trapdoor, committed, opened⟩ := law oracle message positions
  rw [transcript_eq, run_bind]
  refine (committed.bind_left _).trans ?_
  rw [bind_assoc]
  apply EvalDistEq.bind_right
  intro words
  rw [pure_bind, run_bind]
  refine ((opened words).bind_left _).trans ?_
  rw [pure_bind, fixed_oracle_run_pure]

end CommitGolfCandidate.S16Hiding
