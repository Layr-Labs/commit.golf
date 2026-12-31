import CommitGolfCandidate.C18.Leaf

/-! C18 hiding. Specialized and generalized from #712 MirrorHidingConditional,
MirrorHidingEager and MirrorHidingScheme. We allow the two branches to use different
secret output translations. Only the opened projections have to agree. The conditional
reference has no layout parameter, and is shared even for adaptive challenge selection. -/
namespace GradedTwoPermutation.Sampling.Mirror
open CommitGolf OracleComp GradedParent
set_option maxRecDepth 8192
set_option maxHeartbeats 750000
set_option exponentiation.threshold 2048
set_option autoImplicit false

section
noncomputable local instance dynamicFunctionSampler {ι α : Type} [Fintype ι] [Fintype α] [Nonempty α] :
    SampleableType (ι → α) := by
  classical
  exact SampleableType.ofFintype _

local instance dynamicDiscreteSpace {α : Type} : MeasurableSpace α := ⊤

theorem conditional_cross_distance (Λ Δ : MirrorLayout) {α : Type} {positions : Positions} (cache : Cache)
    (compress : Compression) (messages₀ messages₁ : Index → Words 32) (opened : OpenedDigests positions)
    (observer : DigestTape → OracleComp World α) (firstStage openedRows : List Row) (budget : Nat)
    (seed : cache.entries = openedRows ++ firstStage) (firstCount : firstStage.length ≤ budget)
    (openedCount : openedRows.length ≤ positions.card)
    (bounded : ∀ tape, QueryBounded (observer tape) budget) :
    measureETVDist (conditionalGame Λ cache compress messages₀ opened observer false)
      (conditionalGame Δ cache compress messages₁ opened observer false) ≤
      (messageAllowance budget + messageAllowance budget) +
        (openedHit Λ positions compress messages₀ openedRows +
          openedHit Δ positions compress messages₁ openedRows) := by
  have leg (Λ : MirrorLayout) (messages : Index → Words 32) :
      measureETVDist (conditionalGame Λ cache compress messages opened observer false)
        (conditionalReference cache opened compress observer) ≤
        messageAllowance budget + openedHit Λ positions compress messages openedRows := by
    have first : measureETVDist (conditionalGame Λ cache compress messages opened observer false)
        (conditionalProgrammed Λ cache compress messages opened observer) ≤
        (repeatAllowance + ((budget : ENNReal) * hiddenRate +
          openedHit Λ positions compress messages openedRows)) + outputAllowance budget := by
      unfold measureETVDist
      rw [← (conditional_programmed_eq Λ cache compress messages opened observer).evalDist_eq]
      exact conditional_precharge Λ cache compress messages opened observer firstStage openedRows budget
        seed firstCount openedCount
    have second := conditional_observer_bound Λ cache compress messages opened observer budget bounded
    rw [measureETVDist_comm] at second
    refine (measureETVDist_triangle _ (conditionalProgrammed Λ cache compress messages opened observer) _).trans
      ((add_le_add first second).trans_eq ?_)
    unfold messageAllowance
    ring
  have right := leg Δ messages₁
  rw [measureETVDist_comm] at right
  refine (measureETVDist_triangle _ (conditionalReference cache opened compress observer) _).trans
    ((add_le_add (leg Λ messages₀) right).trans_eq ?_)
  ring


theorem opened_read_agree {State : Type} {openingSize : Nat} (c : Compression)
    (ch : Hiding.HidingChallenge State openingSize) (tape : List Block) :
    readOpenedDigests (C18.fixedLayout c ch.message₁) ch.positions tape =
      readOpenedDigests (C18.fixedLayout c ch.message₀) ch.positions tape := by
  funext i
  have e : (C18.fixedLayout c ch.message₁).digest i.val = (C18.fixedLayout c ch.message₀).digest i.val := by
    funext y
    rw [C18.fixedLayout_digest, C18.fixedLayout_digest, opened_message_same ch i]
  unfold readOpenedDigests
  rw [e]

noncomputable def c18_twoPhaseReference (family : Message → MirrorLayout) {State Output : Type} {openingSize : Nat}
    (adversary : Hiding.HidingAdversary State Output openingSize) (build : TranscriptBuilder)
    (compress : Compression) (which : Bool) : ProbComp Output := do
  let (challenge, initial) ← lazyRun compress adversary.choose (PermutationCache.empty Block)
  let salts ← $ᵗ OpenedSalts challenge.positions
  let message := if which then challenge.message₁ else challenge.message₀
  let Λ := family message
  let plans := leafPlans Λ compress (messageWords challenge.message₀) (publicOpenedSalts salts)
    challenge.positions.toList
  let (raw, seeded) ← runPrepared initial [] plans
  let observer := fun tape =>
    let (root, proof) := build compress challenge.positions salts tape
    adversary.observe challenge.aux root proof
  conditionalGame Λ seeded compress (messageWords message)
    (readOpenedDigests Λ challenge.positions raw.reverse) observer false

theorem c18_two_phase_reference_distance {State Output : Type} {openingSize : Nat}
    (family : Message → MirrorLayout)
    (hin : ∀ a b, (family a).input = (family b).input)
    (hfix : ∀ (ch : Hiding.HidingChallenge State openingSize) tape,
       readOpenedDigests (family ch.message₁) ch.positions tape =
       readOpenedDigests (family ch.message₀) ch.positions tape)
    (adversary : Hiding.HidingAdversary State Output openingSize) (build : TranscriptBuilder)
    (compress : Compression) (budget : Nat) (bounded : Hiding.QueryBound adversary budget) :
    measureETVDist (c18_twoPhaseReference family adversary build compress false)
      (c18_twoPhaseReference family adversary build compress true) ≤ mirrorAllowance budget := by
  unfold c18_twoPhaseReference
  apply distance_bind_support_le
  intro first inFirst
  let Λ := family first.1.message₀
  let Δ := family first.1.message₁
  have before : first.2.entries.length ≤ budget := by
    have count := lazy_cache_length compress adversary.choose (PermutationCache.empty Block) budget
      (hiding_choose_query_bound adversary bounded) first inFirst
    simpa only [PermutationCache.empty, List.length_nil, Nat.zero_add] using count
  let positions := first.1.positions
  let opened := messageWords first.1.message₀
  let aux (shown : OpenedSalts positions) : ProbComp (OpenedSalts positions × UnopenedSalts positions) := do
    let closed ← $ᵗ UnopenedSalts positions
    pure (shown, closed)
  have plans_eq (salts : OpenedSalts first.1.positions) :
      leafPlans (family first.1.message₁) compress (messageWords first.1.message₀) (publicOpenedSalts salts) first.1.positions.toList =
      leafPlans (family first.1.message₀) compress (messageWords first.1.message₀) (publicOpenedSalts salts) first.1.positions.toList := by
    unfold leafPlans
    rw [hin first.1.message₁ first.1.message₀]
  have averaged := distance_bind_le_add_events ($ᵗ OpenedSalts positions)
    (fun salts => (runPrepared first.2 []
        (leafPlans Λ compress opened (publicOpenedSalts salts) positions.toList)) >>= fun prepared =>
      conditionalGame Λ prepared.2 compress (messageWords first.1.message₀)
        (readOpenedDigests Λ positions prepared.1.reverse)
        (fun tape => adversary.observe first.1.aux (build compress positions salts tape).1
          (build compress positions salts tape).2) false)
    (fun salts => (runPrepared first.2 []
        (leafPlans Λ compress opened (publicOpenedSalts salts) positions.toList)) >>= fun prepared =>
      conditionalGame Δ prepared.2 compress (messageWords first.1.message₁)
        (readOpenedDigests Λ positions prepared.1.reverse)
        (fun tape => adversary.observe first.1.aux (build compress positions salts tape).1
          (build compress positions salts tape).2) false)
    (messageAllowance budget + messageAllowance budget) aux
    (Coincide Λ positions compress opened (messageWords first.1.message₀))
    (Coincide Δ positions compress opened (messageWords first.1.message₁)) (by
      intro salts _
      apply distance_bind_support_le
      intro prepared inPrepared
      obtain ⟨rows, layout, count, tags⟩ := prepared_opened_rows Λ positions compress opened salts
        first.2 prepared inPrepared
      have tags' : ∀ row ∈ rows, OpenedInput Δ positions compress opened salts row.1 := by
        unfold OpenedInput at *
        dsimp only [Δ]
        rw [hin first.1.message₁ first.1.message₀]
        exact tags
      refine (conditional_cross_distance Λ Δ prepared.2 compress _ _ _ _ first.2.entries rows budget
        layout before count (fun tape =>
          two_stage_observe_bound adversary bounded compress first inFirst _ _)).trans ?_
      exact add_le_add le_rfl (add_le_add
        (opened_hit_le_coincide Λ positions compress opened _ salts rows tags)
        (opened_hit_le_coincide Δ positions compress opened _ salts rows tags')))
  refine (le_of_eq_of_le ?_ averaged).trans ?_
  · simp only [Bool.false_eq_true, ite_false, ite_true, hfix first.1, plans_eq]
    rfl
  · unfold mirrorAllowance
    exact add_le_add le_rfl (add_le_add
      (opened_hidden_coincide_le Λ positions compress opened (messageWords first.1.message₀))
      (opened_hidden_coincide_le Δ positions compress opened (messageWords first.1.message₁)))

noncomputable def c18_viewReference {State Output : Type} {openingSize : Nat}
    (adversary : Hiding.HidingAdversary State Output openingSize) (build : TranscriptBuilder)
    (compress : Compression) (which : Bool) : ProbComp Output := do
  let permutation ← (PermutationCache.empty Block).sample
  let challenge ← eagerRun compress permutation.val adversary.choose
  let salts ← sampleCompleteSaltTape
  observeTranscriptView adversary (C18.honestView build) compress challenge which permutation.val salts

theorem c18_eager_reference_equivalence {State Output : Type} {openingSize : Nat}
    (adversary : Hiding.HidingAdversary State Output openingSize) (build : TranscriptBuilder)
    (compress : Compression) (which : Bool) :
    c18_viewReference adversary build compress which =ᵈ
      c18_twoPhaseReference (C18.fixedLayout compress) adversary build compress which := by
  let finish := fun challenge p => ($ᵗ CompleteSaltTape) >>=
    observeTranscriptView adversary (C18.honestView build) compress challenge which p
  apply (adaptive_posterior_equivalence compress adversary.choose (PermutationCache.empty Block) finish).trans
  unfold c18_twoPhaseReference
  apply EvalDistEq.bind_right
  rintro ⟨challenge, initial⟩
  let message := if which then challenge.message₁ else challenge.message₀
  let Λ := C18.fixedLayout compress message
  let plan (opened : OpenedSalts challenge.positions) :=
    leafPlans Λ compress (messageWords challenge.message₀) (publicOpenedSalts opened) challenge.positions.toList
  let closedRun (opened : OpenedSalts challenge.positions) (raw : List Block) (p : BiPermutation Block)
      (closed : UnopenedSalts challenge.positions) :=
    runPlanned (fun remaining p => fixedOracleRun (fixedOracle compress p)
      (observeTape adversary build compress challenge opened
        (fullDigestTape (readOpenedDigests Λ challenge.positions raw.reverse)
          (unpackDigests Λ challenge.positions remaining.reverse)))) p []
      (unopenedPlans Λ challenge.positions compress (messageWords message) (publicSaltTape closed))
  let readOpened (opened : OpenedSalts challenge.positions) (p : Completion initial.entries) :=
    runPlanned (fun raw p => ($ᵗ UnopenedSalts challenge.positions) >>= closedRun opened raw p) p.val []
      (plan opened)
  trans (do let p ← initial.sample
            let opened ← $ᵗ OpenedSalts challenge.positions
            readOpened opened p)
  · apply EvalDistEq.bind_right
    intro p
    dsimp only [finish]
    apply (split_salt_tape challenge.positions
      (observeTranscriptView adversary (C18.honestView build) compress challenge which p.val)).trans
    apply EvalDistEq.bind_right
    intro opened
    unfold readOpened
    rw [real_planned_leaf_replies]
    apply EvalDistEq.bind_right
    intro closed
    have same := staged_eager_view Λ adversary build compress challenge which p.val opened closed
    dsimp only at same
    rw [real_planned_leaf_replies] at same
    exact (EvalDistEq.of_evalDist_eq (congrArg evalDist same)).symm
  · apply (EvalDistEq.of_evalDist_eq
      (distribution_bind_comm ($ᵗ OpenedSalts challenge.positions) initial.sample readOpened)).symm.trans
    apply EvalDistEq.bind_right
    intro opened
    apply (prepared_posterior_equivalence
      (fun raw p => ($ᵗ UnopenedSalts challenge.positions) >>= closedRun opened raw p) initial [] (plan opened)).trans
    apply EvalDistEq.bind_right
    rintro ⟨raw, posterior⟩
    have comm := distribution_bind_comm ($ᵗ UnopenedSalts challenge.positions) posterior.sample
      (fun closed p => closedRun opened raw p.val closed)
    exact (EvalDistEq.of_evalDist_eq comm).symm

theorem c18_final_reference_distance {State Output : Type} {openingSize : Nat}
    (adversary : Hiding.HidingAdversary State Output openingSize) (build : TranscriptBuilder)
    (compress : Compression) (budget : Nat) (bounded : Hiding.QueryBound adversary budget) :
    measureETVDist (c18_viewReference adversary build compress false)
      (c18_viewReference adversary build compress true) ≤ mirrorAllowance budget := by
  unfold measureETVDist
  rw [(c18_eager_reference_equivalence adversary build compress false).evalDist_eq,
    (c18_eager_reference_equivalence adversary build compress true).evalDist_eq]
  exact c18_two_phase_reference_distance (C18.fixedLayout compress) (fun _ _ => rfl)
    (opened_read_agree compress) adversary build compress budget bounded


theorem c18_final_reference_hiding {State Output : Type} {openingSize : Nat}
    (adversary : Hiding.HidingAdversary State Output openingSize) (build : TranscriptBuilder)
    (compress : Compression) (budget : Nat) (bounded : Hiding.QueryBound adversary budget) :
    measureTVDist (c18_viewReference adversary build compress false)
      (c18_viewReference adversary build compress true) ≤ min 1 (((budget : ℝ) + 1) / 2 ^ 120) := by
  refine le_min (measureTVDist_le_one _ _) ?_
  rw [measureTVDist_eq_toReal_measureETVDist]
  exact (ENNReal.toReal_mono (mirror_allowance_ne_top budget)
    (c18_final_reference_distance adversary build compress budget bounded)).trans
    (mirror_allowance_real_le budget)

end
local instance c18Discrete {α : Type} : MeasurableSpace α := ⊤

theorem c18_sampled_reference_eq {State Output : Type} {openingSize : Nat}
    (adversary : Hiding.HidingAdversary State Output openingSize) (build : TranscriptBuilder)
    (which : Bool) :
    sampledReferenceView adversary (C18.honestView build) which =ᵈ
      (($ᵗ Compression) >>= fun compress => c18_viewReference adversary build compress which) := by
  unfold sampledReferenceView Oracle.sample
  simp only [bind_assoc, pure_bind]
  apply EvalDistEq.bind_right ($ᵗ Compression)
  intro compress
  let : SampleableType (Completion (PermutationCache.empty Block).entries) :=
    (PermutationCache.empty Block).completionSampler
  let next (permutation : Perm) := do
    let challenge ← fixedOracleRun ⟨compress, permutation⟩ adversary.choose
    let salts ← sampleCompleteSaltTape
    observeTranscriptView adversary (C18.honestView build) compress challenge which
      (BiPermutation.equiv Block permutation) salts
  apply (uniform_transport_bind emptyTransport next).trans
  unfold c18_viewReference
  apply EvalDistEq.bind_right
  intro completion
  simp only [next, ← eager_fixed_handler, emptyTransport, Equiv.apply_symm_apply]
  rfl

/-- **The contract's hiding clause for the partial feed-forward leaf.** -/
theorem c18_scheme_hiding_of_mirror_transcript (scheme : Scheme) (build : TranscriptBuilder)
    (refines : TranscriptRefinesView scheme (C18.honestView build)) :
    scheme.Hiding (fun _ budget => min 1 (((budget : ℝ) + 1) / 2 ^ 120)) := by
  apply scheme_hiding_of_transcript_view scheme (C18.honestView build) refines
  intro State Output openingSize adversary budget bounded
  unfold measureTVDist
  rw [(c18_sampled_reference_eq adversary build false).evalDist_eq,
    (c18_sampled_reference_eq adversary build true).evalDist_eq]
  apply measureTVDist_bind_left_le_of_forall_le _ _ _ (by positivity)
  intro compress
  exact c18_final_reference_hiding adversary build compress budget bounded

end GradedTwoPermutation.Sampling.Mirror
