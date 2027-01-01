import CommitGolfCandidate.C18.CapHiding

/-! # P93 hiding: builders that finish with honest cap-shaped permutation queries

The P93 transcript builder evaluates the height-17 layer purely and then asks the forward
permutation for the 6/5/5 cap (28 queries).  We model such a builder by a `CapBuild`: a tree of
forward permutation queries on cap-shaped windows ending in a value.  Evaluating it with
`p.forward` gives the pure builder; running it against the oracle gives the observer used in the
two-phase reference.  The rest is R1's direct hiding argument (`C18/DirectHiding.lean` section 6)
with the observer hit bound replaced by `cap_observer_either_hits`. -/
namespace GradedTwoPermutation.Sampling.C18
open CommitGolf OracleComp GradedParent GradedTwoPermutation.RV64
open GradedTwoPermutation.Sampling.Mirror
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 2048
set_option autoImplicit false

/-! ### Cap builds -/

/-- A finite tree of forward permutation queries ending in a value. -/
inductive CapBuild (β : Type) where
  | ret (value : β) : CapBuild β
  | ask (x : Block) (next : Block → CapBuild β) : CapBuild β

/-- Pure evaluation with a forward permutation. -/
def CapBuild.eval {β : Type} : CapBuild β → (Block → Block) → β
  | .ret value, _ => value
  | .ask x next, f => (next (f x)).eval f

/-- At most `m` queries, all cap-shaped. -/
def CapBuild.Good {β : Type} : CapBuild β → Nat → Prop
  | .ret _, _ => True
  | .ask x next, m => 0 < m ∧ CapShaped x ∧ ∀ a, (next a).Good (m - 1)

/-- Ask the cap queries, then continue with an arbitrary oracle computation. -/
def CapBuild.toProg {α β : Type} : CapBuild β → (β → OracleComp World α) → CapProg α
  | .ret value, k => .done (k value)
  | .ask x next, k => .ask x (fun a => (next a).toProg k)

theorem CapBuild.good_toProg {α β : Type} (b : CapBuild β) (k : β → OracleComp World α)
    (q m : Nat) (good : b.Good m) (bounded : ∀ v, QueryBounded (k v) q) :
    (b.toProg k).Good q m := by
  induction b generalizing m with
  | ret value => exact bounded value
  | ask x next ih =>
    obtain ⟨mpos, shaped, rest⟩ := good
    exact ⟨mpos, shaped, fun a => ih a (m - 1) (rest a)⟩

theorem CapBuild.run_fixed {α β : Type} (compress : Compression) (p : BiPermutation Block)
    (b : CapBuild β) (k : β → OracleComp World α) :
    fixedOracleRun (fixedOracle compress p) (b.toProg k).run =
      fixedOracleRun (fixedOracle compress p) (k (b.eval p.forward)) := by
  induction b with
  | ret value => rfl
  | ask x next ih =>
    change fixedOracleRun (fixedOracle compress p)
        ((liftM (World.query (Sum.inr (Sum.inr (Sum.inl x)))) : OracleComp World _) >>=
          fun a => ((next a).toProg k).run) = _
    rw [fixed_oracle_run_public (fixedOracle compress p) (Sum.inr (Sum.inl x))]
    exact ih (p.forward x)

/-! ### P93 builder and view types -/

/-- A transcript builder with forward permutation access (P93: the cap above height 17). -/
abbrev TranscriptBuilderP (Pm : Type) := Compression → Pm → (positions : Positions) →
  OpenedSalts120 positions → DigestTape → Commitment × Proof

/-- Builder as a cap build. -/
abbrev CapBuilder := Compression → (positions : Positions) →
  OpenedSalts120 positions → DigestTape → CapBuild (Commitment × Proof)

def honestViewP (build : TranscriptBuilderP (Block → Block)) : TranscriptView120 :=
  fun c p msg pos salts =>
    build c p.forward pos (fun i => salts i.val)
      (fun i => digest c p.forward i (messageWords msg i) (salts i))

section
noncomputable local instance hideFunctionSampler {ι α : Type} [Fintype ι] [Fintype α] [Nonempty α] :
    SampleableType (ι → α) := by
  classical
  exact SampleableType.ofFintype _

local instance hideDiscreteSpace {α : Type} : MeasurableSpace α := ⊤

/-! ### Allowance -/

noncomputable def capAllowance (budget : Nat) : ENNReal :=
  (budget : ENNReal) * hiddenRate120Pair + (outputAllowance budget + outputAllowance budget) +
    (2 ^ 50 : ENNReal) * (1 / 2 ^ 256) + (28 : ENNReal) * capRate

theorem cap_allowance_ne_top (budget : Nat) : capAllowance budget ≠ ⊤ := by
  unfold capAllowance outputAllowance capRate
  have := hidden_rate120_pair_ne_top
  finiteness

theorem cap_allowance_toReal_le (budget : Nat) (hsmall : budget < 2 ^ 120) :
    (capAllowance budget).toReal ≤ ((budget : ℝ) + 1) / 2 ^ 120 := by
  have h1 : (capAllowance budget).toReal =
      (budget : ℝ) * (1 / (2 : ℝ) ^ 120 + (2 : ℝ) ^ 25 * (1 / (2 : ℝ) ^ 1344)) +
      28 * ((2 : ℝ) ^ 25 * (1 / (2 : ℝ) ^ 1344)) +
      2 * ((2 : ℝ) ^ 24 * (((budget : ℝ) + (2 : ℝ) ^ 24) / (2 : ℝ) ^ 1600)) +
      (2 : ℝ) ^ 50 * (1 / (2 : ℝ) ^ 256) := by
    unfold capAllowance hiddenRate120Pair outputAllowance capRate
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div,
      ENNReal.toReal_natCast, ENNReal.toReal_one, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    ring
  rw [h1]
  have hmono : 2 * ((2 : ℝ) ^ 24 * (((budget : ℝ) + (2 : ℝ) ^ 24) / (2 : ℝ) ^ 1600)) ≤
      2 * ((2 : ℝ) ^ 24 * ((((budget : ℝ) + 28) + (2 : ℝ) ^ 24) / (2 : ℝ) ^ 1600)) := by
    gcongr; linarith
  have := cap_allowance_real_le budget hsmall
  linarith

/-! ### Two-phase reference with a cap observer -/

def capObserver {State Output : Type} {openingSize : Nat}
    (adversary : Hiding.HidingAdversary State Output openingSize) (capB : CapBuilder)
    (compress : Compression) (aux : State) (positions : Positions)
    (salts : OpenedSalts120 positions) : DigestTape → OracleComp World Output :=
  fun tape => ((capB compress positions salts tape).toProg
    (fun v => adversary.observe aux v.1 v.2)).run

noncomputable def twoPhaseReferenceCap {State Output : Type} {openingSize : Nat}
    (adversary : Hiding.HidingAdversary State Output openingSize) (capB : CapBuilder)
    (compress : Compression) (which : Bool) : ProbComp Output := do
  let (challenge, initial) ← lazyRun compress adversary.choose (PermutationCache.empty Block)
  let salts ← $ᵗ OpenedSalts120 challenge.positions
  let message := if which then challenge.message₁ else challenge.message₀
  let plans := leafPlans120 compress (messageWords challenge.message₀) (publicOpenedSalts120 salts)
    challenge.positions.toList
  let (raw, seeded) ← runPrepared initial [] plans
  conditionalGame120 seeded compress message
    (readOpenedDigests120 compress message challenge.positions raw.reverse)
    (capObserver adversary capB compress challenge.aux challenge.positions salts) false

theorem two_phase_reference_distance_cap {State Output : Type} {openingSize : Nat}
    (adversary : Hiding.HidingAdversary State Output openingSize) (capB : CapBuilder)
    (hgood : ∀ c positions salts tape, (capB c positions salts tape).Good 28)
    (compress : Compression) (budget : Nat) (bounded : Hiding.QueryBound adversary budget) :
    measureETVDist (twoPhaseReferenceCap adversary capB compress false)
      (twoPhaseReferenceCap adversary capB compress true) ≤ capAllowance budget := by
  unfold twoPhaseReferenceCap
  apply distance_bind_support_le
  intro first inFirst
  obtain ⟨calls, inCounted, cacheLen⟩ :=
    lazy_run_joint_budget compress adversary.choose (PermutationCache.empty Block) first inFirst
  have calls_le : calls ≤ budget := (bounded (first.1, calls) inCounted).1
  have before : first.2.entries.length ≤ calls := by
    simpa only [PermutationCache.empty, List.length_nil, Nat.zero_add] using cacheLen
  let openSample : ProbComp (OpenedSalts120 first.1.positions) := $ᵗ OpenedSalts120 first.1.positions
  let baseCost : ENNReal :=
    (budget : ENNReal) * hiddenRate120Pair +
      (outputAllowance budget + outputAllowance budget) +
      (2 ^ 49 : ENNReal) * (1 / 2 ^ 256) + (28 : ENNReal) * capRate
  refine (measureETVDist_bind_left_le_tsum openSample _ _).trans ?_
  have perSalt (salts : OpenedSalts120 first.1.positions) :
      measureETVDist
        (runPrepared first.2 []
          (leafPlans120 compress (messageWords first.1.message₀) (publicOpenedSalts120 salts)
            first.1.positions.toList) >>= fun prepared =>
          conditionalGame120 prepared.2 compress first.1.message₀
            (readOpenedDigests120 compress first.1.message₀ first.1.positions prepared.1.reverse)
            (capObserver adversary capB compress first.1.aux first.1.positions salts) false)
        (runPrepared first.2 []
          (leafPlans120 compress (messageWords first.1.message₀) (publicOpenedSalts120 salts)
            first.1.positions.toList) >>= fun prepared =>
          conditionalGame120 prepared.2 compress first.1.message₁
            (readOpenedDigests120 compress first.1.message₁ first.1.positions prepared.1.reverse)
            (capObserver adversary capB compress first.1.aux first.1.positions salts) false) ≤
        baseCost + Pr{let unopened ← $ᵗ UnopenedSalts120 first.1.positions}[
          CrossHitOpened compress first.1.message₀ first.1.message₁ salts unopened] := by
    apply distance_bind_support_le
    intro prepared inPrepared
    have hprep := prepared_support_header
      (tagged := fun x => ∃ i : {i : Index // i ∈ first.1.positions},
        x = input compress i.val (messageWords first.1.message₀ i.val) (salts i))
      first.2 [] (leafPlans120 compress (messageWords first.1.message₀)
        (publicOpenedSalts120 salts) first.1.positions.toList)
      (by
        intro plan hplan _
        simp only [leafPlans120, List.mem_map] at hplan
        obtain ⟨i, hi, rfl⟩ := hplan
        have him : i ∈ first.1.positions := Finset.mem_toList.mp hi
        exact ⟨⟨i, him⟩, by unfold publicOpenedSalts120; simp [him]⟩)
      prepared inPrepared
    obtain ⟨rows, layout, count, tags⟩ := hprep
    have countCard : rows.length ≤ first.1.positions.card := by
      simpa [leaf_plans120_length] using count
    simp only [opened_read_agree120 compress first.1]
    have dist := conditional_direct_distance_cap prepared.2 compress first.1.message₀ first.1.message₁
      salts
      (readOpenedDigests120 compress first.1.message₀ first.1.positions prepared.1.reverse)
      (capObserver adversary capB compress first.1.aux first.1.positions salts)
      first.2.entries rows calls budget
      ((28 : ENNReal) * capRate + ((budget - calls : Nat) : ENNReal) * hiddenRate120Pair)
      layout before calls_le countCard tags
      (fun digests p => by
        have h := cap_observer_either_hits first.1.positions digests first.1.message₀ first.1.message₁
          compress p ((capB compress first.1.positions salts digests).toProg
            (fun v => adversary.observe first.1.aux v.1 v.2)) 28 (budget - calls)
          (CapBuild.good_toProg _ _ _ _ (hgood _ _ _ _)
            (fun v => hiding_observe_query_bound adversary bounded (first.1, calls) inCounted _ _))
        simpa only [capObserver, Nat.cast_ofNat] using h)
    refine dist.trans ?_
    have hrate : (1 : ENNReal) / 2 ^ 120 ≤ hiddenRate120Pair := by
      unfold hiddenRate120Pair; exact le_self_add
    have hsum : (calls : ENNReal) + ((budget - calls : Nat) : ENNReal) = (budget : ENNReal) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le calls_le]
    calc (calls : ENNReal) * (1 / 2 ^ 120) +
          (2 ^ 49 : ENNReal) * (1 / 2 ^ 256) +
          Pr{let unopened ← $ᵗ UnopenedSalts120 first.1.positions}[
            CrossHitOpened compress first.1.message₀ first.1.message₁ salts unopened] +
          (outputAllowance budget + outputAllowance budget) +
          ((28 : ENNReal) * capRate + ((budget - calls : Nat) : ENNReal) * hiddenRate120Pair)
        ≤ (calls : ENNReal) * hiddenRate120Pair +
          (2 ^ 49 : ENNReal) * (1 / 2 ^ 256) +
          Pr{let unopened ← $ᵗ UnopenedSalts120 first.1.positions}[
            CrossHitOpened compress first.1.message₀ first.1.message₁ salts unopened] +
          (outputAllowance budget + outputAllowance budget) +
          ((28 : ENNReal) * capRate + ((budget - calls : Nat) : ENNReal) * hiddenRate120Pair) :=
          add_le_add (add_le_add (add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left hrate zero_le) le_rfl) le_rfl) le_rfl) le_rfl
      _ = ((calls : ENNReal) + ((budget - calls : Nat) : ENNReal)) * hiddenRate120Pair +
          (outputAllowance budget + outputAllowance budget) +
          (2 ^ 49 : ENNReal) * (1 / 2 ^ 256) + (28 : ENNReal) * capRate +
          Pr{let unopened ← $ᵗ UnopenedSalts120 first.1.positions}[
            CrossHitOpened compress first.1.message₀ first.1.message₁ salts unopened] := by
          rw [add_mul]
          generalize (calls : ENNReal) * hiddenRate120Pair = a
          generalize (2 ^ 49 : ENNReal) * (1 / 2 ^ 256) = b
          generalize Pr{let unopened ← $ᵗ UnopenedSalts120 first.1.positions}[
            CrossHitOpened compress first.1.message₀ first.1.message₁ salts unopened] = c
          generalize (outputAllowance budget + outputAllowance budget) = d
          generalize ((budget - calls : Nat) : ENNReal) * hiddenRate120Pair = e
          generalize (28 : ENNReal) * capRate = f
          ac_rfl
      _ = baseCost + Pr{let unopened ← $ᵗ UnopenedSalts120 first.1.positions}[
            CrossHitOpened compress first.1.message₀ first.1.message₁ salts unopened] := by
          rw [hsum]
  have tsumBound :
      (∑' salts : OpenedSalts120 first.1.positions,
        Pr{let y ← openSample}[y = salts] *
          (baseCost + Pr{let unopened ← $ᵗ UnopenedSalts120 first.1.positions}[
            CrossHitOpened compress first.1.message₀ first.1.message₁ salts unopened])) ≤
      capAllowance budget := by
    have hmul : ∀ salts, Pr{let y ← openSample}[y = salts] *
        (baseCost + Pr{let unopened ← $ᵗ UnopenedSalts120 first.1.positions}[
          CrossHitOpened compress first.1.message₀ first.1.message₁ salts unopened]) =
        Pr{let y ← openSample}[y = salts] * baseCost +
        Pr{let y ← openSample}[y = salts] * Pr{let unopened ← $ᵗ UnopenedSalts120 first.1.positions}[
          CrossHitOpened compress first.1.message₀ first.1.message₁ salts unopened] :=
      fun _ => mul_add _ _ _
    simp_rw [hmul]
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
    have hbind : (∑' salts : OpenedSalts120 first.1.positions,
        Pr{let y ← openSample}[y = salts] *
          Pr{let pair ← (do let unopened ← $ᵗ UnopenedSalts120 first.1.positions
                            pure (salts, unopened))}[
            CrossHitOpened compress first.1.message₀ first.1.message₁ pair.1 pair.2]) =
        Pr{let pair ← (do let opened ← openSample
                          let unopened ← $ᵗ UnopenedSalts120 first.1.positions
                          pure (opened, unopened))}[
          CrossHitOpened compress first.1.message₀ first.1.message₁ pair.1 pair.2] := by
      rw [← prEvent_bind_eq_tsum openSample
        (fun salts => do let unopened ← $ᵗ UnopenedSalts120 first.1.positions; pure (salts, unopened))
        (fun pair => CrossHitOpened compress first.1.message₀ first.1.message₁ pair.1 pair.2)]
    have heqPair : ∀ salts : OpenedSalts120 first.1.positions,
        Pr{let unopened ← $ᵗ UnopenedSalts120 first.1.positions}[
          CrossHitOpened compress first.1.message₀ first.1.message₁ salts unopened] =
        Pr{let pair ← (do let unopened ← $ᵗ UnopenedSalts120 first.1.positions
                          pure (salts, unopened))}[
          CrossHitOpened compress first.1.message₀ first.1.message₁ pair.1 pair.2] := by
      intro salts; rw [bind_pure_comp, prEvent_map]
    simp_rw [heqPair]
    rw [hbind]
    have hcross := @cross_hit_opened_le first.1.positions compress first.1.message₀ first.1.message₁
    refine (add_le_add le_rfl hcross).trans_eq ?_
    unfold baseCost capAllowance
    have h50 : (2 ^ 50 : ENNReal) = 2 ^ 49 + 2 ^ 49 := by rw [pow_succ', two_mul]
    rw [h50, add_mul]
    ac_rfl
  refine (ENNReal.tsum_le_tsum fun salts => mul_le_mul_of_nonneg_left ?_ zero_le).trans tsumBound
  simpa only [Bool.false_eq_true, ite_false, ite_true] using perSalt salts

noncomputable def viewReferenceCap {State Output : Type} {openingSize : Nat}
    (adversary : Hiding.HidingAdversary State Output openingSize) (view : TranscriptView120)
    (compress : Compression) (which : Bool) : ProbComp Output := do
  let permutation ← (PermutationCache.empty Block).sample
  let challenge ← eagerRun compress permutation.val adversary.choose
  let salts ← sampleCompleteSaltTape120
  observeTranscriptView120 adversary view compress challenge which permutation.val salts

theorem eager_reference_equivalence_cap {State Output : Type} {openingSize : Nat}
    (adversary : Hiding.HidingAdversary State Output openingSize)
    (build : TranscriptBuilderP (Block → Block)) (capB : CapBuilder)
    (evalEq : ∀ c f positions salts tape, (capB c positions salts tape).eval f = build c f positions salts tape)
    (compress : Compression) (which : Bool) :
    viewReferenceCap adversary (honestViewP build) compress which =ᵈ
      twoPhaseReferenceCap adversary capB compress which := by
  let finish := fun challenge p => sampleCompleteSaltTape120 >>=
    observeTranscriptView120 adversary (honestViewP build) compress challenge which p
  apply (adaptive_posterior_equivalence compress adversary.choose (PermutationCache.empty Block) finish).trans
  unfold twoPhaseReferenceCap
  apply EvalDistEq.bind_right
  rintro ⟨challenge, initial⟩
  let message := if which then challenge.message₁ else challenge.message₀
  let plan (opened : OpenedSalts120 challenge.positions) :=
    leafPlans120 compress (messageWords challenge.message₀) (publicOpenedSalts120 opened)
      challenge.positions.toList
  let closedRun (opened : OpenedSalts120 challenge.positions) (raw : List Block) (p : BiPermutation Block)
      (closed : UnopenedSalts120 challenge.positions) :=
    runPlanned (fun remaining p => fixedOracleRun (fixedOracle compress p)
      (capObserver adversary capB compress challenge.aux challenge.positions opened
        (fullDigestTape (readOpenedDigests120 compress message challenge.positions raw.reverse)
          (unpackDigests120 compress message challenge.positions remaining.reverse)))) p []
      (unopenedPlans120 challenge.positions compress (messageWords message) (publicSaltTape120 closed))
  let readOpened (opened : OpenedSalts120 challenge.positions) (p : Completion initial.entries) :=
    runPlanned (fun raw p => ($ᵗ UnopenedSalts120 challenge.positions) >>= closedRun opened raw p)
      p.val [] (plan opened)
  trans (do let p ← initial.sample
            let opened ← $ᵗ OpenedSalts120 challenge.positions
            readOpened opened p)
  · apply EvalDistEq.bind_right; intro p
    dsimp only [finish]
    apply (split_salt_tape120 challenge.positions
      (observeTranscriptView120 adversary (honestViewP build) compress challenge which p.val)).trans
    apply EvalDistEq.bind_right; intro opened
    have real_planned120 : ∀ {β : Type} (next : List Block → BiPermutation Block → ProbComp β)
        (perm : BiPermutation Block) (msgs : Index → Words 32) (salts : Index → Salt120)
        (indices : List Index) (answers : List Block),
        runPlanned next perm answers (leafPlans120 compress msgs salts indices) =
          next ((indices.map (fun j => perm.forward (input compress j (msgs j) (salts j)))).reverse ++ answers) perm := by
      intro β next perm msgs salts indices
      induction indices with
      | nil => intro answers; rfl
      | cons j rest ih =>
        intro answers
        change runPlanned next perm (perm.forward (input compress j (msgs j) (salts j)) :: answers)
          (leafPlans120 compress msgs salts rest) = _
        rw [ih]
        simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    unfold readOpened plan
    rw [real_planned120]
    simp only [List.append_nil]
    apply EvalDistEq.bind_right; intro closed
    unfold closedRun unopenedPlans120
    rw [real_planned120]
    simp only [List.append_nil, List.reverse_reverse]
    have tapeEq :
        fullDigestTape
          (readOpenedDigests120 compress message challenge.positions
            (challenge.positions.toList.map (fun j =>
              p.val.forward (input compress j (messageWords challenge.message₀ j) (publicOpenedSalts120 opened j)))))
          (unpackDigests120 compress message challenge.positions
            (((hiddenIndices challenge.positions).map Subtype.val).map (fun j =>
              p.val.forward (input compress j (messageWords message j) (publicSaltTape120 closed j))))) =
        fun i => digest compress p.val.forward i (messageWords message i)
          (combineSaltTape120 challenge.positions opened closed i) := by
      funext i
      by_cases hi : i ∈ challenge.positions
      · unfold fullDigestTape; rw [dite_eq_left hi]
        unfold readOpenedDigests120
        simp only [List.getElem?_map, List.getElem?_idxOf (Finset.mem_toList.mpr hi), Option.map_some, Option.getD_some]
        have hmsg : messageWords challenge.message₀ i = messageWords message i := by
          unfold message; cases which <;> simp [opened_message_same challenge ⟨i, hi⟩]
        have hsalt : publicOpenedSalts120 opened i = combineSaltTape120 challenge.positions opened closed i := by
          unfold publicOpenedSalts120 combineSaltTape120; simp [hi]
        rw [hmsg, hsalt, c18Digest_eq]; rfl
      · unfold fullDigestTape; rw [dite_eq_right hi]
        unfold unpackDigests120
        rw [List.map_map]
        have present : (⟨i, hi⟩ : HiddenIndex challenge.positions) ∈ hiddenIndices challenge.positions := by
          simp [hiddenIndices]
        simp only [List.getElem?_map, List.getElem?_idxOf present, Option.map_some, Option.getD_some, Function.comp_apply]
        have hsalt : publicSaltTape120 closed i = combineSaltTape120 challenge.positions opened closed i := by
          unfold publicSaltTape120 combineSaltTape120; simp [hi]
        rw [hsalt, c18Digest_eq]; rfl
    have openedEq : (fun i : {i : Index // i ∈ challenge.positions} =>
        combineSaltTape120 challenge.positions opened closed i.val) = opened := by
      funext i; unfold combineSaltTape120; simp [i.property]
    simp only [capObserver, CapBuild.run_fixed, evalEq]
    simp only [observeTranscriptView120, honestViewP, message, openedEq, tapeEq]
    rfl
  · apply (EvalDistEq.of_evalDist_eq
      (distribution_bind_comm ($ᵗ OpenedSalts120 challenge.positions) initial.sample readOpened)).symm.trans
    apply EvalDistEq.bind_right; intro opened
    apply (prepared_posterior_equivalence
      (fun raw p => ($ᵗ UnopenedSalts120 challenge.positions) >>= closedRun opened raw p)
      initial [] (plan opened)).trans
    apply EvalDistEq.bind_right
    rintro ⟨raw, posterior⟩
    have comm := distribution_bind_comm ($ᵗ UnopenedSalts120 challenge.positions) posterior.sample
      (fun closed p => closedRun opened raw p.val closed)
    exact (EvalDistEq.of_evalDist_eq comm).symm

theorem final_reference_hiding_cap {State Output : Type} {openingSize : Nat}
    (adversary : Hiding.HidingAdversary State Output openingSize)
    (build : TranscriptBuilderP (Block → Block)) (capB : CapBuilder)
    (evalEq : ∀ c f positions salts tape, (capB c positions salts tape).eval f = build c f positions salts tape)
    (hgood : ∀ c positions salts tape, (capB c positions salts tape).Good 28)
    (compress : Compression) (budget : Nat) (bounded : Hiding.QueryBound adversary budget) :
    measureTVDist (viewReferenceCap adversary (honestViewP build) compress false)
      (viewReferenceCap adversary (honestViewP build) compress true) ≤
        min 1 (((budget : ℝ) + 1) / 2 ^ 120) := by
  by_cases hsmall : budget < 2 ^ 120
  · refine le_min (measureTVDist_le_one _ _) ?_
    rw [measureTVDist_eq_toReal_measureETVDist]
    have hdist : measureETVDist (viewReferenceCap adversary (honestViewP build) compress false)
        (viewReferenceCap adversary (honestViewP build) compress true) ≤ capAllowance budget := by
      unfold measureETVDist
      rw [(eager_reference_equivalence_cap adversary build capB evalEq compress false).evalDist_eq,
        (eager_reference_equivalence_cap adversary build capB evalEq compress true).evalDist_eq]
      exact two_phase_reference_distance_cap adversary capB hgood compress budget bounded
    exact (ENNReal.toReal_mono (cap_allowance_ne_top budget) hdist).trans
      (cap_allowance_toReal_le budget hsmall)
  · have hge : (1 : ℝ) ≤ ((budget : ℝ) + 1) / 2 ^ 120 := by
      have hb : (2 : ℝ) ^ 120 ≤ (budget : ℝ) := by exact_mod_cast Nat.le_of_not_lt hsmall
      have hpos : (0 : ℝ) < (2 : ℝ) ^ 120 := by positivity
      rw [one_le_div hpos]; linarith
    rw [min_eq_left hge]
    exact measureTVDist_le_one _ _

end

section
local instance hideDiscreteSpace2 {α : Type} : MeasurableSpace α := ⊤

theorem sampled_reference_eq_cap {State Output : Type} {openingSize : Nat}
    (adversary : Hiding.HidingAdversary State Output openingSize) (view : TranscriptView120)
    (which : Bool) :
    sampledReferenceView120 adversary view which =ᵈ
      (($ᵗ Compression) >>= fun compress => viewReferenceCap adversary view compress which) := by
  unfold sampledReferenceView120 Oracle.sample
  simp only [bind_assoc, pure_bind]
  apply EvalDistEq.bind_right
  intro compress
  let : SampleableType (Completion (PermutationCache.empty Block).entries) :=
    (PermutationCache.empty Block).completionSampler
  let next (permutation : Perm) := do
    let challenge ← fixedOracleRun ⟨compress, permutation⟩ adversary.choose
    let salts ← sampleCompleteSaltTape120
    observeTranscriptView120 adversary view compress challenge which
      (BiPermutation.equiv Block permutation) salts
  apply (uniform_transport_bind emptyTransport next).trans
  unfold viewReferenceCap
  apply EvalDistEq.bind_right
  intro completion
  simp only [next, ← eager_fixed_handler, emptyTransport, Equiv.apply_symm_apply]
  rfl

/-- **Hiding for a builder whose permutation use is a cap build of at most 28 cap-shaped
forward queries.** -/
theorem cap_scheme_hiding (scheme : Scheme) (build : TranscriptBuilderP (Block → Block))
    (capB : CapBuilder)
    (evalEq : ∀ c f positions salts tape, (capB c positions salts tape).eval f = build c f positions salts tape)
    (hgood : ∀ c positions salts tape, (capB c positions salts tape).Good 28)
    (refines : TranscriptRefinesView120 scheme (honestViewP build)) :
    scheme.Hiding (fun _ budget => min 1 (((budget : ℝ) + 1) / 2 ^ 120)) := by
  constructor
  · intro _ budget; positivity
  · intro openingSize budget _ State Output adversary bounded
    unfold measureTVDist
    rw [(executable_to_reference_view120 scheme (honestViewP build) refines adversary false).evalDist_eq,
      (executable_to_reference_view120 scheme (honestViewP build) refines adversary true).evalDist_eq,
      (sampled_reference_eq_cap adversary (honestViewP build) false).evalDist_eq,
      (sampled_reference_eq_cap adversary (honestViewP build) true).evalDist_eq]
    apply measureTVDist_bind_left_le_of_forall_le _ _ _ (by positivity)
    intro compress
    exact final_reference_hiding_cap adversary build capB evalEq hgood compress budget bounded

theorem hiding_error_eq_cap :
    HIDING_ERROR = fun (_ budget : Nat) => min 1 (((budget : ℝ) + 1) / 2 ^ 120) := by
  funext q t
  rfl

/-- Same, with the contract's `HIDING_ERROR`. -/
theorem cap_scheme_hiding_error (scheme : Scheme) (build : TranscriptBuilderP (Block → Block))
    (capB : CapBuilder)
    (evalEq : ∀ c f positions salts tape, (capB c positions salts tape).eval f = build c f positions salts tape)
    (hgood : ∀ c positions salts tape, (capB c positions salts tape).Good 28)
    (refines : TranscriptRefinesView120 scheme (honestViewP build)) :
    scheme.Hiding HIDING_ERROR := by
  rw [hiding_error_eq_cap]
  exact cap_scheme_hiding scheme build capB evalEq hgood refines

end
end GradedTwoPermutation.Sampling.C18
