import CommitGolfCandidate.C18.DirectHiding

/-! # P93 gate: honest permutation-cap queries cost nothing against the hidden leaves

A cap window carries a constant whose low five bits at byte 174 are non-zero and a zeroed
child field at byte 198.  Every leaf input has `offset i` at byte 174 (even leaves, a multiple
of 32) or at byte 198 (odd leaves, 24 mod 32), so a cap window is never a leaf input.  The
hit bound for such a query is only the output-collision term `2^25 / 2^1344`. -/
namespace GradedTwoPermutation.Sampling.C18
open CommitGolf OracleComp GradedParent GradedTwoPermutation.RV64
open GradedTwoPermutation.Sampling.Mirror
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 2048
set_option autoImplicit false

section
noncomputable local instance capFunctionSampler {ι α : Type} [Fintype ι] [Fintype α] [Nonempty α] :
    SampleableType (ι → α) := by
  classical
  exact SampleableType.ofFintype _

local instance capDiscreteSpace {α : Type} : MeasurableSpace α := ⊤

/-- Shape of every cap window: not an even-leaf offset at byte 174, not an odd-leaf offset at byte 198. -/
def CapShaped (x : Block) : Prop :=
  x.extractLsb' 1392 5 ≠ 0 ∧ x.extractLsb' 1584 5 ≠ 24

theorem offset_low_even (i : Index) (he : c3pEven i) : (offset i).extractLsb' 0 5 = 0 := by
  apply BitVec.eq_of_toNat_eq
  unfold c3pEven at he
  rw [show (0 : BitVec 5).toNat = 0 from rfl]
  simp only [offset, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero]
  omega

theorem offset_low_odd (i : Index) (he : ¬ c3pEven i) : (offset i).extractLsb' 0 5 = 24 := by
  apply BitVec.eq_of_toNat_eq
  unfold c3pEven at he
  rw [show (24 : BitVec 5).toNat = 24 from rfl]
  simp only [offset, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero]
  omega

theorem low5 (x : Block) (s : Nat) : x.extractLsb' s 5 = (x.extractLsb' s 16).extractLsb' 0 5 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  generalize x.toNat >>> s = y
  omega

/-- **Deterministic separation.** No leaf input is cap-shaped. -/
theorem input_ne_capShaped (c : Compression) (i : Index) (v : Words 32) (s : Salt120)
    (x : Block) (hx : CapShaped x) : input c i v s ≠ x := by
  intro e
  have ht := tag_inputB c i v s
  rw [e] at ht
  by_cases he : c3pEven i
  · simp only [he, decide_true, Bool.not_true, tagFieldB, tag, Bool.false_eq_true, ↓reduceIte, eq_self] at ht
    have ho := (sep (sep ht).2).2
    exact hx.1 (by rw [low5, ho]; exact offset_low_even i he)
  · simp only [he, decide_false, Bool.not_false, tagFieldB, tag, ↓reduceIte, eq_self] at ht
    have ho := (sep (sep ht).2).2
    exact hx.2 (by rw [low5, ho]; exact offset_low_odd i he)

noncomputable def capRate : ENNReal := (2 ^ 25 : ENNReal) * (1 / 2 ^ 1344)

/-- A cap-shaped query hits the hidden rows only through an output collision. -/
theorem fixed_reference_either_hit_cap_le (positions : Positions) (compress : Compression)
    (digests : DigestTape) (msg₀ msg₁ : Message) (query : Row) (hq : CapShaped query.1) :
    Pr{let hidden ← sampleKeyTape120 positions}[
      HitsEither120 compress digests msg₀ msg₁ query hidden] ≤ capRate := by
  classical
  let sample := sampleKeyTape120 positions
  have cardBound : (Fintype.card (HiddenIndex positions) : ENNReal) ≤ 2 ^ 24 := by
    have n : Fintype.card (HiddenIndex positions) ≤ 2 ^ 24 :=
      (Fintype.card_le_of_injective (fun i : HiddenIndex positions => i.val) Subtype.val_injective).trans_eq
        (Fintype.card_fin _)
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ENNReal)).mpr n
  have outOne (msg : Message) :
      Pr{let hidden ← sample}[∃ i : HiddenIndex positions,
        (hiddenRow120 compress msg digests i.val (hidden i)).2 = query.2] ≤
        (2 ^ 24 : ENNReal) * (1 / 2 ^ 1344) := by
    calc
      _ = Pr{let hidden ← sample}[∃ i ∈ (Finset.univ : Finset (HiddenIndex positions)),
            (hiddenRow120 compress msg digests i.val (hidden i)).2 = query.2] := by simp
      _ ≤ ∑ i : HiddenIndex positions, Pr{let hidden ← sample}[
            (hiddenRow120 compress msg digests i.val (hidden i)).2 = query.2] :=
          prEvent_exists_finset_le _ _ _
      _ ≤ ∑ _i : HiddenIndex positions, (1 : ENNReal) / 2 ^ 1344 :=
          Finset.sum_le_sum (fun i _ => key_output120_le compress msg i digests query.2)
      _ = (Fintype.card (HiddenIndex positions) : ENNReal) * (1 / 2 ^ 1344) := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right cardBound zero_le
  have outBoth : Pr{let hidden ← sample}[
      (∃ i : HiddenIndex positions, (hiddenRow120 compress msg₀ digests i.val (hidden i)).2 = query.2) ∨
      (∃ i : HiddenIndex positions, (hiddenRow120 compress msg₁ digests i.val (hidden i)).2 = query.2)] ≤
      (2 ^ 25 : ENNReal) * (1 / 2 ^ 1344) := by
    refine (prEvent_or_le sample _ _).trans ((add_le_add (outOne msg₀) (outOne msg₁)).trans_eq ?_)
    have h25 : (2 ^ 25 : ENNReal) = 2 ^ 24 + 2 ^ 24 := by ring
    rw [h25, add_mul]
  refine (prEvent_mono sample _ (fun hidden =>
    (∃ i : HiddenIndex positions, (hiddenRow120 compress msg₀ digests i.val (hidden i)).2 = query.2) ∨
    (∃ i : HiddenIndex positions, (hiddenRow120 compress msg₁ digests i.val (hidden i)).2 = query.2)) ?_).trans outBoth
  rintro hidden (⟨i, h⟩ | ⟨i, h⟩ | h | h)
  · exact absurd h (input_ne_capShaped compress i.val _ _ query.1 hq)
  · exact absurd h (input_ne_capShaped compress i.val _ _ query.1 hq)
  · exact Or.inl h
  · exact Or.inr h

/-- Trace bound with a cap prefix: the honest cap rows are charged `capRate`, the rest `hiddenRate120Pair`. -/
theorem fixed_reference_either_trace_hit_cap_le (positions : Positions) (compress : Compression)
    (digests : DigestTape) (msg₀ msg₁ : Message) (capRows trace : List Row)
    (shaped : ∀ row ∈ capRows, CapShaped row.1) :
    Pr{let hidden ← sampleKeyTape120 positions}[
      ∃ row ∈ capRows ++ trace, HitsEither120 compress digests msg₀ msg₁ row hidden] ≤
      (capRows.length : ENNReal) * capRate + (trace.length : ENNReal) * hiddenRate120Pair := by
  have hcap := prEvent_list_le capRows (sampleKeyTape120 positions)
    (fun row hidden => HitsEither120 compress digests msg₀ msg₁ row hidden)
    capRate (fun row mem => fixed_reference_either_hit_cap_le positions compress digests msg₀ msg₁ row
      (shaped row mem))
  have hrest := fixed_reference_either_trace_hit_le positions compress digests msg₀ msg₁ trace
  refine (prEvent_mono (sampleKeyTape120 positions) _
    (fun hidden => (∃ row ∈ capRows, HitsEither120 compress digests msg₀ msg₁ row hidden) ∨
      (∃ row ∈ trace, HitsEither120 compress digests msg₀ msg₁ row hidden)) ?_).trans
    ((prEvent_or_le _ _ _).trans (add_le_add hcap hrest))
  rintro hidden ⟨row, mem, hit⟩
  rcases List.mem_append.mp mem with m | m
  · exact Or.inl ⟨row, m, hit⟩
  · exact Or.inr ⟨row, m, hit⟩

/-- The allowance still closes at `(budget + 1) / 2^120` with 28 cap queries and the observer's
output allowance taken at `budget + 28`. -/
theorem cap_allowance_real_le (budget : Nat) (hsmall : budget < 2 ^ 120) :
    (budget : ℝ) * (1 / (2 : ℝ) ^ 120 + (2 : ℝ) ^ 25 * (1 / (2 : ℝ) ^ 1344)) +
      28 * ((2 : ℝ) ^ 25 * (1 / (2 : ℝ) ^ 1344)) +
      2 * ((2 : ℝ) ^ 24 * ((((budget : ℝ) + 28) + (2 : ℝ) ^ 24) / (2 : ℝ) ^ 1600)) +
      (2 : ℝ) ^ 50 * (1 / (2 : ℝ) ^ 256) ≤ ((budget : ℝ) + 1) / 2 ^ 120 := by
  have hb : (budget : ℝ) < (2 : ℝ) ^ 120 := by exact_mod_cast hsmall
  have hterm1 : (budget : ℝ) * ((2 : ℝ) ^ 25 * (1 / (2 : ℝ) ^ 1344)) +
      28 * ((2 : ℝ) ^ 25 * (1 / (2 : ℝ) ^ 1344)) ≤ 1 / (2 : ℝ) ^ 122 := by
    have hlt : (budget : ℝ) ≤ (2 : ℝ) ^ 120 := hb.le
    calc (budget : ℝ) * ((2 : ℝ) ^ 25 * (1 / (2 : ℝ) ^ 1344)) + 28 * ((2 : ℝ) ^ 25 * (1 / (2 : ℝ) ^ 1344))
        ≤ (2 : ℝ) ^ 120 * ((2 : ℝ) ^ 25 * (1 / (2 : ℝ) ^ 1344)) +
            28 * ((2 : ℝ) ^ 25 * (1 / (2 : ℝ) ^ 1344)) := by gcongr
      _ ≤ 1 / (2 : ℝ) ^ 122 := by norm_num
  have hterm2 : 2 * ((2 : ℝ) ^ 24 * ((((budget : ℝ) + 28) + (2 : ℝ) ^ 24) / (2 : ℝ) ^ 1600)) ≤
      1 / (2 : ℝ) ^ 122 := by
    have hlt : ((budget : ℝ) + 28) + (2 : ℝ) ^ 24 ≤ (2 : ℝ) ^ 121 := by
      linarith [show (28 : ℝ) + (2 : ℝ) ^ 24 ≤ (2 : ℝ) ^ 120 by norm_num]
    calc 2 * ((2 : ℝ) ^ 24 * ((((budget : ℝ) + 28) + (2 : ℝ) ^ 24) / (2 : ℝ) ^ 1600))
        ≤ 2 * ((2 : ℝ) ^ 24 * ((2 : ℝ) ^ 121 / (2 : ℝ) ^ 1600)) := by gcongr
      _ ≤ 1 / (2 : ℝ) ^ 122 := by norm_num
  have hterm3 : (2 : ℝ) ^ 50 * (1 / (2 : ℝ) ^ 256) ≤ 1 / (2 : ℝ) ^ 121 := by norm_num
  have hsplit : ((budget : ℝ) + 1) / 2 ^ 120 = (budget : ℝ) * (1 / (2 : ℝ) ^ 120) + 1 / 2 ^ 120 := by ring
  rw [hsplit]
  linarith [show (1 : ℝ) / 2 ^ 122 + 1 / 2 ^ 122 + 1 / 2 ^ 121 = 1 / 2 ^ 120 by norm_num]

/-! ### Cap programs: a prefix of forward permutation queries on cap-shaped inputs -/

/-- A computation that first asks forward permutation queries, then runs an arbitrary tail. -/
inductive CapProg (α : Type) where
  | done (tail : OracleComp World α) : CapProg α
  | ask (x : Block) (next : World.Range (Sum.inr (Sum.inr (Sum.inl x))) → CapProg α) : CapProg α

def CapProg.run {α : Type} : CapProg α → OracleComp World α
  | .done tail => tail
  | .ask x next =>
    (liftM (World.query (Sum.inr (Sum.inr (Sum.inl x)))) : OracleComp World _) >>= fun a => (next a).run

/-- At most `m` cap-shaped prefix queries, then a tail with at most `q` queries. -/
def CapProg.Good {α : Type} (q : Nat) : CapProg α → Nat → Prop
  | .done tail, _ => QueryBounded tail q
  | .ask x next, m => 0 < m ∧ CapShaped x ∧ ∀ a, (next a).Good q (m - 1)

theorem cap_trace_split {α : Type} (compress : Compression) (p : BiPermutation Block) (q : Nat)
    (prog : CapProg α) (m : Nat) (good : prog.Good q m) (result : α × List Row)
    (reached : result ∈ support (fixedOracleRun (fixedOracle compress p) (tracePermutation prog.run))) :
    ∃ capRows rest, result.2 = capRows ++ rest ∧ (∀ row ∈ capRows, CapShaped row.1) ∧
      capRows.length ≤ m ∧ rest.length ≤ q := by
  induction prog generalizing m result with
  | done tail =>
    simp only [CapProg.Good] at good
    exact ⟨[], result.2, rfl, by simp, Nat.zero_le _,
      trace_permutation_length _ tail q good result reached⟩
  | ask x next ih =>
    simp only [CapProg.Good] at good
    obtain ⟨mpos, shaped, rest⟩ := good
    simp only [CapProg.run] at reached
    rw [trace_permutation_run_query] at reached
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at reached
    obtain ⟨answer, _, tail, tailReached, rfl⟩ := reached
    obtain ⟨capRows, r, eq, sh, len, rl⟩ := ih answer (m - 1) (rest answer) tail tailReached
    refine ⟨(x, answer) :: capRows, r, ?_, ?_, ?_, rl⟩
    · first | (simp only [permutationHead, eq, List.singleton_append, List.cons_append]; done) | simp [permutationHead, eq]
    · intro row mem
      rcases List.mem_cons.mp mem with rfl | h
      · exact shaped
      · exact sh row h
    · simp only [List.length_cons]; omega

/-- Observer bound with a cap prefix: `m * capRate + q * hiddenRate120Pair`. -/
theorem cap_observer_either_hits (positions : Positions) (digests : DigestTape)
    (msg₀ msg₁ : Message) (compress : Compression) (p : BiPermutation Block)
    {α : Type} (prog : CapProg α) (m q : Nat) (good : prog.Good q m) :
    Pr{let result ← (do let hidden ← sampleKeyTape120 positions
                        let rows₀ := hiddenRows120 compress msg₀ digests hidden
                        let rows₁ := hiddenRows120 compress msg₁ digests hidden
                        flaggedRun (fixedOracle compress p) (marksReferencePair p (rows₀ ++ rows₁)) prog.run)}[
      result.2.2 = true] ≤ (m : ENNReal) * capRate + (q : ENNReal) * hiddenRate120Pair := by
  classical
  generalize hobs : prog.run = observer
  let oracle := fixedOracle compress p
  let traced := fixedOracleRun oracle (tracePermutation observer)
  let flag (hidden : KeyTape120 positions) (result : α × List Row) : α × Unit × Bool :=
    (result.1, (), result.2.any (rowHits
      (hiddenRows120 compress msg₀ digests hidden ++ hiddenRows120 compress msg₁ digests hidden)))
  have reordered := EvalDistEq.of_evalDist_eq
    (distribution_bind_comm (sampleKeyTape120 positions) traced (fun hidden result => pure (flag hidden result)))
  have eventEqual := reordered.prEvent_eq (fun flagged => flagged.2.2 = true)
  have expand (hidden : KeyTape120 positions) :
      flaggedRun oracle (marksReferencePair p
        (hiddenRows120 compress msg₀ digests hidden ++ hiddenRows120 compress msg₁ digests hidden)) observer =
        traced >>= fun result => pure (flag hidden result) := by
    unfold oracle traced flag
    rw [flagged_reference_trace]
    simp only [Bool.false_or, map_eq_bind_pure_comp]; rfl
  simp only [← show oracle = fixedOracle compress p from rfl, expand]
  rw [eventEqual]
  apply prEvent_bind_le_of_forall_le_of_support
  intro result present
  simp only [bind_pure_comp, prEvent_map, flag, List.any_eq_true, rowHits_either_iff]
  obtain ⟨capRows, rest, eq, sh, len, rl⟩ :=
    cap_trace_split compress p q prog m good result (by rw [hobs]; exact present)
  rw [eq]
  refine (fixed_reference_either_trace_hit_cap_le positions compress digests msg₀ msg₁ capRows rest sh).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast len) zero_le)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast rl) zero_le)

/-! ### `conditional_direct_distance` with an abstract observer hit cost (textual copy, one hypothesis changed) -/

theorem conditional_direct_distance_cap {α : Type} {positions : Positions} (cache : Cache)
    (compress : Compression) (msg₀ msg₁ : Message) (openedSalts : OpenedSalts120 positions)
    (opened : OpenedDigests positions)
    (observer : DigestTape → OracleComp World α) (firstStage openedRows : List Row)
    (q₁ budget : Nat) (hitCost : ENNReal)
    (seed : cache.entries = openedRows ++ firstStage)
    (firstCount : firstStage.length ≤ q₁)
    (q₁_le : q₁ ≤ budget)
    (openedCount : openedRows.length ≤ positions.card)
    (openedTagged : ∀ row ∈ openedRows, ∃ i : {i : Index // i ∈ positions},
      row.1 = input compress i.val (messageWords msg₀ i.val) (openedSalts i))
    (hits : ∀ (digests : DigestTape) (p : BiPermutation Block),
      Pr{let result ← (do let hidden ← sampleKeyTape120 positions
                          let rows₀ := hiddenRows120 compress msg₀ digests hidden
                          let rows₁ := hiddenRows120 compress msg₁ digests hidden
                          flaggedRun (fixedOracle compress p) (marksReferencePair p (rows₀ ++ rows₁))
                            (observer digests))}[result.2.2 = true] ≤ hitCost) :
    measureETVDist (conditionalGame120 cache compress msg₀ opened observer false)
      (conditionalGame120 cache compress msg₁ opened observer false) ≤
      (q₁ : ENNReal) * (1 / 2 ^ 120) +
        (2 ^ 49 : ENNReal) * (1 / 2 ^ 256) +
        Pr{let salts ← $ᵗ UnopenedSalts120 positions}[
          CrossHitOpened compress msg₀ msg₁ openedSalts salts] +
        (outputAllowance budget + outputAllowance budget) +
        hitCost := by
  classical
  let sample : ProbComp (UnopenedSalts120 positions) := $ᵗ UnopenedSalts120 positions
  let badFirst (salts : UnopenedSalts120 positions) : Prop :=
    (∃ old ∈ firstStage, HitsInputEither compress msg₀ msg₁ old.1 salts) ∨
      CrossHitHidden compress msg₀ msg₁ salts ∨
      CrossHitOpened compress msg₀ msg₁ openedSalts salts
  let g (msg : Message) (proposed : Bool) (salts : UnopenedSalts120 positions) : ProbComp α := do
    let p ← cache.sample
    let next := fun reverse p => fixedOracleRun (fixedOracle compress p)
      (observer (fullDigestTape opened (unpackDigests120 compress msg positions reverse.reverse)))
    let plans := unopenedPlans120 positions compress (messageWords msg) (publicSaltTape120 salts)
    if proposed then runProposed next p.val [] plans else runPlanned next p.val [] plans
  have sideClean (msg : Message) (salts : UnopenedSalts120 positions)
      (noCrossHidden : ¬ CrossHitMsg compress msg salts)
      (noCrossOpened : ¬ CrossHitOpenedOne compress msg₀ msg openedSalts salts)
      (hside : ∀ old ∈ firstStage, ∀ j : HiddenIndex positions,
        input compress j.val (messageWords msg j.val) (salts j) ≠ old.1) :
      measureETVDist (g msg false salts) (g msg true salts) ≤ outputAllowance budget := by
    have dist := planned_vs_proposed_distance
      (fun reverse p => fixedOracleRun (fixedOracle compress p)
        (observer (fullDigestTape opened (unpackDigests120 compress msg positions reverse.reverse))))
      cache []
      (unopenedPlans120 positions compress (messageWords msg) (publicSaltTape120 salts))
    refine dist.trans ?_
    exact clean_proposal_conflict_le cache compress msg₀ msg openedSalts firstStage openedRows budget seed
      (firstCount.trans q₁_le) openedCount openedTagged salts noCrossHidden noCrossOpened hside
  -- Define a conditional "truncated" distribution agreeing with `g msg true` on `¬ badFirst` and
  -- equal on `badFirst` so the `badFirst` penalty is paid ONLY ONCE across `msg₀` and `msg₁`!
  -- Wait: even simpler! On `sample`, couple `g msg₀ false` and `g msg₁ false` to `g msg₀ true` and
  -- `g msg₁ true` on `¬ badFirst`, and pay `1` on `badFirst`:
  -- Use `measureETVDist (sample >>= a) (sample >>= b) ≤ Pr[badFirst] + E[1_{¬bad} * d(a, b)]`?
  -- Notice `conditionalProgrammed120` averages `salts` inside `sampleKeyTape120`, so we need
  -- `g msg₀ true` vs `g msg₁ true` at the FULL `sample >>= g msg_b true` level!
  -- Trick: define `m₀ salts := if badFirst salts then g msg₀ false salts else g msg₀ true salts`
  -- NO — define `mix msg salts := if badFirst salts then g msg₀ false salts else g msg true salts`!
  -- Check:
  -- (A) `measureETVDist (sample >>= g msg₀ false) (sample >>= mix msg₀)`:
  --     On `badFirst salts`: `g msg₀ false salts = mix msg₀ salts` ⇒ distance = 0!
  --     On `¬ badFirst salts`: distance ≤ `outputAllowance budget`!
  --     So `measureETVDist (sample >>= g msg₀ false) (sample >>= mix msg₀) ≤ outputAllowance budget`!
  -- (B) `measureETVDist (sample >>= mix msg₁) (sample >>= g msg₁ false)`:
  --     On `badFirst salts`: distance ≤ 1!
  --     On `¬ badFirst salts`: distance ≤ `outputAllowance budget`!
  --     So `measureETVDist (sample >>= mix msg₁) (sample >>= g msg₁ false) ≤ Pr[badFirst] + outputAllowance budget`!
  -- (C) `measureETVDist (sample >>= mix msg₀) (sample >>= mix msg₁)`:
  --     Wait: `mix msg₀` and `mix msg₁` AGREE on `badFirst`, and equal `g msg₀ true` / `g msg₁ true` on `¬ badFirst`!
  --     Even better: define `h_b salts := if badFirst salts then pure default ...` — no, we don't have
  --     `Inhabited α`! Instead, compare `mix₀` vs `g msg₀ true`? That would pay `Pr[badFirst]` again!
  --     Wait: HOW do we bound `measureETVDist (sample >>= mix msg₀) (sample >>= mix msg₁)` WITHOUT paying
  --     `Pr[badFirst]` again?!
  --     LOOK! On `badFirst salts`, `mix msg₀ salts = mix msg₁ salts` (distance 0)!
  --     On `¬ badFirst salts`, `mix msg₀ salts = g msg₀ true salts` and `mix msg₁ salts = g msg₁ true salts`!
  --     WAIT: in `g msg_b true`, `salts` is ALREADY FIXED, and we ONLY integrate over `p` and `tape`!
  --     Can we bound `measureETVDist (g msg₀ true salts) (g msg₁ true salts)` FOR FIXED `salts`?
  --     YES!! Look at `programming_pair_distance_le_either_hit`:
  --     For FIXED `salts`, `g msg_b true salts =ᵈ digests >>= fun d => p >>= fun p => tail >>= fun tail => run (p.programRows (rows_b salts d tail)) (obs d)`!
  --     So for EVERY `salts` (even FIXED `salts`!):
  --     `measureETVDist (g msg₀ true salts) (g msg₁ true salts) ≤ Pr_{d, p, tail}[flaggedRun (fixedOracle c p) (marksEither salts d tail) (obs d) = true]`!!
  --     AND averaging that RHS over `salts` gives `Pr_{d, p, hidden}[flaggedRun ... = true] ≤ hitCost`!!
  --     OH!! GENIUS!! ZERO DOUBLE COUNTING OF `Pr[badFirst]`!!
  let tailTape := HiddenIndex positions → BitVec 1344
  let keyOf (salts : UnopenedSalts120 positions) (tails : tailTape) : KeyTape120 positions :=
    fun i => (salts i, tails i)
  let progAt (msg : Message) (salts : UnopenedSalts120 positions) : ProbComp α := do
    let digests ← $ᵗ UnopenedDigestTape positions
    let p ← cache.sample
    let tails ← $ᵗ tailTape
    let all := fullDigestTape opened digests
    fixedOracleRun (fixedOracle compress (p.val.programRows
      (hiddenRows120 compress msg all (keyOf salts tails)))) (observer all)
  -- Show `g msg true salts =ᵈ progAt msg salts` for every fixed `salts`!
  have progAt_eq (msg : Message) (salts : UnopenedSalts120 positions) :
      g msg true salts =ᵈ progAt msg salts := by
    let indices := hiddenIndices positions
    let plans := unopenedPlans120 positions compress (messageWords msg) (publicSaltTape120 salts)
    have hlen : plans.length = indices.length := by
      simp [plans, indices, unopenedPlans120, leaf_plans120_length]
    let run (tape : List Block) (p : Completion cache.entries) : ProbComp α :=
      fixedOracleRun (fixedOracle compress (p.val.programRows (plannedRows [] plans tape)))
        (observer (fullDigestTape opened (unpackDigests120 compress msg positions tape)))
    trans (sampleProposalTape indices.length >>= fun tape => cache.sample >>= run tape)
    · unfold g
      dsimp only [plans] at hlen
      simp only [ite_true, proposed_from_full_tape, hlen, List.append_nil, List.reverse_reverse]
      exact (EvalDistEq.of_evalDist_eq
        (distribution_bind_comm (sampleProposalTape indices.length) cache.sample run)).symm
    · trans (($ᵗ (HiddenIndex positions → Block)) >>= fun replies =>
          cache.sample >>= run (indices.map replies))
      · exact (uniform_enum_block_tape indices (Finset.nodup_toList _)
          (fun i => by simp [indices, hiddenIndices]) (fun tape => cache.sample >>= run tape)).symm
      · let factor : (HiddenIndex positions → Block) ≃
            (UnopenedDigestTape positions × tailTape) :=
          (Equiv.piCongrRight fun i : HiddenIndex positions => split compress msg i.val).trans
            (functionPairEquiv (HiddenIndex positions) (BitVec 256) (BitVec 1344))
        have tr := uniform_transport_bind (transportOfEquiv factor)
          (fun replies : HiddenIndex positions → Block => cache.sample >>= run (indices.map replies))
        refine tr.trans ?_
        rw [SampleableType.uniformSample_prod_eq_bind]
        simp only [bind_assoc, pure_bind]
        apply EvalDistEq.bind_right; intro digests
        have comm := EvalDistEq.of_evalDist_eq (distribution_bind_comm ($ᵗ tailTape) cache.sample
          (fun tails p => fixedOracleRun (fixedOracle compress (p.val.programRows
            (hiddenRows120 compress msg (fullDigestTape opened digests) (keyOf salts tails))))
            (observer (fullDigestTape opened digests))))
        refine (EvalDistEq.bind_right _ (fun tails => ?_)).trans comm
        have hrep : (transportOfEquiv factor).invFun (digests, tails) =
            hiddenReply120 compress msg (fullDigestTape opened digests) (keyOf salts tails) := by
          funext i
          have closed := i.property
          change (split compress msg i.val).symm (digests i, tails i) =
            leafReply compress msg i.val (fullDigestTape opened digests i.val) (tails i)
          simp only [fullDigestTape, closed, dite_false, leafReply]
        have hsalts : publicSaltTape120 salts = hiddenSalts120 (keyOf salts tails) := by
          funext i; unfold publicSaltTape120 hiddenSalts120 keyOf; split <;> rfl
        have hrows := hidden_rows120_match_plans compress msg (fullDigestTape opened digests)
          (keyOf salts tails) indices []
        have hrec := unpack_hidden_tape120 compress msg opened digests (keyOf salts tails)
        apply EvalDistEq.bind_right; intro p
        simp only [run, plans, unopenedPlans120, hrep, hsalts, indices, hiddenRows120] at hrows ⊢
        rw [hrows, hrec]
  -- Per-`salts` observer hit probability:
  let hitProb (salts : UnopenedSalts120 positions) : ENNReal :=
    Pr{let r ← (do let digests ← $ᵗ UnopenedDigestTape positions
                   let p ← cache.sample
                   let tails ← $ᵗ tailTape
                   let all := fullDigestTape opened digests
                   let rows₀ := hiddenRows120 compress msg₀ all (keyOf salts tails)
                   let rows₁ := hiddenRows120 compress msg₁ all (keyOf salts tails)
                   flaggedRun (fixedOracle compress p.val) (marksReferencePair p.val (rows₀ ++ rows₁))
                     (observer all))}[r.2.2 = true]
  have progDist (salts : UnopenedSalts120 positions) :
      measureETVDist (progAt msg₀ salts) (progAt msg₁ salts) ≤ hitProb salts := by
    have real : measureTVDist (progAt msg₀ salts) (progAt msg₁ salts) ≤ (hitProb salts).toReal := by
      unfold progAt hitProb
      refine (distance_bind_le_averaged_bad ($ᵗ UnopenedDigestTape positions) _ _ _ (fun digests =>
        distance_bind_le_averaged_bad cache.sample _ _ _ (fun p =>
          distance_bind_le_averaged_bad ($ᵗ tailTape) _ _ _ (fun tails =>
            programming_pair_distance_le_either_hit compress p.val
              (hiddenRows120 compress msg₀ (fullDigestTape opened digests) (keyOf salts tails))
              (hiddenRows120 compress msg₁ (fullDigestTape opened digests) (keyOf salts tails))
              (observer (fullDigestTape opened digests)))))).trans le_rfl
    rw [measureTVDist_eq_toReal_measureETVDist] at real
    exact (ENNReal.toReal_le_toReal (measureETVDist_ne_top _ _) (prEvent_ne_top _)).mp real
  -- Combine on `¬ badFirst salts`:
  have outerBound := distance_bind_le_bad_add sample (g msg₀ false) (g msg₁ false) badFirst
    (fun salts => (outputAllowance budget + outputAllowance budget) + hitProb salts) (by
      intro salts _ good
      have c₀ : measureETVDist (g msg₀ false salts) (g msg₀ true salts) ≤ outputAllowance budget :=
        sideClean msg₀ salts
          (fun h => good (Or.inr (Or.inl (Or.inl h))))
          (fun h => good (Or.inr (Or.inr (Or.inl h))))
          (fun old ho j heq => good (Or.inl ⟨old, ho, Or.inl ⟨j, heq⟩⟩))
      have c₁ : measureETVDist (g msg₁ false salts) (g msg₁ true salts) ≤ outputAllowance budget :=
        sideClean msg₁ salts
          (fun h => good (Or.inr (Or.inl (Or.inr h))))
          (fun h => good (Or.inr (Or.inr (Or.inr h))))
          (fun old ho j heq => good (Or.inl ⟨old, ho, Or.inr ⟨j, heq⟩⟩))
      have mid : measureETVDist (g msg₀ true salts) (g msg₁ true salts) ≤ hitProb salts := by
        unfold measureETVDist
        rw [(progAt_eq msg₀ salts).evalDist_eq, (progAt_eq msg₁ salts).evalDist_eq]
        exact progDist salts
      rw [measureETVDist_comm] at c₁
      refine (measureETVDist_triangle _ (g msg₀ true salts) _).trans ?_
      refine (add_le_add c₀ ((measureETVDist_triangle _ (g msg₁ true salts) _).trans
        (add_le_add mid c₁))).trans_eq ?_
      ring)
  refine outerBound.trans ?_
  -- Bound `Pr[badFirst]`:
  have badBound : Pr{let salts ← sample}[badFirst salts] ≤
      (q₁ : ENNReal) * (1 / 2 ^ 120) + (2 ^ 49 : ENNReal) * (1 / 2 ^ 256) +
        Pr{let salts ← sample}[CrossHitOpened compress msg₀ msg₁ openedSalts salts] := by
    have hfirst : Pr{let salts ← sample}[∃ old ∈ firstStage, HitsInputEither compress msg₀ msg₁ old.1 salts] ≤
        (q₁ : ENNReal) * (1 / 2 ^ 120) := by
      have h := prEvent_list_le firstStage sample
        (fun old salts => HitsInputEither compress msg₀ msg₁ old.1 salts)
        ((1 : ENNReal) / 2 ^ 120)
        (fun old _ => salts_input_either_le compress msg₀ msg₁ old.1)
      exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast firstCount) zero_le)
    refine (prEvent_or_le sample _ _).trans ?_
    refine (add_le_add hfirst ((prEvent_or_le sample _ _).trans
      (add_le_add (cross_hit_hidden_le compress msg₀ msg₁) le_rfl))).trans_eq ?_
    exact (add_assoc _ _ _).symm
  -- Split the `tsum` into constant `2 * outputAllowance budget` + averaged `hitProb`:
  have tsumSplit : (∑' salts : UnopenedSalts120 positions,
      Pr{let y ← sample}[y = salts] * ((outputAllowance budget + outputAllowance budget) + hitProb salts)) =
      (outputAllowance budget + outputAllowance budget) +
        Pr{let r ← (sample >>= fun salts => do
             let digests ← $ᵗ UnopenedDigestTape positions
             let p ← cache.sample
             let tails ← $ᵗ tailTape
             let all := fullDigestTape opened digests
             let rows₀ := hiddenRows120 compress msg₀ all (keyOf salts tails)
             let rows₁ := hiddenRows120 compress msg₁ all (keyOf salts tails)
             flaggedRun (fixedOracle compress p.val) (marksReferencePair p.val (rows₀ ++ rows₁))
               (observer all))}[r.2.2 = true] := by
    have hmul : ∀ salts, Pr{let y ← sample}[y = salts] *
        ((outputAllowance budget + outputAllowance budget) + hitProb salts) =
        Pr{let y ← sample}[y = salts] * (outputAllowance budget + outputAllowance budget) +
        Pr{let y ← sample}[y = salts] * hitProb salts := fun _ => mul_add _ _ _
    simp_rw [hmul]
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
    rw [← prEvent_bind_eq_tsum sample _ (fun (r : α × Unit × Bool) => r.2.2 = true)]
  rw [tsumSplit]
  -- Bound the averaged `hitProb` by `hitCost`:
  have avgHit : Pr{let r ← (sample >>= fun salts => do
       let digests ← $ᵗ UnopenedDigestTape positions
       let p ← cache.sample
       let tails ← $ᵗ tailTape
       let all := fullDigestTape opened digests
       let rows₀ := hiddenRows120 compress msg₀ all (keyOf salts tails)
       let rows₁ := hiddenRows120 compress msg₁ all (keyOf salts tails)
       flaggedRun (fixedOracle compress p.val) (marksReferencePair p.val (rows₀ ++ rows₁))
         (observer all))}[r.2.2 = true] ≤ hitCost := by
    -- Reorder `(salts, digests, p, tails)` to `(digests, p, hidden)`!
    let inner (digests : UnopenedDigestTape positions) (p : Completion cache.entries)
        (hidden : KeyTape120 positions) :=
      let all := fullDigestTape opened digests
      flaggedRun (fixedOracle compress p.val)
        (marksReferencePair p.val (hiddenRows120 compress msg₀ all hidden ++
          hiddenRows120 compress msg₁ all hidden)) (observer all)
    have reord : (sample >>= fun salts => do
         let digests ← $ᵗ UnopenedDigestTape positions
         let p ← cache.sample
         let tails ← $ᵗ tailTape
         inner digests p (keyOf salts tails)) =ᵈ
        (do let digests ← $ᵗ UnopenedDigestTape positions
            let p ← cache.sample
            let hidden ← sampleKeyTape120 positions
            inner digests p hidden) := by
      trans (do let digests ← $ᵗ UnopenedDigestTape positions
                let salts ← sample
                let p ← cache.sample
                let tails ← $ᵗ tailTape
                inner digests p (keyOf salts tails))
      · exact EvalDistEq.of_evalDist_eq (distribution_bind_comm sample ($ᵗ UnopenedDigestTape positions) _)
      · apply EvalDistEq.bind_right; intro digests
        trans (do let p ← cache.sample
                  let salts ← sample
                  let tails ← $ᵗ tailTape
                  inner digests p (keyOf salts tails))
        · exact EvalDistEq.of_evalDist_eq (distribution_bind_comm sample cache.sample _)
        · apply EvalDistEq.bind_right; intro p
          let pairEquiv := functionPairEquiv (HiddenIndex positions) Salt120 (BitVec 1344)
          have h := uniform_transport_bind (transportOfEquiv pairEquiv.symm)
            (fun pair : UnopenedSalts120 positions × tailTape => inner digests p (keyOf pair.1 pair.2))
          rw [SampleableType.uniformSample_prod_eq_bind] at h
          simp only [bind_assoc, pure_bind] at h
          unfold sampleKeyTape120
          refine h.trans (EvalDistEq.bind_right _ (fun hidden => ?_))
          have hk : keyOf ((transportOfEquiv pairEquiv.symm).invFun hidden).1
              ((transportOfEquiv pairEquiv.symm).invFun hidden).2 = hidden := by
            funext i; rfl
          rw [hk]
    rw [reord.prEvent_eq]
    apply prEvent_bind_le_of_forall_le_of_support; intro digests _
    apply prEvent_bind_le_of_forall_le_of_support; intro p _
    exact hits (fullDigestTape opened digests) p.val
  calc Pr{let salts ← sample}[badFirst salts] +
        ((outputAllowance budget + outputAllowance budget) + _)
      ≤ ((q₁ : ENNReal) * (1 / 2 ^ 120) + (2 ^ 49 : ENNReal) * (1 / 2 ^ 256) +
          Pr{let salts ← sample}[CrossHitOpened compress msg₀ msg₁ openedSalts salts]) +
        ((outputAllowance budget + outputAllowance budget) + hitCost) :=
        add_le_add badBound (add_le_add le_rfl avgHit)
    _ = _ := (add_assoc _ _ _).symm

end
end GradedTwoPermutation.Sampling.C18
