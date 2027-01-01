import CommitGolfCandidate.C18.Leaf
import CommitGolfCandidate.GradedReference.MirrorHidingConditional
import CommitGolfCandidate.GradedReference.MirrorHidingEager

/-! # Direct 2-Game Coupling Hiding Proof for 120-bit (15-byte) Leaf Salts

Proves `scheme.Hiding (fun _ budget => min 1 (((budget : ℝ) + 1) / 2 ^ 120))`
with exact constant `1` on the query term `(q₁ + q₂) / 2^120` by:
1. Jointly splitting `Hiding.QueryBound adversary budget` into `q₁` (choose) and
   `q₂ ≤ budget - q₁` (observe) via `lazy_run_joint_budget`.
2. Conditioning the outer `UnopenedSalts120` draw on a single combined first-stage
   input-hit event `BadFirstInput` (`≤ q₁ / 2^120`, NOT `2 * q₁ / 2^120`), reusing
   `planned_vs_proposed_distance` verbatim on each side off `BadFirstInput`.
3. Coupling `conditionalProgrammed₀` and `conditionalProgrammed₁` directly via
   `oracle_change_distance_le_hit` with combined mark predicate
   `marksReferencePair p (rows₀ ++ rows₁)`, charged against the unprogrammed run
   (`≤ q₂ * (1 / 2^120 + 2^25 / 2^1344)`, NOT `2 * q₂ / 2^120`).
4. Deterministic tag disjointness (`C18.input_disjoint`) eliminates both unopened
   input repeats (`0`) and opened-vs-unopened input hits (`0`). -/
namespace GradedTwoPermutation.Sampling.C18
open CommitGolf OracleComp GradedParent GradedTwoPermutation.RV64
open GradedTwoPermutation.Sampling.Mirror
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 2048
set_option autoImplicit false

section
noncomputable local instance directFunctionSampler {ι α : Type} [Fintype ι] [Fintype α] [Nonempty α] :
    SampleableType (ι → α) := by
  classical
  exact SampleableType.ofFintype _

local instance directDiscreteSpace {α : Type} : MeasurableSpace α := ⊤

/-! ### 1. 120-bit Salt Tape & Key Tape Helpers -/

abbrev Key120 := Salt120 × BitVec 1344
abbrev KeyTape120 (positions : Positions) := HiddenIndex positions → Key120
abbrev RawTape120 (positions : Positions) := HiddenIndex positions → Salt120 × Block

noncomputable def sampleKeyTape120 (positions : Positions) : ProbComp (KeyTape120 positions) :=
  $ᵗ KeyTape120 positions

def publicOpenedSalts120 {positions : Positions} (salts : OpenedSalts120 positions) (i : Index) : Salt120 :=
  if h : i ∈ positions then salts ⟨i, h⟩ else 0

def publicSaltTape120 {positions : Positions} (salts : UnopenedSalts120 positions) (i : Index) : Salt120 :=
  if h : i ∉ positions then salts ⟨i, h⟩ else 0

def hiddenSalts120 {positions : Positions} (hidden : KeyTape120 positions) (i : Index) : Salt120 :=
  if h : i ∉ positions then (hidden ⟨i, h⟩).1 else 0

def combineSaltTape120 (positions : Positions) (opened : OpenedSalts120 positions)
    (unopened : UnopenedSalts120 positions) : CompleteSaltTape120 := fun i =>
  if h : i ∈ positions then opened ⟨i, h⟩ else unopened ⟨i, h⟩

def splitSaltTapeEquiv120 (positions : Positions) :
    CompleteSaltTape120 ≃ OpenedSalts120 positions × UnopenedSalts120 positions where
  toFun salts := (fun i => salts i.val, fun i => salts i.val)
  invFun pair := combineSaltTape120 positions pair.1 pair.2
  left_inv salts := by
    funext i
    dsimp only [combineSaltTape120]
    split <;> rfl
  right_inv pair := by
    ext i <;> simp [combineSaltTape120, i.property]

theorem split_salt_tape120 {α : Type} (positions : Positions)
    (next : CompleteSaltTape120 → ProbComp α) :
    (sampleCompleteSaltTape120 >>= next) =ᵈ
      (do let opened ← $ᵗ OpenedSalts120 positions
          let unopened ← $ᵗ UnopenedSalts120 positions
          next (combineSaltTape120 positions opened unopened)) := by
  unfold sampleCompleteSaltTape120
  let : SampleableType CompleteSaltTape120 := completeSalt120Sampler
  apply (uniform_transport_bind (transportOfEquiv (splitSaltTapeEquiv120 positions)) next).trans
  rw [SampleableType.uniformSample_prod_eq_bind]
  simp only [bind_assoc, pure_bind]
  rfl

def leafPlans120 (compress : Compression) (messages : Index → Words 32)
    (salts : Index → Salt120) (indices : List Index) : List InputPlan :=
  indices.map fun i => fun _ => input compress i (messages i) (salts i)

theorem leaf_plans120_length (compress : Compression) (messages : Index → Words 32)
    (salts : Index → Salt120) (indices : List Index) :
    (leafPlans120 compress messages salts indices).length = indices.length := by
  simp [leafPlans120]

theorem leaf_plan120_inputs (compress : Compression) (messages : Index → Words 32)
    (salts : Index → Salt120) (indices : List Index) (answers tape : List Block)
    (length : tape.length = indices.length) :
    (plannedRows answers (leafPlans120 compress messages salts indices) tape).map Prod.fst =
      indices.map fun i => input compress i (messages i) (salts i) := by
  induction indices generalizing answers tape with
  | nil => cases tape <;> simp [leafPlans120, plannedRows]
  | cons idx rest ih =>
    cases tape with
    | nil => simp at length
    | cons first tail =>
      have exactTail : tail.length = rest.length := by
        simp only [List.length_cons] at length; omega
      change input compress idx (messages idx) (salts idx) ::
        (plannedRows (first :: answers) (leafPlans120 compress messages salts rest) tail).map Prod.fst =
        input compress idx (messages idx) (salts idx) ::
          rest.map fun i => input compress i (messages i) (salts i)
      rw [ih _ _ exactTail]

noncomputable def unopenedPlans120 (positions : Positions) (compress : Compression)
    (messages : Index → Words 32) (salts : Index → Salt120) : List InputPlan :=
  leafPlans120 compress messages salts ((hiddenIndices positions).map Subtype.val)

noncomputable def hiddenInputs120 (positions : Positions) (compress : Compression)
    (messages : Index → Words 32) (salts : UnopenedSalts120 positions) : List Block :=
  (hiddenIndices positions).map fun j => input compress j.val (messages j.val) (salts j)

def CrossHitMsg {positions : Positions} (compress : Compression) (msg : Message)
    (salts : UnopenedSalts120 positions) : Prop :=
  ∃ i j : HiddenIndex positions, i ≠ j ∧
    input compress i.val (messageWords msg i.val) (salts i) =
      input compress j.val (messageWords msg j.val) (salts j)

def CrossHitHidden {positions : Positions} (compress : Compression) (msg₀ msg₁ : Message)
    (salts : UnopenedSalts120 positions) : Prop :=
  CrossHitMsg compress msg₀ salts ∨ CrossHitMsg compress msg₁ salts

def CrossHitOpenedOne {positions : Positions} (compress : Compression) (msg₀ msg : Message)
    (opened : OpenedSalts120 positions) (unopened : UnopenedSalts120 positions) : Prop :=
  ∃ (i : {i : Index // i ∈ positions}) (j : HiddenIndex positions),
    input compress i.val (messageWords msg₀ i.val) (opened i) =
      input compress j.val (messageWords msg j.val) (unopened j)

def CrossHitOpened {positions : Positions} (compress : Compression) (msg₀ msg₁ : Message)
    (opened : OpenedSalts120 positions) (unopened : UnopenedSalts120 positions) : Prop :=
  CrossHitOpenedOne compress msg₀ msg₀ opened unopened ∨
    CrossHitOpenedOne compress msg₀ msg₁ opened unopened

theorem hidden_inputs120_nodup_of_no_cross (positions : Positions) (compress : Compression)
    (msg : Message) (salts : UnopenedSalts120 positions)
    (noCross : ¬ CrossHitMsg compress msg salts) :
    (hiddenInputs120 positions compress (messageWords msg) salts).Nodup := by
  unfold hiddenInputs120
  refine (Finset.nodup_toList _).map_on ?_
  intro a _ b _ eq
  by_contra ne
  exact noCross ⟨a, b, ne, eq⟩

theorem unopened_plan120_inputs (positions : Positions) (compress : Compression)
    (messages : Index → Words 32) (salts : UnopenedSalts120 positions) (tape : List Block)
    (length : tape.length = (hiddenIndices positions).length) :
    (plannedRows [] (unopenedPlans120 positions compress messages (publicSaltTape120 salts)) tape).map
        Prod.fst = hiddenInputs120 positions compress messages salts := by
  unfold unopenedPlans120 hiddenInputs120
  rw [leaf_plan120_inputs compress messages (publicSaltTape120 salts) _ [] tape (by simpa using length),
    List.map_map]
  refine List.map_congr_left fun j _ => ?_
  have salt : publicSaltTape120 salts j.val = salts j := by
    unfold publicSaltTape120; exact dite_eq_left j.property
  simp only [Function.comp_apply, salt]

def hiddenRow120 (compress : Compression) (msg : Message) (digests : DigestTape)
    (i : Index) (key : Key120) : Row :=
  (input compress i (messageWords msg i) key.1, leafReply compress msg i (digests i) key.2)

def hiddenRowsFor120 {positions : Positions} (compress : Compression) (msg : Message)
    (digests : DigestTape) (hidden : KeyTape120 positions)
    (indices : List (HiddenIndex positions)) : List Row :=
  indices.map fun idx => hiddenRow120 compress msg digests idx.val (hidden idx)

noncomputable def hiddenRows120 {positions : Positions} (compress : Compression) (msg : Message)
    (digests : DigestTape) (hidden : KeyTape120 positions) : List Row :=
  hiddenRowsFor120 compress msg digests hidden (hiddenIndices positions)

def hiddenReply120 {positions : Positions} (compress : Compression) (msg : Message)
    (digests : DigestTape) (hidden : KeyTape120 positions) (i : HiddenIndex positions) : Block :=
  leafReply compress msg i.val (digests i.val) (hidden i).2

theorem hidden_rows120_match_plans {positions : Positions} (compress : Compression) (msg : Message)
    (digests : DigestTape) (hidden : KeyTape120 positions)
    (indices : List (HiddenIndex positions)) (answers : List Block) :
    plannedRows answers
      (leafPlans120 compress (messageWords msg) (hiddenSalts120 hidden) (indices.map Subtype.val))
      (indices.map (hiddenReply120 compress msg digests hidden)) =
      hiddenRowsFor120 compress msg digests hidden indices := by
  induction indices generalizing answers with
  | nil => rfl
  | cons idx rest ih =>
    have salt : hiddenSalts120 hidden idx.val = (hidden idx).1 := by
      unfold hiddenSalts120; exact dite_eq_left idx.property
    change (input compress idx.val (messageWords msg idx.val) (hiddenSalts120 hidden idx.val),
        leafReply compress msg idx.val (digests idx.val) (hidden idx).2) ::
      plannedRows (leafReply compress msg idx.val (digests idx.val) (hidden idx).2 :: answers)
        (leafPlans120 compress (messageWords msg) (hiddenSalts120 hidden) (rest.map Subtype.val))
        (rest.map (hiddenReply120 compress msg digests hidden)) =
      hiddenRow120 compress msg digests idx.val (hidden idx) ::
        hiddenRowsFor120 compress msg digests hidden rest
    rw [salt, ih]; rfl

noncomputable def readOpenedDigests120 (compress : Compression) (msg : Message)
    (positions : Positions) (tape : List Block) : OpenedDigests positions :=
  fun i => ((tape[positions.toList.idxOf i.val]?).map (c18Digest compress msg i.val)).getD 0

noncomputable def unpackDigests120 (compress : Compression) (msg : Message)
    (positions : Positions) (tape : List Block) : UnopenedDigestTape positions :=
  fun i => ((tape[(hiddenIndices positions).idxOf i]?).map (c18Digest compress msg i.val)).getD 0

theorem unpack_hidden_tape120 {positions : Positions} (compress : Compression) (msg : Message)
    (opened : OpenedDigests positions) (closed : UnopenedDigestTape positions)
    (hidden : KeyTape120 positions) :
    unpackDigests120 compress msg positions
      ((hiddenIndices positions).map (hiddenReply120 compress msg (fullDigestTape opened closed) hidden)) =
      closed := by
  funext i
  have belongs : i ∈ hiddenIndices positions := by simp [hiddenIndices]
  unfold unpackDigests120
  simp only [List.getElem?_map, List.getElem?_idxOf belongs, Option.map_some, Option.getD_some]
  have hit : fullDigestTape opened closed i.val = closed i := by
    unfold fullDigestTape; exact dite_eq_right i.property
  change c18Digest compress msg i.val (leafReply compress msg i.val (fullDigestTape opened closed i.val) (hidden i).2) = closed i
  rw [c18Digest_reply, hit]

theorem opened_read_agree120 {State : Type} {openingSize : Nat} (compress : Compression)
    (ch : Hiding.HidingChallenge State openingSize) (tape : List Block) :
    readOpenedDigests120 compress ch.message₁ ch.positions tape =
      readOpenedDigests120 compress ch.message₀ ch.positions tape := by
  funext i
  unfold readOpenedDigests120
  have hdig : c18Digest compress ch.message₁ i.val = c18Digest compress ch.message₀ i.val := by
    funext x; rw [c18Digest_eq, c18Digest_eq, opened_message_same ch i]
  rw [hdig]

def splitKey120 (compress : Compression) (msg : Message) (i : Index) :
    (Salt120 × Block) ≃ (BitVec 256 × Key120) where
  toFun raw := ((split compress msg i raw.2).1, raw.1, (split compress msg i raw.2).2)
  invFun sep := (sep.2.1, (split compress msg i).symm (sep.1, sep.2.2))
  left_inv raw := by rcases raw with ⟨s, y⟩; simp
  right_inv sep := by rcases sep with ⟨d, s, t⟩; simp

def factorReplies120 (compress : Compression) (msg : Message) (positions : Positions) :
    RawTape120 positions ≃ (UnopenedDigestTape positions × KeyTape120 positions) :=
  (Equiv.piCongrRight fun i : HiddenIndex positions => splitKey120 compress msg i.val).trans
    (functionPairEquiv (HiddenIndex positions) (BitVec 256) Key120)

theorem expose_unopened_digests120 {α : Type} (compress : Compression) (msg : Message)
    (positions : Positions) (next : UnopenedDigestTape positions → KeyTape120 positions → ProbComp α) :
    (do let raw ← $ᵗ RawTape120 positions
        let sep := factorReplies120 compress msg positions raw
        next sep.1 sep.2) =ᵈ
      (do let digests ← $ᵗ UnopenedDigestTape positions
          let hidden ← sampleKeyTape120 positions
          next digests hidden) := by
  have h := (uniform_transport_bind (transportOfEquiv (factorReplies120 compress msg positions).symm)
    (fun pair => next pair.1 pair.2)).symm
  refine h.trans ?_
  rw [SampleableType.uniformSample_prod_eq_bind]
  simp only [bind_assoc, pure_bind]; rfl

/-! ### 2. Single-Query Hit Bounds (Exact Constant 1 on `1 / 2^120`) -/

theorem two_coord_salt_le {ι : Type} [Fintype ι] [DecidableEq ι]
    [SampleableType (ι → Salt120)]
    {i j : ι} (hij : i ≠ j) (a b : Salt120) :
    Pr{let f ← $ᵗ (ι → Salt120)}[f i = a ∧ f j = b] ≤ (1 : ENNReal) / 2 ^ 256 := by
  let read : (ι → Salt120) ≃ Salt120 × ({k : ι // k ≠ i} → Salt120) :=
    Equiv.piSplitAt i (fun _ => Salt120)
  have h1 : (do let f ← $ᵗ (ι → Salt120); pure (f i, f j)) =ᵈ
      (do let x ← $ᵗ Salt120; let y ← $ᵗ Salt120; pure (x, y)) := by
    have sep := (uniform_transport_bind (transportOfEquiv read.symm)
      (fun p : Salt120 × ({k : ι // k ≠ i} → Salt120) =>
        (pure (p.1, p.2 ⟨j, hij.symm⟩) : ProbComp (Salt120 × Salt120)))).symm
    have eq1 : (do let f ← $ᵗ (ι → Salt120); pure (f i, f j)) =
        (do let f ← $ᵗ (ι → Salt120); pure ((read f).1, (read f).2 ⟨j, hij.symm⟩)) := rfl
    rw [eq1]
    apply sep.trans
    rw [SampleableType.uniformSample_prod_eq_bind]
    simp only [bind_assoc, pure_bind]
    apply EvalDistEq.bind_right; intro x
    exact uniform_tape_coordinate (ι := {k : ι // k ≠ i}) (α := Salt120)
      ⟨j, hij.symm⟩ (fun y => pure (x, y))
  have lhsEq : Pr{let f ← $ᵗ (ι → Salt120)}[f i = a ∧ f j = b] =
      Pr{let pair ← (do let f ← $ᵗ (ι → Salt120); pure (f i, f j))}[pair = (a, b)] := by
    rw [bind_pure_comp, prEvent_map]; simp only [Prod.mk.injEq]
  rw [lhsEq, h1.prEvent_eq, prEvent_bind_eq_tsum]
  have hsingle : ∀ x : Salt120, x ≠ a →
      Pr{let u ← $ᵗ Salt120}[u = x] *
        Pr{let pair ← (do let y ← $ᵗ Salt120; pure (x, y))}[pair = (a, b)] = 0 := by
    intro x hxa
    have h0 : Pr{let pair ← (do let y ← $ᵗ Salt120; pure (x, y))}[pair = (a, b)] = 0 := by
      rw [bind_pure_comp, prEvent_map]
      exact prEvent_eq_zero_of_forall_mem_support _ _ (fun _ _ h => hxa (congrArg Prod.fst h))
    rw [h0, mul_zero]
  rw [tsum_eq_single a hsingle]
  have hy : Pr{let pair ← (do let y ← $ᵗ Salt120; pure (a, y))}[pair = (a, b)] ≤ (1 : ENNReal) / 2 ^ 128 := by
    rw [bind_pure_comp, prEvent_map]
    simp only [Prod.mk.injEq, true_and]
    exact uniform_injective_guess id Function.injective_id b
  have hx : Pr{let u ← $ᵗ Salt120}[u = a] ≤ (1 : ENNReal) / 2 ^ 128 :=
    uniform_injective_guess id Function.injective_id a
  refine (mul_le_mul' hx hy).trans_eq ?_
  rw [one_div, one_div,
    ← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness)), ← pow_add]

theorem cross_hit_msg_le {positions : Positions} (compress : Compression) (msg : Message) :
    Pr{let salts ← $ᵗ UnopenedSalts120 positions}[CrossHitMsg compress msg salts] ≤
      (2 ^ 48 : ENNReal) * (1 / 2 ^ 256) := by
  let sample : ProbComp (UnopenedSalts120 positions) := $ᵗ UnopenedSalts120 positions
  have step : Pr{let salts ← sample}[CrossHitMsg compress msg salts] ≤
      Pr{let salts ← sample}[∃ i ∈ (Finset.univ : Finset (HiddenIndex positions)),
        ∃ j ∈ (Finset.univ : Finset (HiddenIndex positions)),
          c3pEven i.val ∧ ¬ c3pEven j.val ∧
          salts i = crossEvenTarget compress j.val (messageWords msg j.val) ∧
          salts j = crossOddTarget compress i.val (messageWords msg i.val)] := by
    apply prEvent_mono
    rintro salts ⟨i, j, hij, heq⟩
    by_cases hi : c3pEven i.val
    · by_cases hj : c3pEven j.val
      · exact (input_disjoint_same_parity (by simp only [hi, hj]) (fun h => hij (Subtype.ext h)) heq).elim
      · obtain ⟨hs, ht⟩ := cross_parity_eq_salts hi hj heq
        exact ⟨i, Finset.mem_univ i, j, Finset.mem_univ j, hi, hj, hs, ht⟩
    · by_cases hj : c3pEven j.val
      · obtain ⟨hs, ht⟩ := cross_parity_eq_salts hj hi heq.symm
        exact ⟨j, Finset.mem_univ j, i, Finset.mem_univ i, hj, hi, hs, ht⟩
      · exact (input_disjoint_same_parity (by simp only [hi, hj]) (fun h => hij (Subtype.ext h)) heq).elim
  have cardBound : (Fintype.card (HiddenIndex positions) : ENNReal) ≤ 2 ^ 24 := by
    have n : Fintype.card (HiddenIndex positions) ≤ 2 ^ 24 :=
      (Fintype.card_le_of_injective (fun i : HiddenIndex positions => i.val) Subtype.val_injective).trans_eq
        (Fintype.card_fin _)
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ENNReal)).mpr n
  have inner (i : HiddenIndex positions) :
      Pr{let salts ← sample}[∃ j ∈ (Finset.univ : Finset (HiddenIndex positions)),
        c3pEven i.val ∧ ¬ c3pEven j.val ∧
        salts i = crossEvenTarget compress j.val (messageWords msg j.val) ∧
        salts j = crossOddTarget compress i.val (messageWords msg i.val)] ≤
      (2 ^ 24 : ENNReal) * (1 / 2 ^ 256) := by
    refine (prEvent_exists_finset_le _ _ _).trans ?_
    have each (j : HiddenIndex positions) :
        Pr{let salts ← sample}[c3pEven i.val ∧ ¬ c3pEven j.val ∧
          salts i = crossEvenTarget compress j.val (messageWords msg j.val) ∧
          salts j = crossOddTarget compress i.val (messageWords msg i.val)] ≤
        (1 : ENNReal) / 2 ^ 256 := by
      by_cases hpar : c3pEven i.val ∧ ¬ c3pEven j.val
      · have hne : i ≠ j := fun h => hpar.2 (h ▸ hpar.1)
        refine (prEvent_mono sample _
          (fun s => s i = crossEvenTarget compress j.val (messageWords msg j.val) ∧
                    s j = crossOddTarget compress i.val (messageWords msg i.val))
          (fun _ h => ⟨h.2.2.1, h.2.2.2⟩)).trans ?_
        exact two_coord_salt_le hne _ _
      · exact (prEvent_eq_zero_of_forall_mem_support _ _ (fun _ _ h => hpar ⟨h.1, h.2.1⟩)).le.trans zero_le
    calc _ ≤ ∑ _j : HiddenIndex positions, (1 : ENNReal) / 2 ^ 256 :=
          Finset.sum_le_sum (fun j _ => each j)
      _ = (Fintype.card (HiddenIndex positions) : ENNReal) * (1 / 2 ^ 256) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (2 ^ 24 : ENNReal) * (1 / 2 ^ 256) := mul_le_mul_of_nonneg_right cardBound zero_le
  refine step.trans ((prEvent_exists_finset_le _ _ _).trans ?_)
  calc _ ≤ ∑ _i : HiddenIndex positions, (2 ^ 24 : ENNReal) * (1 / 2 ^ 256) :=
        Finset.sum_le_sum (fun i _ => inner i)
    _ = (Fintype.card (HiddenIndex positions) : ENNReal) * ((2 ^ 24 : ENNReal) * (1 / 2 ^ 256)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (2 ^ 24 : ENNReal) * ((2 ^ 24 : ENNReal) * (1 / 2 ^ 256)) :=
        mul_le_mul_of_nonneg_right cardBound zero_le
    _ = (2 ^ 48 : ENNReal) * (1 / 2 ^ 256) := by
        rw [← mul_assoc, ← pow_add]

theorem cross_hit_hidden_le {positions : Positions} (compress : Compression) (msg₀ msg₁ : Message) :
    Pr{let salts ← $ᵗ UnopenedSalts120 positions}[CrossHitHidden compress msg₀ msg₁ salts] ≤
      (2 ^ 49 : ENNReal) * (1 / 2 ^ 256) := by
  refine (prEvent_or_le _ _ _).trans ((add_le_add (cross_hit_msg_le compress msg₀)
    (cross_hit_msg_le compress msg₁)).trans_eq ?_)
  have h49 : (2 ^ 49 : ENNReal) = 2 ^ 48 + 2 ^ 48 := by rw [pow_succ', two_mul]
  rw [h49, add_mul]

theorem cross_hit_opened_one_le {positions : Positions} (compress : Compression)
    (msg₀ msg : Message) :
    Pr{let pair ← (do let opened ← $ᵗ OpenedSalts120 positions
                      let unopened ← $ᵗ UnopenedSalts120 positions
                      pure (opened, unopened))}[
      CrossHitOpenedOne compress msg₀ msg pair.1 pair.2] ≤ (2 ^ 48 : ENNReal) * (1 / 2 ^ 256) := by
  let : SampleableType CompleteSaltTape120 := completeSalt120Sampler
  have eqSplit := (split_salt_tape120 positions (fun s : CompleteSaltTape120 =>
    (pure (fun i : {i // i ∈ positions} => s i.val,
           fun j : HiddenIndex positions => s j.val) :
      ProbComp (OpenedSalts120 positions × UnopenedSalts120 positions)))).prEvent_eq
      (fun pair => CrossHitOpenedOne compress msg₀ msg pair.1 pair.2)
  have hcomb : ∀ (opened : OpenedSalts120 positions) (unopened : UnopenedSalts120 positions),
      ((fun i : {i // i ∈ positions} => combineSaltTape120 positions opened unopened i.val),
       (fun j : HiddenIndex positions => combineSaltTape120 positions opened unopened j.val)) =
      (opened, unopened) := by
    intro opened unopened
    apply Prod.ext
    · funext i; simp [combineSaltTape120, i.property]
    · funext j; simp [combineSaltTape120, j.property]
  have rhsClean : (do let opened ← $ᵗ OpenedSalts120 positions
                      let unopened ← $ᵗ UnopenedSalts120 positions
                      pure (fun i : {i // i ∈ positions} => combineSaltTape120 positions opened unopened i.val,
                            fun j : HiddenIndex positions => combineSaltTape120 positions opened unopened j.val)) =
      (do let opened ← $ᵗ OpenedSalts120 positions
          let unopened ← $ᵗ UnopenedSalts120 positions
          pure (opened, unopened)) := by
    simp_rw [hcomb]
  rw [rhsClean] at eqSplit
  rw [← eqSplit, bind_pure_comp, prEvent_map]
  let sample : ProbComp CompleteSaltTape120 := sampleCompleteSaltTape120
  let pairType := {i : Index // i ∈ positions} × HiddenIndex positions
  let U : Finset pairType := Finset.univ
  have step : Pr{let s ← sample}[∃ i : {i // i ∈ positions}, ∃ j : HiddenIndex positions,
      input compress i.val (messageWords msg₀ i.val) (s i.val) =
        input compress j.val (messageWords msg j.val) (s j.val)] ≤
      Pr{let s ← sample}[∃ p ∈ U,
        (c3pEven p.1.val ∧ ¬ c3pEven p.2.val ∧
          s p.1.val = crossEvenTarget compress p.2.val (messageWords msg p.2.val) ∧
          s p.2.val = crossOddTarget compress p.1.val (messageWords msg₀ p.1.val)) ∨
        (¬ c3pEven p.1.val ∧ c3pEven p.2.val ∧
          s p.2.val = crossEvenTarget compress p.1.val (messageWords msg₀ p.1.val) ∧
          s p.1.val = crossOddTarget compress p.2.val (messageWords msg p.2.val))] := by
    apply prEvent_mono
    rintro s ⟨i, j, heq⟩
    have hne : i.val ≠ j.val := fun h => j.property (h ▸ i.property)
    by_cases hi : c3pEven i.val
    · by_cases hj : c3pEven j.val
      · exact (input_disjoint_same_parity (by simp only [hi, hj]) hne heq).elim
      · obtain ⟨hs, ht⟩ := cross_parity_eq_salts hi hj heq
        exact ⟨(i, j), Finset.mem_univ (i, j), Or.inl ⟨hi, hj, hs, ht⟩⟩
    · by_cases hj : c3pEven j.val
      · obtain ⟨hs, ht⟩ := cross_parity_eq_salts hj hi heq.symm
        exact ⟨(i, j), Finset.mem_univ (i, j), Or.inr ⟨hi, hj, hs, ht⟩⟩
      · exact (input_disjoint_same_parity (by simp only [hi, hj]) hne heq).elim
  refine step.trans ((prEvent_exists_finset_le _ _ _).trans ?_)
  have each (p : pairType) :
      Pr{let s ← sample}[
        (c3pEven p.1.val ∧ ¬ c3pEven p.2.val ∧
          s p.1.val = crossEvenTarget compress p.2.val (messageWords msg p.2.val) ∧
          s p.2.val = crossOddTarget compress p.1.val (messageWords msg₀ p.1.val)) ∨
        (¬ c3pEven p.1.val ∧ c3pEven p.2.val ∧
          s p.2.val = crossEvenTarget compress p.1.val (messageWords msg₀ p.1.val) ∧
          s p.1.val = crossOddTarget compress p.2.val (messageWords msg p.2.val))] ≤
      (1 : ENNReal) / 2 ^ 256 := by
    have hne : p.1.val ≠ p.2.val := fun h => p.2.property (h ▸ p.1.property)
    by_cases h1 : c3pEven p.1.val
    · by_cases h2 : c3pEven p.2.val
      · exact (prEvent_eq_zero_of_forall_mem_support _ _ (fun _ _ h => by
          rcases h with h | h
          · exact h.2.1 h2
          · exact h.1 h1)).le.trans zero_le
      · refine (prEvent_mono sample _
          (fun s => s p.1.val = crossEvenTarget compress p.2.val (messageWords msg p.2.val) ∧
                    s p.2.val = crossOddTarget compress p.1.val (messageWords msg₀ p.1.val))
          (fun _ h => by rcases h with h | h; exact ⟨h.2.2.1, h.2.2.2⟩; exact (h.1 h1).elim)).trans ?_
        exact two_coord_salt_le hne _ _
    · by_cases h2 : c3pEven p.2.val
      · refine (prEvent_mono sample _
          (fun s => s p.2.val = crossEvenTarget compress p.1.val (messageWords msg₀ p.1.val) ∧
                    s p.1.val = crossOddTarget compress p.2.val (messageWords msg p.2.val))
          (fun _ h => by rcases h with h | h; exact (h1 h.1).elim; exact ⟨h.2.2.1, h.2.2.2⟩)).trans ?_
        exact two_coord_salt_le hne.symm _ _
      · exact (prEvent_eq_zero_of_forall_mem_support _ _ (fun _ _ h => by
          rcases h with h | h
          · exact h1 h.1
          · exact h2 h.2.1)).le.trans zero_le
  have hcard : (U.card : ENNReal) ≤ 2 ^ 48 := by
    have n1 : Fintype.card {i : Index // i ∈ positions} ≤ 2 ^ 24 :=
      (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq (Fintype.card_fin _)
    have n2 : Fintype.card (HiddenIndex positions) ≤ 2 ^ 24 :=
      (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq (Fintype.card_fin _)
    have n3 : U.card ≤ 2 ^ 48 := by
      change Fintype.card pairType ≤ 2 ^ 48
      rw [Fintype.card_prod]
      calc _ ≤ 2 ^ 24 * 2 ^ 24 := Nat.mul_le_mul n1 n2
        _ = 2 ^ 48 := by rw [← pow_add]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ENNReal)).mpr n3
  calc _ ≤ ∑ _p ∈ U, (1 : ENNReal) / 2 ^ 256 := Finset.sum_le_sum (fun p _ => each p)
    _ = (U.card : ENNReal) * (1 / 2 ^ 256) := by simp [nsmul_eq_mul]
    _ ≤ (2 ^ 48 : ENNReal) * (1 / 2 ^ 256) := mul_le_mul_of_nonneg_right hcard zero_le

theorem cross_hit_opened_le {positions : Positions} (compress : Compression)
    (msg₀ msg₁ : Message) :
    Pr{let pair ← (do let opened ← $ᵗ OpenedSalts120 positions
                      let unopened ← $ᵗ UnopenedSalts120 positions
                      pure (opened, unopened))}[
      CrossHitOpened compress msg₀ msg₁ pair.1 pair.2] ≤ (2 ^ 49 : ENNReal) * (1 / 2 ^ 256) := by
  refine (prEvent_or_le _ _ _).trans ((add_le_add (cross_hit_opened_one_le compress msg₀ msg₀)
    (cross_hit_opened_one_le compress msg₀ msg₁)).trans_eq ?_)
  have h49 : (2 ^ 49 : ENNReal) = 2 ^ 48 + 2 ^ 48 := by rw [pow_succ', two_mul]
  rw [h49, add_mul]

/-- Combined input hit for either message vector under a single salt tape. -/
def HitsInputEither {positions : Positions} (compress : Compression)
    (msg₀ msg₁ : Message) (guess : Block) (salts : UnopenedSalts120 positions) : Prop :=
  (∃ i : HiddenIndex positions, input compress i.val (messageWords msg₀ i.val) (salts i) = guess) ∨
  (∃ i : HiddenIndex positions, input compress i.val (messageWords msg₁ i.val) (salts i) = guess)

theorem salts_input_either_le {positions : Positions} (compress : Compression)
    (msg₀ msg₁ : Message) (guess : Block) :
    Pr{let salts ← $ᵗ UnopenedSalts120 positions}[
      HitsInputEither compress msg₀ msg₁ guess salts] ≤ (1 : ENNReal) / 2 ^ 120 := by
  classical
  let sample : ProbComp (UnopenedSalts120 positions) := $ᵗ UnopenedSalts120 positions
  have half (b : Bool) : Pr{let salts ← sample}[∃ i : HiddenIndex positions,
      tag i.val = tagFieldB b guess ∧ salts i = saltFieldB b guess] ≤ (1 : ENNReal) / 2 ^ 128 := by
    apply tagged_event_le (tag := fun i : HiddenIndex positions => tag i.val = tagFieldB b guess)
    · intro i j hi hj
      exact Subtype.ext (index_eq i.val j.val (hi.trans hj.symm))
    · rintro i _ ⟨ht, _⟩; exact ht
    · intro i
      refine (prEvent_mono _ _ _ (fun _ h => h.2)).trans ?_
      have coord := (uniform_tape_coordinate (ι := HiddenIndex positions) (α := Salt120)
        (β := Salt120) i (fun s => pure s)).prEvent_eq (fun s => s = saltFieldB b guess)
      rw [bind_pure_comp, prEvent_map, bind_pure] at coord
      rw [coord]
      exact uniform_injective_guess id Function.injective_id (saltFieldB b guess)
  have step : Pr{let salts ← sample}[HitsInputEither compress msg₀ msg₁ guess salts] ≤
      Pr{let salts ← sample}[
        (∃ i : HiddenIndex positions, tag i.val = tagFieldB false guess ∧ salts i = saltFieldB false guess) ∨
        (∃ i : HiddenIndex positions, tag i.val = tagFieldB true guess ∧ salts i = saltFieldB true guess)] := by
    apply prEvent_mono
    rintro salts (⟨i, h⟩ | ⟨i, h⟩)
    · by_cases he : c3pEven i.val
      · have ht := tag_inputB compress i.val (messageWords msg₀ i.val) (salts i)
        have hs := salt_inputB compress i.val (messageWords msg₀ i.val) (salts i)
        simp only [he, decide_true, Bool.not_true] at ht hs
        exact Or.inl ⟨i, ht.symm.trans (congrArg (tagFieldB false) h), hs.symm.trans (congrArg (saltFieldB false) h)⟩
      · have ht := tag_inputB compress i.val (messageWords msg₀ i.val) (salts i)
        have hs := salt_inputB compress i.val (messageWords msg₀ i.val) (salts i)
        simp only [he, decide_false, Bool.not_false] at ht hs
        exact Or.inr ⟨i, ht.symm.trans (congrArg (tagFieldB true) h), hs.symm.trans (congrArg (saltFieldB true) h)⟩
    · by_cases he : c3pEven i.val
      · have ht := tag_inputB compress i.val (messageWords msg₁ i.val) (salts i)
        have hs := salt_inputB compress i.val (messageWords msg₁ i.val) (salts i)
        simp only [he, decide_true, Bool.not_true] at ht hs
        exact Or.inl ⟨i, ht.symm.trans (congrArg (tagFieldB false) h), hs.symm.trans (congrArg (saltFieldB false) h)⟩
      · have ht := tag_inputB compress i.val (messageWords msg₁ i.val) (salts i)
        have hs := salt_inputB compress i.val (messageWords msg₁ i.val) (salts i)
        simp only [he, decide_false, Bool.not_false] at ht hs
        exact Or.inr ⟨i, ht.symm.trans (congrArg (tagFieldB true) h), hs.symm.trans (congrArg (saltFieldB true) h)⟩
  refine step.trans ((prEvent_or_le _ _ _).trans ((add_le_add (half false) (half true)).trans ?_))
  have hsum : (1 : ENNReal) / 2 ^ 128 + 1 / 2 ^ 128 = 1 / 2 ^ 127 := by
    rw [← ENNReal.add_div, one_add_one_eq_two, pow_succ']
    simpa only [mul_one] using ENNReal.mul_div_mul_left (c := (2 : ENNReal)) 1 (2 ^ 127)
      (by positivity) (by finiteness)
  rw [hsum]
  exact ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num) (by decide : 120 ≤ 127)) 1

def HitsEither120 {positions : Positions} (compress : Compression) (digests : DigestTape)
    (msg₀ msg₁ : Message) (query : Row) (hidden : KeyTape120 positions) : Prop :=
  (∃ i : HiddenIndex positions, (hiddenRow120 compress msg₀ digests i.val (hidden i)).1 = query.1) ∨
  (∃ i : HiddenIndex positions, (hiddenRow120 compress msg₁ digests i.val (hidden i)).1 = query.1) ∨
  (∃ i : HiddenIndex positions, (hiddenRow120 compress msg₀ digests i.val (hidden i)).2 = query.2) ∨
  (∃ i : HiddenIndex positions, (hiddenRow120 compress msg₁ digests i.val (hidden i)).2 = query.2)

noncomputable def hiddenRate120Pair : ENNReal :=
  1 / 2 ^ 120 + (2 ^ 25 : ENNReal) * (1 / 2 ^ 1344)

theorem hidden_rate120_pair_ne_top : hiddenRate120Pair ≠ ⊤ := by
  unfold hiddenRate120Pair; finiteness

theorem coordinate_prob120 {positions : Positions} (index : HiddenIndex positions)
    (event : Key120 → Prop) :
    Pr{let hidden ← sampleKeyTape120 positions}[event (hidden index)] =
      Pr{let key ← $ᵗ Key120}[event key] := by
  have h := (uniform_tape_coordinate (ι := HiddenIndex positions) (α := Key120)
    (β := Key120) index (fun key => pure key)).prEvent_eq event
  rw [bind_pure_comp, prEvent_map, bind_pure] at h
  exact h

theorem key_output120_le {positions : Positions} (compress : Compression) (msg : Message)
    (i : HiddenIndex positions) (digests : DigestTape) (guess : Block) :
    Pr{let hidden ← sampleKeyTape120 positions}[
      (hiddenRow120 compress msg digests i.val (hidden i)).2 = guess] ≤ (1 : ENNReal) / 2 ^ 1344 := by
  rw [coordinate_prob120 i (fun k => (hiddenRow120 compress msg digests i.val k).2 = guess),
    SampleableType.uniformSample_prod_eq_bind]
  simp only [hiddenRow120]
  apply prEvent_bind_le_of_forall_le_of_support
  intro salt _
  change Pr{let _ ← _}[_] ≤ _
  rw [bind_pure_comp, prEvent_map]
  exact uniform_injective_guess _ (leafReply_injective compress msg i.val (digests i.val)) guess

theorem fixed_reference_either_hit_le (positions : Positions) (compress : Compression)
    (digests : DigestTape) (msg₀ msg₁ : Message) (query : Row) :
    Pr{let hidden ← sampleKeyTape120 positions}[
      HitsEither120 compress digests msg₀ msg₁ query hidden] ≤ hiddenRate120Pair := by
  classical
  let sample := sampleKeyTape120 positions
  have inputBound : Pr{let hidden ← sample}[
      (∃ i : HiddenIndex positions, (hiddenRow120 compress msg₀ digests i.val (hidden i)).1 = query.1) ∨
      (∃ i : HiddenIndex positions, (hiddenRow120 compress msg₁ digests i.val (hidden i)).1 = query.1)] ≤
      (1 : ENNReal) / 2 ^ 120 := by
    have half (b : Bool) : Pr{let hidden ← sample}[∃ i : HiddenIndex positions,
        tag i.val = tagFieldB b query.1 ∧ (hidden i).1 = saltFieldB b query.1] ≤ (1 : ENNReal) / 2 ^ 128 := by
      apply tagged_event_le (tag := fun i : HiddenIndex positions => tag i.val = tagFieldB b query.1)
      · intro i j hi hj; exact Subtype.ext (index_eq i.val j.val (hi.trans hj.symm))
      · rintro i _ ⟨ht, _⟩; exact ht
      · intro i
        refine (prEvent_mono _ _ _ (fun _ h => h.2)).trans ?_
        rw [coordinate_prob120 i (fun k => k.1 = saltFieldB b query.1),
          SampleableType.uniformSample_prod_eq_bind]
        have eq := (drop_independent_suffix ($ᵗ Salt120) ($ᵗ BitVec 1344)).prEvent_eq
          (fun s => s = saltFieldB b query.1)
        exact eq.le.trans (uniform_injective_guess id Function.injective_id (saltFieldB b query.1))
    have step : Pr{let hidden ← sample}[
        (∃ i : HiddenIndex positions, (hiddenRow120 compress msg₀ digests i.val (hidden i)).1 = query.1) ∨
        (∃ i : HiddenIndex positions, (hiddenRow120 compress msg₁ digests i.val (hidden i)).1 = query.1)] ≤
        Pr{let hidden ← sample}[
          (∃ i : HiddenIndex positions, tag i.val = tagFieldB false query.1 ∧ (hidden i).1 = saltFieldB false query.1) ∨
          (∃ i : HiddenIndex positions, tag i.val = tagFieldB true query.1 ∧ (hidden i).1 = saltFieldB true query.1)] := by
      apply prEvent_mono
      rintro hidden (⟨i, h⟩ | ⟨i, h⟩)
      · by_cases he : c3pEven i.val
        · have ht := tag_inputB compress i.val (messageWords msg₀ i.val) (hidden i).1
          have hs := salt_inputB compress i.val (messageWords msg₀ i.val) (hidden i).1
          simp only [he, decide_true, Bool.not_true] at ht hs
          exact Or.inl ⟨i, ht.symm.trans (congrArg (tagFieldB false) h), hs.symm.trans (congrArg (saltFieldB false) h)⟩
        · have ht := tag_inputB compress i.val (messageWords msg₀ i.val) (hidden i).1
          have hs := salt_inputB compress i.val (messageWords msg₀ i.val) (hidden i).1
          simp only [he, decide_false, Bool.not_false] at ht hs
          exact Or.inr ⟨i, ht.symm.trans (congrArg (tagFieldB true) h), hs.symm.trans (congrArg (saltFieldB true) h)⟩
      · by_cases he : c3pEven i.val
        · have ht := tag_inputB compress i.val (messageWords msg₁ i.val) (hidden i).1
          have hs := salt_inputB compress i.val (messageWords msg₁ i.val) (hidden i).1
          simp only [he, decide_true, Bool.not_true] at ht hs
          exact Or.inl ⟨i, ht.symm.trans (congrArg (tagFieldB false) h), hs.symm.trans (congrArg (saltFieldB false) h)⟩
        · have ht := tag_inputB compress i.val (messageWords msg₁ i.val) (hidden i).1
          have hs := salt_inputB compress i.val (messageWords msg₁ i.val) (hidden i).1
          simp only [he, decide_false, Bool.not_false] at ht hs
          exact Or.inr ⟨i, ht.symm.trans (congrArg (tagFieldB true) h), hs.symm.trans (congrArg (saltFieldB true) h)⟩
    refine step.trans ((prEvent_or_le _ _ _).trans ((add_le_add (half false) (half true)).trans ?_))
    have hsum : (1 : ENNReal) / 2 ^ 128 + 1 / 2 ^ 128 = 1 / 2 ^ 127 := by
      rw [← ENNReal.add_div, one_add_one_eq_two, pow_succ']
      simpa only [mul_one] using ENNReal.mul_div_mul_left (c := (2 : ENNReal)) 1 (2 ^ 127)
        (by positivity) (by finiteness)
    rw [hsum]
    exact ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num) (by decide : 120 ≤ 127)) 1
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
    ((∃ i, (hiddenRow120 compress msg₀ digests i.val (hidden i)).1 = query.1) ∨
     (∃ i, (hiddenRow120 compress msg₁ digests i.val (hidden i)).1 = query.1)) ∨
    ((∃ i, (hiddenRow120 compress msg₀ digests i.val (hidden i)).2 = query.2) ∨
     (∃ i, (hiddenRow120 compress msg₁ digests i.val (hidden i)).2 = query.2))) ?_).trans
    ((prEvent_or_le sample _ _).trans (add_le_add inputBound outBoth))
  rintro hidden (h | h | h | h)
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem fixed_reference_either_trace_hit_le (positions : Positions) (compress : Compression)
    (digests : DigestTape) (msg₀ msg₁ : Message) (trace : List Row) :
    Pr{let hidden ← sampleKeyTape120 positions}[
      ∃ row ∈ trace, HitsEither120 compress digests msg₀ msg₁ row hidden] ≤
      (trace.length : ENNReal) * hiddenRate120Pair :=
  prEvent_list_le trace (sampleKeyTape120 positions)
    (fun row hidden => HitsEither120 compress digests msg₀ msg₁ row hidden)
    hiddenRate120Pair (fun row _ => fixed_reference_either_hit_le positions compress digests msg₀ msg₁ row)

/-! ### 3. Direct Pair Programming Distance (No Triangle Inequality Through Reference) -/

private theorem pair_unchanged_of_unmarked (compress : Compression) (p : BiPermutation Block)
    (rows₀ rows₁ : List Row) (query : World.Domain)
    (unmarked : marksReferencePair p (rows₀ ++ rows₁) query = false) :
    (fixedOracle compress (p.programRows rows₀)).world query =
      (fixedOracle compress (p.programRows rows₁)).world query ∧
    (fixedOracle compress (p.programRows rows₀)).world query =
      (fixedOracle compress p).world query := by
  have unm₀ : marksReferencePair p rows₀ query = false := by
    rcases query with _ | (_ | (_ | _)) <;>
      simp only [marksReferencePair, List.any_append, Bool.or_eq_false_iff] at unmarked ⊢
    · exact unmarked.1
    · exact unmarked.1
  have unm₁ : marksReferencePair p rows₁ query = false := by
    rcases query with _ | (_ | (_ | _)) <;>
      simp only [marksReferencePair, List.any_append, Bool.or_eq_false_iff] at unmarked ⊢
    · exact unmarked.2
    · exact unmarked.2
  have eq₀ : (fixedOracle compress p).world query = (fixedOracle compress (p.programRows rows₀)).world query := by
    rcases query with _ | (_ | (x | y))
    · rfl
    · rfl
    · have disj : ∀ row ∈ rows₀, x ≠ row.1 ∧ p.forward x ≠ row.2 := by
        intro row hr; apply not_or.mp; intro hit
        have m : marksReferencePair p rows₀ (.inr (.inr (.inl x))) = true :=
          List.any_eq_true.mpr ⟨row, hr, decide_eq_true hit⟩
        rw [m] at unm₀; contradiction
      change (pure (p.forward x) : ProbComp Block) = pure ((p.programRows rows₀).forward x)
      rw [p.program_rows_forward_unchanged rows₀ x disj]
    · have disj : ∀ row ∈ rows₀, p.inverse y ≠ row.1 ∧ y ≠ row.2 := by
        intro row hr; apply not_or.mp; intro hit
        have m : marksReferencePair p rows₀ (.inr (.inr (.inr y))) = true :=
          List.any_eq_true.mpr ⟨row, hr, decide_eq_true hit⟩
        rw [m] at unm₀; contradiction
      change (pure (p.inverse y) : ProbComp Block) = pure ((p.programRows rows₀).inverse y)
      rw [p.program_rows_inverse_unchanged rows₀ y disj]
  have eq₁ : (fixedOracle compress p).world query = (fixedOracle compress (p.programRows rows₁)).world query := by
    rcases query with _ | (_ | (x | y))
    · rfl
    · rfl
    · have disj : ∀ row ∈ rows₁, x ≠ row.1 ∧ p.forward x ≠ row.2 := by
        intro row hr; apply not_or.mp; intro hit
        have m : marksReferencePair p rows₁ (.inr (.inr (.inl x))) = true :=
          List.any_eq_true.mpr ⟨row, hr, decide_eq_true hit⟩
        rw [m] at unm₁; contradiction
      change (pure (p.forward x) : ProbComp Block) = pure ((p.programRows rows₁).forward x)
      rw [p.program_rows_forward_unchanged rows₁ x disj]
    · have disj : ∀ row ∈ rows₁, p.inverse y ≠ row.1 ∧ y ≠ row.2 := by
        intro row hr; apply not_or.mp; intro hit
        have m : marksReferencePair p rows₁ (.inr (.inr (.inr y))) = true :=
          List.any_eq_true.mpr ⟨row, hr, decide_eq_true hit⟩
        rw [m] at unm₁; contradiction
      change (pure (p.inverse y) : ProbComp Block) = pure ((p.programRows rows₁).inverse y)
      rw [p.program_rows_inverse_unchanged rows₁ y disj]
  exact ⟨eq₀.symm.trans eq₁, eq₀.symm⟩

private theorem flagged_hit_eq_of_agree (left right : Oracle) (marked : World.Domain → Bool)
    (agree : ∀ query, marked query = false → left.world query = right.world query)
    {α : Type} (computation : OracleComp World α) (flag : Bool) :
    Pr{let r ← flaggedRun left marked computation flag}[r.2.2 = true] =
      Pr{let r ← flaggedRun right marked computation flag}[r.2.2 = true] := by
  induction computation using OracleComp.inductionOn generalizing flag with
  | pure value =>
    simp [flaggedRun]
  | query_bind query next ih =>
    rw [flagged_run_query_bind, flagged_run_query_bind]
    cases hit : marked query with
    | false =>
      rw [agree query hit]
      simp only [Bool.or_false]
      rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
      congr 1; funext ans
      rw [ih ans flag]
    | true =>
      have always (o : Oracle) :
          Pr{let r ← (o.world query >>= fun ans => flaggedRun o marked (next ans) (flag || true))}[
            r.2.2 = true] = 1 := by
        apply (prEvent_eq_one_iff _ _).mpr
        intro r hr
        rw [mem_support_bind_iff] at hr
        obtain ⟨ans, _, hr'⟩ := hr
        simp only [Bool.or_true] at hr'
        have mono : ∀ (c : OracleComp World α) (r : α × Unit × Bool),
            r ∈ support (flaggedRun o marked c true) → r.2.2 = true := by
          intro c
          induction c using OracleComp.inductionOn with
          | pure v =>
            intro r h; simp [flaggedRun] at h; subst h; rfl
          | query_bind q k ihk =>
            intro r h
            rw [flagged_run_query_bind, mem_support_bind_iff] at h
            obtain ⟨a, _, ha⟩ := h
            simp only [Bool.true_or] at ha
            exact ihk a r ha
        exact mono (next ans) r hr'
      rw [always left, always right]

theorem programming_pair_distance_le_either_hit (compress : Compression) (p : BiPermutation Block)
    (rows₀ rows₁ : List Row) {α : Type} (computation : OracleComp World α) :
    measureTVDist
      (fixedOracleRun (fixedOracle compress (p.programRows rows₀)) computation)
      (fixedOracleRun (fixedOracle compress (p.programRows rows₁)) computation) ≤
    (Pr{let result ← flaggedRun (fixedOracle compress p) (marksReferencePair p (rows₀ ++ rows₁)) computation}[
      result.2.2 = true]).toReal := by
  have h := oracle_change_distance_le_hit
    (fixedOracle compress (p.programRows rows₀))
    (fixedOracle compress (p.programRows rows₁))
    (marksReferencePair p (rows₀ ++ rows₁))
    (fun q hq => (pair_unchanged_of_unmarked compress p rows₀ rows₁ q hq).1)
    computation
  have eq := flagged_hit_eq_of_agree
    (fixedOracle compress (p.programRows rows₀))
    (fixedOracle compress p)
    (marksReferencePair p (rows₀ ++ rows₁))
    (fun q hq => (pair_unchanged_of_unmarked compress p rows₀ rows₁ q hq).2)
    computation false
  simpa only [prEvent_map] using h.trans (le_of_eq (congrArg ENNReal.toReal eq))

theorem rowHits_either_iff {positions : Positions} (compress : Compression)
    (msg₀ msg₁ : Message) (digests : DigestTape) (hidden : KeyTape120 positions) (query : Row) :
    rowHits (hiddenRows120 compress msg₀ digests hidden ++ hiddenRows120 compress msg₁ digests hidden) query = true ↔
      HitsEither120 compress digests msg₀ msg₁ query hidden := by
  classical
  simp only [rowHits, List.any_append, Bool.or_eq_true, List.any_eq_true, hiddenRows120,
    hiddenRowsFor120, hiddenIndices, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
    decide_eq_true_eq, HitsEither120]
  constructor
  · rintro (⟨row, ⟨i, rfl⟩, h | h⟩ | ⟨row, ⟨i, rfl⟩, h | h⟩)
    · exact Or.inl ⟨i, h.symm⟩
    · exact Or.inr (Or.inr (Or.inl ⟨i, h.symm⟩))
    · exact Or.inr (Or.inl ⟨i, h.symm⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨i, h.symm⟩))
  · rintro (⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩)
    · exact Or.inl ⟨_, ⟨i, rfl⟩, Or.inl h.symm⟩
    · exact Or.inr ⟨_, ⟨i, rfl⟩, Or.inl h.symm⟩
    · exact Or.inl ⟨_, ⟨i, rfl⟩, Or.inr h.symm⟩
    · exact Or.inr ⟨_, ⟨i, rfl⟩, Or.inr h.symm⟩

theorem independent_hidden_observer_either_hits (positions : Positions) (digests : DigestTape)
    (msg₀ msg₁ : Message) (compress : Compression) (p : BiPermutation Block)
    {α : Type} (observer : OracleComp World α) (budget : Nat) (bounded : QueryBounded observer budget) :
    Pr{let result ← (do let hidden ← sampleKeyTape120 positions
                        let rows₀ := hiddenRows120 compress msg₀ digests hidden
                        let rows₁ := hiddenRows120 compress msg₁ digests hidden
                        flaggedRun (fixedOracle compress p) (marksReferencePair p (rows₀ ++ rows₁)) observer)}[
      result.2.2 = true] ≤ (budget : ENNReal) * hiddenRate120Pair := by
  classical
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
  have cost := fixed_reference_either_trace_hit_le positions compress digests msg₀ msg₁ result.2
  refine cost.trans (mul_le_mul_of_nonneg_right ?_ zero_le)
  exact_mod_cast trace_permutation_length oracle observer budget bounded result present

theorem independent_hidden_observer_either_distance (positions : Positions) (digests : DigestTape)
    (msg₀ msg₁ : Message) (compress : Compression) (p : BiPermutation Block)
    {α : Type} (observer : OracleComp World α) (budget : Nat) (bounded : QueryBounded observer budget) :
    measureETVDist
      (sampleKeyTape120 positions >>= fun hidden => fixedOracleRun
        (fixedOracle compress (p.programRows (hiddenRows120 compress msg₀ digests hidden))) observer)
      (sampleKeyTape120 positions >>= fun hidden => fixedOracleRun
        (fixedOracle compress (p.programRows (hiddenRows120 compress msg₁ digests hidden))) observer) ≤
      (budget : ENNReal) * hiddenRate120Pair := by
  classical
  have finite : (budget : ENNReal) * hiddenRate120Pair ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top budget) hidden_rate120_pair_ne_top
  have real : measureTVDist
      (sampleKeyTape120 positions >>= fun hidden => fixedOracleRun
        (fixedOracle compress (p.programRows (hiddenRows120 compress msg₀ digests hidden))) observer)
      (sampleKeyTape120 positions >>= fun hidden => fixedOracleRun
        (fixedOracle compress (p.programRows (hiddenRows120 compress msg₁ digests hidden))) observer) ≤
      ((budget : ENNReal) * hiddenRate120Pair).toReal := by
    refine (distance_bind_le_averaged_bad (sampleKeyTape120 positions) _ _
      (fun hidden => flaggedRun (fixedOracle compress p)
        (marksReferencePair p (hiddenRows120 compress msg₀ digests hidden ++
          hiddenRows120 compress msg₁ digests hidden)) observer)
      (fun hidden => programming_pair_distance_le_either_hit compress p
        (hiddenRows120 compress msg₀ digests hidden)
        (hiddenRows120 compress msg₁ digests hidden) observer)).trans ?_
    exact ENNReal.toReal_mono finite
      (independent_hidden_observer_either_hits positions digests msg₀ msg₁ compress p observer budget bounded)
  rw [measureTVDist_eq_toReal_measureETVDist] at real
  exact (ENNReal.toReal_le_toReal (measureETVDist_ne_top _ _) finite).mp real

/-! ### 4. Joint Budget Split for `lazyRun` -/

theorem lazy_run_joint_budget {α : Type} (compress : Compression)
    (program : OracleComp World α) (cache : Cache) (result : α × Cache)
    (present : result ∈ support (lazyRun compress program cache)) :
    ∃ calls : Nat,
      (result.1, calls) ∈ support (Hiding.counted program) ∧
      result.2.entries.length ≤ cache.entries.length + calls := by
  induction program using OracleComp.inductionOn generalizing cache result with
  | pure value =>
    simp only [lazyRun, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at present
    subst result
    refine ⟨0, ?_, Nat.le_add_right _ _⟩
    change (value, Multiplicative.toAdd (1 : Multiplicative Nat)) ∈
      support (pure (value, (1 : Multiplicative Nat)) >>= fun v => pure (v.1, Multiplicative.toAdd v.2))
    simp
  | query_bind query next ih =>
    have expand : lazyRun compress ((liftM (World.query query) : OracleComp World _) >>= next) cache =
        (lazyHandler compress query).run cache >>= fun r => lazyRun compress (next r.1) r.2 := by
      simp [lazyRun, simulateQ_bind, StateT.run_bind]
    rw [expand] at present
    obtain ⟨⟨answer, middle⟩, reached, finished⟩ := (mem_support_bind_iff _ _ _).mp present
    have advances : middle.entries.length ≤ cache.entries.length + Oracle.callCost query := by
      rcases query with coins | (inp | (inp | out))
      · simp only [lazyHandler, StateT.run_monadLift, mem_support_bind_iff, support_pure,
          Set.mem_singleton_iff] at reached
        obtain ⟨_, _, same⟩ := reached; cases same; rfl
      · simp only [lazyHandler, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
        cases reached; exact Nat.le_succ _
      · exact forward_cache_growth cache inp (answer, middle) reached
      · exact inverse_cache_growth cache out (answer, middle) reached
    obtain ⟨tailCalls, inCounted, tailLen⟩ := ih answer middle result finished
    refine ⟨Oracle.callCost query + tailCalls, ?_, by omega⟩
    rw [Hiding.counted, costDist, instrumentedRun, simulateQ_bind, simulateQ_query, WriterT.run_bind]
    refine (mem_support_bind_iff _ _ _).mpr
      ⟨(answer, (Multiplicative.ofAdd (Oracle.callCost query) : Multiplicative Nat)), ?_, ?_⟩
    · simp [QueryImpl.withAddCost, QueryImpl.withCost]
    · change (result.1, Oracle.callCost query + tailCalls) ∈ support
        ((fun v : α × Nat => (v.1, Oracle.callCost query + v.2)) <$> Hiding.counted (next answer))
      rw [support_map]
      exact ⟨(result.1, tailCalls), inCounted, by simp [Nat.add_comm]⟩

/-! ### 5. Conditional Direct 2-Game Coupling (`q₁/2^120 + 2*outputAllowance + q₂*hiddenRate120Pair`) -/

noncomputable def conditionalGame120 {α : Type} {positions : Positions} (cache : Cache)
    (compress : Compression) (msg : Message) (opened : OpenedDigests positions)
    (observer : DigestTape → OracleComp World α) (proposed : Bool) : ProbComp α := do
  let salts ← $ᵗ UnopenedSalts120 positions
  let p ← cache.sample
  let next := fun reverse p => fixedOracleRun (fixedOracle compress p)
    (observer (fullDigestTape opened (unpackDigests120 compress msg positions reverse.reverse)))
  let plans := unopenedPlans120 positions compress (messageWords msg) (publicSaltTape120 salts)
  if proposed then runProposed next p.val [] plans else runPlanned next p.val [] plans

noncomputable def conditionalProgrammed120 {α : Type} {positions : Positions} (cache : Cache)
    (compress : Compression) (msg : Message) (opened : OpenedDigests positions)
    (observer : DigestTape → OracleComp World α) : ProbComp α := do
  let digests ← $ᵗ UnopenedDigestTape positions
  let p ← cache.sample
  let hidden ← sampleKeyTape120 positions
  let all := fullDigestTape opened digests
  fixedOracleRun (fixedOracle compress (p.val.programRows (hiddenRows120 compress msg all hidden)))
    (observer all)

theorem independent_honest_proposals120 {α : Type} (compress : Compression) (msg : Message)
    (positions : Positions) (opened : OpenedDigests positions)
    (next : (Index → Salt120) → List Block → ProbComp α) :
    (do let salts ← $ᵗ UnopenedSalts120 positions
        let tape ← sampleProposalTape (hiddenIndices positions).length
        next (publicSaltTape120 salts) tape) =ᵈ
      (do let digests ← $ᵗ UnopenedDigestTape positions
          let hidden ← sampleKeyTape120 positions
          next (hiddenSalts120 hidden)
            ((hiddenIndices positions).map (hiddenReply120 compress msg (fullDigestTape opened digests) hidden))) := by
  classical
  let indices := hiddenIndices positions
  let paired (salts : UnopenedSalts120 positions) (replies : HiddenIndex positions → Block) :=
    next (publicSaltTape120 salts) (indices.map replies)
  trans (do let salts ← $ᵗ UnopenedSalts120 positions
            let replies ← $ᵗ (HiddenIndex positions → Block)
            paired salts replies)
  · apply EvalDistEq.bind_right; intro salts
    exact (uniform_enum_block_tape indices (Finset.nodup_toList _)
      (fun i => by simp [indices, hiddenIndices]) (next (publicSaltTape120 salts))).symm
  · let combine := functionPairEquiv (HiddenIndex positions) Salt120 Block
    trans (do let raw ← $ᵗ RawTape120 positions
              paired (combine raw).1 (combine raw).2)
    · have same := uniform_transport_bind (transportOfEquiv combine.symm)
        (fun pair => paired pair.1 pair.2)
      rw [SampleableType.uniformSample_prod_eq_bind] at same
      simp only [bind_assoc, pure_bind, transportOfEquiv, Equiv.symm_symm] at same
      exact same
    · let fromSecret (digests : UnopenedDigestTape positions) (hidden : KeyTape120 positions) :=
        next (hiddenSalts120 hidden)
          (indices.map (hiddenReply120 compress msg (fullDigestTape opened digests) hidden))
      trans (do let raw ← $ᵗ RawTape120 positions
                let pieces := factorReplies120 compress msg positions raw
                fromSecret pieces.1 pieces.2)
      · apply EvalDistEq.bind_right; intro raw
        dsimp only [paired, fromSecret]
        have sameSalts : publicSaltTape120 (combine raw).1 =
            hiddenSalts120 (factorReplies120 compress msg positions raw).2 := by
          funext i; unfold publicSaltTape120 hiddenSalts120; split <;> rfl
        have sameReplies : (combine raw).2 =
            hiddenReply120 compress msg (fullDigestTape opened (factorReplies120 compress msg positions raw).1)
              (factorReplies120 compress msg positions raw).2 := by
          funext i
          have closed := i.property
          simp only [hiddenReply120, fullDigestTape, closed, dite_false]
          change (raw i).2 = (split compress msg i.val).symm ((split compress msg i.val (raw i).2).1,
            (split compress msg i.val (raw i).2).2)
          simp
        rw [sameSalts, sameReplies]
      · exact expose_unopened_digests120 compress msg positions fromSecret

theorem conditional_programmed120_eq {α : Type} {positions : Positions} (cache : Cache)
    (compress : Compression) (msg : Message) (opened : OpenedDigests positions)
    (observer : DigestTape → OracleComp World α) :
    conditionalGame120 cache compress msg opened observer true =ᵈ
      conditionalProgrammed120 cache compress msg opened observer := by
  let indices := hiddenIndices positions
  let run (salts : Index → Salt120) (tape : List Block) (p : Completion cache.entries) : ProbComp α :=
    fixedOracleRun (fixedOracle compress (p.val.programRows
      (plannedRows [] (unopenedPlans120 positions compress (messageWords msg) salts) tape)))
      (observer (fullDigestTape opened (unpackDigests120 compress msg positions tape)))
  let finish (salts : Index → Salt120) (tape : List Block) : ProbComp α :=
    cache.sample >>= run salts tape
  trans (do let salts ← $ᵗ UnopenedSalts120 positions
            let tape ← sampleProposalTape indices.length
            finish (publicSaltTape120 salts) tape)
  · unfold conditionalGame120
    apply EvalDistEq.bind_right; intro salts
    simp only [ite_true]
    let plans := unopenedPlans120 positions compress (messageWords msg) (publicSaltTape120 salts)
    have length : plans.length = indices.length := by
      simp [plans, unopenedPlans120, indices, leaf_plans120_length]
    dsimp only [plans] at length
    simp only [proposed_from_full_tape, length, List.append_nil, List.reverse_reverse]
    exact (EvalDistEq.of_evalDist_eq
      (distribution_bind_comm (sampleProposalTape indices.length) cache.sample
        (run (publicSaltTape120 salts)))).symm
  · apply (independent_honest_proposals120 compress msg positions opened finish).trans
    unfold conditionalProgrammed120
    apply EvalDistEq.bind_right; intro digests
    let observeProg (secret : KeyTape120 positions) (p : Completion cache.entries) : ProbComp α :=
      fixedOracleRun (fixedOracle compress (p.val.programRows
        (hiddenRows120 compress msg (fullDigestTape opened digests) secret)))
        (observer (fullDigestTape opened digests))
    trans (do let secret ← sampleKeyTape120 positions
              let p ← cache.sample
              observeProg secret p)
    · apply EvalDistEq.bind_right; intro secret
      have rows := hidden_rows120_match_plans compress msg (fullDigestTape opened digests) secret indices []
      have recovered := unpack_hidden_tape120 compress msg opened digests secret
      simp only [finish, run, observeProg]
      simp only [indices, unopenedPlans120, hiddenRows120] at rows ⊢
      rw [rows, recovered]
    · exact EvalDistEq.of_evalDist_eq
        (distribution_bind_comm (sampleKeyTape120 positions) cache.sample observeProg)

/-- **Outer-split ETV bound**: if two distributions share a common draw `common`, and off a bad
event `bad` their continuations are within `error` (or a pointwise function `f x`), then the
overall ETV distance is bounded by `Pr[bad]` plus the averaged bound. -/
theorem distance_bind_le_bad_add {ι α : Type} (common : ProbComp ι) (left right : ι → ProbComp α)
    (bad : ι → Prop) (f : ι → ENNReal)
    (good : ∀ x ∈ support common, ¬ bad x → measureETVDist (left x) (right x) ≤ f x) :
    measureETVDist (common >>= left) (common >>= right) ≤
      Pr{let x ← common}[bad x] + ∑' x : ι, Pr{let y ← common}[y = x] * f x := by
  classical
  refine (measureETVDist_bind_left_le_tsum common left right).trans ?_
  have split (x : ι) :
      Pr{let y ← common}[y = x] * measureETVDist (left x) (right x) ≤
        Pr{let y ← common}[y = x] * Pr{let z ← (pure x : ProbComp ι)}[bad z] +
          Pr{let y ← common}[y = x] * f x := by
    by_cases hx : x ∈ support common
    · by_cases hb : bad x
      · have hone : Pr{let z ← (pure x : ProbComp ι)}[bad z] = 1 := by
          simp [hb]
        rw [hone, mul_one]
        have le1 : measureETVDist (left x) (right x) ≤ 1 := measureETVDist_le_one _ _
        calc Pr{let y ← common}[y = x] * measureETVDist (left x) (right x)
            ≤ Pr{let y ← common}[y = x] * 1 := mul_le_mul_of_nonneg_left le1 zero_le
          _ = Pr{let y ← common}[y = x] := mul_one _
          _ ≤ Pr{let y ← common}[y = x] + Pr{let y ← common}[y = x] * f x := le_self_add
      · have hzero : Pr{let z ← (pure x : ProbComp ι)}[bad z] = 0 := by
          simp [hb]
        rw [hzero, mul_zero, zero_add]
        exact mul_le_mul_of_nonneg_left (good x hx hb) zero_le
    · have z : Pr{let y ← common}[y = x] = 0 :=
        (prEvent_eq_zero_iff common (· = x)).2 (fun y mem equal => hx (equal ▸ mem))
      rw [z]; simp
  refine (ENNReal.tsum_le_tsum split).trans ?_
  rw [ENNReal.tsum_add]
  have hbad : (∑' x : ι, Pr{let y ← common}[y = x] * Pr{let z ← (pure x : ProbComp ι)}[bad z]) =
      Pr{let x ← common}[bad x] := by
    rw [← prEvent_bind_eq_tsum (common) (fun x => (pure x : ProbComp ι)) bad, bind_pure]
  rw [hbad]

/-- Clean per-side proposal conflict bound when `salts` avoids `firstStage` and cross-parity collisions. -/
theorem clean_proposal_conflict_le {positions : Positions} (cache : Cache) (compress : Compression)
    (msg₀ msg : Message) (openedSalts : OpenedSalts120 positions)
    (firstStage openedRows : List Row) (budget : Nat)
    (seed : cache.entries = openedRows ++ firstStage)
    (firstCount : firstStage.length ≤ budget)
    (openedCount : openedRows.length ≤ positions.card)
    (openedTagged : ∀ row ∈ openedRows, ∃ i : {i : Index // i ∈ positions},
      row.1 = input compress i.val (messageWords msg₀ i.val) (openedSalts i))
    (salts : UnopenedSalts120 positions)
    (noCrossHidden : ¬ CrossHitMsg compress msg salts)
    (noCrossOpened : ¬ CrossHitOpenedOne compress msg₀ msg openedSalts salts)
    (noFirst : ∀ old ∈ firstStage, ∀ j : HiddenIndex positions,
      input compress j.val (messageWords msg j.val) (salts j) ≠ old.1) :
    Pr{let flag ← proposedConflict cache []
        (unopenedPlans120 positions compress (messageWords msg) (publicSaltTape120 salts))}[
      flag = true] ≤ outputAllowance budget := by
  classical
  let indices := hiddenIndices positions
  let plan := unopenedPlans120 positions compress (messageWords msg) (publicSaltTape120 salts)
  have hlen : plan.length = indices.length := by
    simp [plan, indices, unopenedPlans120, leaf_plans120_length]
  have total := hidden_index_count positions
  have plansBound : indices.length ≤ 2 ^ 24 := by dsimp [indices]; omega
  have withReplies : cache.entries.length + indices.length ≤ budget + 2 ^ 24 := by
    rw [seed, List.length_append]; dsimp [indices]; omega
  have inputs (tape : List Block) (possible : tape ∈ support (sampleProposalTape plan.length)) :
      (plannedRows [] plan tape).map Prod.fst =
        hiddenInputs120 positions compress (messageWords msg) salts :=
    unopened_plan120_inputs positions compress (messageWords msg) salts tape
      ((sampleProposalTape_length possible).trans hlen)
  have nodup := hidden_inputs120_nodup_of_no_cross positions compress msg salts noCrossHidden
  have proposed := proposal_conflict_decompose cache [] plan
    (fun tape possible => (inputs tape possible).symm ▸ nodup)
  have noHit : Pr{let tape ← sampleProposalTape plan.length}[
      plannedInputHit cache.entries [] plan tape] = 0 := by
    apply prEvent_eq_zero_of_forall_mem_support
    rintro tape possible ⟨row, present, used⟩
    have member : row.1 ∈ (plannedRows [] plan tape).map Prod.fst :=
      List.mem_map.mpr ⟨row, present, rfl⟩
    rw [inputs tape possible] at member
    obtain ⟨j, _, equal⟩ := List.mem_map.mp member
    have found : ∃ old ∈ openedRows ++ firstStage, old.1 = row.1 := by
      simpa [UnusedInput, seed] using used
    obtain ⟨old, mem, heq⟩ := found
    rcases List.mem_append.mp mem with ho | hf
    · obtain ⟨i, hi⟩ := openedTagged old ho
      exact noCrossOpened ⟨i, j, hi.symm.trans (heq.trans equal.symm)⟩
    · exact noFirst old hf j (equal.trans heq.symm)
  rw [noHit, zero_add] at proposed
  refine proposed.trans ?_
  unfold outputAllowance
  rw [hlen]
  apply mul_le_mul
  · exact_mod_cast plansBound
  · apply ENNReal.div_le_div_right; exact_mod_cast withReplies
  · exact zero_le
  · exact zero_le

/-- **Direct 2-game conditional distance**: charges `q₁ / 2^120` ONCE across both messages,
cross-parity collision bounds, `2 * outputAllowance budget`, and `q₂ * hiddenRate120Pair`. -/
theorem conditional_direct_distance {α : Type} {positions : Positions} (cache : Cache)
    (compress : Compression) (msg₀ msg₁ : Message) (openedSalts : OpenedSalts120 positions)
    (opened : OpenedDigests positions)
    (observer : DigestTape → OracleComp World α) (firstStage openedRows : List Row)
    (q₁ q₂ budget : Nat)
    (seed : cache.entries = openedRows ++ firstStage)
    (firstCount : firstStage.length ≤ q₁)
    (q₁_le : q₁ ≤ budget)
    (openedCount : openedRows.length ≤ positions.card)
    (openedTagged : ∀ row ∈ openedRows, ∃ i : {i : Index // i ∈ positions},
      row.1 = input compress i.val (messageWords msg₀ i.val) (openedSalts i))
    (bounded : ∀ tape, QueryBounded (observer tape) q₂) :
    measureETVDist (conditionalGame120 cache compress msg₀ opened observer false)
      (conditionalGame120 cache compress msg₁ opened observer false) ≤
      (q₁ : ENNReal) * (1 / 2 ^ 120) +
        (2 ^ 49 : ENNReal) * (1 / 2 ^ 256) +
        Pr{let salts ← $ᵗ UnopenedSalts120 positions}[
          CrossHitOpened compress msg₀ msg₁ openedSalts salts] +
        (outputAllowance budget + outputAllowance budget) +
        (q₂ : ENNReal) * hiddenRate120Pair := by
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
  --     AND averaging that RHS over `salts` gives `Pr_{d, p, hidden}[flaggedRun ... = true] ≤ q₂ * hiddenRate120Pair`!!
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
  -- Bound the averaged `hitProb` by `q₂ * hiddenRate120Pair`:
  have avgHit : Pr{let r ← (sample >>= fun salts => do
       let digests ← $ᵗ UnopenedDigestTape positions
       let p ← cache.sample
       let tails ← $ᵗ tailTape
       let all := fullDigestTape opened digests
       let rows₀ := hiddenRows120 compress msg₀ all (keyOf salts tails)
       let rows₁ := hiddenRows120 compress msg₁ all (keyOf salts tails)
       flaggedRun (fixedOracle compress p.val) (marksReferencePair p.val (rows₀ ++ rows₁))
         (observer all))}[r.2.2 = true] ≤ (q₂ : ENNReal) * hiddenRate120Pair := by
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
    exact independent_hidden_observer_either_hits positions (fullDigestTape opened digests)
      msg₀ msg₁ compress p.val (observer (fullDigestTape opened digests)) q₂ (bounded _)
  calc Pr{let salts ← sample}[badFirst salts] +
        ((outputAllowance budget + outputAllowance budget) + _)
      ≤ ((q₁ : ENNReal) * (1 / 2 ^ 120) + (2 ^ 49 : ENNReal) * (1 / 2 ^ 256) +
          Pr{let salts ← sample}[CrossHitOpened compress msg₀ msg₁ openedSalts salts]) +
        ((outputAllowance budget + outputAllowance budget) + (q₂ : ENNReal) * hiddenRate120Pair) :=
        add_le_add badBound (add_le_add le_rfl avgHit)
    _ = _ := (add_assoc _ _ _).symm

/-! ### 6. Two-Phase Reference, Eager Equivalence & Final Contract Hiding Bound -/

noncomputable def directAllowance120 (budget : Nat) : ENNReal :=
  (budget : ENNReal) * hiddenRate120Pair + (outputAllowance budget + outputAllowance budget) +
    (2 ^ 50 : ENNReal) * (1 / 2 ^ 256)

theorem direct_allowance120_ne_top (budget : Nat) : directAllowance120 budget ≠ ⊤ := by
  unfold directAllowance120 outputAllowance
  have := hidden_rate120_pair_ne_top
  finiteness

theorem direct_allowance120_real_le (budget : Nat) (hsmall : budget < 2 ^ 120) :
    (directAllowance120 budget).toReal ≤ ((budget : ℝ) + 1) / 2 ^ 120 := by
  have hb : (budget : ℝ) < (2 : ℝ) ^ 120 := by exact_mod_cast hsmall
  have h1 : (directAllowance120 budget).toReal =
      (budget : ℝ) * (1 / (2 : ℝ) ^ 120 + (2 : ℝ) ^ 25 * (1 / (2 : ℝ) ^ 1344)) +
      2 * ((2 : ℝ) ^ 24 * (((budget : ℝ) + (2 : ℝ) ^ 24) / (2 : ℝ) ^ 1600)) +
      (2 : ℝ) ^ 50 * (1 / (2 : ℝ) ^ 256) := by
    unfold directAllowance120 hiddenRate120Pair outputAllowance
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_div,
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_natCast, ENNReal.toReal_one, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    ring
  rw [h1]
  have hterm1 : (budget : ℝ) * ((2 : ℝ) ^ 25 * (1 / (2 : ℝ) ^ 1344)) ≤ 1 / (2 : ℝ) ^ 122 := by
    have hlt : (budget : ℝ) ≤ (2 : ℝ) ^ 120 := hb.le
    calc (budget : ℝ) * ((2 : ℝ) ^ 25 * (1 / (2 : ℝ) ^ 1344))
        ≤ (2 : ℝ) ^ 120 * ((2 : ℝ) ^ 25 * (1 / (2 : ℝ) ^ 1344)) := by gcongr
      _ ≤ 1 / (2 : ℝ) ^ 122 := by norm_num
  have hterm2 : 2 * ((2 : ℝ) ^ 24 * (((budget : ℝ) + (2 : ℝ) ^ 24) / (2 : ℝ) ^ 1600)) ≤ 1 / (2 : ℝ) ^ 122 := by
    have hlt : (budget : ℝ) + (2 : ℝ) ^ 24 ≤ (2 : ℝ) ^ 121 := by linarith [show (2 : ℝ) ^ 24 ≤ (2 : ℝ) ^ 120 by norm_num]
    calc 2 * ((2 : ℝ) ^ 24 * (((budget : ℝ) + (2 : ℝ) ^ 24) / (2 : ℝ) ^ 1600))
        ≤ 2 * ((2 : ℝ) ^ 24 * ((2 : ℝ) ^ 121 / (2 : ℝ) ^ 1600)) := by gcongr
      _ ≤ 1 / (2 : ℝ) ^ 122 := by norm_num
  have hterm3 : (2 : ℝ) ^ 50 * (1 / (2 : ℝ) ^ 256) ≤ 1 / (2 : ℝ) ^ 121 := by norm_num
  linarith [show (1 : ℝ) / 2 ^ 122 + 1 / 2 ^ 122 + 1 / 2 ^ 121 = 1 / 2 ^ 120 by norm_num]

noncomputable def twoPhaseReference120 {State Output : Type} {openingSize : Nat}
    (adversary : Hiding.HidingAdversary State Output openingSize) (build : TranscriptBuilder120)
    (compress : Compression) (which : Bool) : ProbComp Output := do
  let (challenge, initial) ← lazyRun compress adversary.choose (PermutationCache.empty Block)
  let salts ← $ᵗ OpenedSalts120 challenge.positions
  let message := if which then challenge.message₁ else challenge.message₀
  let plans := leafPlans120 compress (messageWords challenge.message₀) (publicOpenedSalts120 salts)
    challenge.positions.toList
  let (raw, seeded) ← runPrepared initial [] plans
  let observer := fun tape =>
    let (root, proof) := build compress challenge.positions salts tape
    adversary.observe challenge.aux root proof
  conditionalGame120 seeded compress message
    (readOpenedDigests120 compress message challenge.positions raw.reverse) observer false

theorem two_phase_reference_distance120 {State Output : Type} {openingSize : Nat}
    (adversary : Hiding.HidingAdversary State Output openingSize) (build : TranscriptBuilder120)
    (compress : Compression) (budget : Nat) (bounded : Hiding.QueryBound adversary budget) :
    measureETVDist (twoPhaseReference120 adversary build compress false)
      (twoPhaseReference120 adversary build compress true) ≤ directAllowance120 budget := by
  unfold twoPhaseReference120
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
      (2 ^ 49 : ENNReal) * (1 / 2 ^ 256)
  refine (measureETVDist_bind_left_le_tsum openSample _ _).trans ?_
  have perSalt (salts : OpenedSalts120 first.1.positions) :
      measureETVDist
        (runPrepared first.2 []
          (leafPlans120 compress (messageWords first.1.message₀) (publicOpenedSalts120 salts)
            first.1.positions.toList) >>= fun prepared =>
          conditionalGame120 prepared.2 compress first.1.message₀
            (readOpenedDigests120 compress first.1.message₀ first.1.positions prepared.1.reverse)
            (fun tape => adversary.observe first.1.aux
              (build compress first.1.positions salts tape).1
              (build compress first.1.positions salts tape).2) false)
        (runPrepared first.2 []
          (leafPlans120 compress (messageWords first.1.message₀) (publicOpenedSalts120 salts)
            first.1.positions.toList) >>= fun prepared =>
          conditionalGame120 prepared.2 compress first.1.message₁
            (readOpenedDigests120 compress first.1.message₁ first.1.positions prepared.1.reverse)
            (fun tape => adversary.observe first.1.aux
              (build compress first.1.positions salts tape).1
              (build compress first.1.positions salts tape).2) false) ≤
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
    have dist := conditional_direct_distance prepared.2 compress first.1.message₀ first.1.message₁
      salts
      (readOpenedDigests120 compress first.1.message₀ first.1.positions prepared.1.reverse)
      (fun tape => adversary.observe first.1.aux
        (build compress first.1.positions salts tape).1
        (build compress first.1.positions salts tape).2)
      first.2.entries rows calls (budget - calls) budget layout before calls_le countCard tags
      (fun tape => hiding_observe_query_bound adversary bounded (first.1, calls) inCounted _ _)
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
          ((budget - calls : Nat) : ENNReal) * hiddenRate120Pair
        ≤ (calls : ENNReal) * hiddenRate120Pair +
          (2 ^ 49 : ENNReal) * (1 / 2 ^ 256) +
          Pr{let unopened ← $ᵗ UnopenedSalts120 first.1.positions}[
            CrossHitOpened compress first.1.message₀ first.1.message₁ salts unopened] +
          (outputAllowance budget + outputAllowance budget) +
          ((budget - calls : Nat) : ENNReal) * hiddenRate120Pair :=
          add_le_add (add_le_add (add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left hrate zero_le) le_rfl) le_rfl) le_rfl) le_rfl
      _ = ((calls : ENNReal) + ((budget - calls : Nat) : ENNReal)) * hiddenRate120Pair +
          (outputAllowance budget + outputAllowance budget) +
          (2 ^ 49 : ENNReal) * (1 / 2 ^ 256) +
          Pr{let unopened ← $ᵗ UnopenedSalts120 first.1.positions}[
            CrossHitOpened compress first.1.message₀ first.1.message₁ salts unopened] := by
          rw [add_mul]
          generalize (calls : ENNReal) * hiddenRate120Pair = a
          generalize (2 ^ 49 : ENNReal) * (1 / 2 ^ 256) = b
          generalize Pr{let unopened ← $ᵗ UnopenedSalts120 first.1.positions}[
            CrossHitOpened compress first.1.message₀ first.1.message₁ salts unopened] = c
          generalize (outputAllowance budget + outputAllowance budget) = d
          generalize ((budget - calls : Nat) : ENNReal) * hiddenRate120Pair = e
          ac_rfl
      _ = baseCost + Pr{let unopened ← $ᵗ UnopenedSalts120 first.1.positions}[
            CrossHitOpened compress first.1.message₀ first.1.message₁ salts unopened] := by
          rw [hsum]
  have tsumBound :
      (∑' salts : OpenedSalts120 first.1.positions,
        Pr{let y ← openSample}[y = salts] *
          (baseCost + Pr{let unopened ← $ᵗ UnopenedSalts120 first.1.positions}[
            CrossHitOpened compress first.1.message₀ first.1.message₁ salts unopened])) ≤
      directAllowance120 budget := by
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
    unfold baseCost directAllowance120
    have h50 : (2 ^ 50 : ENNReal) = 2 ^ 49 + 2 ^ 49 := by rw [pow_succ', two_mul]
    rw [h50, add_mul]
    ac_rfl
  refine (ENNReal.tsum_le_tsum fun salts => mul_le_mul_of_nonneg_left ?_ zero_le).trans tsumBound
  simpa only [Bool.false_eq_true, ite_false, ite_true] using perSalt salts

def observeTranscriptView120 {State Output : Type} {openingSize : Nat}
    (adversary : Hiding.HidingAdversary State Output openingSize) (view : TranscriptView120)
    (compress : Compression) (challenge : Hiding.HidingChallenge State openingSize) (which : Bool)
    (p : BiPermutation Block) (salts : CompleteSaltTape120) : ProbComp Output :=
  let message := if which then challenge.message₁ else challenge.message₀
  let (root, proof) := view compress p message challenge.positions salts
  fixedOracleRun (fixedOracle compress p) (adversary.observe challenge.aux root proof)

noncomputable def viewReference120 {State Output : Type} {openingSize : Nat}
    (adversary : Hiding.HidingAdversary State Output openingSize) (build : TranscriptBuilder120)
    (compress : Compression) (which : Bool) : ProbComp Output := do
  let permutation ← (PermutationCache.empty Block).sample
  let challenge ← eagerRun compress permutation.val adversary.choose
  let salts ← sampleCompleteSaltTape120
  observeTranscriptView120 adversary (honestView build) compress challenge which permutation.val salts

theorem eager_reference_equivalence120 {State Output : Type} {openingSize : Nat}
    (adversary : Hiding.HidingAdversary State Output openingSize) (build : TranscriptBuilder120)
    (compress : Compression) (which : Bool) :
    viewReference120 adversary build compress which =ᵈ
      twoPhaseReference120 adversary build compress which := by
  let finish := fun challenge p => sampleCompleteSaltTape120 >>=
    observeTranscriptView120 adversary (honestView build) compress challenge which p
  apply (adaptive_posterior_equivalence compress adversary.choose (PermutationCache.empty Block) finish).trans
  unfold twoPhaseReference120
  apply EvalDistEq.bind_right
  rintro ⟨challenge, initial⟩
  let message := if which then challenge.message₁ else challenge.message₀
  let plan (opened : OpenedSalts120 challenge.positions) :=
    leafPlans120 compress (messageWords challenge.message₀) (publicOpenedSalts120 opened)
      challenge.positions.toList
  let closedRun (opened : OpenedSalts120 challenge.positions) (raw : List Block) (p : BiPermutation Block)
      (closed : UnopenedSalts120 challenge.positions) :=
    runPlanned (fun remaining p => fixedOracleRun (fixedOracle compress p)
      (let tape := fullDigestTape (readOpenedDigests120 compress message challenge.positions raw.reverse)
          (unpackDigests120 compress message challenge.positions remaining.reverse)
       let (root, proof) := build compress challenge.positions opened tape
       adversary.observe challenge.aux root proof)) p []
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
      (observeTranscriptView120 adversary (honestView build) compress challenge which p.val)).trans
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
    simp only [observeTranscriptView120, honestView, message, openedEq, tapeEq]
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

theorem final_reference_hiding120 {State Output : Type} {openingSize : Nat}
    (adversary : Hiding.HidingAdversary State Output openingSize) (build : TranscriptBuilder120)
    (compress : Compression) (budget : Nat) (bounded : Hiding.QueryBound adversary budget) :
    measureTVDist (viewReference120 adversary build compress false)
      (viewReference120 adversary build compress true) ≤ min 1 (((budget : ℝ) + 1) / 2 ^ 120) := by
  by_cases hsmall : budget < 2 ^ 120
  · refine le_min (measureTVDist_le_one _ _) ?_
    rw [measureTVDist_eq_toReal_measureETVDist]
    have hdist : measureETVDist (viewReference120 adversary build compress false)
        (viewReference120 adversary build compress true) ≤ directAllowance120 budget := by
      unfold measureETVDist
      rw [(eager_reference_equivalence120 adversary build compress false).evalDist_eq,
        (eager_reference_equivalence120 adversary build compress true).evalDist_eq]
      exact two_phase_reference_distance120 adversary build compress budget bounded
    exact (ENNReal.toReal_mono (direct_allowance120_ne_top budget) hdist).trans
      (direct_allowance120_real_le budget hsmall)
  · have hge : (1 : ℝ) ≤ ((budget : ℝ) + 1) / 2 ^ 120 := by
      have hb : (2 : ℝ) ^ 120 ≤ (budget : ℝ) := by exact_mod_cast Nat.le_of_not_lt hsmall
      have hpos : (0 : ℝ) < (2 : ℝ) ^ 120 := by positivity
      rw [one_le_div hpos]; linarith
    rw [min_eq_left hge]
    exact measureTVDist_le_one _ _

end

section
local instance directDiscreteSpace2 {α : Type} : MeasurableSpace α := ⊤

noncomputable def sampledReferenceView120 {State Output : Type} {openingSize : Nat}
    (adversary : Hiding.HidingAdversary State Output openingSize) (view : TranscriptView120)
    (which : Bool) : ProbComp Output := do
  let oracle ← Oracle.sample
  let challenge ← fixedOracleRun oracle adversary.choose
  let salts ← sampleCompleteSaltTape120
  observeTranscriptView120 adversary view oracle.compression challenge which
    (BiPermutation.equiv Block oracle.permutation) salts

theorem sampled_reference_eq120 {State Output : Type} {openingSize : Nat}
    (adversary : Hiding.HidingAdversary State Output openingSize) (build : TranscriptBuilder120)
    (which : Bool) :
    sampledReferenceView120 adversary (honestView build) which =ᵈ
      (($ᵗ Compression) >>= fun compress => viewReference120 adversary build compress which) := by
  unfold sampledReferenceView120 Oracle.sample
  simp only [bind_assoc, pure_bind]
  apply EvalDistEq.bind_right
  intro compress
  let : SampleableType (Completion (PermutationCache.empty Block).entries) :=
    (PermutationCache.empty Block).completionSampler
  let next (permutation : Perm) := do
    let challenge ← fixedOracleRun ⟨compress, permutation⟩ adversary.choose
    let salts ← sampleCompleteSaltTape120
    observeTranscriptView120 adversary (honestView build) compress challenge which
      (BiPermutation.equiv Block permutation) salts
  apply (uniform_transport_bind emptyTransport next).trans
  unfold viewReference120
  apply EvalDistEq.bind_right
  intro completion
  simp only [next, ← eager_fixed_handler, emptyTransport, Equiv.apply_symm_apply]
  rfl

theorem executable_to_reference_view120 {State Output : Type} {openingSize : Nat}
    (scheme : Scheme) (view : TranscriptView120) (refines : TranscriptRefinesView120 scheme view)
    (adversary : Hiding.HidingAdversary State Output openingSize) (which : Bool) :
    Hiding.runHiding (Hiding.hidingExperiment scheme adversary which) =ᵈ
      sampledReferenceView120 adversary view which := by
  have grouping :
      Hiding.hidingExperiment scheme adversary which = (do
        let challenge ← adversary.choose
        let message := if which then challenge.message₁ else challenge.message₀
        let (root, proof) ← executableTranscript scheme message challenge.positions
        adversary.observe challenge.aux root proof) := by
    simp [Hiding.hidingExperiment, executableTranscript, bind_assoc]
  have counted :
      Hiding.runHiding (Hiding.hidingExperiment scheme adversary which) =
        (Oracle.sample >>= fun oracle => fixedOracleRun oracle (Hiding.hidingExperiment scheme adversary which)) := by
    simp only [Hiding.runHiding, fixedOracleRun, map_eq_bind_pure_comp, Function.comp_def]
  rw [counted]
  unfold sampledReferenceView120
  apply EvalDistEq.bind_right Oracle.sample
  intro oracle
  rw [grouping, fixed_oracle_run_bind]
  apply EvalDistEq.bind_right
  intro challenge
  rw [fixed_oracle_run_bind]
  let message := if which then challenge.message₁ else challenge.message₀
  apply ((refines oracle message challenge.positions).bind_left
    (fun (v : Commitment × Proof) => fixedOracleRun oracle
      (adversary.observe challenge.aux v.1 v.2))).trans
  simp only [bind_assoc, pure_bind, observeTranscriptView120, message]
  apply EvalDistEq.bind_right
  intro salts
  have equivalentOracle : fixedOracle oracle.compression (BiPermutation.equiv Block oracle.permutation) = oracle := by
    unfold fixedOracle; rw [Equiv.symm_apply_apply]
  rw [equivalentOracle]

/-- **The contract's hiding clause for the 120-bit salt partial feed-forward leaf.** -/
theorem c18_scheme_hiding_direct (scheme : Scheme) (build : TranscriptBuilder120)
    (refines : TranscriptRefinesView120 scheme (honestView build)) :
    scheme.Hiding (fun _ budget => min 1 (((budget : ℝ) + 1) / 2 ^ 120)) := by
  constructor
  · intro _ budget; positivity
  · intro openingSize budget _ State Output adversary bounded
    unfold measureTVDist
    rw [(executable_to_reference_view120 scheme (honestView build) refines adversary false).evalDist_eq,
      (executable_to_reference_view120 scheme (honestView build) refines adversary true).evalDist_eq,
      (sampled_reference_eq120 adversary build false).evalDist_eq,
      (sampled_reference_eq120 adversary build true).evalDist_eq]
    apply measureTVDist_bind_left_le_of_forall_le _ _ _ (by positivity)
    intro compress
    exact final_reference_hiding120 adversary build compress budget bounded

end
end GradedTwoPermutation.Sampling.C18
