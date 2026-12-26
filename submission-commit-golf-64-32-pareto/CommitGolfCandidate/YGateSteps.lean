import CommitGolfCandidate.YGateState
import CommitGolfCandidate.ReconstructedBindingCompression
import CommitGolfCandidate.YGateCredit

/-! Y-gate: the three exact step lemmas for the joint Y invariant.

For a state with `GoodY` and no escape (`¬ Esc B`):
* fresh compression: the bad answers are the base tree rejects plus
  `2^8·|answers|` (G2) + `2^8·|trace|` (G3) + `2^9·U` (late masks, U ≤ B);
* fresh forward permutation: at most `4·2^1360` bad outputs per old forward entry (G5);
* fresh inverse permutation: at most `2^1352` bad inputs per cached answer (G3).
All three fit the common hazard `hazardY`. -/

namespace CommitGolfCandidate.YGate
open CommitGolf OracleComp OracleSpec CommitGolfCandidate.JointOracle241
open CommitGolfCandidate.Permutation CommitGolfCandidate.Reconstruction.Binding
set_option exponentiation.threshold 2100
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

noncomputable section

/-- Per-query hazard: base chain term, `258·count` (full-answer, unary, G2, G3, inverse G3),
and the late-mask allowance `2^9·B`. -/

structure StepBoundY (B : Nat) (q : PublicSpec.Domain) (s : State) where
  w : Nat
  bound : w ≤ 9
  reject : PublicSpec.Range q × State → Prop
  rate : Pr{let r ← handler (.inr q) s}[reject r] ≤ ENNReal.ofReal (hazardY B (used s) s.count w)
  live : ∀ r ∈ support (handler (.inr q) s), ¬ reject r → GoodY r.2 ∧ used r.2 = used s + w

theorem used_leY (s : State) (good : GoodY s) : used s ≤ s.count := by
  have m := mass_bound _ _ good.1 (table_covered s)
  have k := keys_le s
  have c := s.size
  unfold used; omega

theorem trace_toFinset_card (s : State) : s.trace.toFinset.card ≤ s.trace.length :=
  List.toFinset_card_le _

/-! ### Fresh compression -/

noncomputable def BadG2 (s : State) : Finset (BitVec 256) :=
  (ans s).biUnion fun y₀ => Finset.univ.filter fun y : BitVec 256 => low248 y = low248 y₀

noncomputable def BadG3 (s : State) : Finset (BitVec 256) :=
  (s.trace.toFinset.filter (fun e : Entry PermState => e.dir = Dir.inv)).biUnion fun e =>
    Finset.univ.filter fun y : BitVec 256 => low248 y = wG e.inp

noncomputable def BadLate (s : State) : Finset (BitVec 256) :=
  (UPairs s).biUnion fun p => (M s p.2.inp).biUnion fun y₂ =>
    Finset.univ.filter fun y : BitVec 256 => fOf y = wF p.1.inp ∧ masked p.1.out y = masked p.2.out y₂

noncomputable def BadC (s : State) : Finset (BitVec 256) := BadG2 s ∪ BadG3 s ∪ BadLate s

theorem mem_BadG2 {s : State} {y : BitVec 256} :
    y ∈ BadG2 s ↔ ∃ y₀ ∈ ans s, low248 y = low248 y₀ := by
  simp only [BadG2, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_BadG3 {s : State} {y : BitVec 256} :
    y ∈ BadG3 s ↔ ∃ e ∈ s.trace, e.dir = Dir.inv ∧ low248 y = wG e.inp := by
  simp only [BadG3, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_toFinset, and_assoc]

theorem mem_BadLate {s : State} {y : BitVec 256} :
    y ∈ BadLate s ↔ ∃ p ∈ UPairs s, ∃ y₂ ∈ M s p.2.inp,
      fOf y = wF p.1.inp ∧ masked p.1.out y = masked p.2.out y₂ := by
  simp only [BadLate, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]

theorem badG2_card (s : State) : (BadG2 s).card ≤ (ans s).card * 2^8 := by
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ y₀ ∈ ans s, (Finset.univ.filter fun y : BitVec 256 => low248 y = low248 y₀).card
      ≤ ∑ _y₀ ∈ ans s, 2^8 := Finset.sum_le_sum fun y₀ _ => low248_fiber _
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

theorem badG3_card (s : State) : (BadG3 s).card ≤ s.trace.length * 2^8 := by
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ e ∈ s.trace.toFinset.filter (fun e : Entry PermState => e.dir = Dir.inv),
        (Finset.univ.filter fun y : BitVec 256 => low248 y = wG e.inp).card
      ≤ ∑ _e ∈ s.trace.toFinset.filter (fun e : Entry PermState => e.dir = Dir.inv), 2^8 :=
        Finset.sum_le_sum fun e _ => low248_fiber _
    _ = (s.trace.toFinset.filter (fun e : Entry PermState => e.dir = Dir.inv)).card * 2^8 := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ s.trace.length * 2^8 :=
        Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (trace_toFinset_card s))

theorem badLate_card (s : State) (no : ¬ Esc1 s) : (BadLate s).card ≤ U s * 2^9 := by
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ p ∈ UPairs s, ((M s p.2.inp).biUnion fun y₂ =>
          Finset.univ.filter fun y : BitVec 256 => fOf y = wF p.1.inp ∧
            masked p.1.out y = masked p.2.out y₂).card
      ≤ ∑ _p ∈ UPairs s, 2^9 := by
        refine Finset.sum_le_sum fun p _ => Finset.card_biUnion_le.trans ?_
        calc ∑ y₂ ∈ M s p.2.inp, (Finset.univ.filter fun y : BitVec 256 => fOf y = wF p.1.inp ∧
                masked p.1.out y = masked p.2.out y₂).card
            ≤ ∑ _y₂ ∈ M s p.2.inp, 2^8 :=
              Finset.sum_le_sum fun y₂ _ => masked_solutions_card _ _ _ _
          _ = (M s p.2.inp).card * 2^8 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ 2 * 2^8 := Nat.mul_le_mul_right _ (M_le_two no _)
          _ = 2^9 := by norm_num
    _ = U s * 2^9 := by rw [Finset.sum_const, smul_eq_mul]; rfl

theorem badC_card (B : Nat) (s : State) (no : ¬ Esc B s) : (BadC s).card ≤ 2^8 * s.count + 2^9 * B := by
  have n1 : ¬ Esc1 s := fun h => no (Or.inl h)
  have n2 : U s ≤ B := by have : ¬ B < U s := fun h => no (Or.inr h); omega
  have a := badG2_card s
  have b := badG3_card s
  have c := badLate_card s n1
  have u1 := Finset.card_union_le (BadG2 s ∪ BadG3 s) (BadLate s)
  have u2 := Finset.card_union_le (BadG2 s) (BadG3 s)
  have ak := ans_card s
  have sz := s.size
  unfold BadC
  nlinarith

/-- The tree rejects of the base certificate (verbatim from its `cast_hazard`). -/
theorem cast_hazard_base (s : State) (k : BitVec 512) (good : GoodY s) :
    let test := Reject (table s) (decodeKey k)
    Pr{let y ← $ᵗ BitVec 256}[test (unpack y)] ≤
      ENNReal.ofReal (hazard (used s) s.count (weight (table s) (decodeKey k))) := by
  classical
  dsimp only
  let test := Reject (table s) (decodeKey k)
  have card : (Finset.univ.filter (fun y : BitVec 256 => test (unpack y))).card ≤
      (Finset.univ.filter test).card :=
    Finset.card_le_card_of_injOn unpack
      (by intro y h; simpa only [Finset.coe_filter,Finset.mem_univ,true_and,Set.mem_ofPred_eq] using h)
      (by intro a _ b _ h; simpa using congrArg pack h)
  have c := fresh_answer_count _ _ (decodeKey k) good.1 (table_covered s) good.2.1
  have ck : (keys s).card ≤ s.count := by have := keys_le s; have := s.size; omega
  let w := weight (table s) (decodeKey k)
  have raw : (Finset.univ.filter (fun y : BitVec 256 => test (unpack y))).card ≤
      320147 * (used s+2)*w + 2*s.count+1 := by
    change 1000000 * (Finset.univ.filter test).card ≤ _ at c
    change _ ≤ 1000000 * (2*(keys s).card+1) + 1221263 * 2^18 * mass (table s)*w at c
    have rank : mass (table s) ≤ used s+2 := by unfold used; omega
    have m := Nat.mul_le_mul_right w rank
    nlinarith only [card,c,ck,m,Nat.zero_le ((used s+2)*w)]
  rw [SampleableType.prEvent_uniformSample]
  change ((Finset.univ.filter (fun y : BitVec 256 => test (unpack y))).card : ENNReal) /
      Fintype.card (BitVec 256) ≤ _
  rw [← FinEnum.card_eq_fintypeCard,FinEnum.card_bitVec]
  have sr := ENNReal.ofReal_le_ofReal (show
      ((Finset.univ.filter (fun y : BitVec 256 => test (unpack y))).card : ℝ) / 2^256 ≤
      hazard (used s) s.count w from by unfold hazard; gcongr; exact_mod_cast raw)
  simpa only [ENNReal.ofReal_div_of_pos (by positivity : (0:ℝ) < 2^256), ENNReal.ofReal_natCast,
    show ENNReal.ofReal ((2:ℝ)^256) = (2:ENNReal)^256 by norm_num,
    Nat.cast_pow,Nat.cast_ofNat] using sr

theorem badC_prob (B : Nat) (s : State) (no : ¬ Esc B s) :
    Pr{let y ← $ᵗ BitVec 256}[y ∈ BadC s] ≤
      ENNReal.ofReal ((2^8 * (s.count:ℝ) + 2^9 * B) / 2^256) := by
  rw [SampleableType.prEvent_uniformSample, card_bitvec]
  have f : (Finset.univ.filter (fun y : BitVec 256 => y ∈ BadC s)).card ≤ 2^8 * s.count + 2^9 * B := by
    refine le_trans ?_ (badC_card B s no)
    rw [Finset.filter_mem_eq_inter]; exact Finset.card_le_card Finset.inter_subset_right
  have sr := ENNReal.ofReal_le_ofReal (show
      ((Finset.univ.filter (fun y : BitVec 256 => y ∈ BadC s)).card : ℝ) / 2^256 ≤
        (2^8 * (s.count:ℝ) + 2^9 * B) / 2^256 from by gcongr; exact_mod_cast f)
  simpa only [ENNReal.ofReal_div_of_pos (by positivity : (0:ℝ) < 2^256), ENNReal.ofReal_natCast,
    show ENNReal.ofReal ((2:ℝ)^256) = (2:ENNReal)^256 by norm_num, Nat.cast_pow, Nat.cast_ofNat] using sr

theorem compression_prob (B : Nat) (s : State) (k : BitVec 512) (good : GoodY s) (no : ¬ Esc B s) :
    Pr{let y ← $ᵗ BitVec 256}[Reject (table s) (decodeKey k) (unpack y) ∨ y ∈ BadC s] ≤
      ENNReal.ofReal (hazardY B (used s) s.count (weight (table s) (decodeKey k))) := by
  refine (prEvent_or_le _ _ _).trans ?_
  have h1 := cast_hazard_base s k good
  have h2 := badC_prob B s no
  refine (add_le_add h1 h2).trans ?_
  rw [← ENNReal.ofReal_add (by unfold hazard; positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold hazard hazardY
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : (0:ℝ) ≤ (s.count:ℝ) := by positivity
  nlinarith

/-- New joint violations after a fresh compression answer lie in `BadC`. -/
theorem store_goodY (s : State) (k : BitVec 512) (y : BitVec 256)
    (good : GoodY s) (fresh : s.cache k = none)
    (ok : ¬ Reject (table s) (decodeKey k) (unpack y)) (notBad : y ∉ BadC s) :
    GoodY (s.store k y) ∧ used (s.store k y) = used s + weight (table s) (decodeKey k) := by
  obtain ⟨dist, noEnd, g2, g3, g5⟩ := good
  have nb2 : y ∉ BadG2 s := fun h => notBad (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have nb3 : y ∉ BadG3 s := fun h => notBad (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have nbl : y ∉ BadLate s := fun h => notBad (Finset.mem_union_right _ h)
  have novel : ∀ j, table s j ≠ some (unpack y) := fun _ h => ok (Or.inl ⟨_,h⟩)
  have newUnary : table s (unary (unpack y)) = none := by
    by_contra hn; exact ok (Or.inr (Or.inl hn))
  have noSelf : unary (unpack y) ≠ decodeKey k := fun h => ok (Or.inr (Or.inr (Or.inl h)))
  have noPay : ¬ EndpointCollision (put (table s) (decodeKey k) (unpack y)) :=
    fun h => ok (Or.inr (Or.inr (Or.inr h)))
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [table_store]; exact distinct_put _ _ _ dist novel
  · rw [table_store]; exact noPay
  · -- G2
    intro x x' y₁ y₂ h₁ h₂ ne eq
    by_cases ex : x = k
    · subst ex
      have ex' : x' ≠ x := fun h => ne h.symm
      rw [store_cache_self s x y] at h₁
      rw [store_cache_ne s y ex'] at h₂
      cases Option.some.inj h₁
      exact nb2 (mem_BadG2.2 ⟨y₂, mem_ans.2 ⟨x', h₂⟩, eq⟩)
    · rw [store_cache_ne s y ex] at h₁
      by_cases ex' : x' = k
      · subst ex'
        rw [store_cache_self s x' y] at h₂
        cases Option.some.inj h₂
        exact nb2 (mem_BadG2.2 ⟨y₁, mem_ans.2 ⟨x, h₁⟩, eq.symm⟩)
      · rw [store_cache_ne s y ex'] at h₂
        exact g2 x x' y₁ y₂ h₁ h₂ ne eq
  · -- G3
    intro e he inv y₁ hy₁ eq
    rcases (mem_ans_store fresh).1 hy₁ with rfl | old
    · exact nb3 (mem_BadG3.2 ⟨e, he, inv, eq⟩)
    · exact g3 e he inv y₁ old eq
  · -- G5
    intro e he e' he' fe fe' ne
    have old := g5 e he e' he' fe fe' ne
    refine ⟨?_, old.2⟩
    intro y₁ hy₁ y₂ hy₂ eq
    rcases (mem_M_store fresh).1 hy₁ with ⟨rfl, f₁⟩ | o₁ <;>
      rcases (mem_M_store fresh).1 hy₂ with ⟨rfl, f₂⟩ | o₂
    · exact old.2 (f₁.symm.trans f₂) (masked_same eq)
    · exact nbl (mem_BadLate.2 ⟨(e, e'),
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨List.mem_toFinset.2 he, List.mem_toFinset.2 he'⟩,
          fe, fe', ne, masked_mid eq⟩, y₂, o₂, f₁, eq⟩)
    · exact nbl (mem_BadLate.2 ⟨(e', e),
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨List.mem_toFinset.2 he', List.mem_toFinset.2 he⟩,
          fe', fe, fun h => ne h.symm, masked_mid eq.symm⟩, y₁, o₁, f₂, eq.symm⟩)
    · exact old.1 y₁ o₁ y₂ o₂ eq
  · unfold used
    rw [table_store, mass_put _ _ _ dist (table_fresh s k fresh) newUnary noSelf]
    change _ + _ + s.trace.length = _; omega

noncomputable def compression_stepY (B : Nat) (k : BitVec 512) (s : State) (good : GoodY s)
    (no : ¬ Esc B s) : StepBoundY B (.inl k) s := by
  classical
  cases h : s.cache k with
  | some y =>
    refine ⟨0, by decide, fun _ => False, ?_, ?_⟩
    · simp
    · intro r hr _
      change r ∈ support (match s.cache k with
        | some a => pure (a,s.bump)
        | none => do let a ← $ᵗ CompressionSpec.Range k; pure (a,s.store k a)) at hr
      rw [h] at hr
      simp only [support_pure,Set.mem_singleton_iff] at hr
      subst r; exact ⟨good, rfl⟩
  | none =>
    refine ⟨weight (table s) (decodeKey k), weight_le _ _,
      fun r => Reject (table s) (decodeKey k) (unpack r.1) ∨ r.1 ∈ BadC s, ?_, ?_⟩
    · change prEvent ((fun r => Reject (table s) (decodeKey k) (unpack r.1) ∨ r.1 ∈ BadC s) <$>
        (match s.cache k with
        | some a => pure (a,s.bump)
        | none => do let a ← $ᵗ CompressionSpec.Range k; pure (a,s.store k a))) ≤ _
      split
      · rename_i _ e; simp [h] at e
      · rw [bind_pure_comp,Functor.map_map]
        change Pr{let y ← $ᵗ BitVec 256}[Reject (table s) (decodeKey k) (unpack y) ∨ y ∈ BadC s] ≤ _
        exact compression_prob B s k good no
    · intro r hr ok
      change r ∈ support (match s.cache k with
        | some a => pure (a,s.bump)
        | none => do let a ← $ᵗ CompressionSpec.Range k; pure (a,s.store k a)) at hr
      rw [h] at hr
      obtain ⟨a,_,hr⟩ := (mem_support_bind_iff _ _ _).mp hr
      simp only [support_pure,Set.mem_singleton_iff] at hr
      subst r
      exact store_goodY s k a good h (fun x => ok (Or.inl x)) (fun x => ok (Or.inr x))

/-! ### Fresh forward permutation -/

/-- Bad 240-bit outputs for a new forward entry with input `k`, relative to an old forward
entry `e'`. -/
noncomputable def Vals (s : State) (k : PermState) (e' : Entry PermState) : Finset (BitVec 240) :=
  ((M s k) ×ˢ (M s e'.inp)).image (fun p : BitVec 256 × BitVec 256 =>
      out240 e'.out ^^^ (ffOf p.2).setWidth 240 ^^^ (ffOf p.1).setWidth 240) ∪
    (if M s k = ∅ ∧ wF k = wF e'.inp then {out240 e'.out} else ∅)

theorem vals_card (s : State) (no : ¬ Esc1 s) (k : PermState) (e' : Entry PermState) :
    (Vals s k e').card ≤ 4 := by
  unfold Vals
  refine (Finset.card_union_le _ _).trans ?_
  by_cases hM : M s k = ∅
  · rw [hM]
    simp only [Finset.empty_product, Finset.image_empty, Finset.card_empty, zero_add]
    split <;> simp
  · have e : ¬ (M s k = ∅ ∧ wF k = wF e'.inp) := fun h => hM h.1
    rw [if_neg e, Finset.card_empty, add_zero]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    have a := M_le_two no k
    have b := M_le_two no e'.inp
    nlinarith

theorem masked_solve {z z' : BitVec 1600} {y₁ y₂ : BitVec 256} (h : masked z y₁ = masked z' y₂) :
    out240 z = out240 z' ^^^ (ffOf y₂).setWidth 240 ^^^ (ffOf y₁).setWidth 240 := by
  have e := congrArg (fun t => t ^^^ (ffOf y₁).setWidth 240) h
  simpa [masked, BitVec.xor_assoc] using e

noncomputable def BadF (s : State) (k : PermState) : Finset (BitVec 1600) :=
  (s.trace.toFinset.filter (fun e : Entry PermState => e.dir = Dir.fwd)).biUnion fun e' =>
    (Vals s k e').biUnion fun v => Finset.univ.filter fun z : BitVec 1600 => out240 z = v

theorem mem_BadF {s : State} {k : PermState} {z : BitVec 1600} :
    z ∈ BadF s k ↔ ∃ e' ∈ s.trace, e'.dir = Dir.fwd ∧ out240 z ∈ Vals s k e' := by
  simp only [BadF, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_toFinset, and_assoc]
  constructor
  · rintro ⟨e', he', fe', v, hv, rfl⟩; exact ⟨e', he', fe', hv⟩
  · rintro ⟨e', he', fe', hv⟩; exact ⟨e', he', fe', _, hv, rfl⟩

theorem badF_card (s : State) (no : ¬ Esc1 s) (k : PermState) :
    (BadF s k).card ≤ s.trace.length * 2^1362 := by
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ e' ∈ s.trace.toFinset.filter (fun e : Entry PermState => e.dir = Dir.fwd),
        ((Vals s k e').biUnion fun v => Finset.univ.filter fun z : BitVec 1600 => out240 z = v).card
      ≤ ∑ _e' ∈ s.trace.toFinset.filter (fun e : Entry PermState => e.dir = Dir.fwd), 2^1362 := by
        refine Finset.sum_le_sum fun e' _ => Finset.card_biUnion_le.trans ?_
        calc ∑ v ∈ Vals s k e', (Finset.univ.filter fun z : BitVec 1600 => out240 z = v).card
            ≤ ∑ _v ∈ Vals s k e', 2^1360 := Finset.sum_le_sum fun v _ => out240_fiber v
          _ = (Vals s k e').card * 2^1360 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ 4 * 2^1360 := Nat.mul_le_mul_right _ (vals_card s no k e')
          _ = 2^1362 := by norm_num
    _ ≤ s.trace.length * 2^1362 := by
        rw [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (trace_toFinset_card s))

theorem forward_goodY (s : State) (k z : PermState) (h : z ∈ s.trace.fwdAns k)
    (good : GoodY s) (fresh : k ∉ s.trace.usedIn) (notBad : z ∉ BadF s k) :
    GoodY (s.forward k z h) := by
  obtain ⟨dist, noEnd, g2, g3, g5⟩ := good
  have tr : (s.forward k z h).trace = ⟨Dir.fwd, k, z⟩ :: s.trace := by
    change s.trace.stepF k z = _
    simp [Trace.stepF, fresh]
  have hit {e' : Entry PermState} (he' : e' ∈ s.trace) (fe' : e'.dir = Dir.fwd)
      (v : out240 z ∈ Vals s k e') : False :=
    notBad (mem_BadF.2 ⟨e', he', fe', v⟩)
  have pairNew {e' : Entry PermState} (he' : e' ∈ s.trace) (fe' : e'.dir = Dir.fwd) :
      (∀ y ∈ M s k, ∀ y' ∈ M s e'.inp, masked z y ≠ masked e'.out y') ∧
      (wF k = wF e'.inp → out240 z ≠ out240 e'.out) := by
    constructor
    · intro y hy y' hy' eq
      exact hit he' fe' (Finset.mem_union_left _ (Finset.mem_image.2
        ⟨(y, y'), Finset.mem_product.2 ⟨hy, hy'⟩, (masked_solve eq).symm⟩))
    · intro wf eq
      by_cases hM : M s k = ∅
      · exact hit he' fe' (Finset.mem_union_right _ (by rw [if_pos ⟨hM, wf⟩]; exact Finset.mem_singleton.2 eq))
      · obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.2 hM
        have hy' : y ∈ M s e'.inp := mem_M.2 ⟨(mem_M.1 hy).1, (mem_M.1 hy).2.trans wf⟩
        refine hit he' fe' (Finset.mem_union_left _ (Finset.mem_image.2
          ⟨(y, y), Finset.mem_product.2 ⟨hy, hy'⟩, ?_⟩))
        simp [eq, BitVec.xor_assoc]
  refine ⟨dist, noEnd, g2, ?_, ?_⟩
  · intro e he inv y hy eq
    rw [tr] at he
    rcases List.mem_cons.1 he with rfl | old
    · cases inv
    · exact g3 e old inv y hy eq
  · intro e he e' he' fe fe' ne
    rw [tr] at he he'
    rcases List.mem_cons.1 he with rfl | o
    · rcases List.mem_cons.1 he' with rfl | o'
      · exact (ne rfl).elim
      · exact pairNew o' fe'
    · rcases List.mem_cons.1 he' with rfl | o'
      · have p := pairNew o fe
        refine ⟨fun y hy y' hy' eq => p.1 y' hy' y hy eq.symm,
          fun wf eq => p.2 wf.symm eq.symm⟩
      · exact g5 e o e' o' fe fe' ne

private theorem forward_rate (B : Nat) (s : State) (good : GoodY s) (small : s.count < 2^238) :
    (((s.trace.length * 2^1362 : Nat) : ENNReal) / ((2^1600 - s.trace.length : Nat) : ENNReal)) ≤
      ENNReal.ofReal (hazardY B (used s) s.count 1) := by
  have ul := used_leY s good
  have rl : s.trace.length ≤ used s := by unfold used; omega
  have rSmall : s.trace.length ≤ 2^238 := by omega
  have rCard : s.trace.length ≤ 2^1600 := by omega
  have den : (0 : ℝ) < ((2^1600 - s.trace.length : Nat) : ℝ) := by
    exact_mod_cast (show 0 < 2^1600 - s.trace.length by omega)
  have rate : ((s.trace.length * 2^1362 : Nat) : ℝ) / ((2^1600 - s.trace.length : Nat) : ℝ) ≤
      hazardY B (used s) s.count 1 := by
    rw [div_le_iff₀ den, Nat.cast_sub rCard]
    push_cast
    set r : ℝ := (s.trace.length : ℝ)
    set n : ℝ := (used s : ℝ)
    have r0 : (0:ℝ) ≤ r := by positivity
    have rs : r ≤ 2^238 := by simp only [r]; exact_mod_cast rSmall
    have rn : r ≤ n := by simp only [r, n]; exact_mod_cast rl
    have n0 : (0:ℝ) ≤ n := by positivity
    have c0 : (0:ℝ) ≤ s.count := by positivity
    have B0 : (0:ℝ) ≤ B := by positivity
    have hD : (2^1600 : ℝ) - 2^238 ≤ 2^1600 - r := by linarith
    have Dpos : (0:ℝ) ≤ 2^1600 - r := by linarith
    have s1 : r * 2^1362 ≤ n * 2^1362 := by gcongr
    have s2 : n * 2^1362 ≤ (320147*(n+2)*1)/2^256 * (2^1600 - 2^238) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    have s3 : (320147*(n+2)*1)/2^256 * (2^1600 - 2^238) ≤ (320147*(n+2)*1)/2^256 * (2^1600 - r) :=
      mul_le_mul_of_nonneg_left hD (by positivity)
    have s4 : (320147*(n+2)*1)/2^256 * (2^1600 - r) ≤
        hazardY B n s.count 1 * (2^1600 - r) := by
      apply mul_le_mul_of_nonneg_right _ Dpos
      unfold hazardY
      gcongr
      linarith
    linarith
  have conv := ENNReal.ofReal_le_ofReal rate
  rwa [ENNReal.ofReal_div_of_pos den, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast] at conv

noncomputable def forward_stepY (B : Nat) (k : PermState) (s : State) (good : GoodY s)
    (no : ¬ Esc B s) (small : s.count < 2^238) : StepBoundY B (.inr (.inl k)) s := by
  classical
  have n1 : ¬ Esc1 s := fun h => no (Or.inl h)
  refine ⟨if k ∈ s.trace.usedIn then 0 else 1, by split <;> decide,
    fun r => k ∉ s.trace.usedIn ∧ r.1 ∈ BadF s k, ?_, ?_⟩
  · change prEvent ((fun r => k ∉ s.trace.usedIn ∧ r.1 ∈ BadF s k) <$>
      (do let a ← sampleSet (s.trace.fwdAns k) (s.wf.fwdAns_nonempty k)
          pure (a.val,s.forward k a.val a.property))) ≤ _
    rw [bind_pure_comp,Functor.map_map]
    change Pr{let a ← sampleSet (s.trace.fwdAns k) (s.wf.fwdAns_nonempty k)}[
      k ∉ s.trace.usedIn ∧ a.val ∈ BadF s k] ≤ _
    by_cases cached : k ∈ s.trace.usedIn
    · simp [cached]
    · simp only [cached, not_false_eq_true, true_and, ite_false, Nat.cast_one]
      have sample := sampleSet_bound (s.trace.fwdAns k) (s.wf.fwdAns_nonempty k)
        (fun v => v ∈ BadF s k) (s.trace.length * 2^1362) (by
          refine le_trans (Finset.card_le_card_of_injOn (fun v => v)
            (fun v hv => Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2)
            (fun a _ b _ h => h)) (badF_card s n1 k))
      have card : (s.trace.fwdAns k).card = 2^1600-s.trace.length := by
        rw [Trace.fwdAns,ite_eq_right (fun h => (cached h).elim),s.wf.card_freeOut]
        rw [← FinEnum.card_eq_fintypeCard,FinEnum.card_bitVec]
        rfl
      rw [card] at sample
      exact sample.trans (forward_rate B s good small)
  · intro r hr live
    change r ∈ support (do
      let a ← sampleSet (s.trace.fwdAns k) (s.wf.fwdAns_nonempty k)
      pure (a.val,s.forward k a.val a.property)) at hr
    simp only [support_bind,support_pure,Set.mem_iUnion,Set.mem_singleton_iff] at hr
    obtain ⟨a,_,rfl⟩ := hr
    by_cases cached : k ∈ s.trace.usedIn
    · refine ⟨?_, ?_⟩
      · have tr : (s.forward k a.val a.property).trace = s.trace := by
          change s.trace.stepF k a.val = _; simp [Trace.stepF, cached]
        obtain ⟨d, e, g2, g3, g5⟩ := good
        refine ⟨d, e, g2, ?_, ?_⟩
        · intro x hx; rw [tr] at hx; exact g3 x hx
        · intro x hx x' hx'; rw [tr] at hx hx'; exact g5 x hx x' hx'
      · change mass (table s) + (s.trace.stepF k a.val).length = _
        unfold Reconstruction.Binding.used
        simp [Trace.stepF,cached]
    · refine ⟨forward_goodY s k a.val a.property good cached (fun h => live ⟨cached, h⟩), ?_⟩
      change mass (table s) + (s.trace.stepF k a.val).length = _
      unfold Reconstruction.Binding.used
      simp [Trace.stepF,cached,List.length_cons]; omega

/-! ### Fresh inverse permutation -/

noncomputable def BadI (s : State) : Finset (BitVec 1600) :=
  (ans s).biUnion fun y => Finset.univ.filter fun x : BitVec 1600 => wG x = low248 y

theorem mem_BadI {s : State} {x : BitVec 1600} : x ∈ BadI s ↔ ∃ y ∈ ans s, wG x = low248 y := by
  simp only [BadI, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]

theorem badI_card (s : State) : (BadI s).card ≤ s.count * 2^1352 := by
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ y ∈ ans s, (Finset.univ.filter fun x : BitVec 1600 => wG x = low248 y).card
      ≤ ∑ _y ∈ ans s, 2^1352 := Finset.sum_le_sum fun y _ => wG_fiber _
    _ = (ans s).card * 2^1352 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ s.count * 2^1352 := by
        have a := ans_card s
        have z := s.size
        exact Nat.mul_le_mul_right _ (by omega)

theorem inverse_goodY (s : State) (k x : PermState) (h : x ∈ s.trace.invAns k)
    (good : GoodY s) (fresh : k ∉ s.trace.usedOut) (notBad : x ∉ BadI s) :
    GoodY (s.inverse x k h) := by
  obtain ⟨dist, noEnd, g2, g3, g5⟩ := good
  have tr : (s.inverse x k h).trace = ⟨Dir.inv, x, k⟩ :: s.trace := by
    change s.trace.stepI x k = _
    simp [Trace.stepI, fresh]
  refine ⟨dist, noEnd, g2, ?_, ?_⟩
  · intro e he inv y hy eq
    rw [tr] at he
    rcases List.mem_cons.1 he with rfl | old
    · exact notBad (mem_BadI.2 ⟨y, hy, eq.symm⟩)
    · exact g3 e old inv y hy eq
  · intro e he e' he' fe fe' ne
    rw [tr] at he he'
    rcases List.mem_cons.1 he with rfl | o
    · cases fe
    · rcases List.mem_cons.1 he' with rfl | o'
      · cases fe'
      · exact g5 e o e' o' fe fe' ne

private theorem inverse_rate (B : Nat) (s : State) (small : s.count < 2^238) :
    (((s.count * 2^1352 : Nat) : ENNReal) / ((2^1600 - s.trace.length : Nat) : ENNReal)) ≤
      ENNReal.ofReal (hazardY B (used s) s.count 1) := by
  have rl : s.trace.length ≤ s.count := by have := s.size; omega
  have rCard : s.trace.length ≤ 2^1600 := by omega
  have den : (0 : ℝ) < ((2^1600 - s.trace.length : Nat) : ℝ) := by
    exact_mod_cast (show 0 < 2^1600 - s.trace.length by omega)
  have rate : ((s.count * 2^1352 : Nat) : ℝ) / ((2^1600 - s.trace.length : Nat) : ℝ) ≤
      hazardY B (used s) s.count 1 := by
    rw [div_le_iff₀ den, Nat.cast_sub rCard]
    push_cast
    set r : ℝ := (s.trace.length : ℝ)
    set c : ℝ := (s.count : ℝ)
    have r0 : (0:ℝ) ≤ r := by positivity
    have rc : r ≤ c := by simp only [r, c]; exact_mod_cast rl
    have cs : c ≤ 2^238 := by simp only [c]; exact_mod_cast small.le
    have c0 : (0:ℝ) ≤ c := by positivity
    have B0 : (0:ℝ) ≤ B := by positivity
    have u0 : (0:ℝ) ≤ used s := by positivity
    have hD : (2^1600 : ℝ) - 2^238 ≤ 2^1600 - r := by linarith
    have Dpos : (0:ℝ) ≤ 2^1600 - r := by linarith
    have s2 : c * 2^1352 ≤ (258*c)/2^256 * (2^1600 - 2^238) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    have s3 : (258*c)/2^256 * (2^1600 - 2^238) ≤ (258*c)/2^256 * (2^1600 - r) :=
      mul_le_mul_of_nonneg_left hD (by positivity)
    have s4 : (258*c)/2^256 * (2^1600 - r) ≤ hazardY B (used s) c 1 * (2^1600 - r) := by
      apply mul_le_mul_of_nonneg_right _ Dpos
      unfold hazardY
      gcongr
      nlinarith
    linarith
  have conv := ENNReal.ofReal_le_ofReal rate
  rwa [ENNReal.ofReal_div_of_pos den, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast] at conv

noncomputable def inverse_stepY (B : Nat) (k : PermState) (s : State) (good : GoodY s)
    (small : s.count < 2^238) : StepBoundY B (.inr (.inr k)) s := by
  classical
  refine ⟨if k ∈ s.trace.usedOut then 0 else 1, by split <;> decide,
    fun r => k ∉ s.trace.usedOut ∧ r.1 ∈ BadI s, ?_, ?_⟩
  · change prEvent ((fun r => k ∉ s.trace.usedOut ∧ r.1 ∈ BadI s) <$>
      (do let a ← sampleSet (s.trace.invAns k) (s.wf.invAns_nonempty k)
          pure (a.val,s.inverse a.val k a.property))) ≤ _
    rw [bind_pure_comp,Functor.map_map]
    change Pr{let a ← sampleSet (s.trace.invAns k) (s.wf.invAns_nonempty k)}[
      k ∉ s.trace.usedOut ∧ a.val ∈ BadI s] ≤ _
    by_cases cached : k ∈ s.trace.usedOut
    · simp [cached]
    · simp only [cached, not_false_eq_true, true_and, ite_false, Nat.cast_one]
      have sample := sampleSet_bound (s.trace.invAns k) (s.wf.invAns_nonempty k)
        (fun v => v ∈ BadI s) (s.count * 2^1352) (by
          refine le_trans (Finset.card_le_card_of_injOn (fun v => v)
            (fun v hv => Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2)
            (fun a _ b _ h => h)) (badI_card s))
      have card : (s.trace.invAns k).card = 2^1600-s.trace.length := by
        rw [Trace.invAns,ite_eq_right (fun h => (cached h).elim),s.wf.card_freeIn]
        rw [← FinEnum.card_eq_fintypeCard,FinEnum.card_bitVec]
        rfl
      rw [card] at sample
      exact sample.trans (inverse_rate B s small)
  · intro r hr live
    change r ∈ support (do
      let a ← sampleSet (s.trace.invAns k) (s.wf.invAns_nonempty k)
      pure (a.val,s.inverse a.val k a.property)) at hr
    simp only [support_bind,support_pure,Set.mem_iUnion,Set.mem_singleton_iff] at hr
    obtain ⟨a,_,rfl⟩ := hr
    by_cases cached : k ∈ s.trace.usedOut
    · refine ⟨?_, ?_⟩
      · have tr : (s.inverse a.val k a.property).trace = s.trace := by
          change s.trace.stepI a.val k = _; simp [Trace.stepI, cached]
        obtain ⟨d, e, g2, g3, g5⟩ := good
        refine ⟨d, e, g2, ?_, ?_⟩
        · intro x hx; rw [tr] at hx; exact g3 x hx
        · intro x hx x' hx'; rw [tr] at hx hx'; exact g5 x hx x' hx'
      · change mass (table s) + (s.trace.stepI a.val k).length = _
        unfold Reconstruction.Binding.used
        simp [Trace.stepI,cached]
    · refine ⟨inverse_goodY s k a.val a.property good cached (fun h => live ⟨cached, h⟩), ?_⟩
      change mass (table s) + (s.trace.stepI a.val k).length = _
      unfold Reconstruction.Binding.used
      simp [Trace.stepI,cached,List.length_cons]; omega

noncomputable def query_stepY (B : Nat) (query : PublicSpec.Domain) (s : State) (good : GoodY s)
    (no : ¬ Esc B s) (small : s.count < 2^238) : StepBoundY B query s :=
  match query with
  | .inl k => compression_stepY B k s good no
  | .inr (.inl k) => forward_stepY B k s good no small
  | .inr (.inr k) => inverse_stepY B k s good small

end

end CommitGolfCandidate.YGate
