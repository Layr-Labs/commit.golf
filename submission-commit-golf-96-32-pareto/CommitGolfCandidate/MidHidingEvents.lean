import CommitGolfCandidate.MidHidingProgram

/-! Salt events for the one-step hiding argument.

`rowOf ab salt i` is the final compression input of leaf `i`, built from the
two content digests `ab i` and the leaf's 192-bit salt. Over uniform pair words:

* a row equals a fixed block with probability at most `2^-192` (`row_eq_fixed_le`);
* two different rows are equal with probability at most `2^-192`, also inside a
  pair, where the two salts share 64 bits (`row_collision_le`);
* `GoodRows` (no row is a cached key, all rows distinct) fails with probability
  at most `(keys * N + N^2) / 2^192` (`bad_rows_le`);
* some row lies in a fixed list with probability at most `length * N / 2^192`
  (`rows_in_list_le`);
* five pairs share one midpoint with probability at most `(N/2)^5 / 2^256`
  (`bad_midpoint_words_le`).

The collision and midpoint bounds follow dadon's b4f31491 (`MoonHiding`,
section 4: `hiddenCall3_pair_collision_le`, `badRand_t2_le`,
`badRand_pairColl_le`, `BadMidpoint`, `badMidpoint_le`). -/
namespace CommitGolfCandidate.LateHiding

-- Observations retain the discrete measurable structure used by the contract.
local instance eventsDiscreteSpace {α : Type} : MeasurableSpace α := ⊤
open CommitGolf OracleComp OracleSpec

/-! ### The salt field of a final row -/

/-- Where a final row keeps its salt: the low 192 bits of an odd row, the high
192 bits of an even row. -/
def saltField (odd : Bool) (x : Late.Block) : Late.Salt :=
  x.extractLsb' (if odd then 0 else 576) 192

private theorem even_row_salt (s : Late.Salt) (a b : Late.Digest) :
    (((s ++ (0 : BitVec 64)) ++ b) ++ a).extractLsb' 576 192 = s := by
  rw [BitVec.extractLsb'_append_eq_of_le (by decide : 256 ≤ 576)]
  rw [BitVec.extractLsb'_append_eq_of_le (by decide : 256 ≤ 576 - 256)]
  rw [BitVec.extractLsb'_append_eq_of_le (by decide : 64 ≤ 576 - 256 - 256)]
  simp

private theorem odd_row_salt (s : Late.Salt) (a b : Late.Digest) :
    (((b ++ a) ++ (0 : BitVec 64)) ++ s).extractLsb' 0 192 = s :=
  BitVec.extractLsb'_append_eq_right

private theorem odd_row_high (s : Late.Salt) (a b : Late.Digest) :
    (((b ++ a) ++ (0 : BitVec 64)) ++ s).extractLsb' 576 192 = b.extractLsb' 64 192 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hk, decide_true, Bool.true_and,
    show ¬ (576 + k < 192) by omega, show ¬ (576 + k - 192 < 64) by omega,
    show ¬ (576 + k - 192 - 64 < 256) by omega, ite_false,
    show 576 + k - 192 - 64 - 256 = 64 + k by omega]

private theorem even_row_low (s : Late.Salt) (a b : Late.Digest) :
    (((s ++ (0 : BitVec 64)) ++ b) ++ a).extractLsb' 0 192 = a.extractLsb' 0 192 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add,
    hk, decide_true, Bool.true_and, show k < 256 by omega, ite_true]

/-- A final row determines its salt. -/
theorem salt_field_final (odd : Bool) (s : Late.Salt) (a b : Late.Digest) :
    saltField odd (Late.finalBlock odd s a b) = s := by
  cases odd
  · exact even_row_salt s a b
  · exact odd_row_salt s a b

/-- Read as an even row, an odd row shows part of its second digest in the salt field. -/
theorem salt_field_cross_even (s : Late.Salt) (a b : Late.Digest) :
    saltField false (Late.finalBlock true s a b) = b.extractLsb' 64 192 :=
  odd_row_high s a b

/-- Read as an odd row, an even row shows part of its first digest in the salt field. -/
theorem salt_field_cross_odd (s : Late.Salt) (a b : Late.Digest) :
    saltField true (Late.finalBlock false s a b) = a.extractLsb' 0 192 :=
  even_row_low s a b

/-! ### Rows -/

/-- The final compression input of leaf `i`. -/
def rowOf (ab : Index → Late.Digest × Late.Digest) (salt : Late.SaltTape) (i : Index) : Late.Block :=
  Late.finalBlock (i.val.testBit 0) (salt i) (ab i).1 (ab i).2

theorem row_salt (ab : Index → Late.Digest × Late.Digest) (salt : Late.SaltTape) (i : Index) :
    saltField (i.val.testBit 0) (rowOf ab salt i) = salt i :=
  salt_field_final _ _ _ _

/-! ### Tags -/

/-- The tag slot of a block read as a row of the given parity: the top 40 bits of its salt field. -/
def tagField (odd : Bool) (x : Late.Block) : BitVec 40 := (saltField odd x).extractLsb' 152 40

theorem tag_of_salt (p : Nat) (r : BitVec 152) :
    (Late.tagPad p ++ r).extractLsb' 152 40 = Late.tagPad p := by
  rw [BitVec.extractLsb'_append_eq_of_le (by decide : 152 ≤ 152)]
  simp

theorem unpack_tag (words : PairIndex → Late.PairCoins) (i : Index) :
    (unpackTape words i).extractLsb' 152 40 = Late.tagPad (i.val / 2) := by
  by_cases he : i.val % 2 = 0
  · rw [unpack_even _ i he, tag_of_salt]
  · rw [unpack_odd _ i he, tag_of_salt]

/-- Every row carries its pair's tag. -/
theorem row_tag (ab : Index → Late.Digest × Late.Digest) (words : PairIndex → Late.PairCoins)
    (i : Index) : tagField (i.val.testBit 0) (rowOf ab (unpackTape words) i) = Late.tagPad (i.val / 2) := by
  unfold tagField
  rw [row_salt, unpack_tag]

theorem tag_to_nat {p : Nat} (hp : p < 8388608) : (Late.tagOf p).toNat = 1610621000 + 192 * p := by
  unfold Late.tagOf
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem tag_injective {p q : Nat} (hp : p < LENGTH / 2) (hq : q < LENGTH / 2)
    (h0 : Late.tagPad p = Late.tagPad q) : p = q := by
  have half : LENGTH / 2 = 8388608 := by unfold LENGTH LOG_LENGTH; norm_num
  rw [half] at hp hq
  have h : Late.tagOf p = Late.tagOf q := by
    have := congrArg (fun v : BitVec 40 => v.extractLsb' 8 32) h0
    simpa only [Late.tagPad, BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 8), Nat.sub_self,
      BitVec.extractLsb'_eq_self] using this
  have e := congrArg BitVec.toNat h
  rw [tag_to_nat hp, tag_to_nat hq] at e
  omega

private theorem half_lt (i : Index) : i.val / 2 < LENGTH / 2 := by
  have inside := i.isLt
  have even : LENGTH = 2 * (LENGTH / 2) := by decide
  omega

private theorem parity_eq {a b : Nat} (h : a.testBit 0 = b.testBit 0) : a % 2 = b % 2 := by
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · omega
  · rw [test_bit_even ha, test_bit_odd hb] at h; cases h
  · rw [test_bit_odd ha, test_bit_even hb] at h; cases h
  · omega

/-- One leaf of each parity carries a given tag. -/
theorem parity_tag_unique (q : Bool) (t : BitVec 40) :
    (Finset.univ.filter (fun i : Index => i.val.testBit 0 = q ∧ Late.tagPad (i.val / 2) = t)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  have pair := tag_injective (half_lt a) (half_lt b) (ha.2.trans hb.2.symm)
  have par := parity_eq (ha.1.trans hb.1.symm)
  exact Fin.ext (by omega)

/-- The leaves whose row may equal a block: the tag in the block's slot names their pair. -/
def candidates (x : Late.Block) : Finset Index :=
  Finset.univ.filter (fun i : Index => Late.tagPad (i.val / 2) = tagField (i.val.testBit 0) x)

theorem candidates_card (x : Late.Block) : (candidates x).card ≤ 2 := by
  have split : candidates x ⊆
      Finset.univ.filter (fun i : Index => i.val.testBit 0 = false ∧
        Late.tagPad (i.val / 2) = tagField false x) ∪
      Finset.univ.filter (fun i : Index => i.val.testBit 0 = true ∧
        Late.tagPad (i.val / 2) = tagField true x) := by
    intro i hi
    simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
    cases h : i.val.testBit 0
    · left; rw [h] at hi; exact ⟨rfl, hi⟩
    · right; rw [h] at hi; exact ⟨rfl, hi⟩
  exact (Finset.card_le_card split).trans ((Finset.card_union_le _ _).trans
    (add_le_add (parity_tag_unique _ _) (parity_tag_unique _ _)))

theorem mem_candidates (ab : Index → Late.Digest × Late.Digest) (words : PairIndex → Late.PairCoins)
    (i : Index) (x : Late.Block) (same : rowOf ab (unpackTape words) i = x) : i ∈ candidates x := by
  simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← same, row_tag]

/-! ### One row and one block -/

/-- A row hits a fixed block only by hitting the 152 random bits of its salt. -/
theorem row_eq_fixed_le (ab : Index → Late.Digest × Late.Digest) (i : Index) (x : Late.Block) :
    prEvent ((fun words : PairIndex → Late.PairCoins => rowOf ab (unpackTape words) i = x) <$>
      ($ᵗ (PairIndex → Late.PairCoins))) ≤ (1 : ENNReal) / 2 ^ 152 := by
  refine (prEvent_mono_of_support _ _ _ ?_).trans
    (salt_target_le i (saltRandom (saltField (i.val.testBit 0) x)))
  intro words _ same
  rw [← same, row_salt]

/-- Some row equals a fixed block with probability at most `2 / 2^152`. -/
theorem row_hits_le (ab : Index → Late.Digest × Late.Digest) (x : Late.Block) :
    prEvent ((fun words : PairIndex → Late.PairCoins => ∃ i : Index, rowOf ab (unpackTape words) i = x) <$>
      ($ᵗ (PairIndex → Late.PairCoins))) ≤ (2 : ENNReal) / 2 ^ 152 := by
  have hle : prEvent ((fun words : PairIndex → Late.PairCoins =>
        ∃ i : Index, rowOf ab (unpackTape words) i = x) <$> ($ᵗ (PairIndex → Late.PairCoins))) ≤
      prEvent ((fun words : PairIndex → Late.PairCoins => ∃ i ∈ candidates x,
        rowOf ab (unpackTape words) i = x) <$> ($ᵗ (PairIndex → Late.PairCoins))) := by
    apply prEvent_mono_of_support
    intro words _ ⟨i, same⟩
    exact ⟨i, mem_candidates ab words i x same, same⟩
  refine hle.trans ((prEvent_exists_finset_le_sum _ (candidates x) _).trans
    ((Finset.sum_le_sum (fun i _ => row_eq_fixed_le ab i x)).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  exact ENNReal.div_le_div_right (by exact_mod_cast candidates_card x) _

/-- Some row lies in a fixed finite set of blocks with probability at most `2 * card / 2^152`. -/
theorem rows_in_finset_le (ab : Index → Late.Digest × Late.Digest) (F : Finset Late.Block) :
    prEvent ((fun words : PairIndex → Late.PairCoins =>
      ∃ k ∈ F, ∃ i : Index, rowOf ab (unpackTape words) i = k) <$>
      ($ᵗ (PairIndex → Late.PairCoins))) ≤ ((2 * F.card : Nat) : ENNReal) / 2 ^ 152 := by
  refine (prEvent_exists_finset_le_sum _ F _).trans
    ((Finset.sum_le_sum (fun k _ => row_hits_le ab k)).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc]
  apply le_of_eq
  push_cast
  ring_nf

/-- No row is a key the cache already holds, except with `2 * keys / 2^152`. -/
theorem rows_cached_le (cache : CompressionCache) (keys : Finset Late.Block)
    (covered : ∀ k, cache k ≠ none → k ∈ keys) (ab : Index → Late.Digest × Late.Digest) :
    prEvent ((fun words : PairIndex → Late.PairCoins =>
      ∃ i : Index, cache (rowOf ab (unpackTape words) i) ≠ none) <$>
      ($ᵗ (PairIndex → Late.PairCoins))) ≤
      ((2 * keys.card : Nat) : ENNReal) / 2 ^ 152 := by
  refine (prEvent_mono_of_support _ _ _ ?_).trans (rows_in_finset_le ab keys)
  intro words _ ⟨i, full⟩
  exact ⟨_, covered _ full, i, rfl⟩

/-! ### Two rows -/

/-- An even row read as an odd row, or an odd row read as an even row, shows only digest bits. -/
theorem cross_field (q : Bool) (s s' : Late.Salt) (a b : Late.Digest) :
    saltField (!q) (Late.finalBlock q s a b) = saltField (!q) (Late.finalBlock q s' a b) := by
  cases q
  · exact (salt_field_cross_odd s a b).trans (salt_field_cross_odd s' a b).symm
  · exact (salt_field_cross_even s a b).trans (salt_field_cross_even s' a b).symm

/-- What leaf `i'`'s row shows in the salt slot of the opposite parity; it depends on the
digests only. -/
def crossField (ab : Index → Late.Digest × Late.Digest) (i' : Index) : Late.Salt :=
  saltField (!i'.val.testBit 0) (Late.finalBlock (i'.val.testBit 0) 0 (ab i').1 (ab i').2)

theorem row_cross (ab : Index → Late.Digest × Late.Digest) (salt : Late.SaltTape) (i' : Index) :
    saltField (!i'.val.testBit 0) (rowOf ab salt i') = crossField ab i' :=
  cross_field _ _ _ _ _

/-- The leaves of the opposite parity whose row could equal leaf `i'`'s: at most one. -/
def partners (ab : Index → Late.Digest × Late.Digest) (i' : Index) : Finset Index :=
  Finset.univ.filter (fun i : Index => i.val.testBit 0 = !i'.val.testBit 0 ∧
    Late.tagPad (i.val / 2) = (crossField ab i').extractLsb' 152 40)

/-- All rows are pairwise distinct, except with `N / 2^152`. Rows of one parity carry distinct
tags. A row can equal a row of the other parity only if its pair's tag and its random bits
equal digest bits of that row. -/
theorem rows_collide_le (ab : Index → Late.Digest × Late.Digest) :
    prEvent ((fun words : PairIndex → Late.PairCoins => ∃ i : Index, ∃ i' : Index, i ≠ i' ∧
      rowOf ab (unpackTape words) i = rowOf ab (unpackTape words) i') <$>
      ($ᵗ (PairIndex → Late.PairCoins))) ≤
      ((LENGTH : Nat) : ENNReal) / 2 ^ 152 := by
  have hle : prEvent ((fun words : PairIndex → Late.PairCoins => ∃ i : Index, ∃ i' : Index, i ≠ i' ∧
        rowOf ab (unpackTape words) i = rowOf ab (unpackTape words) i') <$>
        ($ᵗ (PairIndex → Late.PairCoins))) ≤
      prEvent ((fun words : PairIndex → Late.PairCoins => ∃ i' : Index, ∃ i ∈ partners ab i',
        saltRandom (unpackTape words i) = saltRandom (crossField ab i')) <$>
        ($ᵗ (PairIndex → Late.PairCoins))) := by
    apply prEvent_mono_of_support
    intro words _ ⟨i, i', hne, same⟩
    have tagI := row_tag ab words i
    have tagI' := row_tag ab words i'
    by_cases par : i.val.testBit 0 = i'.val.testBit 0
    · exfalso
      apply hne
      rw [same, par, tagI'] at tagI
      have pair := tag_injective (half_lt i) (half_lt i') tagI.symm
      have p2 := parity_eq par
      exact Fin.ext (by omega)
    · have opp : i.val.testBit 0 = !i'.val.testBit 0 := by
        cases h : i.val.testBit 0 <;> cases h' : i'.val.testBit 0 <;> simp_all
      have field := row_salt ab (unpackTape words) i
      rw [same, opp, row_cross] at field
      refine ⟨i', i, ?_, ?_⟩
      · simp only [partners, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨opp, ?_⟩
        rw [field, unpack_tag]
      · rw [← field]
  refine hle.trans ((prEvent_exists_le_sum _ _).trans ?_)
  have inner : ∀ i' : Index,
      prEvent ((fun words : PairIndex → Late.PairCoins => ∃ i ∈ partners ab i',
        saltRandom (unpackTape words i) = saltRandom (crossField ab i')) <$>
        ($ᵗ (PairIndex → Late.PairCoins))) ≤ (1 : ENNReal) / 2 ^ 152 := by
    intro i'
    refine (prEvent_exists_finset_le_sum _ _ _).trans
      ((Finset.sum_le_sum (fun i _ => salt_target_le i (saltRandom (crossField ab i')))).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    apply ENNReal.div_le_div_right
    exact_mod_cast parity_tag_unique _ _
  refine (Finset.sum_le_sum (fun i' _ => inner i')).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]

/-- The rows the programming step needs: none is a cached key and no two are equal. -/
def GoodRows (cache : CompressionCache) (ab : Index → Late.Digest × Late.Digest)
    (words : PairIndex → Late.PairCoins) : Prop :=
  (∀ i : Index, cache (rowOf ab (unpackTape words) i) = none) ∧
    Function.Injective (rowOf ab (unpackTape words))

theorem bad_rows_le (cache : CompressionCache) (keys : Finset Late.Block)
    (covered : ∀ k, cache k ≠ none → k ∈ keys) (ab : Index → Late.Digest × Late.Digest) :
    prEvent ((fun words : PairIndex → Late.PairCoins => ¬ GoodRows cache ab words) <$>
      ($ᵗ (PairIndex → Late.PairCoins))) ≤
      ((2 * keys.card + LENGTH : Nat) : ENNReal) / 2 ^ 152 := by
  have cached := rows_cached_le cache keys covered ab
  have collide := rows_collide_le ab
  refine (prEvent_mono_of_support _ _ _ ?_).trans
    ((prEvent_or_le ($ᵗ (PairIndex → Late.PairCoins)) _ _).trans
      ((add_le_add cached collide).trans ?_))
  · intro words _ bad
    by_cases populated : ∃ i : Index, cache (rowOf ab (unpackTape words) i) ≠ none
    · exact Or.inl populated
    · right
      by_contra distinct
      apply bad
      refine ⟨fun i => ?_, fun i i' same => ?_⟩
      · by_contra full
        exact populated ⟨i, full⟩
      · by_contra different
        exact distinct ⟨i, i', different, same⟩
  · rw [← ENNReal.add_div, ← Nat.cast_add]

/-- A fixed list of blocks contains some row with probability at most
`2 * length / 2^152`. The list must not depend on the salts. -/
theorem rows_in_list_le (ab : Index → Late.Digest × Late.Digest) (blocks : List Late.Block) :
    prEvent ((fun words : PairIndex → Late.PairCoins =>
      ∃ i : Index, rowOf ab (unpackTape words) i ∈ blocks) <$>
      ($ᵗ (PairIndex → Late.PairCoins))) ≤
      ((2 * blocks.length : Nat) : ENNReal) / 2 ^ 152 := by
  classical
  refine (prEvent_mono_of_support _ _ _ ?_).trans
    ((rows_in_finset_le ab blocks.toFinset).trans ?_)
  · intro words _ ⟨i, member⟩
    exact ⟨_, List.mem_toFinset.mpr member, i, rfl⟩
  · apply ENNReal.div_le_div_right
    exact Nat.cast_le.mpr (Nat.mul_le_mul_left 2 (List.toFinset_card_le blocks))

end CommitGolfCandidate.LateHiding
