import CommitGolfCandidate.LateHidingSalts

/-! Pair words with a shared midpoint, split into independent parts.

A 320-bit pair word is `s_R ++ s_M ++ s_L` with 128, 64 and 128 bits. The even
leaf's salt is `s_M ++ s_L` and the odd leaf's salt is `s_R ++ s_M`. A uniform
function from pairs to words is three independent uniform functions, and each
of `s_L` and `s_R` splits further by an arbitrary set of pairs, here the pairs
whose even or odd leaf is opened. Each leaf's 192-bit salt is uniform on its own.

The lemmas on uniform samples and the union bounds follow dadon's b4f31491
(`MoonHidingCore`, section 1, and `MoonHiding`, section 4), restated for
`Late.pairSalts` and `unpackTape`. -/
namespace CommitGolfCandidate.LateHiding

-- Observations retain the discrete measurable structure used by the contract.
local instance splitDiscreteSpace {α : Type} : MeasurableSpace α := ⊤
open CommitGolf OracleComp OracleSpec

/-! ### Pairs and parity -/

private theorem length_two : LENGTH = 2 * (LENGTH / 2) := by decide

def pairOf (i : Index) : PairIndex :=
  ⟨i.val / 2, by
    have inside := i.isLt
    have even := length_two
    omega⟩

def evenIdx (j : PairIndex) : Index :=
  ⟨2 * j.val, by
    have inside := j.isLt
    have even := length_two
    omega⟩

def oddIdx (j : PairIndex) : Index :=
  ⟨2 * j.val + 1, by
    have inside := j.isLt
    have even := length_two
    omega⟩

theorem index_eq_even (i : Index) (even : i.val % 2 = 0) : i = evenIdx (pairOf i) :=
  Fin.ext (by simp only [evenIdx, pairOf]; omega)

theorem index_eq_odd (i : Index) (odd : i.val % 2 ≠ 0) : i = oddIdx (pairOf i) :=
  Fin.ext (by simp only [oddIdx, pairOf]; omega)

theorem test_bit_even {n : Nat} (even : n % 2 = 0) : n.testBit 0 = false := by
  simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one, decide_eq_false_iff_not]
  omega

theorem test_bit_odd {n : Nat} (odd : n % 2 ≠ 0) : n.testBit 0 = true := by
  simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one, decide_eq_true_eq]
  omega

/-! ### The three parts of a pair word -/

/-- The even leaf's 160 random bits. -/
def pairSL (r : Late.PairCoins) : BitVec 160 := r.extractLsb' 0 160
/-- The 64 bits the commit loop overwrites with tags. -/
def pairSM (r : Late.PairCoins) : BitVec 64 := r.extractLsb' 352 32 ++ r.extractLsb' 160 32
/-- The odd leaf's 160 random bits. -/
def pairSR (r : Late.PairCoins) : BitVec 160 := r.extractLsb' 192 160

theorem pair_salts_even (r : Late.PairCoins) (p : Nat) :
    Late.pairSalts r false p = Late.tagOf p ++ pairSL r := rfl

theorem pair_salts_odd (r : Late.PairCoins) (p : Nat) :
    Late.pairSalts r true p = Late.tagOf p ++ pairSR r := rfl

def joinWord (sL : BitVec 160) (sM : BitVec 64) (sR : BitVec 160) : Late.PairCoins :=
  (sM.extractLsb' 32 32 ++ sR) ++ (sM.extractLsb' 0 32 ++ sL)

theorem pair_word_parts (r : Late.PairCoins) : r = joinWord (pairSL r) (pairSM r) (pairSR r) := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  unfold joinWord pairSR pairSM pairSL
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.zero_add]
  by_cases h1 : b < 192
  · by_cases h0 : b < 160
    · simp [h1, h0]
    · simp [h1, h0, show b - 160 < 32 by omega, show 160 + (b - 160) = b by omega]
  · by_cases h2 : b - 192 < 160
    · simp [h1, h2, show 192 + (b - 192) = b by omega]
    · simp [h1, h2, show b - 192 - 160 < 32 by omega, show 32 + (b - 192 - 160) < 64 by omega,
        show 352 + (b - 192 - 160) = b by omega]

theorem pairSL_join (sL : BitVec 160) (sM : BitVec 64) (sR : BitVec 160) :
    pairSL (joinWord sL sM sR) = sL := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  unfold joinWord pairSL
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.zero_add, hb, decide_true,
    Bool.true_and, show b < 192 by omega, ite_true, ite_true]

theorem pairSR_join (sL : BitVec 160) (sM : BitVec 64) (sR : BitVec 160) :
    pairSR (joinWord sL sM sR) = sR := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  unfold joinWord pairSR
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hb, decide_true,
    Bool.true_and, show ¬ (192 + b < 192) by omega, ite_false, show 192 + b - 192 = b by omega,
    ite_true]

theorem pairSM_join (sL : BitVec 160) (sM : BitVec 64) (sR : BitVec 160) :
    pairSM (joinWord sL sM sR) = sM := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  unfold joinWord pairSM
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : b < 32
  · simp [h, show 160 + b < 192 by omega, show ¬ (160 + b < 160) by omega,
      show 160 + b - 160 = b by omega, hb]
  · simp [h, show ¬ (352 + (b - 32) < 192) by omega, show 352 + (b - 32) - 192 - 160 < 32 by omega,
      show ¬ (352 + (b - 32) - 192 < 160) by omega, show b - 32 < 32 by omega,
      show 32 + (352 + (b - 32) - 192 - 160) = b by omega, hb]

/-- The salt of leaf `i`, by parity. -/
theorem unpack_even (words : PairIndex → Late.PairCoins) (i : Index) (even : i.val % 2 = 0) :
    unpackTape words i = Late.tagOf (i.val / 2) ++ pairSL (words (pairOf i)) := by
  change Late.pairSalts (words (pairOf i)) (i.val.testBit 0) (i.val / 2) = _
  rw [test_bit_even even, pair_salts_even]

theorem unpack_odd (words : PairIndex → Late.PairCoins) (i : Index) (odd : i.val % 2 ≠ 0) :
    unpackTape words i = Late.tagOf (i.val / 2) ++ pairSR (words (pairOf i)) := by
  change Late.pairSalts (words (pairOf i)) (i.val.testBit 0) (i.val / 2) = _
  rw [test_bit_odd odd, pair_salts_odd]

def combineWords
    (sL : PairIndex → BitVec 160) (sM : PairIndex → BitVec 64) (sR : PairIndex → BitVec 160) :
    PairIndex → Late.PairCoins :=
  fun j => joinWord (sL j) (sM j) (sR j)

theorem pairSL_combine (sL : PairIndex → BitVec 160) (sM : PairIndex → BitVec 64)
    (sR : PairIndex → BitVec 160) (j : PairIndex) :
    pairSL (combineWords sL sM sR j) = sL j := pairSL_join _ _ _

theorem pairSM_combine (sL : PairIndex → BitVec 160) (sM : PairIndex → BitVec 64)
    (sR : PairIndex → BitVec 160) (j : PairIndex) :
    pairSM (combineWords sL sM sR j) = sM j := pairSM_join _ _ _

theorem pairSR_combine (sL : PairIndex → BitVec 160) (sM : PairIndex → BitVec 64)
    (sR : PairIndex → BitVec 160) (j : PairIndex) :
    pairSR (combineWords sL sM sR j) = sR j := pairSR_join _ _ _

theorem combine_bijective :
    Function.Bijective
      (fun p : (PairIndex → BitVec 160) × (PairIndex → BitVec 64) × (PairIndex → BitVec 160) =>
        combineWords p.1 p.2.1 p.2.2) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun r => (fun j => pairSL (r j), fun j => pairSM (r j), fun j => pairSR (r j)), ?_, ?_⟩
  · rintro ⟨sL, sM, sR⟩
    refine Prod.ext (funext fun j => pairSL_combine sL sM sR j)
      (Prod.ext (funext fun j => pairSM_combine sL sM sR j)
        (funext fun j => pairSR_combine sL sM sR j))
  · intro r
    funext j
    exact (pair_word_parts (r j)).symm

/-! ### Uniform samples -/

theorem prod_uniform_bind {A B α : Type} [SampleableType A] [SampleableType B]
    (next : A × B → ProbComp α) :
    𝒟[do let a ← $ᵗ A
         let b ← $ᵗ B
         next (a, b)] =
    𝒟[($ᵗ (A × B)) >>= next] := by
  calc
    𝒟[do let a ← $ᵗ A
         let b ← $ᵗ B
         next (a, b)]
      = 𝒟[(do let a ← $ᵗ A; let b ← $ᵗ B; pure (a, b)) >>= next] := by
          simp only [bind_assoc, pure_bind]
    _ = 𝒟[($ᵗ (A × B)) >>= next] := by
          rw [← SampleableType.uniformSample_prod_eq_bind]

theorem triple_uniform_bind {A B C D α : Type}
    [SampleableType A] [SampleableType B] [SampleableType C] [SampleableType D]
    (f : A × B × C → D) (hf : Function.Bijective f) (next : D → ProbComp α) :
    𝒟[do let a ← $ᵗ A
         let b ← $ᵗ B
         let c ← $ᵗ C
         next (f (a, b, c))] =
    𝒟[($ᵗ D) >>= next] := by
  have hbij := ((SampleableType.map_uniformSample_evalDistEq_of_bijective hf).bind_left
    next).evalDist_eq
  calc
    𝒟[do let a ← $ᵗ A
         let b ← $ᵗ B
         let c ← $ᵗ C
         next (f (a, b, c))]
      = 𝒟[do let a ← $ᵗ A
             let bc ← $ᵗ (B × C)
             next (f (a, bc))] := by
          apply _root_.evalDist_bind_congr; intro a
          exact prod_uniform_bind (fun bc => next (f (a, bc)))
    _ = 𝒟[($ᵗ (A × B × C)) >>= fun p => next (f p)] :=
          prod_uniform_bind (fun p => next (f p))
    _ = 𝒟[(f <$> ($ᵗ (A × B × C))) >>= next] := by
          rw [bind_map_left]
    _ = 𝒟[($ᵗ D) >>= next] := hbij

/-- Uniform pair words are three independent uniform parts. -/
theorem combine_uniform_bind {α : Type} (next : (PairIndex → Late.PairCoins) → ProbComp α) :
    𝒟[do let sL ← $ᵗ (PairIndex → BitVec 160)
         let sM ← $ᵗ (PairIndex → BitVec 64)
         let sR ← $ᵗ (PairIndex → BitVec 160)
         next (combineWords sL sM sR)] =
    𝒟[($ᵗ (PairIndex → Late.PairCoins)) >>= next] :=
  triple_uniform_bind
    (fun p : (PairIndex → BitVec 160) × (PairIndex → BitVec 64) × (PairIndex → BitVec 160) =>
      combineWords p.1 p.2.1 p.2.2)
    combine_bijective next

/-- A uniform function is two independent uniform functions merged along any set. -/
theorem merge_function_bind {D R α : Type} [DecidableEq D]
    [SampleableType (D → R)] (S : Finset D) (next : (D → R) → ProbComp α) :
    𝒟[do let sOpen ← $ᵗ (D → R)
         let sHidden ← $ᵗ (D → R)
         next (fun i => if i ∈ S then sOpen i else sHidden i)] =
    𝒟[($ᵗ (D → R)) >>= next] := by
  let swap : (D → R) × (D → R) → (D → R) × (D → R) :=
    fun p => (fun i => if i ∈ S then p.1 i else p.2 i, fun i => if i ∈ S then p.2 i else p.1 i)
  have hinv : Function.Involutive swap := by
    rintro ⟨a, b⟩
    ext i <;> by_cases hi : i ∈ S <;> simp [swap, hi]
  have hswap := ((SampleableType.map_uniformSample_evalDistEq_of_bijective hinv.bijective).bind_left
    (fun p => next p.1)).evalDist_eq
  calc
    𝒟[do let sOpen ← $ᵗ (D → R)
         let sHidden ← $ᵗ (D → R)
         next (fun i => if i ∈ S then sOpen i else sHidden i)]
      = 𝒟[(do let sOpen ← $ᵗ (D → R)
              let sHidden ← $ᵗ (D → R)
              pure (sOpen, sHidden)) >>= fun p => next (swap p).1] := by
          simp only [bind_assoc, pure_bind, swap]
    _ = 𝒟[($ᵗ ((D → R) × (D → R))) >>= fun p => next (swap p).1] := by
          rw [← SampleableType.uniformSample_prod_eq_bind]
    _ = 𝒟[(swap <$> ($ᵗ ((D → R) × (D → R)))) >>= fun p => next p.1] := by
          rw [bind_map_left]
    _ = 𝒟[($ᵗ ((D → R) × (D → R))) >>= fun p => next p.1] := hswap
    _ = 𝒟[(do let sOpen ← $ᵗ (D → R)
              let sHidden ← $ᵗ (D → R)
              pure (sOpen, sHidden)) >>= fun p => next p.1] := by
          rw [SampleableType.uniformSample_prod_eq_bind]
    _ = 𝒟[do let sOpen ← $ᵗ (D → R)
             let _sHidden ← $ᵗ (D → R)
             next sOpen] := by
          simp only [bind_assoc, pure_bind]
    _ = 𝒟[($ᵗ (D → R)) >>= next] := by
          apply _root_.evalDist_bind_congr
          intro sOpen
          exact OracleComp.evalDist_bind_const _ _

/-- Resampling one coordinate of a uniform function preserves its distribution,
also for randomized continuations. -/
theorem uniform_coordinate_bind {D R α : Type} [DecidableEq D] [Finite D] [Finite R]
    [Nonempty R] [SampleableType R] [SampleableType (D → R)]
    (index : D) (next : (D → R) → ProbComp α) :
    𝒟[do let values ← $ᵗ (D → R)
         let value ← $ᵗ R
         next (Function.update values index value)] =
    𝒟[do let values ← $ᵗ (D → R); next values] := by
  have marginal : 𝒟[do let value ← $ᵗ R
                        let values ← $ᵗ (D → R)
                        pure (Function.update values index value)] = 𝒟[$ᵗ (D → R)] := by
    simpa only [bind_pure] using evalDist_uniformSample_bind_update_map
      SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample index
      (fun values : D → R => values)
  trans 𝒟[do let value ← $ᵗ R
              let values ← $ᵗ (D → R)
              next (Function.update values index value)]
  · exact distribution_bind_comm _ _ _
  · trans 𝒟[(do let value ← $ᵗ R
                let values ← $ᵗ (D → R)
                pure (Function.update values index value)) >>= next]
    · simp only [bind_assoc, pure_bind]
    · rw [evalDist_bind_of_discrete, marginal, ← evalDist_bind_of_discrete]

/-! ### Opened and hidden parts -/

def evenOpenSet (positions : Positions) : Finset PairIndex :=
  Finset.univ.filter (fun j => evenIdx j ∈ positions)

def oddOpenSet (positions : Positions) : Finset PairIndex :=
  Finset.univ.filter (fun j => oddIdx j ∈ positions)

/-- Pair words from the parts an opening reveals and the two private halves of
the unopened leaves. The midpoint `sM` counts as revealed for every pair. -/
def mergeWords (positions : Positions)
    (sLOpen : PairIndex → BitVec 160) (sM : PairIndex → BitVec 64) (sROpen : PairIndex → BitVec 160)
    (sLHid sRHid : PairIndex → BitVec 160) : PairIndex → Late.PairCoins :=
  combineWords
    (fun j => if j ∈ evenOpenSet positions then sLOpen j else sLHid j)
    sM
    (fun j => if j ∈ oddOpenSet positions then sROpen j else sRHid j)

theorem pairSM_merge (positions : Positions)
    (sLOpen : PairIndex → BitVec 160) (sM : PairIndex → BitVec 64) (sROpen : PairIndex → BitVec 160)
    (sLHid sRHid : PairIndex → BitVec 160) (j : PairIndex) :
    pairSM (mergeWords positions sLOpen sM sROpen sLHid sRHid j) = sM j :=
  pairSM_combine _ sM _ j

/-- An opened leaf's salt does not depend on the private halves. -/
theorem unpack_merge_opened (positions : Positions)
    (sLOpen : PairIndex → BitVec 160) (sM : PairIndex → BitVec 64) (sROpen : PairIndex → BitVec 160)
    (sLHid sRHid : PairIndex → BitVec 160) (i : Index) (hi : i ∈ positions) :
    unpackTape (mergeWords positions sLOpen sM sROpen sLHid sRHid) i =
      unpackTape (combineWords sLOpen sM sROpen) i := by
  by_cases he : i.val % 2 = 0
  · have hmem : pairOf i ∈ evenOpenSet positions := by
      simp only [evenOpenSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [← index_eq_even i he]
    rw [unpack_even _ i he, unpack_even _ i he]
    unfold mergeWords
    rw [pairSL_combine, pairSL_combine, ite_eq_left hmem]
  · have hmem : pairOf i ∈ oddOpenSet positions := by
      simp only [oddOpenSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [← index_eq_odd i he]
    rw [unpack_odd _ i he, unpack_odd _ i he]
    unfold mergeWords
    rw [pairSR_combine, pairSR_combine, ite_eq_left hmem]

theorem unpack_merge_hidden_even (positions : Positions)
    (sLOpen : PairIndex → BitVec 160) (sM : PairIndex → BitVec 64) (sROpen : PairIndex → BitVec 160)
    (sLHid sRHid : PairIndex → BitVec 160) (i : Index) (hi : i ∉ positions) (he : i.val % 2 = 0) :
    unpackTape (mergeWords positions sLOpen sM sROpen sLHid sRHid) i =
      Late.tagOf (i.val / 2) ++ sLHid (pairOf i) := by
  have hnmem : pairOf i ∉ evenOpenSet positions := by
    simp only [evenOpenSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rwa [← index_eq_even i he]
  rw [unpack_even _ i he]
  unfold mergeWords
  rw [pairSL_combine, ite_eq_right hnmem]

theorem unpack_merge_hidden_odd (positions : Positions)
    (sLOpen : PairIndex → BitVec 160) (sM : PairIndex → BitVec 64) (sROpen : PairIndex → BitVec 160)
    (sLHid sRHid : PairIndex → BitVec 160) (i : Index) (hi : i ∉ positions) (ho : i.val % 2 ≠ 0) :
    unpackTape (mergeWords positions sLOpen sM sROpen sLHid sRHid) i =
      Late.tagOf (i.val / 2) ++ sRHid (pairOf i) := by
  have hnmem : pairOf i ∉ oddOpenSet positions := by
    simp only [oddOpenSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rwa [← index_eq_odd i ho]
  rw [unpack_odd _ i ho]
  unfold mergeWords
  rw [pairSR_combine, ite_eq_right hnmem]

/-- Uniform pair words are five independent uniform functions: the revealed
parts and the private halves. -/
theorem merge_uniform_bind (positions : Positions) {α : Type}
    (next : (PairIndex → Late.PairCoins) → ProbComp α) :
    𝒟[do let sLOpen ← $ᵗ (PairIndex → BitVec 160)
         let sM ← $ᵗ (PairIndex → BitVec 64)
         let sROpen ← $ᵗ (PairIndex → BitVec 160)
         let sLHid ← $ᵗ (PairIndex → BitVec 160)
         let sRHid ← $ᵗ (PairIndex → BitVec 160)
         next (mergeWords positions sLOpen sM sROpen sLHid sRHid)] =
    𝒟[($ᵗ (PairIndex → Late.PairCoins)) >>= next] := by
  unfold mergeWords
  rw [← combine_uniform_bind next]
  rw [← merge_function_bind (evenOpenSet positions) (fun sL =>
    do let sM ← $ᵗ (PairIndex → BitVec 64)
       let sR ← $ᵗ (PairIndex → BitVec 160)
       next (combineWords sL sM sR))]
  apply _root_.evalDist_bind_congr; intro sLOpen
  rw [distribution_bind_comm ($ᵗ (PairIndex → BitVec 160)) ($ᵗ (PairIndex → BitVec 64))
    (fun sLHid sM => ($ᵗ (PairIndex → BitVec 160)) >>= fun sR =>
      next (combineWords (fun j => if j ∈ evenOpenSet positions then sLOpen j else sLHid j) sM sR))]
  apply _root_.evalDist_bind_congr; intro sM
  trans 𝒟[do let sLHid ← $ᵗ (PairIndex → BitVec 160)
             let sROpen ← $ᵗ (PairIndex → BitVec 160)
             let sRHid ← $ᵗ (PairIndex → BitVec 160)
             next (combineWords (fun j => if j ∈ evenOpenSet positions then sLOpen j else sLHid j)
               sM (fun j => if j ∈ oddOpenSet positions then sROpen j else sRHid j))]
  · exact distribution_bind_comm ($ᵗ (PairIndex → BitVec 160)) ($ᵗ (PairIndex → BitVec 160))
      (fun sROpen sLHid => ($ᵗ (PairIndex → BitVec 160)) >>= fun sRHid =>
        next (combineWords (fun j => if j ∈ evenOpenSet positions then sLOpen j else sLHid j)
          sM (fun j => if j ∈ oddOpenSet positions then sROpen j else sRHid j)))
  · apply _root_.evalDist_bind_congr; intro sLHid
    exact merge_function_bind (oddOpenSet positions)
      (fun sR => next (combineWords
        (fun j => if j ∈ evenOpenSet positions then sLOpen j else sLHid j) sM sR))

/-! ### Union bounds and uniform targets -/

theorem prEvent_exists_finset_le_sum {α ι : Type} [DecidableEq ι]
    (comp : ProbComp α) (S : Finset ι) (P : ι → α → Prop) :
    prEvent ((fun a => ∃ i ∈ S, P i a) <$> comp) ≤
      ∑ i ∈ S, prEvent ((fun a => P i a) <$> comp) := by
  induction S using Finset.induction_on with
  | empty =>
    have hz : prEvent ((fun a => ∃ i ∈ (∅ : Finset ι), P i a) <$> comp) = 0 :=
      prEvent_eq_zero_of_forall_mem_support _ _ (fun _ _ ⟨i, hi, _⟩ => Finset.notMem_empty i hi)
    rw [hz]; simp
  | @insert x S hx ih =>
    rw [Finset.sum_insert hx]
    have hsplit : prEvent ((fun a => ∃ i ∈ insert x S, P i a) <$> comp) ≤
        prEvent ((fun a => P x a) <$> comp) + prEvent ((fun a => ∃ i ∈ S, P i a) <$> comp) := by
      refine (prEvent_mono_of_support _ _ _ ?_).trans
        (prEvent_or_le comp (P x) (fun a => ∃ i ∈ S, P i a))
      intro a _ ⟨i, hi, hpa⟩
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · exact Or.inl hpa
      · exact Or.inr ⟨i, hiS, hpa⟩
    exact hsplit.trans (add_le_add le_rfl ih)

theorem prEvent_exists_le_sum {α ι : Type} [Fintype ι] [DecidableEq ι]
    (comp : ProbComp α) (P : ι → α → Prop) :
    prEvent ((fun a => ∃ i : ι, P i a) <$> comp) ≤
      ∑ i : ι, prEvent ((fun a => P i a) <$> comp) := by
  have hle : prEvent ((fun a => ∃ i : ι, P i a) <$> comp) ≤
      prEvent ((fun a => ∃ i ∈ (Finset.univ : Finset ι), P i a) <$> comp) :=
    prEvent_mono_of_support _ _ _ (fun _ _ ⟨i, h⟩ => ⟨i, Finset.mem_univ i, h⟩)
  exact hle.trans (prEvent_exists_finset_le_sum comp Finset.univ P)

theorem prEvent_uniform_eq_target {α : Type} [Fintype α] [DecidableEq α] [SampleableType α]
    (target : α) :
    prEvent ((fun x : α => x = target) <$> ($ᵗ α)) = (1 : ENNReal) / Fintype.card α := by
  rw [SampleableType.prEvent_uniformSample]
  have hfilt : (Finset.univ.filter (fun x : α => x = target)).card = 1 := by
    rw [Finset.filter_eq', ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_univ _)),
      Finset.card_singleton]
  rw [hfilt, Nat.cast_one]

theorem prEvent_uniform_coord_le {D R : Type} [DecidableEq D] [Finite D] [Finite R]
    [Nonempty R] [SampleableType R] [SampleableType (D → R)]
    (i0 : D) (p : R → Prop) {ε : ENNReal} (hp : prEvent (p <$> ($ᵗ R)) ≤ ε) :
    prEvent ((fun f : D → R => p (f i0)) <$> ($ᵗ (D → R))) ≤ ε := by
  rw [map_eq_bind_pure_comp, ← id_map (x := ($ᵗ (D → R)) >>= _)]
  change prEvent (id <$> (do let values ← $ᵗ (D → R); pure (p (values i0)))) ≤ ε
  have hswap := (EvalDistEq.of_evalDist_eq
    (uniform_coordinate_bind (D := D) (R := R) i0 (fun f => pure (p (f i0))))).prEvent_eq id
  rw [← hswap]
  apply prEvent_bind_le_of_forall_le_of_support
  intro f _
  have hev : (do let fresh ← $ᵗ R; pure (p (Function.update f i0 fresh i0))) = (p <$> ($ᵗ R)) := by
    simp only [Function.update_self, map_eq_bind_pure_comp]; rfl
  rw [hev, prEvent_map]
  exact hp

theorem prEvent_map_eq_id_bind {α : Type} (mx : ProbComp α) (P : α → Prop) :
    prEvent (P <$> mx) = prEvent (id <$> (mx >>= fun a => pure (P a))) := by
  have h : (mx >>= fun a => pure (P a)) = (P <$> mx) := by
    rw [map_eq_bind_pure_comp]; rfl
  rw [h, prEvent_map]; rfl

theorem prEvent_uniform_coord_cond_le {D R : Type} [DecidableEq D] [Finite D] [Finite R]
    [Nonempty R] [SampleableType R] [SampleableType (D → R)]
    (i0 : D) (P : (D → R) → Prop) {ε : ENNReal}
    (hP : ∀ f : D → R, prEvent ((fun r : R => P (Function.update f i0 r)) <$> ($ᵗ R)) ≤ ε) :
    prEvent (P <$> ($ᵗ (D → R))) ≤ ε := by
  rw [prEvent_map_eq_id_bind]
  have hswap := (EvalDistEq.of_evalDist_eq
    (uniform_coordinate_bind (D := D) (R := R) i0 (fun f => pure (P f)))).prEvent_eq id
  rw [← hswap]
  apply prEvent_bind_le_of_forall_le; intro f
  have hev : (do let r ← $ᵗ R; pure (P (Function.update f i0 r))) =
      ((fun r : R => P (Function.update f i0 r)) <$> ($ᵗ R)) := by
    rw [map_eq_bind_pure_comp]; rfl
  rw [hev, prEvent_map]
  exact hP f

theorem prEvent_prod_fst_le {A B : Type} [SampleableType A] [SampleableType B]
    (P : A → Prop) {ε : ENNReal} (hP : prEvent (P <$> ($ᵗ A)) ≤ ε) :
    prEvent ((fun p : A × B => P p.1) <$> ($ᵗ (A × B))) ≤ ε := by
  have hp : 𝒟[(fun p : A × B => P p.1) <$> ($ᵗ (A × B))] = 𝒟[P <$> ($ᵗ A)] := by
    rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
    change 𝒟[($ᵗ (A × B)) >>= fun p => pure (P p.1)] = 𝒟[($ᵗ A) >>= fun a => pure (P a)]
    rw [← prod_uniform_bind (fun p : A × B => pure (P p.1))]
    apply _root_.evalDist_bind_congr; intro a
    exact OracleComp.evalDist_bind_const ($ᵗ B) (pure (P a))
  have hpr := (EvalDistEq.of_evalDist_eq hp).prEvent_eq id
  rw [prEvent_map, prEvent_map] at hpr
  exact (le_of_eq hpr).trans hP

theorem prEvent_prod_snd_le {A B : Type} [SampleableType A] [SampleableType B]
    (P : B → Prop) {ε : ENNReal} (hP : prEvent (P <$> ($ᵗ B)) ≤ ε) :
    prEvent ((fun p : A × B => P p.2) <$> ($ᵗ (A × B))) ≤ ε := by
  have hp : 𝒟[(fun p : A × B => P p.2) <$> ($ᵗ (A × B))] = 𝒟[P <$> ($ᵗ B)] := by
    rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
    change 𝒟[($ᵗ (A × B)) >>= fun p => pure (P p.2)] = 𝒟[($ᵗ B) >>= fun b => pure (P b)]
    rw [← prod_uniform_bind (fun p : A × B => pure (P p.2))]
    exact OracleComp.evalDist_bind_const ($ᵗ A) (($ᵗ B) >>= fun b => pure (P b))
  have hpr := (EvalDistEq.of_evalDist_eq hp).prEvent_eq id
  rw [prEvent_map, prEvent_map] at hpr
  exact (le_of_eq hpr).trans hP

theorem prEvent_bind_fst_mid_snd {A B C : Type}
    [SampleableType A] [SampleableType B] [SampleableType C]
    (P : B → Prop) {ε : ENNReal} (hP : prEvent (P <$> ($ᵗ B)) ≤ ε) :
    prEvent (id <$> (do let _ ← $ᵗ A; let b ← $ᵗ B; let _ ← $ᵗ C; pure (P b))) ≤ ε := by
  apply prEvent_bind_le_of_forall_le; intro _
  have h : 𝒟[do let b ← $ᵗ B; let _ ← $ᵗ C; pure (P b)] = 𝒟[P <$> ($ᵗ B)] := by
    rw [map_eq_bind_pure_comp]
    apply _root_.evalDist_bind_congr; intro b
    exact OracleComp.evalDist_bind_const ($ᵗ C) (pure (P b))
  have hpr := (EvalDistEq.of_evalDist_eq h).prEvent_eq id
  rw [prEvent_map] at hpr
  exact (le_of_eq hpr).trans hP

set_option maxRecDepth 100000 in
private theorem card_ratio :
    ((2 ^ 224 : Nat) : ENNReal) / ((2 ^ 384 : Nat) : ENNReal) = 1 / 2 ^ 160 := by
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [show (2 : ENNReal) ^ 384 = 2 ^ 224 * 2 ^ 160 by rw [← pow_add],
    ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inl (pow_ne_zero 224 two_ne_zero))
      (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)),
    mul_comm ((2 : ENNReal) ^ 224)⁻¹, mul_assoc,
    ENNReal.inv_mul_cancel (pow_ne_zero 224 two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top),
    mul_one, one_div]

/-- A part of a uniform pair word that, with the rest, determines the word takes each value
with probability `2^-160`. -/
private theorem part_target (part : Late.PairCoins → BitVec 160)
    (rest : Late.PairCoins → BitVec 224)
    (determined : ∀ a b, part a = part b → rest a = rest b → a = b) (t : BitVec 160) :
    prEvent ((fun r : Late.PairCoins => part r = t) <$> ($ᵗ Late.PairCoins)) ≤
      (1 : ENNReal) / 2 ^ 160 := by
  classical
  rw [SampleableType.prEvent_uniformSample]
  have hinj : Set.InjOn rest
      ((Finset.univ.filter (fun r : Late.PairCoins => part r = t)) : Set Late.PairCoins) := by
    intro a ha b hb same
    rw [Finset.mem_coe, Finset.mem_filter] at ha hb
    exact determined a b (ha.2.trans hb.2.symm) same
  have hcard :
      (Finset.univ.filter (fun r : Late.PairCoins => part r = t)).card ≤ 2 ^ 224 := by
    calc
      (Finset.univ.filter (fun r : Late.PairCoins => part r = t)).card
        ≤ (Finset.univ : Finset (BitVec 224)).card :=
          Finset.card_le_card_of_injOn rest (fun _ _ => Finset.mem_univ _) hinj
      _ = 2 ^ 224 := by rw [Finset.card_univ, Fintype.card_bitVec]
  rw [Fintype.card_bitVec 384]
  exact (ENNReal.div_le_div_right (Nat.cast_le.mpr hcard) _).trans (le_of_eq card_ratio)

private theorem split_append {x x' : BitVec 64} {y y' : BitVec 160} (h : x ++ y = x' ++ y') :
    x = x' ∧ y = y' := by
  constructor
  · have := congrArg (fun v : BitVec 224 => v.extractLsb' 160 64) h
    simpa only [BitVec.extractLsb'_append_eq_of_le (by decide : 160 ≤ 160), Nat.sub_self,
      BitVec.extractLsb'_eq_self] using this
  · have := congrArg (fun v : BitVec 224 => v.extractLsb' 0 160) h
    simpa only [BitVec.extractLsb'_append_eq_right] using this

/-- The even leaf's random bits take each value with probability `2^-160`. -/
theorem pair_sl_target (t : BitVec 160) :
    prEvent ((fun r : Late.PairCoins => pairSL r = t) <$> ($ᵗ Late.PairCoins)) ≤
      (1 : ENNReal) / 2 ^ 160 :=
  part_target pairSL (fun r => pairSM r ++ pairSR r)
    (fun a b h1 h2 => by
      obtain ⟨hm, hr⟩ := split_append h2
      rw [pair_word_parts a, pair_word_parts b, h1, hm, hr]) t

/-- The odd leaf's random bits take each value with probability `2^-160`. -/
theorem pair_sr_target (t : BitVec 160) :
    prEvent ((fun r : Late.PairCoins => pairSR r = t) <$> ($ᵗ Late.PairCoins)) ≤
      (1 : ENNReal) / 2 ^ 160 :=
  part_target pairSR (fun r => pairSM r ++ pairSL r)
    (fun a b h1 h2 => by
      obtain ⟨hm, hl⟩ := split_append h2
      rw [pair_word_parts a, pair_word_parts b, h1, hm, hl]) t

/-- The random part of a leaf's salt: bits 0 to 160 below the tag. -/
def saltRandom (s : Late.Salt) : BitVec 160 := s.extractLsb' 0 160

theorem salt_random_tag (p : Nat) (x : BitVec 160) : saltRandom (Late.tagOf p ++ x) = x :=
  BitVec.extractLsb'_append_eq_right

/-- **Each leaf's salt is uniform on its 160 random bits.** -/
theorem salt_target_le (i : Index) (t : BitVec 160) :
    prEvent ((fun words : PairIndex → Late.PairCoins => saltRandom (unpackTape words i) = t) <$>
      ($ᵗ (PairIndex → Late.PairCoins))) ≤ (1 : ENNReal) / 2 ^ 160 := by
  by_cases he : i.val % 2 = 0
  · simp only [unpack_even _ i he, salt_random_tag]
    exact prEvent_uniform_coord_le (D := PairIndex) (R := Late.PairCoins) (pairOf i)
      (fun r => pairSL r = t) (pair_sl_target t)
  · simp only [unpack_odd _ i he, salt_random_tag]
    exact prEvent_uniform_coord_le (D := PairIndex) (R := Late.PairCoins) (pairOf i)
      (fun r => pairSR r = t) (pair_sr_target t)

end CommitGolfCandidate.LateHiding
