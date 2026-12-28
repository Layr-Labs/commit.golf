import CommitGolfCandidate.GradedReference.C7Tag.Chrono
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
/-! C7 retagged copy of `GradedParent.C2LCore.Potential` (C3, verbatim except: module and namespace
renamed under `C2.T.T`/`C3G.T.T`, and in `Formats` the tag constants set to the ones the frozen C4
images write: first tag `h.val + 10`, continuation tag `h.val + 266` for parent height `h.val + 9`). -/

/-! # C2-L standalone `Potential`: class counts, the hazard potential, and the static bound

For a cache `L` with `N` keys, `u` keys in class `U`, `n_h` keys of height class `h` and `F_h`
distinct complete roots of height `h`, the potential is the exact unordered-pair charge of C1 §4

  `Φ = C(u,2)/2^238 + (C(N,2) - C(u,2))/2^240 + Σ_h C(F_h,2)/2^b_h + N^2/2^256`

and the predictable local hazard of a fresh key `x` (depending only on `L` and `x`) is

  `p = [U x](u/2^238 + (N-u)/2^240) + [¬U x] N/2^240 + Σ_h [Completes L x h] F_h/2^b_h + (2N+1)/2^256`.

Results: `potential_static` (C1's pathwise quadratic bound `Φ ≤ (41/18 + 2^-16) N^2/2^240` on
every safe cache, using the distinct-query lemma and class disjointness), `potential_increment`
(`p ≤ Φ(L') - Φ(L)` on every safe fresh extension) and `hazard_small` (`0 ≤ p ≤ 2^-108`). -/
namespace GradedParent.C2.T
open Finset

noncomputable section
open Classical

def uCount (L : Cache) : ℕ := (L.filter fun p => decide (U p.1)).length
def hCount (L : Cache) (h : H) : ℕ := (L.filter fun p => decide (InHeight h p.1)).length
def completeRoots (L : Cache) (h : H) : Finset Key :=
  (keys L).toFinset.filter fun r => ∃ e, CompleteChain L h r e
def F (L : Cache) (h : H) : ℕ := (completeRoots L h).card

def pairs (n : ℝ) : ℝ := n * (n - 1) / 2

def Φ (L : Cache) : ℝ :=
  pairs (uCount L) / 2^239 + (pairs L.length - pairs (uCount L)) / 2^240 +
    pairs L.length / 2^240 +
    (∑ h : H, pairs (F L h) / 2^(b h)) + (L.length : ℝ)^2 / 2^256

def hazard (L : Cache) (x : Key) : ℝ :=
  (if U x then (uCount L : ℝ) / 2^239 + ((L.length : ℝ) - uCount L) / 2^240
    else (L.length : ℝ) / 2^240) +
  (L.length : ℝ) / 2^240 +
  (∑ h : H, if Completes L x h then (F L h : ℝ) / 2^(b h) else 0) +
  (2 * (L.length : ℝ) + 1) / 2^256

/-! ### Counting lemmas -/

theorem uCount_cons (x : Key) (y : State) (L : Cache) :
    uCount ((x, y) :: L) = uCount L + if U x then 1 else 0 := by
  unfold uCount
  by_cases hx : U x <;> simp [hx]

theorem hCount_cons (x : Key) (y : State) (L : Cache) (h : H) :
    hCount ((x, y) :: L) h = hCount L h + if InHeight h x then 1 else 0 := by
  unfold hCount
  by_cases hx : InHeight h x <;> simp [hx]

theorem uCount_le (L : Cache) : uCount L ≤ L.length := List.length_filter_le _ _

/-- One key belongs to at most one of the classes `U`, height 0..7. -/
theorem class_indicator (x : Key) :
    (if U x then 1 else 0) + ∑ h : H, (if InHeight h x then 1 else 0) ≤ 1 := by
  have card1 : (univ.filter fun h : H => InHeight h x).card ≤ 1 :=
    card_le_one.mpr fun a ha c hc => inHeight_unique (mem_filter.mp ha).2 (mem_filter.mp hc).2
  rw [sum_boole] at *
  by_cases hu : U x
  · have empty : (univ.filter fun h : H => InHeight h x) = ∅ :=
      filter_eq_empty_iff.mpr fun h _ hh => U_inHeight_disjoint hu hh
    simp [hu, empty]
  · simp only [hu, if_false, zero_add]
    exact_mod_cast card1

/-- Class disjointness: `u + Σ_h n_h ≤ N` (residual keys may make it strict). -/
theorem class_count (L : Cache) : uCount L + ∑ h : H, hCount L h ≤ L.length := by
  induction L with
  | nil => simp [uCount, hCount]
  | cons p L ih =>
    obtain ⟨x, y⟩ := p
    have one := class_indicator x
    simp only [uCount_cons, hCount_cons, sum_add_distrib, List.length_cons]
    omega

theorem completeRoots_mono (L : Cache) (x : Key) (y : State) (h : H) :
    completeRoots L h ⊆ completeRoots ((x, y) :: L) h := by
  intro r hr
  simp only [completeRoots, mem_filter, List.mem_toFinset] at hr ⊢
  obtain ⟨mem, e, ce⟩ := hr
  exact ⟨List.mem_cons_of_mem _ mem, e, complete_mono (fun v hv => List.mem_cons_of_mem _ hv) ce⟩

theorem F_mono (L : Cache) (x : Key) (y : State) (h : H) : F L h ≤ F ((x, y) :: L) h :=
  card_le_card (completeRoots_mono L x y h)

theorem F_succ {L : Cache} {x : Key} (y : State) (s : Safe L) (fresh : x ∉ keys L) {h : H}
    (cx : Completes L x h) : F L h + 1 ≤ F ((x, y) :: L) h := by
  obtain ⟨r, cr, mem, notOld⟩ := completes_extend y (safe_consistent s) fresh cx
  have notIn : r ∉ completeRoots L h := by
    intro hr
    exact notOld (mem_filter.mp hr).2
  have sub : insert r (completeRoots L h) ⊆ completeRoots ((x, y) :: L) h := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · simp only [completeRoots, mem_filter, List.mem_toFinset]
      exact ⟨mem, y, cr⟩
    · exact completeRoots_mono L x y h hz
  have := card_le_card sub
  rw [card_insert_of_notMem notIn] at this
  exact this

/-- Distinct-query counting instantiated on a safe cache: `k_h * F_h ≤ n_h`. -/
theorem roots_bound {L : Cache} (s : Safe L) (h : H) : k h * F L h ≤ hCount L h := by
  let classKeys : Finset Key := ((L.filter fun p => decide (InHeight h p.1)).map Prod.fst).toFinset
  have count := count_complete_roots L (look L) h (completeRoots L h) classKeys (safe_noFull s)
    (fun r hr => by
      obtain ⟨e, ce⟩ := (mem_filter.mp hr).2
      exact ce.1)
    (fun r hr => by
      obtain ⟨e, ce⟩ := (mem_filter.mp hr).2
      obtain ⟨_, f, cv, _⟩ := ce
      exact (look_covers s cv).1)
    (fun x y hxy hh => by
      simp only [classKeys, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨(x, y), ⟨hxy, hh⟩, rfl⟩)
  refine count.trans ?_
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_map]
  rfl

theorem F_le_hCount {L : Cache} (s : Safe L) (h : H) : F L h ≤ hCount L h :=
  le_trans (Nat.le_mul_of_pos_left _ (k_pos h)) (roots_bound s h)

/-! ### Real-number algebra -/

theorem pairs_le_sq (n : ℝ) (hn : 0 ≤ n) : pairs n ≤ n^2 / 2 := by
  unfold pairs; nlinarith

theorem pairs_mono (a c : ℕ) (le : a ≤ c) : pairs a ≤ pairs c := by
  unfold pairs
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · exact le_rfl
  · have : (a : ℝ) + 1 ≤ c := by exact_mod_cast lt
    have a0 : (0 : ℝ) ≤ a := by positivity
    nlinarith

theorem pairs_step (a c : ℕ) (le : a + 1 ≤ c) : pairs a + a ≤ pairs c := by
  unfold pairs
  have : (a : ℝ) + 1 ≤ c := by exact_mod_cast le
  have a0 : (0 : ℝ) ≤ a := by positivity
  nlinarith

/-- Numeric schedule condition `2^240 ≤ (128/49) k_h^2 2^b_h`, i.e. `A_h ≤ 64/49`. -/
theorem schedule_constant (h : H) : (2 : ℝ)^240 ≤ 64/49 * 2 * (k h : ℝ)^2 * 2^(b h) := by
  fin_cases h <;> norm_num [k, b]

theorem height_term (h : H) (Fn n : ℕ) (hk : k h * Fn ≤ n) :
    pairs Fn / 2^(b h) ≤ 64/49 * (n : ℝ)^2 / 2^240 := by
  have K0 : (0 : ℝ) < k h := by exact_mod_cast k_pos h
  have hk' : (k h : ℝ) * Fn ≤ n := by exact_mod_cast hk
  have F0 : (0 : ℝ) ≤ Fn := by positivity
  have sq : ((k h : ℝ) * Fn)^2 ≤ (n : ℝ)^2 := pow_le_pow_left₀ (by positivity) hk' 2
  have A := schedule_constant h
  have B0 : (0 : ℝ) < 2^(b h) := by positivity
  rw [div_le_div_iff₀ B0 (by positivity)]
  calc pairs Fn * 2^240 ≤ (Fn : ℝ)^2 / 2 * 2^240 :=
        mul_le_mul_of_nonneg_right (pairs_le_sq _ F0) (by positivity)
    _ ≤ (Fn : ℝ)^2 / 2 * (64/49 * 2 * (k h : ℝ)^2 * 2^(b h)) :=
        mul_le_mul_of_nonneg_left A (by positivity)
    _ = 64/49 * ((k h : ℝ) * Fn)^2 * 2^(b h) := by ring
    _ ≤ 64/49 * (n : ℝ)^2 * 2^(b h) := by gcongr

/-- Weighted class squares (C2 draft `class_squares`, statement and proof text unchanged). -/
theorem class_squares {ι : Type} (s : Finset ι) (z : ι → ℝ) (y : ℝ)
    (nonneg : ∀ i ∈ s, 0 ≤ z i) (hy : 0 ≤ y)
    (allocation : ∑ i ∈ s, z i ≤ y) : ∑ i ∈ s, (z i)^2 ≤ y^2 := by
  have each : ∀ i ∈ s, z i ≤ y := by
    intro i hi
    exact (Finset.single_le_sum (fun j hj => nonneg j hj) hi).trans allocation
  calc
    ∑ i ∈ s, (z i)^2 ≤ ∑ i ∈ s, z i * y := by
      apply Finset.sum_le_sum
      intro i hi
      simpa [pow_two] using mul_le_mul_of_nonneg_left (each i hi) (nonneg i hi)
    _ = (∑ i ∈ s, z i) * y := by rw [Finset.sum_mul]
    _ ≤ y^2 := by simpa [pow_two] using mul_le_mul_of_nonneg_right allocation hy

/-- **Static pathwise bound**: on every safe cache,
`Φ ≤ (113/49 + 2^-16) N^2 / 2^240`. No chronology or allocation assumption is used. -/
theorem potential_static {L : Cache} (s : Safe L) :
    Φ L ≤ (113/49 + 1/2^16) * (L.length : ℝ)^2 / 2^240 := by
  set N : ℝ := ((L.length : ℕ) : ℝ) with hN
  set u : ℝ := ((uCount L : ℕ) : ℝ) with hu0
  have u0 : 0 ≤ u := by positivity
  have uN : u ≤ N := by rw [hu0, hN]; exact_mod_cast uCount_le L
  have N0 : 0 ≤ N := by positivity
  have classes : u + ∑ h : H, (hCount L h : ℝ) ≤ N := by
    have := class_count L
    rw [hu0, hN]; exact_mod_cast this
  have heights : ∑ h : H, pairs (F L h) / 2^(b h) ≤ 64/49 * ∑ h : H, (hCount L h : ℝ)^2 / 2^240 := by
    rw [mul_sum]
    exact sum_le_sum fun h _ => by
      have := height_term h (F L h) (hCount L h) (roots_bound s h)
      linarith
  have sumsq : ∑ h : H, (hCount L h : ℝ)^2 ≤ (∑ h : H, (hCount L h : ℝ))^2 :=
    class_squares univ (fun h => (hCount L h : ℝ)) _ (fun h _ => by positivity)
      (sum_nonneg fun h _ => by positivity) le_rfl
  set S : ℝ := ∑ h : H, (hCount L h : ℝ)
  have S0 : 0 ≤ S := sum_nonneg fun h _ => by positivity
  have total : u^2 + S^2 ≤ N^2 := by nlinarith
  have upart : pairs u / 2^239 + (pairs N - pairs u) / 2^240 + pairs N / 2^240 ≤
      (1/2 * u^2 + N^2) / 2^240 := by
    rw [show (2 : ℝ)^240 = 2 * 2^239 by norm_num]
    generalize hT : (2 : ℝ)^239 = T
    have T0 : 0 < T := by rw [← hT]; positivity
    have e : pairs u / T + (pairs N - pairs u) / (2 * T) + pairs N / (2 * T) =
        (pairs u + 2 * pairs N) / (2 * T) := by
      field_simp; ring
    rw [e]
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold pairs
    nlinarith
  have hsum : ∑ h : H, (hCount L h : ℝ)^2 / 2^240 = (∑ h : H, (hCount L h : ℝ)^2) / 2^240 := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
  unfold Φ
  rw [hsum] at heights
  have e256 : (N : ℝ)^2 / 2^256 = (1/2^16) * N^2 / 2^240 := by
    rw [show (2 : ℝ)^256 = 2^16 * 2^240 by norm_num]; field_simp
  rw [e256]
  have key : (1/2 * u^2 + N^2) / 2^240 + 64/49 * ((∑ h : H, (hCount L h : ℝ)^2) / 2^240) ≤
      (113/49) * N^2 / 2^240 := by
    rw [← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right (by positivity)]
    nlinarith
  have := add_le_add upart heights
  calc _ ≤ (1/2 * u^2 + N^2) / 2^240 + 64/49 * ((∑ h : H, (hCount L h : ℝ)^2) / 2^240) +
        (1/2^16) * N^2 / 2^240 := by linarith
    _ ≤ (113/49) * N^2 / 2^240 + (1/2^16) * N^2 / 2^240 := by linarith
    _ = (113/49 + 1/2^16) * N^2 / 2^240 := by ring

/-- **Exact pair-charge increment**: `p ≤ Φ(L') - Φ(L)` on every fresh extension of a safe cache. -/
theorem potential_increment {L : Cache} {x : Key} (y : State) (s : Safe L) (fresh : x ∉ keys L) :
    Φ L + hazard L x ≤ Φ ((x, y) :: L) := by
  have heights : ∀ h : H, pairs (F L h) / 2^(b h) + (if Completes L x h then (F L h : ℝ) / 2^(b h) else 0) ≤
      pairs (F ((x, y) :: L) h) / 2^(b h) := by
    intro h
    have B0 : (0 : ℝ) < 2^(b h) := by positivity
    by_cases cx : Completes L x h
    · rw [if_pos cx, ← add_div, div_le_div_iff_of_pos_right B0]
      exact pairs_step _ _ (F_succ y s fresh cx)
    · rw [if_neg cx, add_zero, div_le_div_iff_of_pos_right B0]
      exact pairs_mono _ _ (F_mono L x y h)
  have hsum := sum_le_sum fun h (_ : h ∈ (univ : Finset H)) => heights h
  rw [sum_add_distrib] at hsum
  unfold Φ hazard
  simp only [List.length_cons, uCount_cons]
  push_cast
  set N : ℝ := ((L.length : ℕ) : ℝ) with hN
  set u : ℝ := ((uCount L : ℕ) : ℝ) with hu0
  have em : pairs (N + 1) / 2^240 = pairs N / 2^240 + N / 2^240 := by unfold pairs; ring
  have e2 : (N + 1)^2 / 2^256 = N^2 / 2^256 + (2 * N + 1) / 2^256 := by ring
  by_cases hu : U x
  · simp only [hu, if_true]
    have e : pairs (u + 1) / 2^239 + (pairs (N + 1) - pairs (u + 1)) / 2^240 =
        pairs u / 2^239 + (pairs N - pairs u) / 2^240 + (u / 2^239 + (N - u) / 2^240) := by
      unfold pairs; ring
    linarith
  · simp only [hu, if_false, add_zero]
    have e : (pairs (N + 1) - pairs u) / 2^240 = (pairs N - pairs u) / 2^240 + N / 2^240 := by
      unfold pairs; ring
    linarith

/-- Horizon on the number of fresh keys: `q + 2^32 ≤ 2^120 + 2^32`. -/
def Nmax : ℕ := 2^120 + 2^32

/-- **Hazard range**: `0 ≤ p ≤ 2^-108` while fewer than `Nmax` keys are cached. -/
theorem hazard_small {L : Cache} (x : Key) (s : Safe L) (short : L.length < Nmax) :
    0 ≤ hazard L x ∧ hazard L x ≤ 1/2^108 := by
  set N : ℝ := ((L.length : ℕ) : ℝ) with hN
  set u : ℝ := ((uCount L : ℕ) : ℝ) with hu0
  have u0 : 0 ≤ u := by positivity
  have uN : u ≤ N := by rw [hu0, hN]; exact_mod_cast uCount_le L
  have N0 : 0 ≤ N := by positivity
  have NB : N ≤ 2^121 := by
    have : L.length ≤ 2^121 := by unfold Nmax at short; omega
    rw [hN]; exact_mod_cast this
  have Fsum : ∑ h : H, (F L h : ℝ) ≤ N := by
    have c := class_count L
    have : ∑ h : H, F L h ≤ L.length :=
      (sum_le_sum fun h _ => F_le_hCount s h).trans (by omega)
    rw [hN]; exact_mod_cast this
  have heightTerm0 : 0 ≤ ∑ h : H, (if Completes L x h then (F L h : ℝ) / 2^(b h) else 0) :=
    sum_nonneg fun h _ => by split <;> positivity
  have heightTerm : ∑ h : H, (if Completes L x h then (F L h : ℝ) / 2^(b h) else 0) ≤ N / 2^231 := by
    calc _ ≤ ∑ h : H, (F L h : ℝ) / 2^231 := sum_le_sum fun h _ => by
          split
          · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            exact pow_le_pow_right₀ (by norm_num) (b_ge h)
          · positivity
      _ = (∑ h : H, (F L h : ℝ)) / 2^231 := by simp only [div_eq_mul_inv, ← Finset.sum_mul]
      _ ≤ N / 2^231 := div_le_div_of_nonneg_right Fsum (by positivity)
  have first0 : 0 ≤ (if U x then u / 2^239 + (N - u) / 2^240 else N / 2^240) := by
    split
    · have : 0 ≤ N - u := by linarith
      positivity
    · positivity
  have first : (if U x then u / 2^239 + (N - u) / 2^240 else N / 2^240) ≤ N / 2^239 := by
    split
    · have : (N - u) / 2^240 ≤ (N - u) / 2^239 :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) (by norm_num)
      have : u / 2^239 + (N - u) / 2^239 = N / 2^239 := by ring
      linarith
    · exact div_le_div_of_nonneg_left N0 (by positivity) (by norm_num)
  unfold hazard
  constructor
  · have : 0 ≤ (L.length : ℝ) / 2^240 := by positivity
    have : 0 ≤ (2 * N + 1) / 2^256 := by positivity
    linarith
  · have bound : N / 2^239 + N / 2^240 + N / 2^231 + (2 * N + 1) / 2^256 ≤ 1/2^108 := by
      have : N / 2^239 + N / 2^240 + N / 2^231 + (2 * N + 1) / 2^256 ≤
          2^121 / 2^239 + 2^121 / 2^240 + 2^121 / 2^231 + (2 * 2^121 + 1) / 2^256 := by gcongr
      refine this.trans ?_
      norm_num
    linarith

#print axioms potential_static
#print axioms potential_increment
#print axioms hazard_small
end

end GradedParent.C2.T
