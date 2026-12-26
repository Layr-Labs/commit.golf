import CommitGolfCandidate.YGateState
import CommitGolfCandidate.JointOracle241Sampling
import CommitGolfCandidate.YGateCredit

/-! Y-gate: first-moment supermartingale for the two escape events.

* triples: `T3 = Σ_v C(nv v, 3)`, `P2 = Σ_v C(nv v, 2)` with the exact Pascal steps
  `T3' = T3 + C(nv (fOf y), 2)` and `P2' = P2 + nv (fOf y)` after a fresh compression answer;
* u-pairs: `U' ≤ U + 2·m(z)` after a fresh forward answer `z`, where `m(z)` counts trace
  entries whose output agrees with `z` on bits [64,240).

The potential `Ψ = T3 + p·b·P2 + p²(c·C(b,2) + C(b,3)) + (U + 2α(c·b + C(b,2)))/(B+1)`
(`p = 2^-184`, `α = 2^1424/(2^1600-Q)`, `b` = remaining public budget, `c` = count) is a
supermartingale for every public query, covers `Esc B`, and starts at `escapeY B Q`. -/

namespace CommitGolfCandidate.YGate
open CommitGolf OracleComp OracleSpec CommitGolfCandidate.JointOracle241
open CommitGolfCandidate.Permutation CommitGolfCandidate.Reconstruction.Binding
set_option exponentiation.threshold 2100
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

noncomputable section

/-! ### Triples -/

theorem mem_store_keys (s : State) (k x : BitVec 512) (y : BitVec 256) :
    x ∈ (s.store k y).keys ↔ x = k ∨ x ∈ s.keys := by
  unfold State.store
  exact Finset.mem_insert

theorem nv_store {s : State} {k : BitVec 512} (y : BitVec 256) (fresh : s.cache k = none)
    (v : BitVec 184) : nv (s.store k y) v = nv s v + if fOf y = v then 1 else 0 := by
  unfold nv
  have old : k ∉ (s.keys.filter fun x => (s.cache x).map fOf = some v) := by
    intro h
    have := (Finset.mem_filter.1 h).2
    rw [fresh] at this
    cases this
  by_cases hv : fOf y = v
  · rw [if_pos hv]
    refine Eq.trans (congrArg Finset.card (Finset.ext fun x => ?_)) (Finset.card_insert_of_notMem old)
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases e : x = k
      · subst e
        exact Finset.mem_insert.2 (Or.inl rfl)
      · rcases (mem_store_keys s k x y).1 h1 with h1 | h1
        · exact (e h1).elim
        · rw [store_cache_ne s y e] at h2
          exact Finset.mem_insert.2 (Or.inr (Finset.mem_filter.2 ⟨h1, h2⟩))
    · intro h
      rcases Finset.mem_insert.1 h with e | h
      · subst e
        refine ⟨(mem_store_keys s x x y).2 (Or.inl rfl), ?_⟩
        rw [store_cache_self s x y]
        exact (congrArg some hv : some (fOf y) = some v)
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
        have e : x ≠ k := by
          intro e
          subst e
          rw [fresh] at h2
          cases h2
        refine ⟨(mem_store_keys s k x y).2 (Or.inr h1), ?_⟩
        rw [store_cache_ne s y e]
        exact h2
  · rw [if_neg hv, add_zero]
    refine congrArg Finset.card (Finset.ext fun x => ?_)
    simp only [Finset.mem_filter]
    by_cases e : x = k
    · subst e
      rw [store_cache_self s x y, fresh]
      constructor
      · rintro ⟨_, h2⟩
        exact (hv (Option.some.inj (h2 : some (fOf y) = some v))).elim
      · rintro ⟨_, h2⟩
        cases h2
    · rw [store_cache_ne s y e]
      constructor
      · rintro ⟨h1, h2⟩
        rcases (mem_store_keys s k x y).1 h1 with h1 | h1
        · exact (e h1).elim
        · exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨(mem_store_keys s k x y).2 (Or.inr h1), h2⟩

def T3 (s : State) : Nat := ∑ v : BitVec 184, (nv s v).choose 3

def P2 (s : State) : Nat := ∑ v : BitVec 184, (nv s v).choose 2

theorem T3_store {s : State} {k : BitVec 512} (y : BitVec 256) (fresh : s.cache k = none) :
    T3 (s.store k y) = T3 s + (nv s (fOf y)).choose 2 := by
  unfold T3
  have step : ∀ v : BitVec 184, (nv (s.store k y) v).choose 3 =
      (nv s v).choose 3 + if fOf y = v then (nv s v).choose 2 else 0 := by
    intro v
    rw [nv_store y fresh v]
    split_ifs
    · rw [Nat.choose_succ_succ']; ring
    · simp
  rw [Finset.sum_congr rfl fun v _ => step v, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp

theorem P2_store {s : State} {k : BitVec 512} (y : BitVec 256) (fresh : s.cache k = none) :
    P2 (s.store k y) = P2 s + nv s (fOf y) := by
  unfold P2
  have step : ∀ v : BitVec 184, (nv (s.store k y) v).choose 2 =
      (nv s v).choose 2 + if fOf y = v then nv s v else 0 := by
    intro v
    rw [nv_store y fresh v]
    split_ifs
    · rw [Nat.choose_succ_succ', Nat.choose_one_right]; ring
    · simp
  rw [Finset.sum_congr rfl fun v _ => step v, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp

/-- Averaging over a uniform compression answer: each f-field has at most `2^72` preimages. -/
theorem sum_fiber (g : BitVec 184 → Nat) :
    ∑ y : BitVec 256, g (fOf y) ≤ 2^72 * ∑ v : BitVec 184, g v := by
  classical
  rw [Finset.sum_comp, Finset.mul_sum]
  calc ∑ v ∈ Finset.univ.image fOf, (Finset.univ.filter fun y : BitVec 256 => fOf y = v).card • g v
      ≤ ∑ v ∈ Finset.univ.image fOf, 2^72 * g v := by
        apply Finset.sum_le_sum
        intro v _
        rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ (le_trans (le_of_eq (by congr 1)) (fOf_fiber v))
    _ ≤ ∑ v : BitVec 184, 2^72 * g v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem sum_nv (s : State) : ∑ v : BitVec 184, nv s v ≤ s.keys.card := by
  classical
  let f : BitVec 512 → Option (BitVec 184) := fun x => (s.cache x).map fOf
  have total : s.keys.card = ∑ o : Option (BitVec 184), (s.keys.filter fun x => f x = o).card :=
    Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ _)
  rw [Fintype.sum_option] at total
  unfold nv
  calc ∑ v : BitVec 184, (s.keys.filter fun x => (s.cache x).map fOf = some v).card
      ≤ (s.keys.filter fun x => f x = none).card +
          ∑ v : BitVec 184, (s.keys.filter fun x => f x = some v).card := Nat.le_add_left _ _
    _ = s.keys.card := total.symm

theorem nv_forward (s : State) (x y : PermState) (h : y ∈ s.trace.fwdAns x) :
    nv (s.forward x y h) = nv s := rfl

theorem nv_inverse (s : State) (x y : PermState) (h : x ∈ s.trace.invAns y) :
    nv (s.inverse x y h) = nv s := rfl

theorem nv_bump (s : State) : nv s.bump = nv s := rfl

theorem T3_forward (s : State) (x y : PermState) (h : y ∈ s.trace.fwdAns x) :
    T3 (s.forward x y h) = T3 s := by unfold T3; rw [nv_forward]
theorem P2_forward (s : State) (x y : PermState) (h : y ∈ s.trace.fwdAns x) :
    P2 (s.forward x y h) = P2 s := by unfold P2; rw [nv_forward]
theorem T3_inverse (s : State) (x y : PermState) (h : x ∈ s.trace.invAns y) :
    T3 (s.inverse x y h) = T3 s := by unfold T3; rw [nv_inverse]
theorem P2_inverse (s : State) (x y : PermState) (h : x ∈ s.trace.invAns y) :
    P2 (s.inverse x y h) = P2 s := by unfold P2; rw [nv_inverse]
theorem T3_bump (s : State) : T3 s.bump = T3 s := by unfold T3; rw [nv_bump]
theorem P2_bump (s : State) : P2 s.bump = P2 s := by unfold P2; rw [nv_bump]

/-! ### U-pairs -/

theorem U_le_of {s t : State} (sub : ∀ e ∈ t.trace, e.dir = Dir.fwd → e ∈ s.trace) : U t ≤ U s := by
  unfold U UPairs
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hm, hc⟩ := Finset.mem_filter.1 hp
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hm
  refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, ?_⟩, hc⟩
  · exact List.mem_toFinset.2 (sub _ (List.mem_toFinset.1 h1) hc.1)
  · exact List.mem_toFinset.2 (sub _ (List.mem_toFinset.1 h2) hc.2.1)

theorem U_bump (s : State) : U s.bump = U s := rfl

theorem U_store (s : State) (k : BitVec 512) (y : BitVec 256) : U (s.store k y) = U s := rfl

theorem U_inverse (s : State) (x y : PermState) (h : x ∈ s.trace.invAns y) :
    U (s.inverse x y h) ≤ U s := by
  apply U_le_of
  intro e he fwd
  change e ∈ s.trace.stepI x y at he
  unfold Trace.stepI at he
  split_ifs at he with used
  · exact he
  · rcases List.mem_cons.1 he with rfl | he
    · cases fwd
    · exact he

/-- Trace entries whose output agrees with `z` on bits [64,240). -/
def m (s : State) (z : PermState) : Nat :=
  (s.trace.toFinset.filter fun e : Entry PermState => mid176 e.out = mid176 z).card

theorem U_forward (s : State) (x z : PermState) (h : z ∈ s.trace.fwdAns x) :
    U (s.forward x z h) ≤ U s + 2 * m s z := by
  classical
  have tr : (s.forward x z h).trace = s.trace.stepF x z := rfl
  by_cases used : x ∈ s.trace.usedIn
  · have same : (s.forward x z h).trace = s.trace := by rw [tr]; simp [Trace.stepF, used]
    have := U_le_of (s := s) (t := s.forward x z h) (fun e he _ => by rw [same] at he; exact he)
    omega
  · let e0 : Entry PermState := ⟨Dir.fwd, x, z⟩
    have cons : (s.forward x z h).trace = e0 :: s.trace := by rw [tr]; simp [Trace.stepF, used, e0]
    let Mz := s.trace.toFinset.filter fun e : Entry PermState => mid176 e.out = mid176 z
    have sub : UPairs (s.forward x z h) ⊆
        UPairs s ∪ Mz.image (fun e => (e0, e)) ∪ Mz.image (fun e => (e, e0)) := by
      intro p hp
      obtain ⟨hm, d1, d2, ne, eq⟩ := Finset.mem_filter.1 hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hm
      rw [cons, List.mem_toFinset, List.mem_cons] at h1 h2
      rcases h1 with e1 | h1
      · rcases h2 with e2 | h2
        · exact (ne (e1.trans e2.symm)).elim
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨p.2, ?_, ?_⟩))
          · refine Finset.mem_filter.2 ⟨List.mem_toFinset.2 h2, ?_⟩
            rw [← eq, e1]
          · rw [← e1]
      · rcases h2 with e2 | h2
        · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨p.1, ?_, ?_⟩)
          · refine Finset.mem_filter.2 ⟨List.mem_toFinset.2 h1, ?_⟩
            rw [eq, e2]
          · rw [← e2]
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2
            ⟨Finset.mem_product.2 ⟨List.mem_toFinset.2 h1, List.mem_toFinset.2 h2⟩, d1, d2, ne, eq⟩))
    have c1 := Finset.card_le_card sub
    have c2 := Finset.card_union_le (UPairs s ∪ Mz.image (fun e => (e0, e))) (Mz.image (fun e => (e, e0)))
    have c3 := Finset.card_union_le (UPairs s) (Mz.image (fun e => (e0, e)))
    have c4 : (Mz.image (fun e => (e0, e))).card ≤ Mz.card := Finset.card_image_le
    have c5 : (Mz.image (fun e => (e, e0))).card ≤ Mz.card := Finset.card_image_le
    change (UPairs (s.forward x z h)).card ≤ (UPairs s).card + 2 * Mz.card
    omega

theorem count_mid (A : Finset (BitVec 1600)) (w : BitVec 176) :
    (∑ z ∈ A, if w = mid176 z then 1 else 0) ≤ 2^1424 := by
  rw [← Finset.card_filter]
  exact le_trans (Finset.card_le_card (fun z hz =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hz).2.symm⟩)) (mid176_fiber w)

theorem sum_m (s : State) (A : Finset PermState) :
    ∑ z ∈ A, m s z ≤ s.trace.length * 2^1424 := by
  unfold m
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  calc ∑ e ∈ s.trace.toFinset, ∑ z ∈ A, (if mid176 e.out = mid176 z then 1 else 0)
      ≤ ∑ _e ∈ s.trace.toFinset, 2^1424 := by
        apply Finset.sum_le_sum
        intro e _
        exact count_mid A (mid176 e.out)
    _ = s.trace.toFinset.card * 2^1424 := by simp
    _ ≤ s.trace.length * 2^1424 := Nat.mul_le_mul_right _ (List.toFinset_card_le _)

/-! ### The potential -/

def pY : ℝ := 1/2^184

def alphaY (Q : Nat) : ℝ := 2^1424 / (2^1600 - (Q:ℝ))

theorem alphaY_nonneg {Q : Nat} (hQ : Q < 2^1600) : 0 ≤ alphaY Q := by
  unfold alphaY
  have : (Q:ℝ) < 2^1600 := by exact_mod_cast hQ
  exact div_nonneg (by positivity) (by linarith)

/-- `Ψ(s,b)`: triples plus u-pairs, with `b` public queries still to come. -/
def Psi (B Q : Nat) (s : State) (b : Nat) : ℝ :=
  (T3 s : ℝ) + pY * b * (P2 s : ℝ) + pY^2 * ((s.count:ℝ) * (b.choose 2 : ℝ) + (b.choose 3 : ℝ))
    + ((U s : ℝ) + 2 * alphaY Q * ((s.count:ℝ) * b + (b.choose 2 : ℝ))) / ((B:ℝ) + 1)

theorem psi_nonneg (B Q : Nat) (s : State) (b : Nat) (hα : 0 ≤ alphaY Q) : 0 ≤ Psi B Q s b := by
  unfold Psi pY
  have a1 : 0 ≤ 2 * alphaY Q * ((s.count:ℝ) * b + (b.choose 2 : ℝ)) :=
    mul_nonneg (mul_nonneg (by norm_num) hα) (by positivity)
  have a2 : 0 ≤ ((U s : ℝ) + 2 * alphaY Q * ((s.count:ℝ) * b + (b.choose 2 : ℝ))) / ((B:ℝ) + 1) :=
    div_nonneg (add_nonneg (Nat.cast_nonneg _) a1) (by positivity)
  have a3 : 0 ≤ (T3 s : ℝ) + 1/2^184 * b * (P2 s : ℝ) +
      (1/2^184)^2 * ((s.count:ℝ) * (b.choose 2 : ℝ) + (b.choose 3 : ℝ)) := by positivity
  linarith

theorem psi_cover (B Q : Nat) (s : State) (b : Nat) (hα : 0 ≤ alphaY Q) (h : Esc B s) :
    1 ≤ Psi B Q s b := by
  have a1 : 0 ≤ 2 * alphaY Q * ((s.count:ℝ) * b + (b.choose 2 : ℝ)) :=
    mul_nonneg (mul_nonneg (by norm_num) hα) (by positivity)
  have a2 : 0 ≤ ((U s : ℝ) + 2 * alphaY Q * ((s.count:ℝ) * b + (b.choose 2 : ℝ))) / ((B:ℝ) + 1) :=
    div_nonneg (add_nonneg (Nat.cast_nonneg _) a1) (by positivity)
  have a3 : 0 ≤ pY * b * (P2 s : ℝ) + pY^2 * ((s.count:ℝ) * (b.choose 2 : ℝ) + (b.choose 3 : ℝ)) := by
    unfold pY; positivity
  unfold Psi
  rcases h with ⟨v, hv⟩ | h
  · have c1 : 1 ≤ (nv s v).choose 3 := Nat.choose_pos hv
    have c2 : (nv s v).choose 3 ≤ T3 s :=
      Finset.single_le_sum (f := fun v => (nv s v).choose 3) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    have T1 : (1:ℝ) ≤ T3 s := by exact_mod_cast le_trans c1 c2
    linarith
  · have hU : (B:ℝ) + 1 ≤ U s := by
      have : B + 1 ≤ U s := h
      exact_mod_cast this
    have big : 1 ≤ ((U s : ℝ) + 2 * alphaY Q * ((s.count:ℝ) * b + (b.choose 2 : ℝ))) / ((B:ℝ) + 1) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have : 0 ≤ (T3 s : ℝ) := Nat.cast_nonneg _
    linarith

theorem ch2 (b : Nat) : (((b+1).choose 2 : Nat) : ℝ) = b + (b.choose 2 : ℝ) := by
  rw [Nat.choose_succ_succ', Nat.choose_one_right]; push_cast; ring

theorem ch3 (b : Nat) : (((b+1).choose 3 : Nat) : ℝ) = (b.choose 2 : ℝ) + (b.choose 3 : ℝ) := by
  rw [Nat.choose_succ_succ']; push_cast; ring

/-- One permutation query (or cached compression query) in expectation. -/
theorem psi_alg (B Q : Nat) (s : State) (b : Nat) :
    (T3 s : ℝ) + pY * b * (P2 s : ℝ) + pY^2 * (((s.count:ℝ)+1) * (b.choose 2 : ℝ) + (b.choose 3 : ℝ))
      + ((U s : ℝ) + 2 * (s.count:ℝ) * alphaY Q
          + 2 * alphaY Q * (((s.count:ℝ)+1) * b + (b.choose 2 : ℝ))) / ((B:ℝ) + 1)
      ≤ Psi B Q s (b+1) := by
  have key : Psi B Q s (b+1) - ((T3 s : ℝ) + pY * b * (P2 s : ℝ)
      + pY^2 * (((s.count:ℝ)+1) * (b.choose 2 : ℝ) + (b.choose 3 : ℝ))
      + ((U s : ℝ) + 2 * (s.count:ℝ) * alphaY Q
          + 2 * alphaY Q * (((s.count:ℝ)+1) * b + (b.choose 2 : ℝ))) / ((B:ℝ) + 1))
      = pY * (P2 s : ℝ) + pY^2 * (s.count:ℝ) * b := by
    unfold Psi
    rw [ch2, ch3]
    push_cast
    ring
  have : 0 ≤ pY * (P2 s : ℝ) + pY^2 * (s.count:ℝ) * b := by unfold pY; positivity
  linarith

theorem psi_avg_step {X : Type} (B Q : Nat) (s : State) (b : Nat) (A : Finset X) (t : X → State)
    (hT : ∀ z ∈ A, T3 (t z) = T3 s) (hP : ∀ z ∈ A, P2 (t z) = P2 s)
    (hc : ∀ z ∈ A, (t z).count = s.count + 1)
    (hU : ∑ z ∈ A, (U (t z) : ℝ) ≤ A.card * ((U s : ℝ) + 2 * (s.count:ℝ) * alphaY Q)) :
    ∑ z ∈ A, Psi B Q (t z) b ≤ A.card * Psi B Q s (b+1) := by
  set K1 : ℝ := (T3 s : ℝ) + pY * b * (P2 s : ℝ)
      + pY^2 * (((s.count:ℝ)+1) * (b.choose 2 : ℝ) + (b.choose 3 : ℝ))
      + 2 * alphaY Q * (((s.count:ℝ)+1) * b + (b.choose 2 : ℝ)) / ((B:ℝ) + 1) with hK1
  have each : ∀ z ∈ A, Psi B Q (t z) b = K1 + (U (t z) : ℝ) / ((B:ℝ) + 1) := by
    intro z hz
    unfold Psi
    rw [hT z hz, hP z hz, hc z hz, hK1]
    push_cast
    ring
  rw [Finset.sum_congr rfl each, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.sum_div]
  have alg := psi_alg B Q s b
  have same : K1 + ((U s : ℝ) + 2 * (s.count:ℝ) * alphaY Q) / ((B:ℝ) + 1) =
      (T3 s : ℝ) + pY * b * (P2 s : ℝ) + pY^2 * (((s.count:ℝ)+1) * (b.choose 2 : ℝ) + (b.choose 3 : ℝ))
      + ((U s : ℝ) + 2 * (s.count:ℝ) * alphaY Q
          + 2 * alphaY Q * (((s.count:ℝ)+1) * b + (b.choose 2 : ℝ))) / ((B:ℝ) + 1) := by
    rw [hK1]; ring
  calc (A.card : ℝ) * K1 + (∑ z ∈ A, (U (t z) : ℝ)) / ((B:ℝ) + 1)
      ≤ (A.card : ℝ) * K1 + (A.card * ((U s : ℝ) + 2 * (s.count:ℝ) * alphaY Q)) / ((B:ℝ) + 1) := by
        gcongr
    _ = (A.card : ℝ) * (K1 + ((U s : ℝ) + 2 * (s.count:ℝ) * alphaY Q) / ((B:ℝ) + 1)) := by ring
    _ ≤ (A.card : ℝ) * Psi B Q s (b+1) := by
        gcongr
        rw [same]
        exact alg

theorem psi_perm_step (B Q : Nat) (s t : State) (b : Nat) (hα : 0 ≤ alphaY Q)
    (hT : T3 t = T3 s) (hP : P2 t = P2 s) (hc : t.count = s.count + 1) (hU : U t ≤ U s) :
    Psi B Q t b ≤ Psi B Q s (b+1) := by
  have := psi_avg_step B Q s b ({()} : Finset Unit) (fun _ => t) (fun _ _ => hT) (fun _ _ => hP)
    (fun _ _ => hc) (by
      simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul]
      have : (U t : ℝ) ≤ U s := by exact_mod_cast hU
      have : 0 ≤ 2 * (s.count:ℝ) * alphaY Q := mul_nonneg (by positivity) hα
      linarith)
  simpa using this

/-- A fresh compression query in expectation (sum over the `2^256` answers). -/
theorem psi_store_sum (B Q : Nat) (s : State) (k : BitVec 512) (fresh : s.cache k = none) (b : Nat)
    (hα : 0 ≤ alphaY Q) :
    ∑ y : BitVec 256, Psi B Q (s.store k y) b ≤ 2^256 * Psi B Q s (b+1) := by
  set K0 : ℝ := pY^2 * (((s.count:ℝ)+1) * (b.choose 2 : ℝ) + (b.choose 3 : ℝ))
      + ((U s : ℝ) + 2 * alphaY Q * (((s.count:ℝ)+1) * b + (b.choose 2 : ℝ))) / ((B:ℝ) + 1) with hK0
  have each : ∀ y : BitVec 256, Psi B Q (s.store k y) b =
      K0 + (T3 (s.store k y) : ℝ) + pY * b * (P2 (s.store k y) : ℝ) := by
    intro y
    unfold Psi
    rw [U_store, store_count, hK0]
    push_cast
    ring
  have card : ((Finset.univ : Finset (BitVec 256)).card : ℝ) = 2^256 := by
    rw [Finset.card_univ, card_bitvec]; norm_num
  rw [Finset.sum_congr rfl fun y _ => each y, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, card, ← Finset.mul_sum]
  -- Nat-level sums
  have sT : ∑ y : BitVec 256, T3 (s.store k y) ≤ 2^256 * T3 s + 2^72 * P2 s := by
    have := sum_fiber (fun v => (nv s v).choose 2)
    simp only [T3_store _ fresh, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      card_bitvec, smul_eq_mul]
    unfold P2
    omega
  have sP : ∑ y : BitVec 256, P2 (s.store k y) ≤ 2^256 * P2 s + 2^72 * s.count := by
    have h1 := sum_fiber (fun v => nv s v)
    have h2 := sum_nv s
    have h3 := s.size
    simp only [P2_store _ fresh, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      card_bitvec, smul_eq_mul]
    have : 2^72 * ∑ v : BitVec 184, nv s v ≤ 2^72 * s.count :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have rT : ∑ y : BitVec 256, (T3 (s.store k y) : ℝ) ≤ 2^256 * (T3 s : ℝ) + 2^72 * (P2 s : ℝ) := by
    exact_mod_cast sT
  have rP : ∑ y : BitVec 256, (P2 (s.store k y) : ℝ) ≤ 2^256 * (P2 s : ℝ) + 2^72 * (s.count : ℝ) := by
    exact_mod_cast sP
  have pb : 0 ≤ pY * b := by unfold pY; positivity
  have rP' := mul_le_mul_of_nonneg_left rP pb
  have key : 2^256 * Psi B Q s (b+1) - (2^256 * K0 + (2^256 * (T3 s : ℝ) + 2^72 * (P2 s : ℝ))
      + pY * b * (2^256 * (P2 s : ℝ) + 2^72 * (s.count : ℝ)))
      = 2^257 * alphaY Q * (s.count : ℝ) / ((B:ℝ) + 1) := by
    unfold Psi
    rw [ch2, ch3, hK0]
    simp only [pY]
    push_cast
    ring
  have : 0 ≤ 2^257 * alphaY Q * (s.count : ℝ) / ((B:ℝ) + 1) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hα) (by positivity)) (by positivity)
  linarith

/-- A fresh forward query in expectation. -/
theorem psi_forward_sum (B Q : Nat) (s : State) (x : PermState) (b : Nat) (hα : 0 ≤ alphaY Q)
    (room : s.count < Q) (hQ : Q < 2^1600) :
    ∑ a : (s.trace.fwdAns x), Psi B Q (s.forward x a.val a.property) b ≤
      ((s.trace.fwdAns x).card : ℝ) * Psi B Q s (b+1) := by
  have card_attach : ((Finset.univ : Finset (s.trace.fwdAns x)).card : ℝ) = (s.trace.fwdAns x).card := by
    rw [Finset.card_univ, Fintype.card_coe]
  rw [← card_attach]
  refine psi_avg_step (X := s.trace.fwdAns x) B Q s b Finset.univ (fun a => s.forward x a.val a.property)
    (fun a _ => T3_forward s x a.val a.property) (fun a _ => P2_forward s x a.val a.property)
    (fun _ _ => rfl) ?_
  rw [card_attach]
  have pointwise : ∀ a : (s.trace.fwdAns x),
      (U (s.forward x a.val a.property) : ℝ) ≤ U s + 2 * (m s a.val : ℝ) := by
    intro a
    exact_mod_cast U_forward s x a.val a.property
  have hlen : s.trace.length ≤ s.count := by have := s.size; omega
  by_cases used : x ∈ s.trace.usedIn
  · have same : ∀ a : (s.trace.fwdAns x), U (s.forward x a.val a.property) ≤ U s := by
      intro a
      apply U_le_of
      intro e he _
      change e ∈ s.trace.stepF x a.val at he
      simpa [Trace.stepF, used] using he
    calc ∑ a : (s.trace.fwdAns x), (U (s.forward x a.val a.property) : ℝ)
        ≤ ∑ _a : (s.trace.fwdAns x), (U s : ℝ) :=
          Finset.sum_le_sum fun a _ => by exact_mod_cast same a
      _ = ((s.trace.fwdAns x).card : ℝ) * U s := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
      _ ≤ _ := by
          have : 0 ≤ 2 * (s.count:ℝ) * alphaY Q := mul_nonneg (by positivity) hα
          have : (0:ℝ) ≤ (s.trace.fwdAns x).card := by positivity
          nlinarith
  · have card : ((s.trace.fwdAns x).card : ℝ) = 2^1600 - s.trace.length := by
      have hc : (s.trace.fwdAns x).card = 2^1600 - s.trace.length := by
        rw [Trace.fwdAns, ite_eq_right (fun h => (used h).elim), s.wf.card_freeOut]
        rw [← FinEnum.card_eq_fintypeCard, FinEnum.card_bitVec]
        rfl
      have hl : s.trace.length ≤ 2^1600 := by omega
      rw [hc, Nat.cast_sub hl]; norm_num
    have sm : ∑ a : (s.trace.fwdAns x), (m s a.val : ℝ) ≤ s.trace.length * 2^1424 := by
      have := sum_m s (s.trace.fwdAns x)
      rw [← Finset.sum_coe_sort] at this
      exact_mod_cast this
    have Ql : (Q:ℝ) < 2^1600 := by exact_mod_cast hQ
    have lc : (s.trace.length : ℝ) ≤ s.count := by exact_mod_cast hlen
    have cQ : (s.count : ℝ) + 1 ≤ Q := by exact_mod_cast room
    -- card * alpha ≥ 2^1424 because the trace is shorter than Q
    have ca : (2:ℝ)^1424 ≤ ((s.trace.fwdAns x).card : ℝ) * alphaY Q := by
      rw [card]
      unfold alphaY
      rw [mul_div_assoc', le_div_iff₀ (by linarith)]
      have : (0:ℝ) ≤ 2^1424 := by positivity
      nlinarith
    calc ∑ a : (s.trace.fwdAns x), (U (s.forward x a.val a.property) : ℝ)
        ≤ ∑ a : (s.trace.fwdAns x), ((U s : ℝ) + 2 * (m s a.val : ℝ)) :=
          Finset.sum_le_sum fun a _ => pointwise a
      _ = ((s.trace.fwdAns x).card : ℝ) * U s + 2 * ∑ a : (s.trace.fwdAns x), (m s a.val : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
            Fintype.card_coe, Finset.mul_sum]
      _ ≤ ((s.trace.fwdAns x).card : ℝ) * U s + 2 * ((s.count : ℝ) * 2^1424) := by
          have : (s.trace.length : ℝ) * 2^1424 ≤ (s.count : ℝ) * 2^1424 := by gcongr
          linarith
      _ ≤ _ := by
          have : (s.count : ℝ) * 2^1424 ≤ (s.count : ℝ) * (((s.trace.fwdAns x).card : ℝ) * alphaY Q) :=
            mul_le_mul_of_nonneg_left ca (by positivity)
          nlinarith

/-- An inverse query in expectation: no new forward entry, so `U` does not grow. -/
theorem psi_inverse_sum (B Q : Nat) (s : State) (y : PermState) (b : Nat) (hα : 0 ≤ alphaY Q) :
    ∑ a : (s.trace.invAns y), Psi B Q (s.inverse a.val y a.property) b ≤
      ((s.trace.invAns y).card : ℝ) * Psi B Q s (b+1) := by
  have card_attach : ((Finset.univ : Finset (s.trace.invAns y)).card : ℝ) = (s.trace.invAns y).card := by
    rw [Finset.card_univ, Fintype.card_coe]
  rw [← card_attach]
  refine psi_avg_step (X := s.trace.invAns y) B Q s b Finset.univ (fun a => s.inverse a.val y a.property)
    (fun a _ => T3_inverse s a.val y a.property) (fun a _ => P2_inverse s a.val y a.property)
    (fun _ _ => rfl) ?_
  calc ∑ a : (s.trace.invAns y), (U (s.inverse a.val y a.property) : ℝ)
      ≤ ∑ _a : (s.trace.invAns y), (U s : ℝ) :=
        Finset.sum_le_sum fun a _ => by exact_mod_cast U_inverse s a.val y a.property
    _ = ((Finset.univ : Finset (s.trace.invAns y)).card : ℝ) * U s := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        have : 0 ≤ 2 * (s.count:ℝ) * alphaY Q := mul_nonneg (by positivity) hα
        have : (0:ℝ) ≤ (Finset.univ : Finset (s.trace.invAns y)).card := by positivity
        nlinarith

/-! ### Sampling and the supermartingale induction -/

local instance {α : Type} : MeasurableSpace α := ⊤

theorem sampleSet_bind_le {S α : Type} [Fintype S] (A : Finset S) (nonempty : A.Nonempty)
    (next : A → ProbComp α) (event : α → Prop) (value : A → ℝ) (nonneg : ∀ a, 0 ≤ value a)
    (le : ∀ a, Pr{let r ← next a}[event r] ≤ ENNReal.ofReal (value a)) :
    Pr{let r ← (sampleSet A nonempty >>= next)}[event r] ≤
      ENNReal.ofReal ((∑ a, value a) / A.card) := by
  classical
  let : Nonempty A := ⟨⟨nonempty.choose,nonempty.choose_spec⟩⟩
  let : SampleableType A := SampleableType.ofFintype A
  change Pr{let r ← (($ᵗ A) >>= next)}[event r] ≤ _
  rw [prEvent_bind_eq_sum_fintype]
  simp_rw [SampleableType.prEvent_uniformSample_eq_singleton]
  calc ∑ a : A, (Fintype.card A : ENNReal)⁻¹ * Pr{let r ← next a}[event r]
      ≤ ∑ a : A, (Fintype.card A : ENNReal)⁻¹ * ENNReal.ofReal (value a) :=
        Finset.sum_le_sum fun a _ => by gcongr; exact le a
    _ = ENNReal.ofReal (avg Finset.univ value) := sum_inv_card_mul_ofReal value nonneg
    _ = _ := by
        congr 1
        simp only [avg, Finset.card_univ, Fintype.card_coe]

theorem uniform_bind_le {X α : Type} [SampleableType X] [Fintype X] [Nonempty X]
    (next : X → ProbComp α) (event : α → Prop) (value : X → ℝ) (nonneg : ∀ a, 0 ≤ value a)
    (le : ∀ a, Pr{let r ← next a}[event r] ≤ ENNReal.ofReal (value a)) :
    Pr{let r ← (($ᵗ X) >>= next)}[event r] ≤
      ENNReal.ofReal ((∑ a, value a) / Fintype.card X) := by
  classical
  rw [prEvent_bind_eq_sum_fintype]
  simp_rw [SampleableType.prEvent_uniformSample_eq_singleton]
  calc ∑ a : X, (Fintype.card X : ENNReal)⁻¹ * Pr{let r ← next a}[event r]
      ≤ ∑ a : X, (Fintype.card X : ENNReal)⁻¹ * ENNReal.ofReal (value a) :=
        Finset.sum_le_sum fun a _ => by gcongr; exact le a
    _ = ENNReal.ofReal (avg Finset.univ value) := sum_inv_card_mul_ofReal value nonneg
    _ = _ := by
        congr 1

/-- The first-moment supermartingale: along any adaptive run with `budget` public queries left,
`Pr[Esc B]` at the end is at most the current potential. -/
theorem esc_moment (B Q : Nat) (hQ : Q < 2^1600) {α : Type} (program : OracleComp World α)
    (budget : Nat) (bounded : PublicQueryBound program budget) (s : State)
    (room : s.count + budget ≤ Q) :
    Pr{let r ← model.run program s}[Esc B r.2] ≤ ENNReal.ofReal (Psi B Q s budget) := by
  classical
  have hα := alphaY_nonneg hQ
  induction program using OracleComp.inductionOn generalizing s budget with
  | pure value =>
    have rp : model.run (pure value) s = pure (value,s) := by simp [JointOracleBudget.run]
    rw [rp, prEvent_pure]
    split_ifs with h
    · exact ENNReal.one_le_ofReal.2 (psi_cover B Q s budget hα h)
    · simp
  | query_bind query next ih =>
    rw [run_query]
    change Oracle.callCost query ≤ budget ∧
      (∀ answer, PublicQueryBound (next answer) (budget-Oracle.callCost query)) at bounded
    rcases query with coin | pub
    · simp only [handler, bind_assoc, pure_bind]
      exact prEvent_bind_le_of_forall_le_of_support _ _ _ fun x _ =>
        ih x budget (by simpa [Oracle.callCost] using bounded.2 x) s room
    · have positive : 1 ≤ budget := bounded.1
      obtain ⟨b, rfl⟩ : ∃ b, budget = b + 1 := ⟨budget - 1, by omega⟩
      have nb : ∀ answer, PublicQueryBound (next answer) b := by
        intro a; simpa [Oracle.callCost] using bounded.2 a
      rcases pub with k | x | y
      · cases hc : s.cache k with
        | some y0 =>
          simp only [handler, hc, pure_bind]
          refine (ih y0 b (nb y0) s.bump (by change s.count + 1 + b ≤ Q; omega)).trans ?_
          exact ENNReal.ofReal_le_ofReal (psi_perm_step B Q s s.bump b hα (T3_bump s) (P2_bump s)
            rfl (le_of_eq (U_bump s)))
        | none =>
          simp only [handler, hc, bind_assoc, pure_bind]
          change Pr{let r ← (($ᵗ BitVec 256) >>= fun a => model.run (next a) (s.store k a))}[Esc B r.2] ≤ _
          refine (uniform_bind_le (X := BitVec 256) _ _ (fun a => Psi B Q (s.store k a) b)
            (fun a => psi_nonneg B Q _ b hα)
            (fun a => ih a b (nb a) (s.store k a) (by change s.count + 1 + b ≤ Q; omega))).trans ?_
          apply ENNReal.ofReal_le_ofReal
          rw [card_bitvec, div_le_iff₀ (by positivity)]
          have := psi_store_sum B Q s k hc b hα
          push_cast at this ⊢
          linarith
      · simp only [handler, bind_assoc, pure_bind]
        refine (sampleSet_bind_le _ _ _ _ (fun a => Psi B Q (s.forward x a.val a.property) b)
          (fun a => psi_nonneg B Q _ b hα)
          (fun a => ih a.val b (nb a.val) _ (by change s.count + 1 + b ≤ Q; omega))).trans ?_
        apply ENNReal.ofReal_le_ofReal
        have pos : (0:ℝ) < (s.trace.fwdAns x).card := by
          exact_mod_cast Finset.card_pos.2 (s.wf.fwdAns_nonempty x)
        rw [div_le_iff₀ pos]
        have := psi_forward_sum B Q s x b hα (by omega) hQ
        linarith
      · simp only [handler, bind_assoc, pure_bind]
        refine (sampleSet_bind_le _ _ _ _ (fun a => Psi B Q (s.inverse a.val y a.property) b)
          (fun a => psi_nonneg B Q _ b hα)
          (fun a => ih a.val b (nb a.val) _ (by change s.count + 1 + b ≤ Q; omega))).trans ?_
        apply ENNReal.ofReal_le_ofReal
        have pos : (0:ℝ) < (s.trace.invAns y).card := by
          exact_mod_cast Finset.card_pos.2 (s.wf.invAns_nonempty y)
        rw [div_le_iff₀ pos]
        have := psi_inverse_sum B Q s y b hα
        linarith

theorem psi_empty (B Q : Nat) : Psi B Q State.empty Q = escapeY B Q := by
  have nv0 : ∀ v, nv State.empty v = 0 := fun v => Finset.card_eq_zero.2
    (Finset.eq_empty_of_forall_notMem fun x hx => Finset.notMem_empty x (Finset.mem_filter.1 hx).1)
  have h1 : T3 State.empty = 0 := by unfold T3; simp [nv0]
  have h2 : P2 State.empty = 0 := by unfold P2; simp [nv0]
  have h3 : U State.empty = 0 := by simp [U, UPairs, State.empty]
  have h4 : State.empty.count = 0 := rfl
  unfold Psi escapeY alphaY pY
  rw [h1, h2, h3, h4]
  push_cast
  ring

/-- **First-moment escape bound.** For any adaptive program with at most `Q` public queries,
`Pr[Esc B] ≤ C(Q,3)/2^368 + 2·α·C(Q,2)/(B+1)`. -/
theorem escape_bound (B Q : Nat) (hQ : Q < 2^1600) {α : Type} (program : OracleComp World α)
    (bounded : PublicQueryBound program Q) :
    Pr{let r ← model.run program State.empty}[Esc B r.2] ≤ ENNReal.ofReal (escapeY B Q) := by
  have := esc_moment B Q hQ program Q bounded State.empty (by change 0 + Q ≤ Q; omega)
  rwa [psi_empty] at this

end

end CommitGolfCandidate.YGate
