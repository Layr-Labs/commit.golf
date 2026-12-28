import CommitGolfCandidate.MixedRadixSpec
import CommitGolfCandidate.QueryBudget
import CommitGolfCandidate.Probability
import CommitGolfCandidate.CompressionSampling
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Lazy random-bijection sampling for `π : Equiv.Perm (BitVec 1600)` and exact collision/sponge
security bound (`≤ 4 * Q^2 / 2^256`) for both forward (`π`) and inverse (`π⁻¹`) queries.

Uses a 10-line algebraic involution on `T × Perm` (never evaluating `Fintype Perm`!) to prove
exact equivalence between eager `$ᵗ Perm` and lazy uniform sampling without replacement. -/

namespace CommitGolfCandidate
open CommitGolf OracleComp OracleSpec

local instance permSamplingDiscreteSpace {α : Type} : MeasurableSpace α := ⊤

/-! ### Partial Bijection Log & Exact Extension via Transpositions -/

structure PermLog where
  entries : List (PermState × PermState × Bool)
  nodupDom : (entries.map Prod.fst).Nodup
  nodupRng : (entries.map fun e => e.2.1).Nodup

def PermLog.empty : PermLog := ⟨[], List.nodup_nil, List.nodup_nil⟩

def PermLog.domSet (c : PermLog) : Finset PermState :=
  (c.entries.map Prod.fst).toFinset

def PermLog.rngSet (c : PermLog) : Finset PermState :=
  (c.entries.map fun e => e.2.1).toFinset

def PermLog.fwdGet (c : PermLog) (x : PermState) : Option PermState :=
  (c.entries.find? fun e => e.1 == x).map fun e => e.2.1

def PermLog.bwdGet (c : PermLog) (y : PermState) : Option PermState :=
  (c.entries.find? fun e => e.2.1 == y).map Prod.fst

theorem PermLog.domSet_card (c : PermLog) : c.domSet.card = c.entries.length := by
  unfold PermLog.domSet
  rw [List.toFinset_card_of_nodup c.nodupDom, List.length_map]

theorem PermLog.rngSet_card (c : PermLog) : c.rngSet.card = c.entries.length := by
  unfold PermLog.rngSet
  rw [List.toFinset_card_of_nodup c.nodupRng, List.length_map]

theorem PermLog.mem_domSet_iff (c : PermLog) (x : PermState) :
    x ∈ c.domSet ↔ ∃ y b, (x, y, b) ∈ c.entries := by
  simp only [PermLog.domSet, List.mem_toFinset, List.mem_map, Prod.exists]
  constructor
  · rintro ⟨a, y, b, hmem, rfl⟩; exact ⟨y, b, hmem⟩
  · rintro ⟨y, b, hmem⟩; exact ⟨x, y, b, hmem, rfl⟩

theorem PermLog.mem_rngSet_iff (c : PermLog) (y : PermState) :
    y ∈ c.rngSet ↔ ∃ x b, (x, y, b) ∈ c.entries := by
  simp only [PermLog.rngSet, List.mem_toFinset, List.mem_map, Prod.exists]
  constructor
  · rintro ⟨x, a, b, hmem, rfl⟩; exact ⟨x, b, hmem⟩
  · rintro ⟨x, b, hmem⟩; exact ⟨x, y, b, hmem, rfl⟩

def PermLog.add (c : PermLog) (x y : PermState) (isFwd : Bool)
    (hx : x ∉ c.domSet) (hy : y ∉ c.rngSet) : PermLog where
  entries := (x, y, isFwd) :: c.entries
  nodupDom := List.nodup_cons.mpr ⟨by simpa [PermLog.domSet] using hx, c.nodupDom⟩
  nodupRng := List.nodup_cons.mpr ⟨by simpa [PermLog.rngSet] using hy, c.nodupRng⟩

theorem PermLog.fwdGet_some_mem {c : PermLog} {x y : PermState} (h : c.fwdGet x = some y) :
    ∃ b, (x, y, b) ∈ c.entries := by
  unfold PermLog.fwdGet at h
  cases hf : c.entries.find? (fun e => e.1 == x) with
  | none => rw [hf] at h; cases h
  | some e =>
    rw [hf, Option.map_some, Option.some.injEq] at h
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    simp only [beq_iff_eq] at hpred
    rcases e with ⟨a, z, b⟩
    dsimp only at hpred h
    subst hpred; subst h
    exact ⟨b, hmem⟩

theorem PermLog.fwdGet_none_not_mem {c : PermLog} {x : PermState} (h : c.fwdGet x = none) :
    x ∉ c.domSet := by
  intro hm
  obtain ⟨y, b, hmem⟩ := (c.mem_domSet_iff x).mp hm
  unfold PermLog.fwdGet at h
  have hfn : c.entries.find? (fun e => e.1 == x) = none := by
    cases hf : c.entries.find? (fun e => e.1 == x) with
    | none => rfl
    | some e => rw [hf] at h; cases h
  have := List.find?_eq_none.mp hfn (x, y, b) hmem
  simp at this

theorem PermLog.bwdGet_some_mem {c : PermLog} {x y : PermState} (h : c.bwdGet y = some x) :
    ∃ b, (x, y, b) ∈ c.entries := by
  unfold PermLog.bwdGet at h
  cases hf : c.entries.find? (fun e => e.2.1 == y) with
  | none => rw [hf] at h; cases h
  | some e =>
    rw [hf, Option.map_some, Option.some.injEq] at h
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    simp only [beq_iff_eq] at hpred
    rcases e with ⟨a, z, b⟩
    dsimp only at hpred h
    subst hpred; subst h
    exact ⟨b, hmem⟩

theorem PermLog.bwdGet_none_not_mem {c : PermLog} {y : PermState} (h : c.bwdGet y = none) :
    y ∉ c.rngSet := by
  intro hm
  obtain ⟨x, b, hmem⟩ := (c.mem_rngSet_iff y).mp hm
  unfold PermLog.bwdGet at h
  have hfn : c.entries.find? (fun e => e.2.1 == y) = none := by
    cases hf : c.entries.find? (fun e => e.2.1 == y) with
    | none => rfl
    | some e => rw [hf] at h; cases h
  have := List.find?_eq_none.mp hfn (x, y, b) hmem
  simp at this

/-- Recursively extend any permutation `π` so it matches every `(x, y)` pair in `entries`. -/
def permExtList : List (PermState × PermState × Bool) → Perm → Perm
  | [], π => π
  | (x, y, _) :: rest, π =>
      let π' := permExtList rest π
      Equiv.swap (π' x) y * π'

def permExtending (c : PermLog) (π : Perm) : Perm :=
  permExtList c.entries π

private theorem permExtList_mem {L : List (PermState × PermState × Bool)}
    (hd : (L.map Prod.fst).Nodup) (hr : (L.map fun e => e.2.1).Nodup) (π : Perm)
    {x y : PermState} {b : Bool} (hm : (x, y, b) ∈ L) :
    permExtList L π x = y := by
  induction L with
  | nil => simp at hm
  | cons e rest ih =>
    rcases e with ⟨a, z, bf⟩
    simp only [List.map_cons, List.nodup_cons] at hd hr
    unfold permExtList
    rcases List.mem_cons.mp hm with hEq | hrest
    · cases hEq
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    · have hih := ih hd.2 hr.2 hrest
      have hne_x : x ≠ a := fun h => hd.1 (h ▸ List.mem_map.mpr ⟨(x, y, b), hrest, rfl⟩)
      have hne_y : y ≠ z := fun h => hr.1 (h ▸ List.mem_map.mpr ⟨(x, y, b), hrest, rfl⟩)
      have hne_pa : permExtList rest π x ≠ permExtList rest π a :=
        (permExtList rest π).injective.ne hne_x
      simp only [Equiv.Perm.mul_apply, hih]
      rw [Equiv.swap_apply_of_ne_of_ne (hih ▸ hne_pa) hne_y]

theorem permExtending_mem (c : PermLog) (π : Perm) {x y : PermState} {b : Bool}
    (hm : (x, y, b) ∈ c.entries) : permExtending c π x = y :=
  permExtList_mem c.nodupDom c.nodupRng π hm

theorem permExtending_symm_mem (c : PermLog) (π : Perm) {x y : PermState} {b : Bool}
    (hm : (x, y, b) ∈ c.entries) : (permExtending c π).symm y = x := by
  rw [← permExtending_mem c π hm, Equiv.symm_apply_apply]

theorem permExtending_apply_not_rng (c : PermLog) (π : Perm) {x : PermState}
    (hx : x ∉ c.domSet) : permExtending c π x ∉ c.rngSet := by
  intro hm
  obtain ⟨a, b, hmem⟩ := (c.mem_rngSet_iff _).mp hm
  have heq : permExtending c π x = permExtending c π a := (permExtending_mem c π hmem).symm
  have hxa : x = a := (permExtending c π).injective heq
  exact hx ((c.mem_domSet_iff x).mpr ⟨permExtending c π x, b, hxa ▸ hmem⟩)

theorem permExtending_symm_not_dom (c : PermLog) (π : Perm) {y : PermState}
    (hy : y ∉ c.rngSet) : (permExtending c π).symm y ∉ c.domSet := by
  intro hm
  obtain ⟨z, b, hmem⟩ := (c.mem_domSet_iff _).mp hm
  have h1 := permExtending_mem c π hmem
  rw [Equiv.apply_symm_apply] at h1
  exact hy ((c.mem_rngSet_iff y).mpr ⟨(permExtending c π).symm y, b, h1 ▸ hmem⟩)

private theorem card_bitvec_eq (n : Nat) : Fintype.card (BitVec n) = 2 ^ n := by
  simp

private theorem perm_mul_swap_eq_swap_mul {α : Type} [DecidableEq α] (σ : Equiv.Perm α) (a b : α) :
    σ * Equiv.swap a b = Equiv.swap (σ a) (σ b) * σ := by
  apply Equiv.ext; intro z
  by_cases ha : z = a <;> by_cases hb : z = b <;>
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, ha, hb, σ.injective.eq_iff]

private theorem permExtList_mul_left (L : List (PermState × PermState × Bool)) (τ π : Perm)
    (hfix : ∀ e ∈ L, τ e.2.1 = e.2.1) :
    permExtList L (τ * π) = τ * permExtList L π := by
  induction L with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨a, z, bf⟩
    have hz : τ z = z := hfix (a, z, bf) (by simp)
    have hrest := ih (fun d hd => hfix d (by simp [hd]))
    unfold permExtList
    rw [hrest]
    apply Equiv.ext; intro v
    simp only [Equiv.Perm.mul_apply]
    have h1 := perm_mul_swap_eq_swap_mul τ (permExtList rest π a) z
    have h2 := congrArg (fun f : Perm => f (permExtList rest π v)) h1
    simp only [Equiv.Perm.mul_apply, hz] at h2
    exact h2.symm

private theorem permExtList_mul_right (L : List (PermState × PermState × Bool)) (π σ : Perm)
    (hfix : ∀ e ∈ L, σ e.1 = e.1) :
    permExtList L (π * σ) = permExtList L π * σ := by
  induction L with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨a, z, bf⟩
    have ha : σ a = a := hfix (a, z, bf) (by simp)
    have hrest := ih (fun d hd => hfix d (by simp [hd]))
    unfold permExtList
    rw [hrest]
    apply Equiv.ext; intro v
    simp only [Equiv.Perm.mul_apply, ha]

theorem permExtending_mul_left (c : PermLog) (τ π : Perm)
    (hfix : ∀ y ∈ c.rngSet, τ y = y) :
    permExtending c (τ * π) = τ * permExtending c π :=
  permExtList_mul_left c.entries τ π fun ⟨x, y, b⟩ hm => hfix y ((c.mem_rngSet_iff y).mpr ⟨x, b, hm⟩)

theorem permExtending_mul_right (c : PermLog) (π σ : Perm)
    (hfix : ∀ x ∈ c.domSet, σ x = x) :
    permExtending c (π * σ) = permExtending c π * σ :=
  permExtList_mul_right c.entries π σ fun ⟨x, y, b⟩ hm => hfix x ((c.mem_domSet_iff x).mpr ⟨y, b, hm⟩)

/-! ### Exact Forward & Inverse Marginalization via Involutions -/

set_option warn.classDefReducibility false in
/-- Noncomputable uniform sampler on `{y : PermState // y ∉ S}` that never evaluates `2^1600`. -/
noncomputable def subSampleable (S : Finset PermState) [Nonempty {y : PermState // y ∉ S}] :
    SampleableType {y : PermState // y ∉ S} :=
  @SampleableType.ofFintype {y : PermState // y ∉ S} (Fintype.ofFinite _) inferInstance

noncomputable def sampleNotMem (S : Finset PermState) [Nonempty {y : PermState // y ∉ S}] :
    ProbComp {y : PermState // y ∉ S} :=
  @uniformSample {y : PermState // y ∉ S} (subSampleable S)

private theorem lintegral_uniformSample {A : Type} (inst : SampleableType A)
    (f : A → ENNReal) :
    let : Fintype A := Fintype.ofFinite A
    ∫⁻ a, f a ∂𝒟[@uniformSample A inst] = (Fintype.card A : ENNReal)⁻¹ * ∑ a : A, f a := by
  classical
  letI : SampleableType A := inst
  let : Fintype A := Fintype.ofFinite A
  rw [MeasureTheory.lintegral_fintype]
  have hpt : ∀ a : A, 𝒟[$ᵗ A] {a} = (Fintype.card A : ENNReal)⁻¹ := by
    intro a
    have h := SampleableType.prEvent_uniformSample (α := A) (fun x => x = a)
    have h1 : prEvent ((fun x : A => x = a) <$> ($ᵗ A)) = 𝒟[$ᵗ A] {a} := by
      rw [prEvent, evalDist_map_of_discrete,
        MeasureTheory.Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
      congr 1; ext x; simp
    rw [h1] at h
    have hf : (Finset.univ.filter fun x : A => x = a) = {a} := by
      ext x; simp
    rw [hf, Finset.card_singleton, Nat.cast_one, one_div] at h
    exact h
  simp_rw [hpt, mul_comm _ ((Fintype.card A : ENNReal)⁻¹)]
  rw [Finset.mul_sum]

private theorem uniform_bind_const {A α : Type} (inst : SampleableType A)
    (m : ProbComp α) :
    𝒟[(@uniformSample A inst) >>= fun _ => m] = 𝒟[m] := by
  classical
  letI : SampleableType A := inst
  let : Fintype A := Fintype.ofFinite A
  apply MeasureTheory.Measure.ext; intro s _
  rw [evalDist_bind_of_discrete, MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete
    Measurable.of_discrete.aemeasurable, lintegral_uniformSample inst,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _), one_mul]

private theorem uniform_prod_bij {A B α : Type} (iA : SampleableType A) (iB : SampleableType B)
    (Φ : (A × B) ≃ (A × B)) (g : A × B → ProbComp α) :
    𝒟[(@uniformSample A iA) >>= fun a => (@uniformSample B iB) >>= fun b => g (Φ (a, b))] =
    𝒟[(@uniformSample A iA) >>= fun a => (@uniformSample B iB) >>= fun b => g (a, b)] := by
  classical
  letI : SampleableType A := iA
  letI : SampleableType B := iB
  let : Fintype A := Fintype.ofFinite A
  let : Fintype B := Fintype.ofFinite B
  apply MeasureTheory.Measure.ext; intro s _
  simp only [evalDist_bind_of_discrete, MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete
    Measurable.of_discrete.aemeasurable, lintegral_uniformSample]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc, ← mul_assoc]
  congr 1
  simpa only [Fintype.sum_prod_type] using Fintype.sum_equiv Φ
    (fun p : A × B => 𝒟[g (Φ p)] s) (fun p : A × B => 𝒟[g p] s) (fun _ => rfl)

theorem perm_fwd_marginal {α : Type} (c : PermLog) (x : PermState)
    (hx : x ∉ c.domSet) [Nonempty {y : PermState // y ∉ c.rngSet}]
    (cont : PermState → Perm → ProbComp α) :
    𝒟[do let y ← sampleNotMem c.rngSet
         let π ← $ᵗ Perm
         cont y.1 (permExtending (c.add x y.1 true hx y.2) π)] =
    𝒟[do let π ← $ᵗ Perm
         cont (permExtending c π x) (permExtending c π)] := by
  let T := {y : PermState // y ∉ c.rngSet}
  let Φ_fun : T × Perm → T × Perm := fun ⟨y, π⟩ =>
    let u := permExtending c π x
    (⟨u, permExtending_apply_not_rng c π hx⟩, Equiv.swap u y.1 * π)
  have hΦ_inv : ∀ p : T × Perm, Φ_fun (Φ_fun p) = p := by
    rintro ⟨⟨y, hy⟩, π⟩
    dsimp only [Φ_fun]
    set u := permExtending c π x
    have hu : u ∉ c.rngSet := permExtending_apply_not_rng c π hx
    have hfix : ∀ z ∈ c.rngSet, Equiv.swap u y z = z := fun z hz =>
      Equiv.swap_apply_of_ne_of_ne (fun h => hu (h ▸ hz)) (fun h => hy (h ▸ hz))
    have hext : permExtending c (Equiv.swap u y * π) = Equiv.swap u y * permExtending c π :=
      permExtending_mul_left c (Equiv.swap u y) π hfix
    have hval : permExtending c (Equiv.swap u y * π) x = y := by
      rw [hext, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    apply Prod.ext
    · exact Subtype.ext hval
    · dsimp only
      rw [hval, Equiv.swap_comm, ← mul_assoc, Equiv.swap_mul_self, one_mul]
  let Φ : (T × Perm) ≃ (T × Perm) := ⟨Φ_fun, Φ_fun, hΦ_inv, hΦ_inv⟩
  let g : T × Perm → ProbComp α := fun p => cont (permExtending c p.2 x) (permExtending c p.2)
  have hcomp : ∀ (y : T) (π : Perm),
      cont y.1 (permExtending (c.add x y.1 true hx y.2) π) = g (Φ (y, π)) := by
    rintro ⟨y, hy⟩ π
    simp only [g, Φ, Φ_fun, Equiv.coe_fn_mk]
    set u := permExtending c π x
    have hu : u ∉ c.rngSet := permExtending_apply_not_rng c π hx
    have hfix : ∀ z ∈ c.rngSet, Equiv.swap u y z = z := fun z hz =>
      Equiv.swap_apply_of_ne_of_ne (fun h => hu (h ▸ hz)) (fun h => hy (h ▸ hz))
    have hext : permExtending c (Equiv.swap u y * π) = Equiv.swap u y * permExtending c π :=
      permExtending_mul_left c (Equiv.swap u y) π hfix
    have hval : permExtending c (Equiv.swap u y * π) x = y := by
      rw [hext, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    rw [hval, hext]
    rfl
  calc 𝒟[do let y ← sampleNotMem c.rngSet; let π ← $ᵗ Perm; cont y.1 (permExtending (c.add x y.1 true hx y.2) π)]
      = 𝒟[do let y ← sampleNotMem c.rngSet; let π ← $ᵗ Perm; g (Φ (y, π))] := by
          simp_rw [hcomp]
    _ = 𝒟[do let y ← sampleNotMem c.rngSet; let π ← $ᵗ Perm; g (y, π)] :=
          uniform_prod_bij (subSampleable c.rngSet) inferInstance Φ g
    _ = 𝒟[do let π ← $ᵗ Perm; cont (permExtending c π x) (permExtending c π)] := by
          dsimp only [g]
          exact uniform_bind_const (subSampleable c.rngSet) _

theorem perm_bwd_marginal {α : Type} (c : PermLog) (y : PermState)
    (hy : y ∉ c.rngSet) [Nonempty {x : PermState // x ∉ c.domSet}]
    (cont : PermState → Perm → ProbComp α) :
    𝒟[do let x ← sampleNotMem c.domSet
         let π ← $ᵗ Perm
         cont x.1 (permExtending (c.add x.1 y false x.2 hy) π)] =
    𝒟[do let π ← $ᵗ Perm
         cont ((permExtending c π).symm y) (permExtending c π)] := by
  let T := {x : PermState // x ∉ c.domSet}
  let Ψ_fun : T × Perm → T × Perm := fun ⟨x, π⟩ =>
    let v := (permExtending c π).symm y
    (⟨v, permExtending_symm_not_dom c π hy⟩, π * Equiv.swap v x.1)
  have hΨ_inv : ∀ p : T × Perm, Ψ_fun (Ψ_fun p) = p := by
    rintro ⟨⟨x, hx⟩, π⟩
    dsimp only [Ψ_fun]
    set v := (permExtending c π).symm y
    have hv : v ∉ c.domSet := permExtending_symm_not_dom c π hy
    have hfix : ∀ z ∈ c.domSet, Equiv.swap v x z = z := fun z hz =>
      Equiv.swap_apply_of_ne_of_ne (fun h => hv (h ▸ hz)) (fun h => hx (h ▸ hz))
    have hext : permExtending c (π * Equiv.swap v x) = permExtending c π * Equiv.swap v x :=
      permExtending_mul_right c π (Equiv.swap v x) hfix
    have hval : (permExtending c (π * Equiv.swap v x)).symm y = x := by
      rw [hext, Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap]
      change Equiv.swap v x ((permExtending c π).symm y) = x
      exact Equiv.swap_apply_left v x
    apply Prod.ext
    · exact Subtype.ext hval
    · dsimp only
      rw [hval, Equiv.swap_comm, mul_assoc, Equiv.swap_mul_self, mul_one]
  let Ψ : (T × Perm) ≃ (T × Perm) := ⟨Ψ_fun, Ψ_fun, hΨ_inv, hΨ_inv⟩
  let g : T × Perm → ProbComp α := fun p => cont ((permExtending c p.2).symm y) (permExtending c p.2)
  have hcomp : ∀ (x : T) (π : Perm),
      cont x.1 (permExtending (c.add x.1 y false x.2 hy) π) = g (Ψ (x, π)) := by
    rintro ⟨x, hx⟩ π
    simp only [g, Ψ, Ψ_fun, Equiv.coe_fn_mk]
    set v := (permExtending c π).symm y
    have hv : v ∉ c.domSet := permExtending_symm_not_dom c π hy
    have hfix : ∀ z ∈ c.domSet, Equiv.swap v x z = z := fun z hz =>
      Equiv.swap_apply_of_ne_of_ne (fun h => hv (h ▸ hz)) (fun h => hx (h ▸ hz))
    have hext : permExtending c (π * Equiv.swap v x) = permExtending c π * Equiv.swap v x :=
      permExtending_mul_right c π (Equiv.swap v x) hfix
    have hval : (permExtending c (π * Equiv.swap v x)).symm y = x := by
      rw [hext, Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap]
      change Equiv.swap v x ((permExtending c π).symm y) = x
      exact Equiv.swap_apply_left v x
    have hswap_eq : permExtending c π * Equiv.swap v x =
        Equiv.swap (permExtending c π x) y * permExtending c π := by
      have h1 := perm_mul_swap_eq_swap_mul (permExtending c π) v x
      have hpv : permExtending c π v = y := Equiv.apply_symm_apply _ y
      rw [hpv] at h1
      conv_rhs at h1 => rw [Equiv.swap_comm]
      exact h1
    rw [hval, hext, hswap_eq]
    rfl
  calc 𝒟[do let x ← sampleNotMem c.domSet; let π ← $ᵗ Perm; cont x.1 (permExtending (c.add x.1 y false x.2 hy) π)]
      = 𝒟[do let x ← sampleNotMem c.domSet; let π ← $ᵗ Perm; g (Ψ (x, π))] := by
          simp_rw [hcomp]
    _ = 𝒟[do let x ← sampleNotMem c.domSet; let π ← $ᵗ Perm; g (x, π)] :=
          uniform_prod_bij (subSampleable c.domSet) inferInstance Ψ g
    _ = 𝒟[do let π ← $ᵗ Perm; cont ((permExtending c π).symm y) (permExtending c π)] := by
          dsimp only [g]
          exact uniform_bind_const (subSampleable c.domSet) _

/-! ### Lazy Permutation Runner (`permRun`) & Exact Equivalence -/

noncomputable def permHandler (comp : Compression) :
    QueryImpl World (StateT PermLog ProbComp) :=
  fun query c =>
    match query with
    | .inl coin => do
        let a ← (liftM (unifSpec.query coin) : ProbComp _)
        pure (a, c)
    | .inr (.inl x) => pure (comp x, c)
    | .inr (.inr (.inl x)) =>
        match h : c.fwdGet x with
        | some y => pure (y, c)
        | none =>
            if hlt : c.entries.length < 2 ^ PERMUTATION_WIDTH then
              haveI : Nonempty {y : PermState // y ∉ c.rngSet} := by
                have hcard : c.rngSet.card < Fintype.card PermState := by
                  rw [c.rngSet_card, card_bitvec_eq]; exact hlt
                obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
                exact ⟨⟨y, hy⟩⟩
              do
                let y ← sampleNotMem c.rngSet
                pure (y.1, c.add x y.1 true (c.fwdGet_none_not_mem h) y.2)
            else pure ((0 : PermState), c)
    | .inr (.inr (.inr y)) =>
        match h : c.bwdGet y with
        | some x => pure (x, c)
        | none =>
            if hlt : c.entries.length < 2 ^ PERMUTATION_WIDTH then
              haveI : Nonempty {x : PermState // x ∉ c.domSet} := by
                have hcard : c.domSet.card < Fintype.card PermState := by
                  rw [c.domSet_card, card_bitvec_eq]; exact hlt
                obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
                exact ⟨⟨x, hx⟩⟩
              do
                let x ← sampleNotMem c.domSet
                pure (x.1, c.add x.1 y false x.2 (c.bwdGet_none_not_mem h))
            else pure ((0 : PermState), c)

noncomputable def permRun (comp : Compression) {α : Type}
    (computation : OracleComp World α) (c : PermLog) : ProbComp (α × PermLog) :=
  (simulateQ (permHandler comp) computation).run c

theorem permRun_pure (comp : Compression) {α : Type} (v : α) (c : PermLog) :
    permRun comp (pure v) c = pure (v, c) := rfl

theorem permRun_bind (comp : Compression) {α β : Type}
    (m : OracleComp World α) (k : α → OracleComp World β) (c : PermLog) :
    permRun comp (m >>= k) c = (permRun comp m c >>= fun p => permRun comp (k p.1) p.2) := by
  simp [permRun, simulateQ_bind, StateT.run_bind]

theorem permRun_private (comp : Compression) {α : Type} (coin : unifSpec.Domain)
    (next : unifSpec.Range coin → OracleComp World α) (c : PermLog) :
    permRun comp ((liftM (World.query (.inl coin)) : OracleComp World _) >>= next) c =
      ((liftM (unifSpec.query coin) : ProbComp _) >>= fun a => permRun comp (next a) c) := by
  simp only [permRun, simulateQ_bind, simulateQ_query, StateT.run_bind]
  change (do let a ← liftM (unifSpec.query coin); pure (a, c)) >>= (fun p => permRun comp (next p.1) p.2) = _
  simp only [bind_assoc, pure_bind]; rfl

theorem permRun_compress (comp : Compression) {α : Type} (x : BitVec COMPRESSION_INPUT_LENGTH)
    (next : World.Range (.inr (.inl x)) → OracleComp World α) (c : PermLog) :
    permRun comp ((liftM (World.query (.inr (.inl x))) : OracleComp World _) >>= next) c =
      permRun comp (next (comp x)) c := by
  simp only [permRun, simulateQ_bind, simulateQ_query, StateT.run_bind]
  change (pure (comp x, c) : ProbComp _) >>= (fun p => permRun comp (next p.1) p.2) = _
  simp only [pure_bind]; rfl

private theorem permRun_query_step (comp : Compression) {α : Type} (q : World.Domain)
    (next : World.Range q → OracleComp World α) (c : PermLog) :
    permRun comp ((liftM (World.query q) : OracleComp World _) >>= next) c =
      ((permHandler comp q).run c >>= fun p => permRun comp (next p.1) p.2) := by
  simp only [permRun, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, StateT.run_bind]

theorem permRun_fwd_some (comp : Compression) {α : Type} (x y : PermState)
    (next : World.Range (.inr (.inr (.inl x))) → OracleComp World α) (c : PermLog)
    (hget : c.fwdGet x = some y) :
    permRun comp ((liftM (World.query (.inr (.inr (.inl x)))) : OracleComp World _) >>= next) c =
      permRun comp (next y) c := by
  rw [permRun_query_step]
  have h1 : (permHandler comp (.inr (.inr (.inl x)))).run c = pure (y, c) := by
    change (match h : c.fwdGet x with | some y => pure (y, c) | none => _) = _
    split
    · rename_i y' hy'; rw [hget] at hy'; cases hy'; rfl
    · rename_i hn; rw [hget] at hn; cases hn
  rw [h1, pure_bind]

theorem permRun_fwd_none (comp : Compression) {α : Type} (x : PermState)
    (next : World.Range (.inr (.inr (.inl x))) → OracleComp World α) (c : PermLog)
    (hget : c.fwdGet x = none) (hlt : c.entries.length < 2 ^ PERMUTATION_WIDTH)
    [Nonempty {y : PermState // y ∉ c.rngSet}] :
    permRun comp ((liftM (World.query (.inr (.inr (.inl x)))) : OracleComp World _) >>= next) c =
      (sampleNotMem c.rngSet >>= fun y =>
        permRun comp (next y.1) (c.add x y.1 true (c.fwdGet_none_not_mem hget) y.2)) := by
  rw [permRun_query_step]
  have h1 : (permHandler comp (.inr (.inr (.inl x)))).run c =
      (sampleNotMem c.rngSet >>= fun y =>
        pure (y.1, c.add x y.1 true (c.fwdGet_none_not_mem hget) y.2)) := by
    change (match h : c.fwdGet x with | some y => pure (y, c) | none => _) = _
    split
    · rename_i y' hy'; rw [hget] at hy'; cases hy'
    · simp only [hlt, ↓reduceDIte]
  rw [h1, bind_assoc]; simp only [pure_bind]

theorem permRun_fwd_full (comp : Compression) {α : Type} (x : PermState)
    (next : World.Range (.inr (.inr (.inl x))) → OracleComp World α) (c : PermLog)
    (hget : c.fwdGet x = none) (hge : ¬ c.entries.length < 2 ^ PERMUTATION_WIDTH) :
    permRun comp ((liftM (World.query (.inr (.inr (.inl x)))) : OracleComp World _) >>= next) c =
      permRun comp (next (0 : PermState)) c := by
  rw [permRun_query_step]
  have h1 : (permHandler comp (.inr (.inr (.inl x)))).run c = pure ((0 : PermState), c) := by
    change (match h : c.fwdGet x with | some y => pure (y, c) | none => _) = _
    split
    · rename_i y' hy'; rw [hget] at hy'; cases hy'
    · simp only [hge, ↓reduceDIte]
  rw [h1, pure_bind]

theorem permRun_bwd_some (comp : Compression) {α : Type} (x y : PermState)
    (next : World.Range (.inr (.inr (.inr y))) → OracleComp World α) (c : PermLog)
    (hget : c.bwdGet y = some x) :
    permRun comp ((liftM (World.query (.inr (.inr (.inr y)))) : OracleComp World _) >>= next) c =
      permRun comp (next x) c := by
  rw [permRun_query_step]
  have h1 : (permHandler comp (.inr (.inr (.inr y)))).run c = pure (x, c) := by
    change (match h : c.bwdGet y with | some x => pure (x, c) | none => _) = _
    split
    · rename_i x' hx'; rw [hget] at hx'; cases hx'; rfl
    · rename_i hn; rw [hget] at hn; cases hn
  rw [h1, pure_bind]

theorem permRun_bwd_none (comp : Compression) {α : Type} (y : PermState)
    (next : World.Range (.inr (.inr (.inr y))) → OracleComp World α) (c : PermLog)
    (hget : c.bwdGet y = none) (hlt : c.entries.length < 2 ^ PERMUTATION_WIDTH)
    [Nonempty {x : PermState // x ∉ c.domSet}] :
    permRun comp ((liftM (World.query (.inr (.inr (.inr y)))) : OracleComp World _) >>= next) c =
      (sampleNotMem c.domSet >>= fun x =>
        permRun comp (next x.1) (c.add x.1 y false x.2 (c.bwdGet_none_not_mem hget))) := by
  rw [permRun_query_step]
  have h1 : (permHandler comp (.inr (.inr (.inr y)))).run c =
      (sampleNotMem c.domSet >>= fun x =>
        pure (x.1, c.add x.1 y false x.2 (c.bwdGet_none_not_mem hget))) := by
    change (match h : c.bwdGet y with | some x => pure (x, c) | none => _) = _
    split
    · rename_i x' hx'; rw [hget] at hx'; cases hx'
    · simp only [hlt, ↓reduceDIte]
  rw [h1, bind_assoc]; simp only [pure_bind]

theorem permRun_bwd_full (comp : Compression) {α : Type} (y : PermState)
    (next : World.Range (.inr (.inr (.inr y))) → OracleComp World α) (c : PermLog)
    (hget : c.bwdGet y = none) (hge : ¬ c.entries.length < 2 ^ PERMUTATION_WIDTH) :
    permRun comp ((liftM (World.query (.inr (.inr (.inr y)))) : OracleComp World _) >>= next) c =
      permRun comp (next (0 : PermState)) c := by
  rw [permRun_query_step]
  have h1 : (permHandler comp (.inr (.inr (.inr y)))).run c = pure ((0 : PermState), c) := by
    change (match h : c.bwdGet y with | some x => pure (x, c) | none => _) = _
    split
    · rename_i x' hx'; rw [hget] at hx'; cases hx'
    · simp only [hge, ↓reduceDIte]
  rw [h1, pure_bind]

/-- Exact lazy/eager equivalence for any computation with `c.entries.length + budget < 2^1600`. -/
theorem perm_sampling_equivalence (comp : Compression) {α : Type}
    (computation : OracleComp World α) (budget : Nat)
    (bounded : PublicQueryBound computation budget) (c : PermLog)
    (hcap : c.entries.length + budget ≤ 2 ^ PERMUTATION_WIDTH) :
    𝒟[Prod.fst <$> permRun comp computation c] =
    𝒟[do let π ← $ᵗ Perm
         fixedOracleRun ⟨comp, permExtending c π⟩ computation] := by
  induction computation using OracleComp.inductionOn generalizing budget c with
  | pure v =>
    rw [permRun_pure, map_pure]
    simp only [fixed_oracle_run_pure]
    exact (OracleComp.evalDist_bind_const ($ᵗ Perm) (pure v)).symm
  | query_bind query next ih =>
    change Oracle.callCost query ≤ budget ∧
      (∀ answer, PublicQueryBound (next answer) (budget - Oracle.callCost query)) at bounded
    rcases query with coin | publicQuery
    · rw [permRun_private, map_bind]
      simp only [fixed_oracle_run_private]
      trans 𝒟[do let a ← (liftM (unifSpec.query coin) : ProbComp _)
                 let π ← $ᵗ Perm
                 fixedOracleRun ⟨comp, permExtending c π⟩ (next a)]
      · exact _root_.evalDist_bind_congr _ _ _ fun a =>
          ih a budget (by simpa [Oracle.callCost] using bounded.2 a) c hcap
      · exact distribution_bind_comm _ _ _
    · have hpos : 1 ≤ budget := bounded.1
      have htails : ∀ a, PublicQueryBound (next a) (budget - 1) := bounded.2
      simp only [fixed_oracle_run_public]
      rcases publicQuery with x | permQuery
      · rw [permRun_compress]
        exact ih (comp x) (budget - 1) (htails (comp x)) c (by omega)
      · rcases permQuery with x | y
        · -- Forward query `π(x)`
          cases hget : c.fwdGet x with
          | some y =>
            rw [permRun_fwd_some comp x y next c hget]
            obtain ⟨b, hmem⟩ := c.fwdGet_some_mem hget
            rw [ih y (budget - 1) (htails y) c (by omega)]
            apply _root_.evalDist_bind_congr; intro π
            have hreply : (Oracle.answer (m := Id) ⟨comp, permExtending c π⟩ (.inr (.inl x))) = y :=
              permExtending_mem c π hmem
            rw [hreply]
          | none =>
            have hlt : c.entries.length < 2 ^ PERMUTATION_WIDTH := by omega
            have hx : x ∉ c.domSet := c.fwdGet_none_not_mem hget
            haveI : Nonempty {y : PermState // y ∉ c.rngSet} := by
              have hcard : c.rngSet.card < Fintype.card PermState := by
                rw [c.rngSet_card, card_bitvec_eq]; exact hlt
              obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
              exact ⟨⟨y, hy⟩⟩
            rw [permRun_fwd_none comp x next c hget hlt, map_bind]
            have hih : ∀ y : {y : PermState // y ∉ c.rngSet},
                𝒟[Prod.fst <$> permRun comp (next y.1) (c.add x y.1 true hx y.2)] =
                𝒟[do let π ← $ᵗ Perm
                     fixedOracleRun ⟨comp, permExtending (c.add x y.1 true hx y.2) π⟩ (next y.1)] :=
              fun y => ih y.1 (budget - 1) (htails y.1) (c.add x y.1 true hx y.2) (by
                simp only [PermLog.add, List.length_cons]; omega)
            have hans : ∀ π : Perm,
                (Oracle.answer (m := Id) ⟨comp, permExtending c π⟩ (.inr (.inl x))) =
                permExtending c π x := fun _ => rfl
            simp_rw [hans]
            exact (_root_.evalDist_bind_congr _ _ _ hih).trans
              (perm_fwd_marginal c x hx (fun y π' => fixedOracleRun ⟨comp, π'⟩ (next y)))
        · -- Inverse query `π⁻¹(y)`
          cases hget : c.bwdGet y with
          | some x =>
            rw [permRun_bwd_some comp x y next c hget]
            obtain ⟨b, hmem⟩ := c.bwdGet_some_mem hget
            rw [ih x (budget - 1) (htails x) c (by omega)]
            apply _root_.evalDist_bind_congr; intro π
            have hreply : (Oracle.answer (m := Id) ⟨comp, permExtending c π⟩ (.inr (.inr y))) = x :=
              permExtending_symm_mem c π hmem
            rw [hreply]
          | none =>
            have hlt : c.entries.length < 2 ^ PERMUTATION_WIDTH := by omega
            have hy : y ∉ c.rngSet := c.bwdGet_none_not_mem hget
            haveI : Nonempty {x : PermState // x ∉ c.domSet} := by
              have hcard : c.domSet.card < Fintype.card PermState := by
                rw [c.domSet_card, card_bitvec_eq]; exact hlt
              obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
              exact ⟨⟨x, hx⟩⟩
            rw [permRun_bwd_none comp y next c hget hlt, map_bind]
            have hih : ∀ x : {x : PermState // x ∉ c.domSet},
                𝒟[Prod.fst <$> permRun comp (next x.1) (c.add x.1 y false x.2 hy)] =
                𝒟[do let π ← $ᵗ Perm
                     fixedOracleRun ⟨comp, permExtending (c.add x.1 y false x.2 hy) π⟩ (next x.1)] :=
              fun x => ih x.1 (budget - 1) (htails x.1) (c.add x.1 y false x.2 hy) (by
                simp only [PermLog.add, List.length_cons]; omega)
            have hans : ∀ π : Perm,
                (Oracle.answer (m := Id) ⟨comp, permExtending c π⟩ (.inr (.inr y))) =
                (permExtending c π).symm y := fun _ => rfl
            simp_rw [hans]
            exact (_root_.evalDist_bind_congr _ _ _ hih).trans
              (perm_bwd_marginal c y hy (fun x π' => fixedOracleRun ⟨comp, π'⟩ (next x)))

theorem perm_sampling_empty (comp : Compression) {α : Type}
    (computation : OracleComp World α) (budget : Nat)
    (bounded : PublicQueryBound computation budget) (hcap : budget ≤ 2 ^ PERMUTATION_WIDTH) :
    𝒟[Prod.fst <$> permRun comp computation PermLog.empty] =
    𝒟[do let π ← $ᵗ Perm; fixedOracleRun ⟨comp, π⟩ computation] := by
  simpa [PermLog.empty, permExtending, permExtList] using
    perm_sampling_equivalence comp computation budget bounded PermLog.empty (by simpa [PermLog.empty] using hcap)

/-! ### `PermLogBad` Event, `≤ 4 * Q^2 / 2^256` Bound & Collision Exclusion -/

def isInitCap (cap : BitVec 576) : Prop :=
  cap = capInitTag 1 ∨ cap = capInitTag 0x10 ∨ cap = capInitTag 0x11 ∨
  cap = capInitTag 0x12 ∨ cap = capInitTag 0x13

def FreshFwdBad (L : List (PermState × PermState × Bool)) (y : PermState) : Prop :=
  isInitCap (cap576 y) ∨
  (∃ e ∈ L, cap576 y = cap576 e.2.1 ∨ cap576 y = cap576 e.1 ∨ out256 y = out256 e.2.1)

def FreshBwdBad (L : List (PermState × PermState × Bool)) (x : PermState) : Prop :=
  isInitCap (cap576 x) ∨ (∃ e ∈ L, cap576 x = cap576 e.2.1)

def PermListBad : List (PermState × PermState × Bool) → Prop
  | [] => False
  | (_, y, true) :: rest => FreshFwdBad rest y ∨ PermListBad rest
  | (x, _, false) :: rest => FreshBwdBad rest x ∨ PermListBad rest

def PermBad (c : PermLog) : Prop := PermListBad c.entries

private theorem card_filter_cap576 (v : BitVec 576) [DecidablePred fun s : PermState => cap576 s = v] :
    (Finset.univ.filter (fun s : PermState => cap576 s = v)).card ≤ 2 ^ 1024 := by
  have hsub : Finset.univ.filter (fun s : PermState => cap576 s = v) ⊆
      (Finset.univ (α := BitVec 1024)).image (fun r => r ++ v) := by
    intro s hs
    have hcap : cap576 s = v := (Finset.mem_filter.mp hs).2
    refine Finset.mem_image.mpr ⟨rate1024 s, Finset.mem_univ _, ?_⟩
    rw [← hcap]; unfold rate1024 cap576
    exact BitVec.extractLsb'_append_extractLsb' (w := 1024) (len := 576)
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_univ, card_bitvec_eq]))

private theorem card_filter_out256 (v : Digest) [DecidablePred fun s : PermState => out256 s = v] :
    (Finset.univ.filter (fun s : PermState => out256 s = v)).card ≤ 2 ^ 1344 := by
  have hsub : Finset.univ.filter (fun s : PermState => out256 s = v) ⊆
      (Finset.univ (α := BitVec 1344)).image (fun hi => hi ++ v) := by
    intro s hs
    have hout : out256 s = v := (Finset.mem_filter.mp hs).2
    refine Finset.mem_image.mpr ⟨s.extractLsb' 256 1344, Finset.mem_univ _, ?_⟩
    rw [← hout]; unfold out256
    exact BitVec.extractLsb'_append_extractLsb' (w := 1344) (len := 256)
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_univ, card_bitvec_eq]))

private theorem card_filter_isInitCap [DecidablePred fun s : PermState => isInitCap (cap576 s)] :
    (Finset.univ.filter (fun s : PermState => isInitCap (cap576 s))).card ≤ 5 * 2 ^ 1024 := by
  let S0 := Finset.univ.filter (fun s : PermState => cap576 s = capInitTag 1)
  let S1 := Finset.univ.filter (fun s : PermState => cap576 s = capInitTag 0x10)
  let S2 := Finset.univ.filter (fun s : PermState => cap576 s = capInitTag 0x11)
  let S3 := Finset.univ.filter (fun s : PermState => cap576 s = capInitTag 0x12)
  let S4 := Finset.univ.filter (fun s : PermState => cap576 s = capInitTag 0x13)
  have hsub : Finset.univ.filter (fun s : PermState => isInitCap (cap576 s)) ⊆
      S0 ∪ (S1 ∪ (S2 ∪ (S3 ∪ S4))) := by
    intro s hs
    rcases (Finset.mem_filter.mp hs).2 with h | h | h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))))
  have h0 := card_filter_cap576 (capInitTag 1)
  have h1 := card_filter_cap576 (capInitTag 0x10)
  have h2 := card_filter_cap576 (capInitTag 0x11)
  have h3 := card_filter_cap576 (capInitTag 0x12)
  have h4 := card_filter_cap576 (capInitTag 0x13)
  have hu := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _)) _))
  calc (Finset.univ.filter (fun s : PermState => isInitCap (cap576 s))).card
      ≤ S0.card + (S1.card + (S2.card + (S3.card + S4.card))) := hu
    _ ≤ 2 ^ 1024 + (2 ^ 1024 + (2 ^ 1024 + (2 ^ 1024 + 2 ^ 1024))) :=
        Nat.add_le_add h0 (Nat.add_le_add h1 (Nat.add_le_add h2 (Nat.add_le_add h3 h4)))
    _ = 5 * 2 ^ 1024 := by ring

private theorem card_sub_filter_le {S : Finset PermState} (P : PermState → Prop)
    [Fintype {s : PermState // s ∉ S}] [DecidablePred P] :
    (Finset.univ.filter (fun z : {s : PermState // s ∉ S} => P z.1)).card ≤
      (Finset.univ.filter P).card := by
  have hinj : Set.InjOn (fun z : {s : PermState // s ∉ S} => z.1)
      (Finset.univ.filter (fun z : {s : PermState // s ∉ S} => P z.1) : Set _) :=
    fun _ _ _ _ h => Subtype.ext h
  exact Finset.card_le_card_of_injOn (fun z => z.1)
    (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩) hinj

private theorem card_compl_ge (S : Finset PermState) (hS : S.card ≤ 2 ^ 1599)
    [Fintype {s : PermState // s ∉ S}] :
    2 ^ 1599 ≤ Fintype.card {s : PermState // s ∉ S} := by
  have h1 : Fintype.card {s : PermState // s ∉ S} = (Finset.univ \ S).card := by
    rw [Fintype.card_subtype]
    congr 1; ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_bitvec_eq]
  change 2 ^ 1599 ≤ 2 ^ 1600 - S.card
  have hpow : 2 ^ 1600 = 2 ^ 1599 + 2 ^ 1599 := by
    rw [show (1600 : Nat) = 1599 + 1 by rfl, pow_succ]; omega
  omega

private theorem fresh_fwd_bad_bound (c : PermLog) (hlen : c.entries.length ≤ 2 ^ 122)
    [Nonempty {y : PermState // y ∉ c.rngSet}] :
    (prEvent ((fun y : {y : PermState // y ∉ c.rngSet} => FreshFwdBad c.entries y.1) <$>
      sampleNotMem c.rngSet)) ≤
      ((2 * (c.entries.length + 1) : Nat) : ENNReal) / 2 ^ 256 := by
  classical
  let : Fintype {y : PermState // y ∉ c.rngSet} := Fintype.ofFinite _
  have hpr := @SampleableType.prEvent_uniformSample {y : PermState // y ∉ c.rngSet}
    (subSampleable c.rngSet) (Fintype.ofFinite _) (fun y => FreshFwdBad c.entries y.1) _
  change prEvent ((fun y : {y : PermState // y ∉ c.rngSet} => FreshFwdBad c.entries y.1) <$>
    sampleNotMem c.rngSet) = _ at hpr
  rw [hpr]
  have hcard_all : (Finset.univ.filter (fun y : PermState => FreshFwdBad c.entries y)).card ≤
      (c.entries.length + 1) * 2 ^ 1344 := by
    let E : Finset (PermState × PermState × Bool) := c.entries.toFinset
    have hE_le : E.card ≤ c.entries.length := List.toFinset_card_le _
    let A0 := (Finset.univ : Finset PermState).filter (fun y : PermState => isInitCap (cap576 y))
    let A1 := E.biUnion (fun e : PermState × PermState × Bool => (Finset.univ : Finset PermState).filter (fun y => cap576 y = cap576 e.2.1))
    let A2 := E.biUnion (fun e : PermState × PermState × Bool => (Finset.univ : Finset PermState).filter (fun y => cap576 y = cap576 e.1))
    let A3 := E.biUnion (fun e : PermState × PermState × Bool => (Finset.univ : Finset PermState).filter (fun y => out256 y = out256 e.2.1))
    have hsub : Finset.univ.filter (fun y : PermState => FreshFwdBad c.entries y) ⊆ A0 ∪ A1 ∪ A2 ∪ A3 := by
      intro y hy
      rcases (Finset.mem_filter.mp hy).2 with hi | ⟨e, hm, h1 | h2 | h3⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr hm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr hm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr hm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩⟩)
    have hA1 : A1.card ≤ c.entries.length * 2 ^ 1024 := by
      dsimp only [A1]
      refine Finset.card_biUnion_le.trans ?_
      refine (Finset.sum_le_sum fun (e : PermState × PermState × Bool) _ =>
        card_filter_cap576 (cap576 e.2.1)).trans ?_
      rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hE_le
    have hA2 : A2.card ≤ c.entries.length * 2 ^ 1024 := by
      dsimp only [A2]
      refine Finset.card_biUnion_le.trans ?_
      refine (Finset.sum_le_sum fun (e : PermState × PermState × Bool) _ =>
        card_filter_cap576 (cap576 e.1)).trans ?_
      rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hE_le
    have hA3 : A3.card ≤ c.entries.length * 2 ^ 1344 := by
      dsimp only [A3]
      refine Finset.card_biUnion_le.trans ?_
      refine (Finset.sum_le_sum fun (e : PermState × PermState × Bool) _ =>
        card_filter_out256 (out256 e.2.1)).trans ?_
      rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hE_le
    have hsmall : (5 + 2 * c.entries.length) * 2 ^ 1024 ≤ 2 ^ 1344 := by
      have h1 : 5 + 2 * c.entries.length ≤ 2 ^ 320 := by
        calc 5 + 2 * c.entries.length ≤ 2 ^ 122 + 2 * 2 ^ 122 := by omega
          _ ≤ 4 * 2 ^ 122 := by omega
          _ = 2 ^ 124 := by rw [show (124:Nat) = 122 + 2 by rfl, pow_add]; ring
          _ ≤ 2 ^ 320 := Nat.pow_le_pow_right (by decide) (by decide)
      calc (5 + 2 * c.entries.length) * 2 ^ 1024 ≤ 2 ^ 320 * 2 ^ 1024 := Nat.mul_le_mul_right _ h1
        _ = 2 ^ 1344 := by rw [← pow_add]
    have htot := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
    have hA0 := card_filter_isInitCap
    calc (Finset.univ.filter (fun y : PermState => FreshFwdBad c.entries y)).card
        ≤ A0.card + A1.card + A2.card + A3.card := htot
      _ ≤ 5 * 2 ^ 1024 + c.entries.length * 2 ^ 1024 + c.entries.length * 2 ^ 1024 + c.entries.length * 2 ^ 1344 :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hA0 hA1) hA2) hA3
      _ = (5 + 2 * c.entries.length) * 2 ^ 1024 + c.entries.length * 2 ^ 1344 := by ring
      _ ≤ 2 ^ 1344 + c.entries.length * 2 ^ 1344 := Nat.add_le_add_right hsmall _
      _ = (c.entries.length + 1) * 2 ^ 1344 := by ring
  have hnum : (Finset.univ.filter (fun y : {y : PermState // y ∉ c.rngSet} => FreshFwdBad c.entries y.1)).card ≤
      (c.entries.length + 1) * 2 ^ 1344 :=
    (card_sub_filter_le (FreshFwdBad c.entries)).trans hcard_all
  have hden : 2 ^ 1599 ≤ Fintype.card {y : PermState // y ∉ c.rngSet} :=
    card_compl_ge c.rngSet (by
      rw [c.rngSet_card]
      exact hlen.trans (Nat.pow_le_pow_right (by decide) (by decide)))
  have hdiv : (((c.entries.length + 1) * 2 ^ 1344 : Nat) : ENNReal) / ((2 ^ 1599 : Nat) : ENNReal) =
      ((2 * (c.entries.length + 1) : Nat) : ENNReal) / 2 ^ 256 := by
    have hne0 : (2 : ENNReal) ^ 1343 ≠ 0 := pow_ne_zero 1343 two_ne_zero
    have hnet : (2 : ENNReal) ^ 1343 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [show (2 : ENNReal) ^ 1599 = 2 ^ 1343 * 2 ^ 256 by rw [← pow_add]]
    rw [show (((c.entries.length + 1 : Nat) : ENNReal) * (2 : ENNReal) ^ 1344) =
        2 ^ 1343 * ((2 * (c.entries.length + 1) : Nat) : ENNReal) by
      push_cast; rw [show (2 : ENNReal) ^ 1344 = 2 ^ 1343 * 2 by rw [pow_succ]]; ring]
    exact ENNReal.mul_div_mul_left _ _ hne0 hnet
  calc ((Finset.univ.filter fun y : {y : PermState // y ∉ c.rngSet} => FreshFwdBad c.entries y.1).card : ENNReal) /
        (Fintype.card {y : PermState // y ∉ c.rngSet} : ENNReal)
      ≤ (((c.entries.length + 1) * 2 ^ 1344 : Nat) : ENNReal) / ((2 ^ 1599 : Nat) : ENNReal) :=
          ENNReal.div_le_div (Nat.cast_le.mpr hnum) (Nat.cast_le.mpr hden)
    _ = ((2 * (c.entries.length + 1) : Nat) : ENNReal) / 2 ^ 256 := hdiv

private theorem fresh_bwd_bad_bound (c : PermLog) (hlen : c.entries.length ≤ 2 ^ 122)
    [Nonempty {x : PermState // x ∉ c.domSet}] :
    (prEvent ((fun x : {x : PermState // x ∉ c.domSet} => FreshBwdBad c.entries x.1) <$>
      sampleNotMem c.domSet)) ≤
      ((2 * (c.entries.length + 1) : Nat) : ENNReal) / 2 ^ 256 := by
  classical
  let : Fintype {x : PermState // x ∉ c.domSet} := Fintype.ofFinite _
  have hpr := @SampleableType.prEvent_uniformSample {x : PermState // x ∉ c.domSet}
    (subSampleable c.domSet) (Fintype.ofFinite _) (fun x => FreshBwdBad c.entries x.1) _
  change prEvent ((fun x : {x : PermState // x ∉ c.domSet} => FreshBwdBad c.entries x.1) <$>
    sampleNotMem c.domSet) = _ at hpr
  rw [hpr]
  have hcard_all : (Finset.univ.filter (fun x : PermState => FreshBwdBad c.entries x)).card ≤
      (c.entries.length + 1) * 2 ^ 1344 := by
    let E : Finset (PermState × PermState × Bool) := c.entries.toFinset
    have hE_le : E.card ≤ c.entries.length := List.toFinset_card_le _
    let A0 := (Finset.univ : Finset PermState).filter (fun x : PermState => isInitCap (cap576 x))
    let A1 := E.biUnion (fun e : PermState × PermState × Bool => (Finset.univ : Finset PermState).filter (fun x => cap576 x = cap576 e.2.1))
    have hsub : Finset.univ.filter (fun x : PermState => FreshBwdBad c.entries x) ⊆ A0 ∪ A1 := by
      intro x hx
      rcases (Finset.mem_filter.mp hx).2 with hi | ⟨e, hm, h1⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr hm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩)
    have hA1 : A1.card ≤ c.entries.length * 2 ^ 1024 := by
      dsimp only [A1]
      refine Finset.card_biUnion_le.trans ?_
      refine (Finset.sum_le_sum fun (e : PermState × PermState × Bool) _ =>
        card_filter_cap576 (cap576 e.2.1)).trans ?_
      rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hE_le
    have hsmall : (5 + c.entries.length) * 2 ^ 1024 ≤ 2 ^ 1344 := by
      have h1 : 5 + c.entries.length ≤ 2 ^ 320 := by
        calc 5 + c.entries.length ≤ 2 ^ 122 + 2 ^ 122 := by omega
          _ = 2 ^ 123 := by rw [show (123:Nat) = 122 + 1 by rfl, pow_add]; ring
          _ ≤ 2 ^ 320 := Nat.pow_le_pow_right (by decide) (by decide)
      calc (5 + c.entries.length) * 2 ^ 1024 ≤ 2 ^ 320 * 2 ^ 1024 := Nat.mul_le_mul_right _ h1
        _ = 2 ^ 1344 := by rw [← pow_add]
    have htot := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hA0 := card_filter_isInitCap
    calc (Finset.univ.filter (fun x : PermState => FreshBwdBad c.entries x)).card
        ≤ A0.card + A1.card := htot
      _ ≤ 5 * 2 ^ 1024 + c.entries.length * 2 ^ 1024 := Nat.add_le_add hA0 hA1
      _ = (5 + c.entries.length) * 2 ^ 1024 := by ring
      _ ≤ 2 ^ 1344 := hsmall
      _ ≤ (c.entries.length + 1) * 2 ^ 1344 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hnum : (Finset.univ.filter (fun x : {x : PermState // x ∉ c.domSet} => FreshBwdBad c.entries x.1)).card ≤
      (c.entries.length + 1) * 2 ^ 1344 :=
    (card_sub_filter_le (FreshBwdBad c.entries)).trans hcard_all
  have hden : 2 ^ 1599 ≤ Fintype.card {x : PermState // x ∉ c.domSet} :=
    card_compl_ge c.domSet (by
      rw [c.domSet_card]
      exact hlen.trans (Nat.pow_le_pow_right (by decide) (by decide)))
  have hdiv : (((c.entries.length + 1) * 2 ^ 1344 : Nat) : ENNReal) / ((2 ^ 1599 : Nat) : ENNReal) =
      ((2 * (c.entries.length + 1) : Nat) : ENNReal) / 2 ^ 256 := by
    have hne0 : (2 : ENNReal) ^ 1343 ≠ 0 := pow_ne_zero 1343 two_ne_zero
    have hnet : (2 : ENNReal) ^ 1343 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [show (2 : ENNReal) ^ 1599 = 2 ^ 1343 * 2 ^ 256 by rw [← pow_add]]
    rw [show (((c.entries.length + 1 : Nat) : ENNReal) * (2 : ENNReal) ^ 1344) =
        2 ^ 1343 * ((2 * (c.entries.length + 1) : Nat) : ENNReal) by
      push_cast; rw [show (2 : ENNReal) ^ 1344 = 2 ^ 1343 * 2 by rw [pow_succ]]; ring]
    exact ENNReal.mul_div_mul_left _ _ hne0 hnet
  calc ((Finset.univ.filter fun x : {x : PermState // x ∉ c.domSet} => FreshBwdBad c.entries x.1).card : ENNReal) /
        (Fintype.card {x : PermState // x ∉ c.domSet} : ENNReal)
      ≤ (((c.entries.length + 1) * 2 ^ 1344 : Nat) : ENNReal) / ((2 ^ 1599 : Nat) : ENNReal) :=
          ENNReal.div_le_div (Nat.cast_le.mpr hnum) (Nat.cast_le.mpr hden)
    _ = ((2 * (c.entries.length + 1) : Nat) : ENNReal) / 2 ^ 256 := hdiv

theorem perm_bad_bound_from_log (comp : Compression) {α : Type}
    (computation : OracleComp World α) (budget : Nat)
    (bounded : PublicQueryBound computation budget) (c : PermLog)
    (hgood : ¬ PermBad c) (hW : c.entries.length + budget ≤ 2 ^ 122) :
    (prEvent ((fun result => PermBad result.2) <$> permRun comp computation c)) ≤
      ∑ step ∈ Finset.range budget, ((2 * (c.entries.length + step + 1) : Nat) : ENNReal) / 2 ^ 256 := by
  classical
  induction computation using OracleComp.inductionOn generalizing budget c with
  | pure v =>
    rw [permRun_pure]; simp only [prEvent_pure, hgood, ite_false]; exact zero_le
  | query_bind query next ih =>
    change Oracle.callCost query ≤ budget ∧
      (∀ answer, PublicQueryBound (next answer) (budget - Oracle.callCost query)) at bounded
    rcases query with coin | publicQuery
    · rw [permRun_private]
      apply prEvent_bind_le_of_forall_le_of_support; intro a _
      exact ih a budget (by simpa [Oracle.callCost] using bounded.2 a) c hgood hW
    · have hpos : 1 ≤ budget := bounded.1
      have htails : ∀ a, PublicQueryBound (next a) (budget - 1) := bounded.2
      have hsum_mono :
          (∑ step ∈ Finset.range (budget - 1), ((2 * (c.entries.length + step + 1) : Nat) : ENNReal) / 2 ^ 256) ≤
          ∑ step ∈ Finset.range budget, ((2 * (c.entries.length + step + 1) : Nat) : ENNReal) / 2 ^ 256 :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.sub_le budget 1))
      have hsum_split :
          ((2 * (c.entries.length + 1) : Nat) : ENNReal) / 2 ^ 256 +
          ∑ step ∈ Finset.range (budget - 1), ((2 * (c.entries.length + 1 + step + 1) : Nat) : ENNReal) / 2 ^ 256 =
          ∑ step ∈ Finset.range budget, ((2 * (c.entries.length + step + 1) : Nat) : ENNReal) / 2 ^ 256 := by
        conv_rhs => rw [show budget = (budget - 1) + 1 from by omega]
        rw [Finset.sum_range_succ']
        simp only [Nat.add_zero]
        rw [add_comm]
        congr 1; apply Finset.sum_congr rfl; intro step _
        rw [show c.entries.length + 1 + step + 1 = c.entries.length + (step + 1) + 1 by omega]
      rcases publicQuery with x | permQuery
      · rw [permRun_compress]
        exact (ih (comp x) (budget - 1) (htails (comp x)) c hgood (by omega)).trans hsum_mono
      · rcases permQuery with x | y
        · cases hget : c.fwdGet x with
          | some y =>
            rw [permRun_fwd_some comp x y next c hget]
            exact (ih y (budget - 1) (htails y) c hgood (by omega)).trans hsum_mono
          | none =>
            have hlt : c.entries.length < 2 ^ PERMUTATION_WIDTH := by
              have : 2 ^ 122 < 2 ^ PERMUTATION_WIDTH := Nat.pow_lt_pow_right (by decide) (by decide)
              omega
            have hx : x ∉ c.domSet := c.fwdGet_none_not_mem hget
            haveI : Nonempty {y : PermState // y ∉ c.rngSet} := by
              have hcard : c.rngSet.card < Fintype.card PermState := by
                rw [c.rngSet_card, card_bitvec_eq]; exact hlt
              obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
              exact ⟨⟨y, hy⟩⟩
            rw [permRun_fwd_none comp x next c hget hlt]
            have hcomb := prEvent_bind_le_prEvent_add_of_support (sampleNotMem c.rngSet)
              (fun y => permRun comp (next y.1) (c.add x y.1 true hx y.2))
              (fun y => FreshFwdBad c.entries y.1)
              (fun result => PermBad result.2)
              (fun y _ hsafe => by
                have hgood' : ¬ PermBad (c.add x y.1 true hx y.2) := by
                  unfold PermBad PermLog.add PermListBad; push Not; exact ⟨hsafe, hgood⟩
                have hih := ih y.1 (budget - 1) (htails y.1) (c.add x y.1 true hx y.2)
                  hgood' (by simp only [PermLog.add, List.length_cons]; omega)
                simpa only [PermLog.add, List.length_cons] using hih)
            exact hcomb.trans ((add_le_add (fresh_fwd_bad_bound c (by omega)) le_rfl).trans_eq hsum_split)
        · cases hget : c.bwdGet y with
          | some x =>
            rw [permRun_bwd_some comp x y next c hget]
            exact (ih x (budget - 1) (htails x) c hgood (by omega)).trans hsum_mono
          | none =>
            have hlt : c.entries.length < 2 ^ PERMUTATION_WIDTH := by
              have : 2 ^ 122 < 2 ^ PERMUTATION_WIDTH := Nat.pow_lt_pow_right (by decide) (by decide)
              omega
            have hy : y ∉ c.rngSet := c.bwdGet_none_not_mem hget
            haveI : Nonempty {x : PermState // x ∉ c.domSet} := by
              have hcard : c.domSet.card < Fintype.card PermState := by
                rw [c.domSet_card, card_bitvec_eq]; exact hlt
              obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
              exact ⟨⟨x, hx⟩⟩
            rw [permRun_bwd_none comp y next c hget hlt]
            have hcomb := prEvent_bind_le_prEvent_add_of_support (sampleNotMem c.domSet)
              (fun x => permRun comp (next x.1) (c.add x.1 y false x.2 hy))
              (fun x => FreshBwdBad c.entries x.1)
              (fun result => PermBad result.2)
              (fun x _ hsafe => by
                have hgood' : ¬ PermBad (c.add x.1 y false x.2 hy) := by
                  unfold PermBad PermLog.add PermListBad; push Not; exact ⟨hsafe, hgood⟩
                have hih := ih x.1 (budget - 1) (htails x.1) (c.add x.1 y false x.2 hy)
                  hgood' (by simp only [PermLog.add, List.length_cons]; omega)
                simpa only [PermLog.add, List.length_cons] using hih)
            exact hcomb.trans ((add_le_add (fresh_bwd_bad_bound c (by omega)) le_rfl).trans_eq hsum_split)

theorem perm_bad_bound (comp : Compression) {α : Type}
    (computation : OracleComp World α) (budget : Nat)
    (hW : budget ≤ 2 ^ 122) (_hpos : 1 ≤ budget)
    (bounded : PublicQueryBound computation budget) :
    (prEvent ((fun result => PermBad result.2) <$> permRun comp computation PermLog.empty)) ≤
      ((4 * (budget * budget) : Nat) : ENNReal) / 2 ^ 256 := by
  have hest := perm_bad_bound_from_log comp computation budget bounded PermLog.empty
    (by simp [PermBad, PermLog.empty, PermListBad]) (by simpa [PermLog.empty] using hW)
  refine hest.trans ?_
  have hsum : (∑ step ∈ Finset.range budget, ((2 * (0 + step + 1) : Nat) : ENNReal) / 2 ^ 256) ≤
      ∑ _step ∈ Finset.range budget, ((4 * budget : Nat) : ENNReal) / 2 ^ 256 := by
    apply Finset.sum_le_sum; intro step hstep
    have hs : step < budget := Finset.mem_range.mp hstep
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _
  refine hsum.trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_div_assoc]
  apply ENNReal.div_le_div_right
  push_cast; ring_nf; exact le_rfl

/-! ### Deterministic Collision Exclusion Under `¬ PermBad` -/

theorem permLog_extends_mem {c₁ c₂ : PermLog} (hext : ∀ e ∈ c₁.entries, e ∈ c₂.entries)
    {x y : PermState} {b : Bool} (h : (x, y, b) ∈ c₁.entries) : (x, y, b) ∈ c₂.entries :=
  hext _ h

theorem permRun_mono (comp : Compression) {α : Type}
    (computation : OracleComp World α) (c₁ : PermLog) (res : α × PermLog)
    (hmem : res ∈ support (permRun comp computation c₁)) :
    ∀ e ∈ c₁.entries, e ∈ res.2.entries := by
  induction computation using OracleComp.inductionOn generalizing c₁ res with
  | pure v =>
    rw [permRun_pure, support_pure, Set.mem_singleton_iff] at hmem
    subst res; exact fun _ h => h
  | query_bind query next ih =>
    rcases query with coin | publicQuery
    · rw [permRun_private, mem_support_bind_iff] at hmem
      obtain ⟨a, _, ha⟩ := hmem
      exact ih a c₁ res ha
    · rcases publicQuery with x | permQuery
      · rw [permRun_compress] at hmem
        exact ih (comp x) c₁ res hmem
      · rcases permQuery with x | y
        · cases hget : c₁.fwdGet x with
          | some y =>
            rw [permRun_fwd_some comp x y next c₁ hget] at hmem
            exact ih y c₁ res hmem
          | none =>
            by_cases hlt : c₁.entries.length < 2 ^ PERMUTATION_WIDTH
            · haveI : Nonempty {y : PermState // y ∉ c₁.rngSet} := by
                have hcard : c₁.rngSet.card < Fintype.card PermState := by
                  rw [c₁.rngSet_card, card_bitvec_eq]; exact hlt
                obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
                exact ⟨⟨y, hy⟩⟩
              rw [permRun_fwd_none comp x next c₁ hget hlt, mem_support_bind_iff] at hmem
              obtain ⟨y, _, hy⟩ := hmem
              intro e he
              exact ih y.1 (c₁.add x y.1 true (c₁.fwdGet_none_not_mem hget) y.2) res hy e (List.mem_cons_of_mem _ he)
            · rw [permRun_fwd_full comp x next c₁ hget hlt] at hmem
              exact ih (0 : PermState) c₁ res hmem
        · cases hget : c₁.bwdGet y with
          | some x =>
            rw [permRun_bwd_some comp x y next c₁ hget] at hmem
            exact ih x c₁ res hmem
          | none =>
            by_cases hlt : c₁.entries.length < 2 ^ PERMUTATION_WIDTH
            · haveI : Nonempty {x : PermState // x ∉ c₁.domSet} := by
                have hcard : c₁.domSet.card < Fintype.card PermState := by
                  rw [c₁.domSet_card, card_bitvec_eq]; exact hlt
                obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
                exact ⟨⟨x, hx⟩⟩
              rw [permRun_bwd_none comp y next c₁ hget hlt, mem_support_bind_iff] at hmem
              obtain ⟨x, _, hx⟩ := hmem
              intro e he
              exact ih x.1 (c₁.add x.1 y false x.2 (c₁.bwdGet_none_not_mem hget)) res hx e (List.mem_cons_of_mem _ he)
            · rw [permRun_bwd_full comp y next c₁ hget hlt] at hmem
              exact ih (0 : PermState) c₁ res hmem

private theorem permList_initCap_isFwd {L : List (PermState × PermState × Bool)}
    (hgood : ¬ PermListBad L) {x y : PermState} {b : Bool}
    (hm : (x, y, b) ∈ L) (hi : isInitCap (cap576 x)) : b = true := by
  induction L with
  | nil => simp at hm
  | cons e rest ih =>
    rcases e with ⟨a, z, bf⟩
    cases bf with
    | true =>
      have ⟨_, hrest⟩ : ¬ FreshFwdBad rest z ∧ ¬ PermListBad rest := by
        simpa [PermListBad] using hgood
      rcases List.mem_cons.mp hm with hEq | hr
      · cases hEq; rfl
      · exact ih hrest hr
    | false =>
      have ⟨hbad, hrest⟩ : ¬ FreshBwdBad rest a ∧ ¬ PermListBad rest := by
        simpa [PermListBad] using hgood
      rcases List.mem_cons.mp hm with hEq | hr
      · cases hEq; exact (hbad (Or.inl hi)).elim
      · exact ih hrest hr

private theorem permList_chained_isFwd {L : List (PermState × PermState × Bool)}
    (hgood : ¬ PermListBad L) {x1 y1 x2 y2 : PermState} {b2 : Bool}
    (h1 : (x1, y1, true) ∈ L) (h2 : (x2, y2, b2) ∈ L)
    (hcap : cap576 x2 = cap576 y1) : b2 = true := by
  induction L with
  | nil => simp at h1
  | cons e rest ih =>
    rcases e with ⟨a, z, bf⟩
    cases bf with
    | true =>
      have ⟨hbad, hrest⟩ : ¬ FreshFwdBad rest z ∧ ¬ PermListBad rest := by
        simpa [PermListBad] using hgood
      rcases List.mem_cons.mp h1 with hEq1 | hr1 <;> rcases List.mem_cons.mp h2 with hEq2 | hr2
      · cases hEq2; rfl
      · cases hEq1
        exact (hbad (Or.inr ⟨(x2, y2, b2), hr2, Or.inr (Or.inl hcap.symm)⟩)).elim
      · cases hEq2; rfl
      · exact ih hrest hr1 hr2
    | false =>
      have ⟨hbad, hrest⟩ : ¬ FreshBwdBad rest a ∧ ¬ PermListBad rest := by
        simpa [PermListBad] using hgood
      rcases List.mem_cons.mp h1 with hEq1 | hr1
      · cases hEq1
      · rcases List.mem_cons.mp h2 with hEq2 | hr2
        · cases hEq2
          exact (hbad (Or.inr ⟨(x1, y1, true), hr1, hcap⟩)).elim
        · exact ih hrest hr1 hr2

private theorem permList_fwd_out256_inj {L : List (PermState × PermState × Bool)}
    (hgood : ¬ PermListBad L) {x1 y1 x2 y2 : PermState}
    (h1 : (x1, y1, true) ∈ L) (h2 : (x2, y2, true) ∈ L)
    (hout : out256 y1 = out256 y2) : x1 = x2 := by
  induction L with
  | nil => simp at h1
  | cons e rest ih =>
    rcases e with ⟨a, z, bf⟩
    cases bf with
    | true =>
      have ⟨hbad, hrest⟩ : ¬ FreshFwdBad rest z ∧ ¬ PermListBad rest := by
        simpa [PermListBad] using hgood
      rcases List.mem_cons.mp h1 with hEq1 | hr1 <;> rcases List.mem_cons.mp h2 with hEq2 | hr2
      · cases hEq1; cases hEq2; rfl
      · cases hEq1; exact (hbad (Or.inr ⟨(x2, y2, true), hr2, Or.inr (Or.inr hout)⟩)).elim
      · cases hEq2; exact (hbad (Or.inr ⟨(x1, y1, true), hr1, Or.inr (Or.inr hout.symm)⟩)).elim
      · exact ih hrest hr1 hr2
    | false =>
      have ⟨_, hrest⟩ : ¬ FreshBwdBad rest a ∧ ¬ PermListBad rest := by
        simpa [PermListBad] using hgood
      rcases List.mem_cons.mp h1 with hEq1 | hr1
      · cases hEq1
      · rcases List.mem_cons.mp h2 with hEq2 | hr2
        · cases hEq2
        · exact ih hrest hr1 hr2

private theorem permList_fwd_cap576_inj {L : List (PermState × PermState × Bool)}
    (hgood : ¬ PermListBad L) {x1 y1 x2 y2 : PermState}
    (h1 : (x1, y1, true) ∈ L) (h2 : (x2, y2, true) ∈ L)
    (hcap : cap576 y1 = cap576 y2) : x1 = x2 := by
  induction L with
  | nil => simp at h1
  | cons e rest ih =>
    rcases e with ⟨a, z, bf⟩
    cases bf with
    | true =>
      have ⟨hbad, hrest⟩ : ¬ FreshFwdBad rest z ∧ ¬ PermListBad rest := by
        simpa [PermListBad] using hgood
      rcases List.mem_cons.mp h1 with hEq1 | hr1 <;> rcases List.mem_cons.mp h2 with hEq2 | hr2
      · cases hEq1; cases hEq2; rfl
      · cases hEq1; exact (hbad (Or.inr ⟨(x2, y2, true), hr2, Or.inl hcap⟩)).elim
      · cases hEq2; exact (hbad (Or.inr ⟨(x1, y1, true), hr1, Or.inl hcap.symm⟩)).elim
      · exact ih hrest hr1 hr2
    | false =>
      have ⟨_, hrest⟩ : ¬ FreshBwdBad rest a ∧ ¬ PermListBad rest := by
        simpa [PermListBad] using hgood
      rcases List.mem_cons.mp h1 with hEq1 | hr1
      · cases hEq1
      · rcases List.mem_cons.mp h2 with hEq2 | hr2
        · cases hEq2
        · exact ih hrest hr1 hr2

/-- Under `¬ PermBad c`, any two cached 4-ary cap queries at level `l < 4` with equal
256-bit output MUST have all 4 children equal! -/
theorem permLog_cap4_inj {c : PermLog} (hgood : ¬ PermBad c) {l : Nat} (hl : l < 4)
    {a0 a1 a2 a3 b0 b1 b2 b3 : Digest} {ya yb : PermState} {ba bb : Bool}
    (ha : (cap4Input l a0 a1 a2 a3, ya, ba) ∈ c.entries)
    (hb : (cap4Input l b0 b1 b2 b3, yb, bb) ∈ c.entries)
    (hout : out256 ya = out256 yb) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
  have hi : isInitCap (capInitTag (0x10 + l)) := by
    unfold isInitCap; interval_cases l <;> simp
  have hba : ba = true := permList_initCap_isFwd hgood ha (by rw [cap576_cap4Input]; exact hi)
  have hbb : bb = true := permList_initCap_isFwd hgood hb (by rw [cap576_cap4Input]; exact hi)
  subst hba; subst hbb
  exact cap4Input_inj (permList_fwd_out256_inj hgood ha hb hout)

/-- Under `¬ PermBad c`, any two cached 2-call overwrite-mode leaf sponges with equal
256-bit `eHash` output MUST have identical 2048-bit entries! -/
theorem permLog_leafSponge_inj {c : PermLog} (hgood : ¬ PermBad c)
    {e1 e2 : Entry} {s1a s2a s1b s2b : PermState} {b1a b2a b1b b2b : Bool}
    (h1a : (leafPermIn0 e1, s1a, b1a) ∈ c.entries)
    (h2a : (leafPermIn1 s1a e1, s2a, b2a) ∈ c.entries)
    (h1b : (leafPermIn0 e2, s1b, b1b) ∈ c.entries)
    (h2b : (leafPermIn1 s1b e2, s2b, b2b) ∈ c.entries)
    (hout : out256 s2a = out256 s2b) :
    e1 = e2 := by
  have hi : isInitCap (capInitTag 1) := Or.inl rfl
  have hb1a : b1a = true := permList_initCap_isFwd hgood h1a (by rw [cap576_leafPermIn0]; exact hi)
  have hb1b : b1b = true := permList_initCap_isFwd hgood h1b (by rw [cap576_leafPermIn0]; exact hi)
  subst hb1a; subst hb1b
  have hb2a : b2a = true := permList_chained_isFwd hgood h1a h2a (cap576_leafPermIn1 s1a e1)
  have hb2b : b2b = true := permList_chained_isFwd hgood h1b h2b (cap576_leafPermIn1 s1b e2)
  subst hb2a; subst hb2b
  have hx2 : leafPermIn1 s1a e1 = leafPermIn1 s1b e2 := permList_fwd_out256_inj hgood h2a h2b hout
  have hhi : e1.extractLsb' 1024 1024 = e2.extractLsb' 1024 1024 := by
    have := congrArg rate1024 hx2
    simpa [rate1024_leafPermIn1] using this
  have hcap1 : cap576 s1a = cap576 s1b := by
    have := congrArg cap576 hx2
    simpa [cap576_leafPermIn1] using this
  have hx1 : leafPermIn0 e1 = leafPermIn0 e2 := permList_fwd_cap576_inj hgood h1a h1b hcap1
  have hlo : e1.extractLsb' 0 1024 = e2.extractLsb' 0 1024 := by
    have := congrArg rate1024 hx1
    simpa [rate1024_leafPermIn0] using this
  exact entry_eq_of_halves hlo hhi

end CommitGolfCandidate
