import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # C2-L standalone: adaptive survival in a lazily sampled random-function model

STANDALONE MODEL, not the official `OracleComp`/`compressionRun` semantics.

`Prog K V F G` is an arbitrary adaptive classical program tree with
* uniform private coins on `Fin (n+1)` (free, as in the official `unifSpec`),
* calls to a fixed deterministic function `F → G` (the fixed permutation, either direction),
* queries to a random function `K → V`, answered lazily from a cache: a cached key returns
  its stored reply, a fresh key receives a uniform reply that is recorded at the head of the
  cache (newest first).

`prob ans E P L` is the exact probability that the terminal cache satisfies `E`, starting
from cache `L`. `Bounded P m` is the official structural public-query bound: each random-function
or fixed-function call costs one, private coins cost nothing.

`survival_lower_bound` is the generic adaptive cumulative-hazard theorem: a predictable local
hazard `p`, bounded by the increment of a cache potential `Ψ`, plus a static bound `Ψ ≤ M(|L|)`
on safe caches, give `exp(Ψ L - M(|L| + m)) ≤ Pr[safe terminal cache]` for every adaptive program.
No independence of class allocations and no fixed query schedule is assumed. -/

namespace C2L
open Finset

inductive Prog (K V F G : Type) : Type where
  | done : Prog K V F G
  | coin (n : ℕ) (next : Fin (n + 1) → Prog K V F G) : Prog K V F G
  | fixed (input : F) (next : G → Prog K V F G) : Prog K V F G
  | query (key : K) (next : V → Prog K V F G) : Prog K V F G

variable {K V F G : Type} [DecidableEq K]

/-- Cache lookup; the cache is newest first. -/
def lookup : List (K × V) → K → Option V
  | [], _ => none
  | (a, v) :: L, x => if a = x then some v else lookup L x

theorem lookup_none_iff (L : List (K × V)) (x : K) : lookup L x = none ↔ x ∉ L.map Prod.fst := by
  induction L with
  | nil => simp [lookup]
  | cons p L ih =>
    obtain ⟨a, v⟩ := p
    by_cases h : a = x
    · simp [lookup, h]
    · simp only [lookup, h, ite_false, ih, List.map_cons, List.mem_cons, not_or]
      exact ⟨fun hx => ⟨fun e => h e.symm, hx⟩, fun hx => hx.2⟩

/-- Official structural public-query bound (callCost 1 for public calls, 0 for coins). -/
def Bounded : Prog K V F G → ℕ → Prop
  | .done, _ => True
  | .coin _ next, m => ∀ i, Bounded (next i) m
  | .fixed _ next, m => 1 ≤ m ∧ ∀ g, Bounded (next g) (m - 1)
  | .query _ next, m => 1 ≤ m ∧ ∀ v, Bounded (next v) (m - 1)

variable [Fintype V]

open Classical in
/-- Exact probability that the terminal cache satisfies `E` (lazy sampling). -/
noncomputable def prob (ans : F → G) (E : List (K × V) → Prop) : Prog K V F G → List (K × V) → ℝ
  | .done, L => if E L then 1 else 0
  | .coin n next, L => (∑ i : Fin (n + 1), prob ans E (next i) L) / (n + 1)
  | .fixed a next, L => prob ans E (next (ans a)) L
  | .query x next, L =>
    match lookup L x with
    | some v => prob ans E (next v) L
    | none => (∑ v : V, prob ans E (next v) ((x, v) :: L)) / Fintype.card V

theorem prob_nonneg (ans : F → G) (E : List (K × V) → Prop) (P : Prog K V F G) (L : List (K × V)) :
    0 ≤ prob ans E P L := by
  induction P generalizing L with
  | done => unfold prob; split <;> norm_num
  | coin n next ih =>
    unfold prob
    exact div_nonneg (sum_nonneg fun i _ => ih i L) (by positivity)
  | fixed a next ih => unfold prob; exact ih _ L
  | query x next ih =>
    unfold prob
    split
    · exact ih _ L
    · exact div_nonneg (sum_nonneg fun v _ => ih v _) (by positivity)

theorem prob_mono (ans : F → G) {E E' : List (K × V) → Prop} (sub : ∀ L, E L → E' L)
    (P : Prog K V F G) (L : List (K × V)) : prob ans E P L ≤ prob ans E' P L := by
  induction P generalizing L with
  | done =>
    unfold prob
    by_cases h : E L
    · simp [h, sub L h]
    · simp only [h, ite_false]; split <;> norm_num
  | coin n next ih =>
    unfold prob
    exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => ih i L) (by positivity)
  | fixed a next ih => unfold prob; exact ih _ L
  | query x next ih =>
    unfold prob
    split
    · exact ih _ L
    · exact div_le_div_of_nonneg_right (sum_le_sum fun v _ => ih v _) (by positivity)

/-- Complementary events have complementary probabilities (total mass one). -/
theorem prob_compl [Nonempty V] (ans : F → G) (E : List (K × V) → Prop) (P : Prog K V F G)
    (L : List (K × V)) : prob ans (fun L => ¬ E L) P L = 1 - prob ans E P L := by
  induction P generalizing L with
  | done =>
    unfold prob
    by_cases h : E L <;> simp [h]
  | coin n next ih =>
    unfold prob
    simp only [ih]
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    push_cast
    ring
  | fixed a next ih => unfold prob; exact ih _ L
  | query x next ih =>
    unfold prob
    split
    · exact ih _ L
    · simp only [ih]
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
      have : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      field_simp

/-- Local drift of the exponential compensator. Proof body copied verbatim from the C2 draft
`C2AdaptiveArithmetic.compensator_drift` (which elaborates unchanged under Lean 4.36.0). -/
theorem compensator_drift {p survival : ℝ} (nonneg : 0 ≤ p) (half : p ≤ 1/2)
    (survives : 1-p ≤ survival) : 1 ≤ survival * Real.exp (p + p^2) := by
  have tnonneg : 0 ≤ p + p ^ 2 := by positivity
  have quad := Real.quadratic_le_exp_of_nonneg tnonneg
  have cubic : p + p ^ 2 + p ^ 3 ≤ 1 := by
    nlinarith [mul_nonneg nonneg (sub_nonneg.mpr half),
      mul_nonneg (mul_nonneg nonneg nonneg) (sub_nonneg.mpr half)]
  have poly : 1 ≤ (1 - p) * (1 + (p + p ^ 2) + (p + p ^ 2) ^ 2 / 2) := by
    have expand : (1 - p) * (1 + (p + p ^ 2) + (p + p ^ 2) ^ 2 / 2) - 1 =
        p ^ 2 / 2 * (1 - p - p ^ 2 - p ^ 3) := by ring
    have slack : 0 ≤ p ^ 2 / 2 * (1 - p - p ^ 2 - p ^ 3) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  have drift : 1 ≤ (1-p) * Real.exp (p+p^2) :=
    poly.trans (mul_le_mul_of_nonneg_left quad (by linarith))
  exact drift.trans (mul_le_mul_of_nonneg_right survives (Real.exp_pos _).le)

open Classical

/-- Hypotheses of the generic adaptive survival theorem, for a safety predicate on caches,
a potential `Ψ`, a predictable local hazard `p` (a function of the old cache and the fresh key
only, never of the sampled reply), a static potential bound `M`, and a fresh-key horizon `Nmax`. -/
structure HazardSystem (K V : Type) [DecidableEq K] [Fintype V] where
  Safe : List (K × V) → Prop
  Ψ : List (K × V) → ℝ
  p : List (K × V) → K → ℝ
  M : ℕ → ℝ
  Nmax : ℕ
  /-- The fraction of fresh replies that leave the safe region is at most the hazard. -/
  hazard : ∀ L x, Safe L → x ∉ L.map Prod.fst → L.length < Nmax →
    ((univ.filter fun v : V => ¬ Safe ((x, v) :: L)).card : ℝ) ≤ p L x * Fintype.card V
  /-- On every safe extension the potential grows by at least `p + p²`. -/
  increment : ∀ L x v, Safe L → x ∉ L.map Prod.fst → L.length < Nmax → Safe ((x, v) :: L) →
    Ψ L + p L x + (p L x)^2 ≤ Ψ ((x, v) :: L)
  hazard_range : ∀ L x, Safe L → x ∉ L.map Prod.fst → L.length < Nmax → 0 ≤ p L x ∧ p L x ≤ 1/2
  static : ∀ L, Safe L → L.length ≤ Nmax → Ψ L ≤ M L.length
  M_mono : ∀ a b, a ≤ b → M a ≤ M b

/-- **Generic adaptive survival theorem** (normalized-survival / exponential-compensator form),
by structural induction over an arbitrary adaptive program: coins, fixed-function calls and
cache hits carry zero hazard; each fresh reply pays its predictable hazard. -/
theorem survival_lower_bound [Nonempty V] (S : HazardSystem K V) (ans : F → G) (P : Prog K V F G) :
    ∀ (L : List (K × V)) (m : ℕ), S.Safe L → Bounded P m → L.length + m ≤ S.Nmax →
      Real.exp (S.Ψ L - S.M (L.length + m)) ≤ prob ans S.Safe P L := by
  induction P with
  | done =>
    intro L m safe _ room
    unfold prob
    simp only [safe, ite_true, Real.exp_le_one_iff, sub_nonpos]
    exact (S.static L safe (by omega)).trans (S.M_mono _ _ (by omega))
  | coin n next ih =>
    intro L m safe bound room
    unfold prob
    rw [le_div_iff₀ (by positivity)]
    calc Real.exp (S.Ψ L - S.M (L.length + m)) * (n + 1)
        = ∑ _i : Fin (n + 1), Real.exp (S.Ψ L - S.M (L.length + m)) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ ∑ i : Fin (n + 1), prob ans S.Safe (next i) L :=
          sum_le_sum fun i _ => ih i L m safe (bound i) room
  | fixed a next ih =>
    intro L m safe bound room
    unfold prob
    obtain ⟨pos, rest⟩ := bound
    refine le_trans ?_ (ih (ans a) L (m - 1) safe (rest _) (by omega))
    exact Real.exp_le_exp.mpr (sub_le_sub_left (S.M_mono _ _ (by omega)) _)
  | query x next ih =>
    intro L m safe bound room
    obtain ⟨pos, rest⟩ := bound
    unfold prob
    split
    · rename_i v _
      refine le_trans ?_ (ih v L (m - 1) safe (rest v) (by omega))
      exact Real.exp_le_exp.mpr (sub_le_sub_left (S.M_mono _ _ (by omega)) _)
    · rename_i fresh
      have notMem : x ∉ L.map Prod.fst := (lookup_none_iff L x).mp fresh
      have short : L.length < S.Nmax := by omega
      obtain ⟨p0, phalf⟩ := S.hazard_range L x safe notMem short
      set A := Real.exp (S.Ψ L - S.M (L.length + m)) with hA
      set p := S.p L x
      have cardPos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
      -- the safe replies
      set good := univ.filter fun v : V => S.Safe ((x, v) :: L)
      have bad := S.hazard L x safe notMem short
      have split : (good.card : ℝ) + (univ.filter fun v : V => ¬ S.Safe ((x, v) :: L)).card =
          Fintype.card V := by
        have := Finset.card_filter_add_card_filter_not
          (s := (univ : Finset V)) (fun v : V => S.Safe ((x, v) :: L))
        rw [card_univ] at this
        exact_mod_cast this
      have goodLower : (1 - p) * Fintype.card V ≤ good.card := by linarith
      -- every safe reply keeps at least A * exp(p + p^2)
      have each : ∀ v ∈ good, A * Real.exp (p + p^2) ≤ prob ans S.Safe (next v) ((x, v) :: L) := by
        intro v hv
        have sv : S.Safe ((x, v) :: L) := (mem_filter.mp hv).2
        have step := ih v ((x, v) :: L) (m - 1) sv (rest v) (by simp; omega)
        have inc := S.increment L x v safe notMem short sv
        have len : ((x, v) :: L).length + (m - 1) = L.length + m := by simp; omega
        rw [len] at step
        refine le_trans ?_ step
        rw [hA, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      have sumLower : (good.card : ℝ) * (A * Real.exp (p + p^2)) ≤
          ∑ v : V, prob ans S.Safe (next v) ((x, v) :: L) := by
        calc (good.card : ℝ) * (A * Real.exp (p + p^2))
            = ∑ _v ∈ good, A * Real.exp (p + p^2) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ ∑ v ∈ good, prob ans S.Safe (next v) ((x, v) :: L) := sum_le_sum each
          _ ≤ ∑ v : V, prob ans S.Safe (next v) ((x, v) :: L) :=
              sum_le_sum_of_subset_of_nonneg (subset_univ _)
                (fun v _ _ => prob_nonneg ans S.Safe (next v) _)
      rw [le_div_iff₀ cardPos]
      have Apos : 0 ≤ A := (Real.exp_pos _).le
      have drift := compensator_drift (survival := (good.card : ℝ) / Fintype.card V) p0 phalf
        (by rw [le_div_iff₀ cardPos]; exact goodLower)
      have key : A * Fintype.card V ≤ (good.card : ℝ) * (A * Real.exp (p + p^2)) := by
        have := mul_le_mul_of_nonneg_left drift (mul_nonneg Apos cardPos.le)
        rw [mul_one] at this
        calc A * Fintype.card V ≤ A * Fintype.card V *
              ((good.card : ℝ) / Fintype.card V * Real.exp (p + p^2)) := this
          _ = (good.card : ℝ) * (A * Real.exp (p + p^2)) := by field_simp
      exact key.trans sumLower

/-- Consequence for a bad terminal event contained in the unsafe region. -/
theorem bad_event_bound [Nonempty V] (S : HazardSystem K V) (ans : F → G) (P : Prog K V F G)
    (Bad : List (K × V) → Prop) (badUnsafe : ∀ L, Bad L → ¬ S.Safe L)
    (m : ℕ) (safe0 : S.Safe []) (bound : Bounded P m) (room : m ≤ S.Nmax) (psi0 : S.Ψ [] = 0) :
    prob ans Bad P [] ≤ 1 - Real.exp (- S.M m) := by
  have surv := survival_lower_bound S ans P [] m safe0 bound (by simpa using room)
  simp only [List.length_nil, zero_add, psi0, zero_sub] at surv
  have compl := prob_compl ans S.Safe P []
  have mono := prob_mono ans (E := Bad) (E' := fun L => ¬ S.Safe L) badUnsafe P []
  linarith

end C2L
