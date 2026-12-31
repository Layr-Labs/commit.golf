import CommitGolfCandidate.GradedReference.CompressionSampling
import CommitGolfCandidate.GradedReference.TwoPermutationBindingTrace
import CommitGolfCandidate.GradedReference.C7Tag.Tree
/-! C7 retagged copy of `GradedParent.C3GErasure` (C3, verbatim except: module and namespace
renamed under `C2.T.T`/`C3G.T.T`, and in `Formats` the tag constants set to the ones the frozen C4
images write: first tag `h.val + 10`, continuation tag `h.val + 266` for parent height `h.val + 9`). -/

/-! # C3 (O1): exact erasure of the official lazy compression experiment

The official binding reduction samples the compression primitive lazily with
`compressionRun`, keeping a `CompressionCache` (a partial function), forwarding
private `unifSpec` coins and answering both permutation directions with one fixed
permutation (`CompressionROM.compressionHandler`).

This module maps every official computation `program : OracleComp World α` to a
standalone program tree `toProg program : C2L.Prog` and proves that the official
probability of *every* terminal-cache event equals the standalone probability:

* private coin `.inl n` (uniform on `Fin (n+1)`, cost 0)   ↦ `Prog.coin n`;
* compression query `.inr (.inl x)` (cost 1)                 ↦ `Prog.query x`;
* forward permutation `.inr (.inr (.inl x))` (cost 1)        ↦ `Prog.fixed (.inl x)`;
* inverse permutation `.inr (.inr (.inr y))` (cost 1)        ↦ `Prog.fixed (.inr y)`.

The official cache is related to the standalone newest-first list `L` by the exact
cache correspondence `toCache L = (x ↦ C2L.lookup L x)`. This is the only identification
used: an event on the official cache is read on the standalone side as the same
event of `toCache L`. No order-sensitive event is asserted to be order independent.

Nothing here replaces the official semantics: the left-hand sides are the official
`compressionRun` probabilities, unchanged. -/
namespace GradedParent.C3G.T
open CommitGolf OracleComp OracleSpec GradedParent

abbrev PBlock := BitVec PERMUTATION_WIDTH

/-- The fixed permutation, both directions, as one deterministic function. -/
def permAns (p : Perm) : PBlock ⊕ PBlock → PBlock
  | .inl x => p x
  | .inr y => p.symm y

/-- Standalone programs over the official key, reply and permutation types. -/
abbrev WProg := C2L.Prog (BitVec 512) (BitVec 256) (PBlock ⊕ PBlock) PBlock

/-- One official query step. -/
def stepProg : (query : World.Domain) → (World.Range query → WProg) → WProg
  | .inl n, next => .coin n next
  | .inr (.inl x), next => .query x next
  | .inr (.inr (.inl x)), next => .fixed (.inl x) next
  | .inr (.inr (.inr y)), next => .fixed (.inr y) next

/-- Erasure of an official computation to a standalone program tree. The return value
is dropped: the events below depend only on the terminal compression cache. -/
def toProg {α : Type} (program : OracleComp World α) : WProg :=
  OracleComp.recOn program (fun _ => .done) (fun query _ next => stepProg query next)

theorem toProg_pure {α : Type} (value : α) : toProg (pure value : OracleComp World α) = .done := rfl

theorem toProg_query_bind {α : Type} (query : World.Domain)
    (next : World.Range query → OracleComp World α) :
    toProg ((liftM (World.query query) : OracleComp World _) >>= next) =
      stepProg query (fun answer => toProg (next answer)) := rfl

/-- The official structural public-query bound transfers to the standalone `Bounded`. -/
theorem toProg_bounded {α : Type} (program : OracleComp World α) (budget : Nat)
    (bounded : PublicQueryBound program budget) : C2L.Bounded (toProg program) budget := by
  induction program using OracleComp.inductionOn generalizing budget with
  | pure value => trivial
  | query_bind query next ih =>
    change Oracle.callCost query ≤ budget ∧
      (∀ answer, PublicQueryBound (next answer) (budget - Oracle.callCost query)) at bounded
    rw [toProg_query_bind]
    rcases query with n | x | x | y
    · exact fun i => by simpa [Oracle.callCost] using ih i budget (by simpa [Oracle.callCost] using bounded.2 i)
    · exact ⟨bounded.1, fun v => ih v (budget - 1) (bounded.2 v)⟩
    · exact ⟨bounded.1, fun v => ih v (budget - 1) (bounded.2 v)⟩
    · exact ⟨bounded.1, fun v => ih v (budget - 1) (bounded.2 v)⟩

/-- Standalone rows. -/
abbrev Row := BitVec 512 × BitVec 256

/-- The exact cache correspondence: the official cache answers `x` with the first
(newest) binding of `x` in the standalone list. -/
def toCache (L : List Row) : CompressionCache := QueryCache.ofFn fun x => C2L.lookup L x

theorem toCache_apply (L : List Row) (x : BitVec 512) : toCache L x = C2L.lookup L x := rfl

theorem toCache_nil : toCache [] = ∅ := by
  ext x
  rfl

theorem toCache_cons (L : List Row) (x : CompressionSpec.Domain) (v : CompressionSpec.Range x) :
    (toCache L).cacheQuery x v = toCache ((x, v) :: L) := by
  apply QueryCache.ext
  intro y
  by_cases h : y = x
  · subst h
    rw [QueryCache.cacheQuery_self]
    simp only [toCache, QueryCache.ofFn_apply, C2L.lookup]
    exact (ite_eq_left rfl).symm
  · rw [QueryCache.cacheQuery_of_ne _ _ h]
    simp only [toCache, QueryCache.ofFn_apply, C2L.lookup]
    exact (ite_eq_right fun e => h e.symm).symm

/-- `lookup` only returns stored bindings. -/
theorem lookup_mem {L : List Row} {x : BitVec 512} {v : BitVec 256}
    (h : C2L.lookup L x = some v) : (x, v) ∈ L := by
  induction L with
  | nil => simp [C2L.lookup] at h
  | cons p L ih =>
    obtain ⟨a, w⟩ := p
    by_cases e : a = x
    · subst e
      simp only [C2L.lookup, ite_true, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · simp only [C2L.lookup, e, ite_false] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- Averages of nonnegative reals, in `ENNReal`. -/
theorem ofReal_avg {ι : Type} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (c : ℕ) (hc : 0 < c) :
    ENNReal.ofReal ((∑ i, f i) / c) = ∑ i, (c : ENNReal)⁻¹ * ENNReal.ofReal (f i) := by
  rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (hf i) (Nat.cast_nonneg _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hc), ENNReal.ofReal_natCast, div_eq_mul_inv,
    mul_comm]

/-- A private coin is uniform on `Fin (n+1)`. -/
theorem coin_point (n : ℕ) (a : Fin (n + 1)) :
    Pr{let x ← (liftM (unifSpec.query n) : ProbComp (Fin (n + 1)))}[x = a] =
      ((n + 1 : ℕ) : ENNReal)⁻¹ := by
  let : MeasurableSpace (Fin (n + 1)) := ⊤
  rw [prEvent_eq_evalDist_singleton, evalDist_liftM_unifSpec_query,
    ProbabilityTheory.uniformOn_univ_apply_singleton, Fintype.card_fin]

theorem reply_card : Fintype.card (CompressionSpec.Range (0 : BitVec 512)) = 2 ^ 256 := by
  change Fintype.card (BitVec 256) = 2 ^ 256
  simp

/-- **O1 erasure.** For every fixed permutation, every official computation and every
event `E` of the terminal official compression cache, the official lazy-sampling
probability equals the standalone probability of the same event read through the
exact cache correspondence. -/
theorem erasure (p : Perm) {α : Type} (program : OracleComp World α) (E : CompressionCache → Prop)
    (L : List Row) :
    Pr{let result ← compressionRun p program (toCache L)}[E result.2] =
      ENNReal.ofReal (C2L.prob (permAns p) (fun M => E (toCache M)) (toProg program) L) := by
  classical
  induction program using OracleComp.inductionOn generalizing L with
  | pure value =>
    rw [compression_run_pure, prEvent_pure, toProg_pure]
    unfold C2L.prob
    by_cases h : E (toCache L) <;> simp [h]
  | query_bind query next ih =>
    rw [toProg_query_bind]
    rcases query with n | x | x | y
    · -- private coin
      rw [compression_run_private, prEvent_bind_eq_sum_fintype]
      simp only [stepProg]
      unfold C2L.prob
      have cast : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [cast, ofReal_avg _ (fun i => C2L.prob_nonneg _ _ _ _) _ (Nat.succ_pos n)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [coin_point, ih a L]
    · -- compression query
      rw [compression_run_compress]
      simp only [stepProg]
      unfold C2L.prob
      cases h : C2L.lookup L x with
      | some v =>
        have h' : (toCache L).toFn x = some v := h
        rw [h']
        exact ih v L
      | none =>
        have h' : (toCache L).toFn x = none := h
        rw [h']
        simp only
        rw [prEvent_bind_eq_sum_fintype]
        have card : Fintype.card (BitVec 256) = 2 ^ 256 := by simp
        rw [card]
        have cardR : (Fintype.card (CompressionSpec.Range x) : ENNReal) = ((2 ^ 256 : ℕ) : ENNReal) := by
          change ((Fintype.card (BitVec 256) : ℕ) : ENNReal) = _
          rw [card]
        rw [ofReal_avg _ (fun i => C2L.prob_nonneg _ _ _ _) _ (by positivity)]
        refine Finset.sum_congr rfl fun v _ => ?_
        have e : (toCache L).cacheQuery x v = toCache ((x, v) :: L) := toCache_cons L x v
        rw [SampleableType.prEvent_uniformSample_eq_singleton, cardR, e, ih v ((x, v) :: L)]
    · -- forward permutation
      rw [compression_run_permute]
      simp only [stepProg]
      unfold C2L.prob
      exact ih (p x) L
    · -- inverse permutation
      rw [compression_run_inverse]
      simp only [stepProg]
      unfold C2L.prob
      exact ih (p.symm y) L

#print axioms toProg_bounded
#print axioms erasure

end GradedParent.C3G.T
