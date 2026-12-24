import CommitGolfCandidate.GradedReference.C2LCore.Survival
import CommitGolfCandidate.GradedReference.C7Tag.Hazard
import CommitGolfCandidate.GradedReference.C2LCore.Analytic
/-! C7 retagged copy of `GradedParent.C2LCore.Tree` (C3, verbatim except: module and namespace
renamed under `C2.T.T`/`C3G.T.T`, and in `Formats` the tag constants set to the ones the frozen C4
images write: first tag `h.val + 10`, continuation tag `h.val + 266` for parent height `h.val + 9`). -/

/-! # C2-L standalone `Tree`: the adaptive graded tree bound

`graded_tree_bound` is the standalone analogue of the C2 interface type `GradedTreeBound`:
for every adaptive program over a lazily sampled random function `BitVec 512 → BitVec 256`
(with free private coins and calls to an arbitrary fixed deterministic function, standing for the
fixed permutation in both directions), with a structural public-query bound `calls ≤ q + 2^32`
and `1 ≤ q ≤ 2^120`, the terminal cache contains a static `GradedTreeWitness` (ordinary U/low-238
collision, global low-240 collision, or same-height complete-chain endpoint low-`b_h` collision)
with probability at most `(811033/819200) · q / 2^120`.

STANDALONE: probability is the exact lazy-sampling semantics `C2L.prob`, not VCVio's
`OracleComp`/`compressionRun`; the event is evaluated on the terminal cache rather than on the
official `recordRows` list. See OPEN_OBLIGATIONS for the transfer. -/
namespace GradedParent.C2.T
open Finset C2L

noncomputable section

/-- The concrete hazard system: safe caches, potential `(1 + 2^-108) Φ`, predictable hazard,
and the static budget `M(n) = (1 + 2^-108) (41/18 + 2^-16) n^2 / 2^240`. -/
def treeSystem : HazardSystem Key State where
  Safe := Safe
  Ψ := fun L => (1 + 1/2^108) * Φ L
  p := hazard
  M := fun n => (1 + 1/2^108) * ((113/49 + 1/2^16) * (n : ℝ)^2 / 2^240)
  Nmax := Nmax
  hazard := fun L x s fresh _ => by
    rw [card_bitvec, Nat.cast_pow, Nat.cast_ofNat]
    exact bad_card s fresh
  increment := fun L x v s fresh short _ => by
    have inc := potential_increment v s fresh
    obtain ⟨p0, psmall⟩ := hazard_small x s short
    have sq : hazard L x ^ 2 ≤ 1/2^108 * hazard L x := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_right psmall p0
    show (1 + 1/2^108) * Φ L + hazard L x + hazard L x ^ 2 ≤ (1 + 1/2^108) * Φ ((x, v) :: L)
    linarith
  hazard_range := fun L x s _ short => by
    obtain ⟨p0, psmall⟩ := hazard_small x s short
    exact ⟨p0, psmall.trans (by norm_num)⟩
  static := fun L s _ => by
    have := potential_static s
    exact mul_le_mul_of_nonneg_left this (by positivity)
  M_mono := fun a c le => by
    have : (a : ℝ)^2 ≤ (c : ℝ)^2 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast le) 2
    gcongr

theorem phi_nil : Φ [] = 0 := by
  simp [Φ, uCount, completeRoots, F, keys, pairs]

/-- **Standalone graded tree bound** (C1 TreeBad, adaptive, all programs). -/
theorem graded_tree_bound {Fx Gx : Type} (perm : Fx → Gx) (P : Prog Key State Fx Gx)
    (q calls : ℕ) (hq1 : 1 ≤ q) (hq2 : q ≤ 2^120) (hc : calls ≤ q + 2^32) (hb : Bounded P calls) :
    prob perm GradedTreeWitness P [] ≤ 811033/819200 * ((q : ℝ) / 2^120) := by
  have room : calls ≤ treeSystem.Nmax := by
    show calls ≤ Nmax
    unfold Nmax; omega
  have bound := bad_event_bound treeSystem perm P GradedTreeWitness
    (fun L w s => safe_noWitness s w) calls trivial hb room (by simp [treeSystem, phi_nil])
  have tail := tree_tail q calls hq1 hq2 hc
  exact bound.trans tail

/-- The tree share stays strictly inside the `255/256` C1 allocation. -/
theorem graded_tree_bound_255 {Fx Gx : Type} (perm : Fx → Gx) (P : Prog Key State Fx Gx)
    (q calls : ℕ) (hq1 : 1 ≤ q) (hq2 : q ≤ 2^120) (hc : calls ≤ q + 2^32) (hb : Bounded P calls) :
    prob perm GradedTreeWitness P [] ≤ 255/256 * ((q : ℝ) / 2^120) := by
  refine (graded_tree_bound perm P q calls hq1 hq2 hc hb).trans ?_
  have : (0 : ℝ) ≤ (q : ℝ) / 2^120 := by positivity
  have m : ((811033/819200 : ℚ) : ℝ) < ((255/256 : ℚ) : ℝ) := by exact_mod_cast tree_margin
  push_cast at m
  nlinarith

#print axioms graded_tree_bound
#print axioms graded_tree_bound_255
end

end GradedParent.C2.T
