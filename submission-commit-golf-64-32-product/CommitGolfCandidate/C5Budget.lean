import Mathlib

/-! # C5: corrected checker call accounting and the cap-propagation count

The C4 NEXT_GATE summary stated `90k + 255 ≤ 98k`, which fails for `k < 32`. The intended bound,
`90k + min(255, 8k) ≤ 98k ≤ 100k`, is proved here together with its combinatorial source: the C4
checker marks group nodes `256 + (pos >>> 16)` of the 256-leaf cap tree, propagates marks statically
(`M[n] := M[2n] | M[2n+1]` for `n = 255 .. 1`) and makes one public call per marked internal node.
At most `min(255, 8 · #groups)` internal nodes are marked, and `#groups ≤ k`.

This is a specification-level statement about the program's documented loop structure. The
machine-level fact that the C4 check image makes exactly these calls is obligation O12-X1. -/

namespace CommitGolfCandidate.C5
set_option autoImplicit false

/-- Corrected accounting (coordinator note on C4 NEXT_GATE). -/
theorem corrected_budget (k : Nat) : 90 * k + min 255 (8 * k) ≤ 98 * k ∧ 98 * k ≤ 100 * k := by
  have := Nat.min_le_right 255 (8 * k)
  omega

/-- The uncorrected summary bound holds exactly from `k = 32` on. -/
theorem uncorrected_budget_iff (k : Nat) : 90 * k + 255 ≤ 98 * k ↔ 32 ≤ k := by omega

theorem uncorrected_budget_fails_at_one : ¬ (90 * 1 + 255 ≤ 98 * 1) := by omega

/-- Specification of the propagated marks: internal cap nodes `1 ≤ n < 256` are marked iff a child is;
every other index carries its input mark (membership in the group set). -/
def capMarked (G : Finset Nat) (n : Nat) : Bool :=
  if 1 ≤ n ∧ n < 256 then capMarked G (2 * n) || capMarked G (2 * n + 1) else decide (n ∈ G)
termination_by 512 - n
decreasing_by all_goals omega

/-- The checker's static pass, in program order. -/
def propagateFrom (M : Nat → Bool) : List Nat → Nat → Bool
  | [] => M
  | n :: rest => propagateFrom (Function.update M n (M (2 * n) || M (2 * n + 1))) rest

/-- `[j, j-1, …, 1]`. -/
def descending : Nat → List Nat
  | 0 => []
  | j + 1 => (j + 1) :: descending j

def capPass (M : Nat → Bool) : Nat → Bool := propagateFrom M (descending 255)

set_option maxRecDepth 8192 in
theorem descending_255 : descending 255 = (List.range 255).map (fun i => 255 - i) := by decide

private theorem propagate_correct (G : Finset Nat) :
    ∀ (j : Nat), j < 256 → ∀ (M : Nat → Bool), (∀ n, j < n → M n = capMarked G n) →
      ∀ n, 1 ≤ n → propagateFrom M (descending j) n = capMarked G n := by
  intro j
  induction j with
  | zero =>
    intro _ M agrees n positive
    exact agrees n positive
  | succ j ih =>
    intro small M agrees n positive
    simp only [descending, propagateFrom]
    apply ih (by omega) _ _ n positive
    intro m above
    by_cases here : m = j + 1
    · subst here
      rw [Function.update_self, agrees _ (by omega), agrees _ (by omega)]
      conv_rhs => rw [capMarked]
      rw [ite_eq_left ⟨by omega, small⟩]
    · rw [Function.update_of_ne here]
      exact agrees m (by omega)

/-- The program's pass computes the specification on every internal node. -/
theorem capPass_eq (G : Finset Nat) (n : Nat) (positive : 1 ≤ n) :
    capPass (fun m => decide (m ∈ G)) n = capMarked G n := by
  apply propagate_correct G 255 (by omega) _ _ n positive
  intro m above
  rw [capMarked, ite_eq_right (by omega)]

/-- A marked internal node is a proper ancestor of a marked group. -/
theorem marked_witness (G : Finset Nat) (n : Nat) (positive : 1 ≤ n) (internal : n < 256)
    (marked : capMarked G n = true) : ∃ g ∈ G, ∃ j, 1 ≤ j ∧ g / 2 ^ j = n := by
  rw [capMarked, ite_eq_left ⟨positive, internal⟩, Bool.or_eq_true] at marked
  rcases marked with left | right
  · by_cases deeper : 2 * n < 256
    · obtain ⟨g, member, j, hj, hdiv⟩ := marked_witness G (2 * n) (by omega) deeper left
      refine ⟨g, member, j + 1, by omega, ?_⟩
      rw [pow_succ, ← Nat.div_div_eq_div_mul, hdiv]
      omega
    · rw [capMarked, ite_eq_right (by omega), decide_eq_true_iff] at left
      exact ⟨2 * n, left, 1, le_refl _, by omega⟩
  · by_cases deeper : 2 * n + 1 < 256
    · obtain ⟨g, member, j, hj, hdiv⟩ := marked_witness G (2 * n + 1) (by omega) deeper right
      refine ⟨g, member, j + 1, by omega, ?_⟩
      rw [pow_succ, ← Nat.div_div_eq_div_mul, hdiv]
      omega
    · rw [capMarked, ite_eq_right (by omega), decide_eq_true_iff] at right
      exact ⟨2 * n + 1, right, 1, le_refl _, by omega⟩
termination_by 512 - n
decreasing_by all_goals omega

private theorem ancestor_depth (g n j : Nat) (small : g < 512) (positive : 1 ≤ n) (hdiv : g / 2 ^ j = n) :
    j ≤ 8 := by
  by_contra deep
  have big : 512 ≤ 2 ^ j :=
    (show (512 : Nat) = 2 ^ 9 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
  have : g / 2 ^ j = 0 := Nat.div_eq_of_lt (by omega)
  omega

/-- The marked internal nodes, i.e. the cap-loop calls. -/
def capCalls (G : Finset Nat) : Finset Nat := (Finset.Icc 1 255).filter (fun n => capMarked G n = true)

/-- At most `min(255, 8 · #groups)` internal cap nodes are marked. -/
theorem capCalls_card_le (G : Finset Nat) (groups : ∀ g ∈ G, g < 512) :
    (capCalls G).card ≤ min 255 (8 * G.card) := by
  apply le_min
  · calc (capCalls G).card ≤ (Finset.Icc 1 255).card := Finset.card_filter_le _ _
      _ = 255 := by simp
  · have sub : capCalls G ⊆ (G ×ˢ Finset.Icc 1 8).image (fun p => p.1 / 2 ^ p.2) := by
      intro n member
      simp only [capCalls, Finset.mem_filter, Finset.mem_Icc] at member
      obtain ⟨g, gm, j, hj, hdiv⟩ := marked_witness G n member.1.1 (by omega) member.2
      have := ancestor_depth g n j (groups g gm) member.1.1 hdiv
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists]
      exact ⟨g, j, ⟨gm, hj, this⟩, hdiv⟩
    calc (capCalls G).card ≤ ((G ×ˢ Finset.Icc 1 8).image (fun p => p.1 / 2 ^ p.2)).card :=
          Finset.card_le_card sub
      _ ≤ (G ×ˢ Finset.Icc 1 8).card := Finset.card_image_le
      _ = 8 * G.card := by rw [Finset.card_product]; simp [Nat.mul_comm]

/-- Group nodes of an opening: `256 + (pos >>> 16)`. -/
def groupsOf (positions : Finset Nat) : Finset Nat := positions.image (fun p => 256 + p / 2 ^ 16)

theorem groupsOf_lt (positions : Finset Nat) (domain : ∀ p ∈ positions, p < 2 ^ 24) :
    ∀ g ∈ groupsOf positions, g < 512 := by
  intro g member
  simp only [groupsOf, Finset.mem_image] at member
  obtain ⟨p, pm, rfl⟩ := member
  have := domain p pm
  have : p / 2 ^ 16 < 256 := Nat.div_lt_of_lt_mul (by norm_num; omega)
  omega

/-- Specification-level checker budget: 90 calls per position plus one per propagated internal mark,
computed exactly as the program's static pass, is at most `98k ≤ 100k`. -/
theorem graded_check_calls_spec (positions : Finset Nat) (domain : ∀ p ∈ positions, p < 2 ^ 24) :
    90 * positions.card +
        ((Finset.Icc 1 255).filter (fun n => capPass (fun m => decide (m ∈ groupsOf positions)) n = true)).card
      ≤ 98 * positions.card ∧ 98 * positions.card ≤ 100 * positions.card := by
  have same : (Finset.Icc 1 255).filter
      (fun n => capPass (fun m => decide (m ∈ groupsOf positions)) n = true) = capCalls (groupsOf positions) := by
    unfold capCalls
    apply Finset.filter_congr
    intro n member
    rw [capPass_eq _ n (Finset.mem_Icc.mp member).1]
  rw [same]
  have cap := capCalls_card_le (groupsOf positions) (groupsOf_lt positions domain)
  have groups : (groupsOf positions).card ≤ positions.card := Finset.card_image_le
  have := corrected_budget positions.card
  have : min 255 (8 * (groupsOf positions).card) ≤ min 255 (8 * positions.card) :=
    min_le_min_left _ (by omega)
  omega

end CommitGolfCandidate.C5
