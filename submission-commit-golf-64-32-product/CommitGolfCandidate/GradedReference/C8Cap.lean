import CommitGolfCandidate.GradedReference.C8Setup
import CommitGolfCandidate.GradedReference.C4ProofSize

/-! # C8: the opener's frontier list is the official cap frontier

`flL P` (the frontier nodes the opener's marking pass leaves at words `64…`, in the pre-order
`fsOrder`) equals the pinned leader's `capFrontierNodes groups 1 8` for every list `groups`
with the members of `grpO P`, whenever `P` is non-empty. Hence C4's universal bounds apply:
at most 128 frontier nodes and 5,440 section-B frontier bits. -/

namespace GradedParent.C8
open CommitGolf GradedTwoPermutation.Sampling

set_option autoImplicit false

theorem pow_split {h : Nat} (hh : h ≤ 7) : 2 ^ (8 - h) = 2 * 2 ^ (8 - (h + 1)) := by
  rw [show 8 - h = (8 - (h + 1)) + 1 by omega, pow_succ, mul_comm]

theorem pow_le128 {h : Nat} : 2 ^ (8 - (h + 1)) ≤ 128 :=
  le_trans (Nat.pow_le_pow_right (by norm_num) (show 8 - (h + 1) ≤ 7 by omega)) (by norm_num)

theorem pow_le256 {h : Nat} : 2 ^ (8 - h) ≤ 256 :=
  le_trans (Nat.pow_le_pow_right (by norm_num) (show 8 - h ≤ 8 by omega)) (by norm_num)

/-- The checker-side marks (`C5.capMarked`) agree with the leader's `capIsMarked` at every
cap node, for any list with the same members. -/
theorem marked_eq (G : Finset Nat) (gl : List Nat) (hgl : ∀ x, x ∈ gl ↔ x ∈ G) :
    ∀ h n, h ≤ 8 → 2 ^ (8 - h) ≤ n → n < 2 * 2 ^ (8 - h) → C5.capMarked G n = capIsMarked gl n h
  | 0, n, _, h1, _ => by
    have h256 : 256 ≤ n := by simpa using h1
    rw [C6.cm_leaf G h256]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, capIsMarked, List.any_eq_true, beq_iff_eq, pow_zero, Nat.div_one]
    exact ⟨fun h => ⟨n, (hgl n).2 h, rfl⟩, fun ⟨g, hg, e⟩ => e ▸ (hgl g).1 hg⟩
  | h + 1, n, hh, h1, h2 => by
    have e := pow_split (h := h) (by omega)
    have b1 := pow_le128 (h := h)
    have b0 : 1 ≤ 2 ^ (8 - (h + 1)) := Nat.one_le_two_pow
    rw [C6.cm_int G (by omega) (by omega), cap_marked_children,
      marked_eq G gl hgl h (2 * n) (by omega) (by omega) (by omega),
      marked_eq G gl hgl h (2 * n + 1) (by omega) (by omega) (by omega)]

/-- Below a node with an unmarked parent no node is a frontier node. -/
theorem filter_unmarked (G : Finset Nat) :
    ∀ fuel x, 2 ≤ x → C5.capMarked G (x / 2) = false → (C6.preFrom fuel x).filter (C6.fr G) = []
  | 0, _, _, _ => rfl
  | fuel + 1, x, hx, hp => by
    rw [C6.preFrom]
    split
    · rfl
    · rename_i h512
      have hc : C5.capMarked G (x / 2) = (C5.capMarked G (2 * (x / 2)) || C5.capMarked G (2 * (x / 2) + 1)) :=
        C6.cm_int G (by omega) (by omega)
      have hxm : C5.capMarked G x = false := by
        rcases Nat.even_or_odd' x with ⟨y, rfl | rfl⟩
        · rw [show 2 * y / 2 = y by omega] at hp hc; rw [hp] at hc
          exact (Bool.or_eq_false_iff.mp hc.symm).1
        · rw [show (2 * y + 1) / 2 = y by omega] at hp hc; rw [hp] at hc
          exact (Bool.or_eq_false_iff.mp hc.symm).2
      rw [List.filter_cons, List.filter_append,
        filter_unmarked G fuel (2 * x) (by omega) (by rw [show 2 * x / 2 = x by omega]; exact hxm),
        filter_unmarked G fuel (2 * x + 1) (by omega) (by rw [show (2 * x + 1) / 2 = x by omega]; exact hxm)]
      simp [C6.fr, hp]

/-- **Pre-order frontier = leader frontier** on a subtree whose parent is marked. -/
theorem filter_frontier (G : Finset Nat) (gl : List Nat) (hgl : ∀ x, x ∈ gl ↔ x ∈ G) :
    ∀ h fuel c, h ≤ 7 → h + 1 ≤ fuel → 2 ^ (8 - h) ≤ c → c < 2 * 2 ^ (8 - h) → C5.capMarked G (c / 2) = true →
      (C6.preFrom fuel c).filter (C6.fr G) = capFrontierNodes gl c h := by
  intro h
  induction h with
  | zero =>
    intro fuel c _ hf h1 h2 hp
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have h1' : 256 ≤ c := by simpa using h1
    have h2' : c < 512 := by simpa using h2
    have hm := marked_eq G gl hgl 0 c (by omega) h1 h2
    have e1 : C6.preFrom f (2 * c) = [] := by cases f <;> simp [C6.preFrom]; omega
    have e2 : C6.preFrom f (2 * c + 1) = [] := by cases f <;> simp [C6.preFrom]; omega
    rw [C6.preFrom, ite_eq_right (by omega), e1, e2, List.append_nil]
    show List.filter (C6.fr G) [c] = (if capIsMarked gl c 0 then [] else [c])
    rw [← hm]
    cases hc : C5.capMarked G c <;> simp [C6.fr, hc, hp]
  | succ h ih =>
    intro fuel c hh hf h1 h2 hp
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have e := pow_split (h := h) (by omega)
    have b1 := pow_le128 (h := h)
    have b0 : 1 ≤ 2 ^ (8 - (h + 1)) := Nat.one_le_two_pow
    have hm := marked_eq G gl hgl (h + 1) c (by omega) h1 h2
    rw [C6.preFrom, ite_eq_right (by omega), List.filter_cons, List.filter_append]
    show _ = (if capIsMarked gl c (h + 1) then capFrontierNodes gl (2 * c) h ++ capFrontierNodes gl (2 * c + 1) h
      else [c])
    rw [← hm]
    cases hc : C5.capMarked G c
    · rw [filter_unmarked G f (2 * c) (by omega) (by rw [show 2 * c / 2 = c by omega]; exact hc),
        filter_unmarked G f (2 * c + 1) (by omega) (by rw [show (2 * c + 1) / 2 = c by omega]; exact hc)]
      simp [C6.fr, hc, hp]
    · rw [ih f (2 * c) (by omega) (by omega) (by omega) (by omega) (by rw [show 2 * c / 2 = c by omega]; exact hc),
        ih f (2 * c + 1) (by omega) (by omega) (by omega) (by omega)
          (by rw [show (2 * c + 1) / 2 = c by omega]; exact hc)]
      simp [C6.fr, hc]

theorem fsOrder_split : C6.fsOrder = C6.preFrom 9 2 ++ C6.preFrom 9 3 := rfl

/-- The groups of a non-empty position set mark the cap root. -/
theorem root_marked (P : Positions) (hK : 1 ≤ P.card) (gl : List Nat) (hgl : ∀ x, x ∈ gl ↔ x ∈ grpO P) :
    capIsMarked gl 1 8 = true := by
  have hg : 256 + (posO P 0).val / 2 ^ 16 ∈ grpO P :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
  have hr := grpO_ok P _ hg
  simp only [capIsMarked, List.any_eq_true, beq_iff_eq]
  exact ⟨_, (hgl _).2 hg, by omega⟩

/-- **The opener's frontier list is `capFrontierNodes`.** -/
theorem flL_eq (P : Positions) (hK : 1 ≤ P.card) (gl : List Nat) (hgl : ∀ x, x ∈ gl ↔ x ∈ grpO P) :
    flL P = capFrontierNodes gl 1 8 := by
  have hroot := root_marked P hK gl hgl
  have h1 : C5.capMarked (grpO P) 1 = true := by
    rw [marked_eq (grpO P) gl hgl 8 1 (by norm_num) (by norm_num) (by norm_num)]; exact hroot
  have ht : C6.fsOrder.take 510 = C6.fsOrder := List.take_of_length_le (by rw [C6.fsOrder_spec.1])
  show (C6.fsOrder.take 510).filter (C6.fr (grpO P)) = _
  rw [ht, fsOrder_split, List.filter_append,
    filter_frontier (grpO P) gl hgl 7 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1,
    filter_frontier (grpO P) gl hgl 7 9 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1]
  show _ = (if capIsMarked gl 1 (7 + 1) then capFrontierNodes gl (2 * 1) 7 ++ capFrontierNodes gl (2 * 1 + 1) 7
    else [1])
  rw [ite_eq_left hroot]

/-- The ordered groups list used for the length statements. -/
noncomputable def grpL (P : Positions) : List Nat := (grpO P).toList

theorem grpL_mem (P : Positions) : ∀ x, x ∈ grpL P ↔ x ∈ grpO P := fun _ => Finset.mem_toList

theorem FC_eq (P : Positions) (hK : 1 ≤ P.card) : FC P = (capFrontierNodes (grpL P) 1 8).length := by
  rw [← flL_eq P hK _ (grpL_mem P)]; exact (C7.flPre_length _ _).symm

theorem FC_le128 (P : Positions) (hK : 1 ≤ P.card) : FC P ≤ 128 := by
  rw [FC_eq P hK]; exact C4.frontier_count_le _

end GradedParent.C8
