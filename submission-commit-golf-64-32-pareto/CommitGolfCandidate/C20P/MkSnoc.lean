import CommitGolfCandidate.C20P.Front

/-! # C20-P. Adding one group to the exact marks (pure). -/
namespace C20P
open GradedParent.P93 GradedTwoPermutation.Sampling GradedParent
set_option autoImplicit false

/-- The six nodes the mark loop writes for group `G` (512 ≤ G < 1024). -/
def hitN (G n : Nat) : Bool :=
  n = G || n = G / 2 || n = G / 4 || n = 32 + (G / 4 - 128) / 6 || n = 16 + (G / 4 - 128) / 30 || n = 1

theorem any_or' {α : Type} (l : List α) (p q : α → Bool) :
    l.any (fun x => p x || q x) = (l.any p || l.any q) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons, ih]
    cases p a <;> cases q a <;> cases l.any p <;> cases l.any q <;> rfl

theorem any_congr' {α : Type} (l : List α) (p q : α → Bool) (h : ∀ x ∈ l, p x = q x) :
    l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem cim_snoc (gs : List Nat) (G n h : Nat) :
    capIsMarked (gs ++ [G]) n h = (capIsMarked gs n h || G / 2 ^ h == n) := by
  simp [capIsMarked, List.any_append]

theorem tm_snoc (gs : List Nat) (G j : Nat) (a : 512 ≤ G) (b : G < 1024) (hj : j < 22) :
    tMarked (gs ++ [G]) j = (tMarked gs j || decide ((G / 4 - 128) / 6 = j)) := by
  unfold tMarked
  have e : ((tChildren j).any fun c => capIsMarked (gs ++ [G]) (128 + c) 2) =
      (((tChildren j).any fun c => capIsMarked gs (128 + c) 2) ||
        (tChildren j).any fun c => G / 2 ^ 2 == 128 + c) := by
    simp only [cim_snoc, any_or']
  rw [e]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, beq_iff_eq, decide_eq_true_eq, tChildren, List.mem_filter,
    List.mem_range']
  constructor
  · rintro ⟨c, ⟨⟨i, hi, rfl⟩, hc⟩, e⟩
    norm_num at e hc ⊢; omega
  · intro h
    refine ⟨G / 4 - 128, ⟨⟨G / 4 - 128 - 6 * j, by omega, by omega⟩, (by first | omega | (simp only [decide_eq_true_eq]; omega))⟩, by norm_num; omega⟩

theorem um_snoc (gs : List Nat) (G k : Nat) (a : 512 ≤ G) (b : G < 1024) (hk : k < 5) :
    uMarked (gs ++ [G]) k = (uMarked gs k || decide ((G / 4 - 128) / 30 = k)) := by
  unfold uMarked
  have e : ((uChildren k).any fun j => tMarked (gs ++ [G]) j) =
      (((uChildren k).any fun j => tMarked gs j) ||
        (uChildren k).any fun j => decide ((G / 4 - 128) / 6 = j)) := by
    rw [← any_or']
    apply any_congr'
    intro j hj
    have : j < 22 := by unfold uChildren at hj; simp at hj; omega
    exact tm_snoc gs G j a b this
  rw [e]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, decide_eq_true_eq, uChildren, List.mem_filter, List.mem_range']
  constructor
  · rintro ⟨j, ⟨⟨i, hi, rfl⟩, hc⟩, e⟩
    simp at hc; omega
  · intro h
    refine ⟨(G / 4 - 128) / 6, ⟨⟨(G / 4 - 128) / 6 - 5 * k, by omega, by omega⟩, (by first | omega | (simp only [decide_eq_true_eq]; omega))⟩, rfl⟩

theorem mk_snoc (gs : List Nat) (G n : Nat) (a : 512 ≤ G) (b : G < 1024) (hn : n < 1024) :
    mk (gs ++ [G]) n = (mk gs n || hitN G n) := by
  unfold mk hitN
  by_cases h1 : n = 1
  · subst h1; simp
  by_cases hU : 16 ≤ n ∧ n < 21
  · rw [if_neg h1, if_pos hU, if_neg h1, if_pos hU, um_snoc gs G _ a b (by omega)]
    congr 1
    apply Bool.eq_iff_iff.mpr; simp; omega
  by_cases hT : 32 ≤ n ∧ n < 54
  · rw [if_neg h1, if_neg hU, if_pos hT, if_neg h1, if_neg hU, if_pos hT, tm_snoc gs G _ a b (by omega)]
    congr 1
    apply Bool.eq_iff_iff.mpr; simp; omega
  by_cases h2 : 128 ≤ n ∧ n < 256
  · rw [if_neg h1, if_neg hU, if_neg hT, if_pos h2, if_neg h1, if_neg hU, if_neg hT, if_pos h2, cim_snoc]
    congr 1
    apply Bool.eq_iff_iff.mpr; simp; omega
  by_cases h3 : 256 ≤ n ∧ n < 512
  · rw [if_neg h1, if_neg hU, if_neg hT, if_neg h2, if_pos h3, if_neg h1, if_neg hU, if_neg hT, if_neg h2,
      if_pos h3, cim_snoc]
    congr 1
    apply Bool.eq_iff_iff.mpr; simp; omega
  by_cases h4 : 512 ≤ n ∧ n < 1024
  · rw [if_neg h1, if_neg hU, if_neg hT, if_neg h2, if_neg h3, if_pos h4, if_neg h1, if_neg hU, if_neg hT,
      if_neg h2, if_neg h3, if_pos h4, cim_snoc]
    congr 1
    apply Bool.eq_iff_iff.mpr; simp; omega
  · rw [if_neg h1, if_neg hU, if_neg hT, if_neg h2, if_neg h3, if_neg h4, if_neg h1, if_neg hU, if_neg hT,
      if_neg h2, if_neg h3, if_neg h4]
    symm; simp; omega

theorem mk_nil (n : Nat) : mk [] n = false := by
  unfold mk; split_ifs <;> simp [uMarked, tMarked, capIsMarked, List.any_eq_false] <;> rfl

end C20P
