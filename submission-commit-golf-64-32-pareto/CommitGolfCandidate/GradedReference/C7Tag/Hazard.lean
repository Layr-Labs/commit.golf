import CommitGolfCandidate.GradedReference.C7Tag.Potential
/-! C7 retagged copy of `GradedParent.C2LCore.Hazard` (C3, verbatim except: module and namespace
renamed under `C2.T.T`/`C3G.T.T`, and in `Formats` the tag constants set to the ones the frozen C4
images write: first tag `h.val + 10`, continuation tag `h.val + 266` for parent height `h.val + 9`). -/

/-! # C2-L standalone `Hazard`: fibre/union bound for one fresh uniform reply

`bad_card`: from a safe cache `L` and a fresh key `x`, at most `p(L,x) · 2^256` of the `2^256`
possible replies make the cache unsafe. The targets are: prior full outputs (`N`), left halves
of prior keys and of `x` itself (`N+1`), low-238 values of prior `U` replies when `x ∈ U`
(`u · 2^18`), low-240 values of the remaining prior replies (`(N-u) · 2^16` or `N · 2^16`), and,
for each height whose completion `x` predicts, the low-`b_h` endpoints of the `F_h` prior complete
roots (`F_h · 2^(256-b_h)`). -/
namespace GradedParent.C2.T
open Finset

noncomputable section
open Classical

theorem filter_notU_length (L : Cache) :
    (L.filter fun p => !decide (U p.1)).length = L.length - uCount L := by
  have := List.length_eq_length_filter_add (l := L) (fun p => decide (U p.1))
  unfold uCount
  omega

theorem endpoint_target {L : Cache} (s : Safe L) {h : H} {r : Key} {c : State}
    (cr : CompleteChain L h r c) :
    r ∈ completeRoots L h ∧ c = look L (keyAt (look L) h r (k h - 1)) := by
  obtain ⟨fr, f, cv, fin⟩ := cr
  have kp := k_pos h
  obtain ⟨_, agree⟩ := look_covers s cv
  refine ⟨?_, ?_⟩
  · simp only [completeRoots, mem_filter, List.mem_toFinset]
    exact ⟨mem_keys (cv 0 kp), c, fr, f, cv, fin⟩
  · rw [agree _ (by omega), look_eq s (cv (k h - 1) (by omega)), fin]

theorem bad_card {L : Cache} {x : Key} (s : Safe L) (fresh : x ∉ keys L) :
    ((univ.filter fun y : State => ¬ Safe ((x, y) :: L)).card : ℝ) ≤ hazard L x * 2^256 := by
  set N := L.length with hN
  set u := uCount L with hu
  have uN : u ≤ N := uCount_le L
  -- target sets
  let A1 : Finset State := (outputs L).toFinset
  let A2 : Finset State := ((x :: keys L).map leftHalf).toFinset
  let T3 : Finset ℕ := ((L.filter fun p => decide (U p.1)).map fun p => low 239 p.2).toFinset
  let A3 : Finset State := if U x then univ.filter (fun y : State => low 239 y ∈ T3) else ∅
  let T4 : Finset ℕ := ((L.filter fun p => decide (¬ (U x ∧ U p.1))).map fun p => low 240 p.2).toFinset
  let A4 : Finset State := univ.filter (fun y : State => low 240 y ∈ T4)
  let T4m : Finset (BitVec 240) := (L.map fun p => mid240 p.2).toFinset
  let A4m : Finset State := univ.filter (fun y : State => mid240 y ∈ T4m)
  let T5 : H → Finset ℕ := fun h =>
    (completeRoots L h).image (fun r => low (b h) (look L (keyAt (look L) h r (k h - 1))))
  let A5 : Finset State := (univ.filter fun h : H => Completes L x h).biUnion
    (fun h => univ.filter (fun y : State => low (b h) y ∈ T5 h))
  have cover : (univ.filter fun y : State => ¬ Safe ((x, y) :: L)) ⊆ A1 ∪ A2 ∪ A3 ∪ A4 ∪ A4m ∪ A5 := by
    intro y hy
    have bad := unsafe_bad s fresh (mem_filter.mp hy).2
    simp only [mem_union]
    rcases bad with o | bk | ⟨ux, z, c, rz, uz, eq⟩ | ⟨z, c, rz, nb, eq⟩ |
        ⟨z, c, rz, eq⟩ | ⟨h, cx, r, c, cr, eq⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (List.mem_toFinset.mpr o)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (List.mem_toFinset.mpr bk)))))
    · refine Or.inl (Or.inl (Or.inl (Or.inr ?_)))
      simp only [A3, if_pos ux, mem_filter, mem_univ, true_and, T3, List.mem_toFinset, List.mem_map,
        List.mem_filter, decide_eq_true_eq]
      exact ⟨(z, c), ⟨rz, uz⟩, eq.symm⟩
    · refine Or.inl (Or.inl (Or.inr ?_))
      simp only [A4, mem_filter, mem_univ, true_and, T4, List.mem_toFinset, List.mem_map,
        List.mem_filter, decide_eq_true_eq]
      exact ⟨(z, c), ⟨rz, nb⟩, eq.symm⟩
    · refine Or.inl (Or.inr ?_)
      simp only [A4m, mem_filter, mem_univ, true_and, T4m, List.mem_toFinset, List.mem_map]
      exact ⟨(z, c), rz, eq.symm⟩
    · refine Or.inr ?_
      obtain ⟨rmem, ep⟩ := endpoint_target s cr
      simp only [A5, mem_biUnion, mem_filter, mem_univ, true_and, T5, mem_image]
      exact ⟨h, cx, r, rmem, by rw [← ep]; exact eq.symm⟩
  -- cardinalities
  have c1 : A1.card ≤ N := (List.toFinset_card_le _).trans (by simp [outputs, hN])
  have c2 : A2.card ≤ N + 1 := (List.toFinset_card_le _).trans (by simp [keys, hN])
  have c3 : A3.card ≤ if U x then u * 2^17 else 0 := by
    by_cases ux : U x
    · simp only [A3, if_pos ux]
      refine (fibre_card_set 239 (by norm_num) T3).trans ?_
      have : T3.card ≤ u := (List.toFinset_card_le _).trans (by simp [uCount, hu])
      exact Nat.mul_le_mul_right _ this
    · simp [A3, ux]
  have c4 : A4.card ≤ (if U x then N - u else N) * 2^16 := by
    refine (fibre_card_set 240 (by norm_num) T4).trans (Nat.mul_le_mul_right _ ?_)
    refine (List.toFinset_card_le _).trans ?_
    rw [List.length_map]
    by_cases ux : U x
    · rw [if_pos ux, ← filter_notU_length]
      apply le_of_eq
      congr 1
      apply List.filter_congr
      intro p _
      simp [ux]
    · rw [if_neg ux]
      exact List.length_filter_le _ _
  have c4m : A4m.card ≤ N * 2^16 := by
    refine (mid_fibre_card_set T4m).trans (Nat.mul_le_mul_right _ ?_)
    exact (List.toFinset_card_le _).trans (by simp [hN])
  have c5 : A5.card ≤ ∑ h ∈ univ.filter (fun h : H => Completes L x h), F L h * 2^(256 - b h) := by
    refine card_biUnion_le.trans (sum_le_sum fun h _ => ?_)
    refine (fibre_card_set (b h) (by have := b_le h; omega) (T5 h)).trans ?_
    exact Nat.mul_le_mul_right _ card_image_le
  have u0 := card_union_le (A1 ∪ A2 ∪ A3 ∪ A4 ∪ A4m) A5
  have u1 := card_union_le (A1 ∪ A2 ∪ A3 ∪ A4) A4m
  have u2 := card_union_le (A1 ∪ A2 ∪ A3) A4
  have u3 := card_union_le (A1 ∪ A2) A3
  have u4 := card_union_le A1 A2
  have cc := card_le_card cover
  have nat_total : (univ.filter fun y : State => ¬ Safe ((x, y) :: L)).card ≤
      N + (N + 1) + (if U x then u * 2^17 else 0) + (if U x then N - u else N) * 2^16 + N * 2^16 +
        ∑ h ∈ univ.filter (fun h : H => Completes L x h), F L h * 2^(256 - b h) := by
    have := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add c1 c2) c3) c4) c4m) c5
    omega
  -- real comparison with the hazard
  have pow_split : ∀ h : H, (2 : ℝ)^(256 - b h) * 2^(b h) = 2^256 := by
    intro h; rw [← pow_add, Nat.sub_add_cancel (by have := b_le h; omega)]
  have heights : ((∑ h ∈ univ.filter (fun h : H => Completes L x h), F L h * 2^(256 - b h) : ℕ) : ℝ) =
      (∑ h : H, if Completes L x h then (F L h : ℝ) / 2^(b h) else 0) * 2^256 := by
    push_cast
    rw [sum_mul, sum_filter]
    refine sum_congr rfl fun h _ => ?_
    split
    · rw [← pow_split h]; field_simp
    · simp
  have firstTerm : (((if U x then u * 2^17 else 0) + (if U x then N - u else N) * 2^16 : ℕ) : ℝ) =
      (if U x then (u : ℝ) / 2^239 + ((N : ℝ) - u) / 2^240 else (N : ℝ) / 2^240) * 2^256 := by
    by_cases ux : U x
    · simp only [if_pos ux]
      push_cast [Nat.cast_sub uN]
      rw [show (2 : ℝ)^256 = 2^17 * 2^239 by norm_num, show (2 : ℝ)^240 = 2 * 2^239 by norm_num]
      generalize hT : (2 : ℝ)^239 = T
      have T0 : T ≠ 0 := by rw [← hT]; positivity
      field_simp
      ring
    · simp only [if_neg ux]
      push_cast
      rw [show (2 : ℝ)^256 = 2^16 * 2^240 by norm_num]
      field_simp
      norm_num
  have midTerm : ((N * 2^16 : ℕ) : ℝ) = (N : ℝ) / 2^240 * 2^256 := by
    push_cast
    rw [show (2 : ℝ)^256 = 2^16 * 2^240 by norm_num]
    field_simp
    norm_num
  have last : ((N + (N + 1) : ℕ) : ℝ) = (2 * (N : ℝ) + 1) / 2^256 * 2^256 := by
    push_cast; field_simp; ring
  have cast_total : ((univ.filter fun y : State => ¬ Safe ((x, y) :: L)).card : ℝ) ≤
      ((N + (N + 1) : ℕ) : ℝ) + (((if U x then u * 2^17 else 0) + (if U x then N - u else N) * 2^16 : ℕ) : ℝ) +
        ((N * 2^16 : ℕ) : ℝ) +
        ((∑ h ∈ univ.filter (fun h : H => Completes L x h), F L h * 2^(256 - b h) : ℕ) : ℝ) := by
    have h2 := nat_total.trans (le_of_eq (show N + (N + 1) + (if U x then u * 2^17 else 0) +
        (if U x then N - u else N) * 2^16 + N * 2^16 +
          ∑ h ∈ univ.filter (fun h : H => Completes L x h), F L h * 2^(256 - b h) =
        (N + (N + 1)) + ((if U x then u * 2^17 else 0) + (if U x then N - u else N) * 2^16) +
          N * 2^16 + ∑ h ∈ univ.filter (fun h : H => Completes L x h), F L h * 2^(256 - b h) by ring))
    exact_mod_cast h2
  rw [heights, firstTerm, midTerm, last] at cast_total
  unfold hazard
  rw [← hN, ← hu]
  linarith

#print axioms bad_card
end

end GradedParent.C2.T
