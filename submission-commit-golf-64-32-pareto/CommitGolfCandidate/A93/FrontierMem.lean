import CommitGolfCandidate.C18.CapSpec

/-! # ACC: completeness of the P93 cap frontier (pure).

Every node that the honest checker reads from the frontier (an unmarked child of a marked node, in the
6/5/5 cap and in the binary heights 15–17) is listed in `capFrontier655 groups`. These discharge `hT`,
`hU` and the frontier part of `hsup` of `A93.border93_honest` once the mark bytes are known to be
`capIsMarked` / `tMarked` / `uMarked`. -/
namespace A93
open GradedParent.P93 GradedTwoPermutation.Sampling
set_option autoImplicit false

theorem mem_uChildren {j : Nat} (hj : j < 22) : j ∈ uChildren (j / 5) := by
  simp only [uChildren, List.mem_filter, decide_eq_true_eq]
  exact ⟨List.mem_range'.mpr ⟨j % 5, by omega, by omega⟩, hj⟩

theorem mem_tChildren {c : Nat} (hc : c < 128) : c ∈ tChildren (c / 6) := by
  simp only [tChildren, List.mem_filter, decide_eq_true_eq]
  exact ⟨List.mem_range'.mpr ⟨c % 6, by omega, by omega⟩, hc⟩

theorem uMarked_of_t {g : List Nat} {j : Nat} (hj : j < 22) (h : tMarked g j = true) : uMarked g (j / 5) = true := by
  unfold uMarked; rw [List.any_eq_true]; exact ⟨j, mem_uChildren hj, h⟩

theorem tMarked_of_17 {g : List Nat} {c : Nat} (hc : c < 128) (h : capIsMarked g (128 + c) 2 = true) :
    tMarked g (c / 6) = true := by
  unfold tMarked; rw [List.any_eq_true]; exact ⟨c, mem_tChildren hc, h⟩

theorem lt22_of_tChildren {j : Nat} (hj : j < 22) : j / 5 < 5 := by omega

theorem mem_of_t {g : List Nat} {j x : Nat} (hj : j < 22) (hu : uMarked g (j / 5) = true)
    (hx : x ∈ tFrontier g j) : x ∈ capFrontier655 g := by
  unfold capFrontier655
  rw [List.mem_flatMap]
  refine ⟨j / 5, List.mem_range.mpr (by omega), ?_⟩
  unfold uFrontier; rw [if_pos hu, List.mem_flatMap]
  exact ⟨j, mem_uChildren hj, hx⟩

theorem mem_of_sub {g : List Nat} {c x : Nat} (hc : c < 128) (ht : tMarked g (c / 6) = true)
    (hx : x ∈ subFrontier g c) : x ∈ capFrontier655 g := by
  have hj : c / 6 < 22 := by omega
  apply mem_of_t hj (uMarked_of_t hj ht)
  unfold tFrontier; rw [if_pos ht, List.mem_flatMap]
  exact ⟨c, mem_tChildren hc, hx⟩

/-- An unmarked `U_k` is listed. -/
theorem frontier_U {g : List Nat} {k : Nat} (hk : k < 5) (h : uMarked g k = false) :
    16 + k ∈ capFrontier655 g := by
  unfold capFrontier655
  rw [List.mem_flatMap]
  refine ⟨k, List.mem_range.mpr hk, ?_⟩
  unfold uFrontier; rw [if_neg (by rw [h]; decide)]; simp

/-- An unmarked `T_j` under a marked `U` is listed. -/
theorem frontier_T {g : List Nat} {j : Nat} (hj : j < 22) (hu : uMarked g (j / 5) = true)
    (h : tMarked g j = false) : 32 + j ∈ capFrontier655 g := by
  apply mem_of_t hj hu
  unfold tFrontier; rw [if_neg (by rw [h]; decide)]; simp

/-- An unmarked height-17 node under a marked `T` is listed. -/
theorem frontier_17 {g : List Nat} {c : Nat} (hc : c < 128) (ht : tMarked g (c / 6) = true)
    (h : capIsMarked g (128 + c) 2 = false) : 128 + c ∈ capFrontier655 g := by
  apply mem_of_sub hc ht
  unfold subFrontier capFrontierNodes; rw [if_neg (by rw [h]; decide)]; simp

theorem marked_up {g : List Nat} {n h : Nat} (m : capIsMarked g n h = true) : capIsMarked g (n / 2) (h + 1) = true := by
  unfold capIsMarked at *
  rw [List.any_eq_true] at *
  obtain ⟨x, hx, e⟩ := m
  refine ⟨x, hx, ?_⟩
  simp only [beq_iff_eq] at *
  rw [pow_succ, ← Nat.div_div_eq_div_mul, e]

/-- An unmarked height-16 node under a marked height-17 node is listed. -/
theorem frontier_16 {g : List Nat} {k : Nat} (lo : 256 ≤ k) (hi : k < 512)
    (hp : capIsMarked g (k / 2) 2 = true) (h : capIsMarked g k 1 = false) : k ∈ capFrontier655 g := by
  have hc : k / 2 - 128 < 128 := by omega
  have e : 128 + (k / 2 - 128) = k / 2 := by omega
  apply mem_of_sub hc (tMarked_of_17 hc (by rw [e]; exact hp))
  unfold subFrontier
  rw [e, capFrontierNodes, if_pos hp, List.mem_append]
  have hk : capFrontierNodes g k 1 = [k] := by
    unfold capFrontierNodes; rw [if_neg (by rw [h]; decide)]
  rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
  · left; rw [show 2 * (k / 2) = k by omega, hk]; simp
  · right; rw [show 2 * (k / 2) + 1 = k by omega, hk]; simp

/-- An unmarked height-15 node under a marked height-16 node is listed. -/
theorem frontier_15 {g : List Nat} {k : Nat} (lo : 512 ≤ k) (hi : k < 1024)
    (hp : capIsMarked g (k / 2) 1 = true) (h : capIsMarked g k 0 = false) : k ∈ capFrontier655 g := by
  have hp2 : capIsMarked g (k / 2 / 2) 2 = true := marked_up hp
  have e4 : k / 2 / 2 = k / 4 := by omega
  rw [e4] at hp2
  have hc : k / 4 - 128 < 128 := by omega
  have e : 128 + (k / 4 - 128) = k / 4 := by omega
  apply mem_of_sub hc (tMarked_of_17 hc (by rw [e]; exact hp2))
  unfold subFrontier
  rw [e, capFrontierNodes, if_pos hp2, List.mem_append]
  have hk : k ∈ capFrontierNodes g (k / 2) 1 := by
    rw [capFrontierNodes, if_pos hp, List.mem_append]
    have h0 : capFrontierNodes g k 0 = [k] := by
      unfold capFrontierNodes; rw [if_neg (by rw [h]; decide)]
    rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
    · left; rw [show 2 * (k / 2) = k by omega, h0]; simp
    · right; rw [show 2 * (k / 2) + 1 = k by omega, h0]; simp
  rcases Nat.even_or_odd (k / 2) with ⟨r, hr⟩ | ⟨r, hr⟩
  · left; rw [show 2 * (k / 4) = k / 2 by omega]; exact hk
  · right; rw [show 2 * (k / 4) + 1 = k / 2 by omega]; exact hk

end A93
