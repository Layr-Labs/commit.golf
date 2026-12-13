import CommitGolfCandidate.MoonTree

namespace CommitGolfCandidate
open CommitGolf

theorem cap_tails_joint (nodes : Nat → Nat → Digest) (positions : Positions)
    (batch : positions.card = BATCH) :
    totalTailBits (capFrontierTails nodes positions) + 4 * capFrontierCount positions ≤ 2780 := by
  have hm15 := levelMarked_succ_le positions 14 (by omega)
  have hm16 : levelMarkedCount positions 16 ≤ 128 := by
    have h := levelMarked_le_card positions 16 (by omega)
    rw [batch] at h
    exact h
  have ⟨eq14, _⟩ := frontier_add_marked_odd positions 14 (by omega) (by decide)
  have eq15 := frontier_add_marked_even positions 15 (by omega) (by decide)
  have ⟨eq16, _⟩ := frontier_add_marked_odd positions 16 (by omega) (by decide)
  have h17 := frontier_add_unmarked_succ positions 17 (by omega)
  have h18 := frontier_add_unmarked_succ positions 18 (by omega)
  have h19 := frontier_add_unmarked_succ positions 19 (by omega)
  have h20 := frontier_add_unmarked_succ positions 20 (by omega)
  have h21 := frontier_add_unmarked_succ positions 21 (by omega)
  have h22 := frontier_add_unmarked_succ positions 22 (by omega)
  have h23 := frontier_add_unmarked_succ positions 23 (by omega)
  simp only [Nat.reduceAdd] at hm15 eq14 eq15 eq16 h17 h18 h19 h20 h21 h22 h23
  have size17 : levelMarkedCount positions 17 + levelUnmarkedCount positions 17 = 86 := by
    simpa [levelSize_17] using levelMarked_add_unmarked positions 17
  have flat : ∀ (l : List Nat) (f : Nat → List TailChunk),
      totalTailBits (l.flatMap f) = (l.map (fun x => totalTailBits (f x))).sum := by
    intro l f
    induction l with
    | nil => simp [totalTailBits]
    | cons a r ih => simp only [List.flatMap_cons, totalTailBits_append, ih, List.map_cons, List.sum_cons]
  have toSum : ∀ (n : Nat) (f : Nat → Nat),
      ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          ih, Finset.sum_range_succ]
  unfold capFrontierTails capFrontierCount
  rw [flat, toSum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, Nat.reduceAdd,
    capLevelFrontierTails_bits, levelTailBits, levelWidth, Nat.reduceMod]
  omega

theorem scored_writer_cost (count tailBits packed body : Nat) (maxCount : count ≤ 299)
    (budget : tailBits + 4 * count ≤ 37 * 128 + 2780)
    (packing : packed = (tailBits + 7) / 8)
    (lengthBound : body + packed ≤ 69365) :
    40 * count + 5 * (body / 8) + 9 * packed ≤ 61925 := by
  have joint : packed + count ≤ 1089 := by omega
  have combined : body / 8 + packed + count ≤ 9660 := by omega
  omega

end CommitGolfCandidate
