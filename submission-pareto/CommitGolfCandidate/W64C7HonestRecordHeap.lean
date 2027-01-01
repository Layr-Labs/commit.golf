import CommitGolfCandidate.W64C7HonestRecordLevel
import CommitGolfCandidate.W64C7HonestBounds

namespace CommitGolfCandidate.W64C7.HonestRecord
open CommitGolf TwoPermutationPrototype
open TwoPermutationPrototype.Sampling (CompleteSaltTape node_keep_full node_keep_240 node_keep_238)
open CommitGolfCandidate.W64C7.Honest CommitGolfCandidate.W64C7.HonestSteps
open GradedParent.C2.T

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def address (pos : Index) (n : Nat) : Nat :=
  (4194304 + (pos.val / 4 ^^^ 1)) / 2^(14-n)

theorem address_step (pos : Index) (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 14) :
    address pos n / 2 = address pos (n - 1) := by
  unfold address
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ, show (14 - n).succ = 14 - (n - 1) by omega]

theorem address_sibling (pos : Index) (n : Nat) (hi : n ≤ 14) :
    (address pos n ^^^ 1) = if 14 - n = 0 then 4194304 + pos.val / 4
      else ((4194304 + pos.val / 4) / 2 ^ (14 - n)) ^^^ 1 := by
  unfold address
  split
  · next hz =>
    rw [hz, Nat.pow_zero, Nat.div_one, Sampling.Quartet.xor_one_cases, Sampling.Quartet.xor_one_cases]
    split <;> split <;> omega
  · next hn =>
    rw [Sampling.Quartet.flip_start_shift _ _ (by omega)]

theorem address_width (o : Oracle) (m : Message) (salts : CompleteSaltTape)
    (pos : Index) (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 14) :
    (tree o m salts (address pos n ^^^ 1)).toNat < 2 ^ siblingWidth n := by
  by_cases hl : 13 ≤ n
  · have heq : siblingWidth n = 256 := by interval_cases n <;> rfl
    rw [heq]; exact BitVec.isLt _
  · have hw : siblingWidth n = 192 + if 14 - n < 6 then 48 else Format.tailW.getD (14 - n - 6) 0 := by
      interval_cases n <;> rfl
    rw [hw, address_sibling pos n hi, ite_eq_right (by omega)]
    exact sibling_bound o m salts pos _ (by omega) (by omega)

theorem address_depth (pos : Index) (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 14) :
    2^(7+n) ≤ address pos n / 2 ∧ address pos n / 2 < 2^(7+n+1) := by
  have hx := Sampling.Quartet.xor_one_lt (g := pos.val / 4) (by have : pos.val < 16777216 := pos.isLt; omega)
  unfold address
  interval_cases n <;> constructor <;> omega

private theorem orderedPair (tr : Nat → State) (a : Nat) :
    GradedTwoPermutation.Sampling.pathPair a (tr a) (tr (a ^^^ 1)) = tr (2*(a/2)+1) ++ tr (2*(a/2)) := by
  rw [GradedTwoPermutation.Sampling.pathPair, Sampling.Quartet.xor_one_cases]
  split <;> congr 2 <;> omega

private theorem orderedKey (tr : Nat → State) (a : Nat) (h : H) :
    Rows.hardKey h a (Rows.c238 (tr a)) (Rows.c238 (tr (a ^^^ 1))) =
      Rows.hardKey h 0 (Rows.c238 (tr (2*(a/2)))) (Rows.c238 (tr (2*(a/2)+1))) := by
  simp only [Rows.hardKey, Sampling.Quartet.xor_one_cases, Nat.zero_mod, ite_true]
  split <;> congr 3 <;> omega

theorem step_tree (o : Oracle) (m : Message) (salts : CompleteSaltTape)
    (pos : Index) (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 14) :
    parentValue o n (address pos n) (tree o m salts (address pos n))
      (tree o m salts (address pos n ^^^ 1)) = tree o m salts (address pos (n - 1)) := by
  rw [← address_step pos n lo hi]
  generalize ha : address pos n = a
  have ⟨hl, hu⟩ := address_depth pos n lo hi
  rw [ha] at hl hu
  have hlog : Nat.log2 (a / 2) = 7+n :=
    (Nat.log2_eq_iff (Nat.ne_of_gt (lt_of_lt_of_le (by positivity) hl))).2 ⟨hl, hu⟩
  by_cases hn : n ≤ 7
  · have hp1 : 2 ^ 8 ≤ a / 2 := le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hl
    have hp2 : a / 2 < 2 ^ 15 := lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (by omega))
    rw [parentValue, dite_eq_left hn]
    dsimp only
    rw [orderedKey]
    unfold tree
    conv_rhs => rw [Format.c7HeapFrom, dite_eq_right (by omega), dite_eq_left hp1]
    have heq : (⟨n-1, by omega⟩ : H) = ⟨Nat.log2 (a / 2) - 8, by omega⟩ :=
      Fin.ext (by simp only [hlog]; omega)
    rw [heq]
  · have hp1 : 2^15 ≤ a / 2 := le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hl
    have hp2 : a / 2 < 4194304 :=
      lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7+n+1 ≤ 22))
    have hp : ∀ b, 2^15 ≤ b → tree o m salts b = QuartetCommit.physicalHeap o m salts b := by
      intro b hb
      rw [tree, Format.c7HeapFrom, dite_eq_left hb]
    rw [parentValue, dite_eq_right hn]
    dsimp only
    rw [orderedPair, hp _ (by omega), hp _ (by omega), hp _ hp1,
        QuartetCommit.physical_heap_parent _ _ _ _ (by omega) hp2]
    by_cases he : n = 14
    · subst n
      exact (node_keep_full (node := a / 2) (by omega) _).symm
    · have hp3 : a / 2 < 2^21 :=
        lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (by omega))
      by_cases hw : 10 ≤ n
      · have hp4 : 2^17 ≤ a / 2 := le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hl
        have h13 : n ≤ 13 := by omega
        interval_cases n <;> exact (node_keep_240 hp4 hp3 _).symm
      · have hp4 : a / 2 < 2^17 := lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (by omega))
        interval_cases n <;> exact (node_keep_238 hp4 _).symm

end CommitGolfCandidate.W64C7.HonestRecord
