import CommitGolfCandidate.C20E.Heap
import CommitGolfCandidate.P93.Spec
namespace C20Q
open C20E
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (fastBits slowBits proofBase slowBase)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

open GradedParent.C2
set_option maxHeartbeats 5000000

def band (k n : Nat) : Prop := 2^(24-k) ≤ n ∧ n < 2^(25-k)

theorem band_path (i : Index) (k : Nat) (hk : k ≤ 16) :
    band k (nodeAt i.val k) ∧ band k (nodeAt i.val k ^^^ 1) := by
  have hi : i.val < 16777216 := i.isLt
  have e := indices (nodeAt i.val k)
  unfold band nodeAt at *
  interval_cases k <;> norm_num at * <;> omega

theorem band_hard (k n : Nat) (lo : 9 ≤ k) (hi : k ≤ 16) (b : band k n) :
    256 ≤ n ∧ n < 65536 ∧ (hardIndex n).val + 9 = k := by
  unfold band at b
  interval_cases k <;> norm_num at b <;> unfold hardIndex <;> split_ifs <;> omega

theorem band_width (k n : Nat) (hk : k ≤ 16) (b : band k n) : storedWidth n = GradedParent.P93.levelWidth93 k := by
  unfold storedWidth
  by_cases h : 9 ≤ k
  · obtain ⟨l,r,e⟩ := band_hard k n h hk b
    rw [ite_eq_left ⟨l,r⟩, ← e]
    generalize hardIndex n = q
    fin_cases q <;> decide
  · unfold band at b
    have le : k ≤ 8 := by omega
    interval_cases k <;> norm_num [GradedParent.P93.levelWidth93] at b ⊢ <;> split_ifs <;> omega

theorem width_path (c : Compression) (d : DigestTape) (i : Index) (k : Nat) (hk : k ≤ 16) :
    w2Bound (gradedHeap c d (nodeAt i.val k)).toNat (GradedParent.P93.levelWidth93 k - 192) ∧
    w2Bound (gradedHeap c d (nodeAt i.val k ^^^ 1)).toNat (GradedParent.P93.levelWidth93 k - 192) := by
  have h (n : Nat) (b : band k n) : w2Bound (gradedHeap c d n).toNat (GradedParent.P93.levelWidth93 k - 192) := by
    rw [← band_width k n hk b]
    exact heap_bound c d n (lt_of_lt_of_le (by positivity) b.1)
  exact ⟨h _ (band_path i k hk).1,h _ (band_path i k hk).2⟩

theorem ordinary (c : Compression) (d : DigestTape) (i : Index) (k : Nat) (hk : k < 8)
    (K : T.Key) (key : K.toNat = oriented (nodeAt i.val k)
      (gradedHeap c d (nodeAt i.val k)).toNat (gradedHeap c d (nodeAt i.val k ^^^ 1)).toNat) :
    (gradedHeap c d (nodeAt i.val (k+1))).toNat = maskW2 (c K).toNat (GradedParent.P93.levelWidth93 (k+1) - 192) := by
  have b := (band_path i (k+1) (by omega)).1
  have e := band_width _ _ (by omega : k+1 ≤ 16) b
  have g : 65536 ≤ nodeAt i.val (k+1) ∧ nodeAt i.val (k+1) < LENGTH := by
    unfold band at b
    change _ ∧ _ < 16777216
    interval_cases k <;> norm_num at b ⊢ <;> omega
  rw [← e,← nodeAt_succ]
  apply simple_parent c d _ _ _ _ _ key <;> rw [nodeAt_succ] <;> omega

theorem hardened (c : Compression) (d : DigestTape) (i : Index) (h : T.H)
    (K : T.Key) (key : K.toNat = oriented (nodeAt i.val (h.val+8))
      (gradedHeap c d (nodeAt i.val (h.val+8))).toNat
      (gradedHeap c d (nodeAt i.val (h.val+8) ^^^ 1)).toNat + 2^432*(h.val+10)) :
    (gradedHeap c d (nodeAt i.val (h.val+8+1))).toNat =
      maskW2 (c (ck c (padN h) K (T.k h-1))).toNat (T.b h - 192) := by
  have hh := h.isLt
  obtain ⟨l,r,e⟩ := band_hard _ _ (by omega) (by omega)
    (band_path i (h.val+8+1) (by omega)).1
  rw [← nodeAt_succ]
  apply hard_parent c d _ h _ _ K key
  · rw [nodeAt_succ];exact ⟨l,r⟩
  · rw [nodeAt_succ];exact Fin.ext (by omega)

end C20Q
