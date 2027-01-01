import CommitGolfCandidate.W64C7HonestData
import CommitGolfCandidate.W64C7HonestUnpackStream

namespace CommitGolfCandidate.W64C7.Honest
open CommitGolf CommitGolf.Riscv TwoPermutationPrototype TwoPermutationPrototype.Sampling
open CommitGolfCandidate.W64C7.Format GradedParent.C2.T

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
variable (o : Oracle) (m : Message) (salts : CompleteSaltTape)

theorem rec_byte (l : List Index) (i j : Nat) (hi : i < l.length) (hj : j < 488) :
    (proof o m salts l).getD (488 * i + j) 0 = (recBytes o m salts l[i]).getD j 0 := by
  have hw := (HonestUnpack.Window.fixed l (recBytes o m salts) i 488 hi
    (rec_len o m salts)).right (stream o m salts l)
  obtain ⟨a, b, he, ha⟩ := hw
  unfold proof
  rw [he, List.getD_eq_getElem _ _ (by rw [List.length_append, ha, List.length_append, rec_len]; omega),
    List.getElem_append_right (by omega),
    ← List.getD_eq_getElem _ _ (by rw [List.length_append, rec_len]; omega), ha, Nat.add_sub_cancel_left,
    List.getD_eq_getElem _ _ (by rw [List.length_append, rec_len]; omega),
    List.getElem_append_left (by rw [rec_len]; omega),
    List.getD_eq_getElem _ _ (by rw [rec_len]; omega)]
  exact 0

theorem wide_bound (n : Nat) (lo : 131072 ≤ n) (hi : n < 2097152) :
    (tree o m salts n).toNat < 2^240 := by
  unfold tree
  rw [c7HeapFrom, dite_eq_left (by omega), QuartetCommit.physical_heap_240 o m salts n lo hi]
  have hp : ∀ v : BitVec 256, (RV64.projectReply v).toNat < 2^240 := by
    intro v
    change ((0 : BitVec 16) ++ v.extractLsb' 0 240).toNat < 2^240
    rw [BitVec.toNat_append, show (0 : BitVec 16).toNat = 0 from rfl, Nat.zero_shiftLeft, Nat.zero_or]
    exact (v.extractLsb' 0 240).isLt
  exact hp _

theorem thin_bound (n : Nat) (lo : 32768 ≤ n) (hi : n < 131072) :
    (tree o m salts n).toNat < 2^238 := by
  unfold tree
  rw [c7HeapFrom, dite_eq_left (by omega), QuartetCommit.physical_heap_238 o m salts n (by omega) hi]
  simp only [pad238, BitVec.toNat_append, BitVec.extractLsb'_toNat,
    show (0 : BitVec 18).toNat = 0 from rfl, Nat.zero_shiftLeft, Nat.zero_or, Nat.shiftRight_zero]
  exact Nat.mod_lt _ (by decide)

theorem hard_bound (n d w : Nat) (lo : 2^d ≤ n) (hi : n < 2^(d+1))
    (dl : 8 ≤ d) (dh : d < 15) (hw : b ⟨d-8, by omega⟩ = w) :
    (tree o m salts n).toNat < 2^w := by
  have hn : 2^8 ≤ n := le_trans (Nat.pow_le_pow_right (by decide) dl) lo
  have hs : n < 2^15 := lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) dh)
  have he : Nat.log2 n = d := (Nat.log2_eq_iff (by omega)).2 ⟨lo,hi⟩
  have hh : ∀ h : H, h.val = Nat.log2 n - 8 → ∀ v, (Rows.hardStore h v).toNat < 2^w := by
    intro h hv v
    have hb : b h = w := by rw [show h = ⟨d-8, by omega⟩ from Fin.ext (by simp [hv, he])]; exact hw
    change (swapW23 (Rows.hardStore h v)).toNat < _
    rw [Rows.hardStore_swap_toNat, low, hb]
    exact Nat.mod_lt _ (by positivity)
  unfold tree
  rw [c7HeapFrom, dite_eq_right (by omega), dite_eq_left hn]
  exact hh _ rfl _

theorem sibling_bound (pos : Index) (j : Nat) (lo : 2 ≤ j) (hi : j < 14) :
    (tree o m salts (((4194304 + pos.val / 4) / 2 ^ j) ^^^ 1)).toNat <
      2 ^ (192 + if j < 6 then 48 else tailW.getD (j - 6) 0) := by
  have hx : pos.val < 16777216 := pos.isLt
  interval_cases j
  · apply wide_bound o m salts <;> first | rfl | decide | (rw [Quartet.xor_one_cases]; split <;> omega) | simp [GradedParent.C2.T.b]
  · apply wide_bound o m salts <;> first | rfl | decide | (rw [Quartet.xor_one_cases]; split <;> omega) | simp [GradedParent.C2.T.b]
  · apply wide_bound o m salts <;> first | rfl | decide | (rw [Quartet.xor_one_cases]; split <;> omega) | simp [GradedParent.C2.T.b]
  · apply wide_bound o m salts <;> first | rfl | decide | (rw [Quartet.xor_one_cases]; split <;> omega) | simp [GradedParent.C2.T.b]
  · apply thin_bound o m salts <;> first | rfl | decide | (rw [Quartet.xor_one_cases]; split <;> omega) | simp [GradedParent.C2.T.b]
  · apply thin_bound o m salts <;> first | rfl | decide | (rw [Quartet.xor_one_cases]; split <;> omega) | simp [GradedParent.C2.T.b]
  · apply hard_bound o m salts _ 14 235 <;> first | rfl | decide | (rw [Quartet.xor_one_cases]; split <;> omega) | simp [GradedParent.C2.T.b]
  · apply hard_bound o m salts _ 13 235 <;> first | rfl | decide | (rw [Quartet.xor_one_cases]; split <;> omega) | simp [GradedParent.C2.T.b]
  · apply hard_bound o m salts _ 12 233 <;> first | rfl | decide | (rw [Quartet.xor_one_cases]; split <;> omega) | simp [GradedParent.C2.T.b]
  · apply hard_bound o m salts _ 11 231 <;> first | rfl | decide | (rw [Quartet.xor_one_cases]; split <;> omega) | simp [GradedParent.C2.T.b]
  · apply hard_bound o m salts _ 10 230 <;> first | rfl | decide | (rw [Quartet.xor_one_cases]; split <;> omega) | simp [GradedParent.C2.T.b]
  · apply hard_bound o m salts _ 9 230 <;> first | rfl | decide | (rw [Quartet.xor_one_cases]; split <;> omega) | simp [GradedParent.C2.T.b]

end CommitGolfCandidate.W64C7.Honest
