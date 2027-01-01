import CommitGolfCandidate.W64C7HonestUnpackSpec

namespace CommitGolfCandidate.W64C7.HonestUnpack
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open CommitGolfCandidate.W64C7.CheckHard CommitGolfCandidate.W64C7.CheckUnpack
open CommitGolfCandidate.W64C7.Format CommitGolfCandidate.W64C7.CheckBits
open CommitGolfCandidate.W64C7.CheckCap (capNodeBits)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

section Window
variable {α β : Type}

/-- A sequence at an exact offset within a larger sequence. -/
def Window (xs : List α) (i : Nat) (ys : List α) : Prop :=
  ∃ l r, xs = l ++ (ys ++ r) ∧ l.length = i

theorem Window.self (xs : List α) : Window xs 0 xs :=
  ⟨[], [], by simp, rfl⟩

theorem Window.right {xs ys : List α} {i : Nat} (h : Window xs i ys) (zs : List α) :
    Window (xs ++ zs) i ys := by
  obtain ⟨l,r,rfl,hl⟩ := h
  exact ⟨l, r ++ zs, by simp, hl⟩

theorem Window.left {xs ys : List α} {i : Nat} (h : Window xs i ys) (zs : List α) :
    Window (zs ++ xs) (zs.length + i) ys := by
  obtain ⟨l,r,rfl,hl⟩ := h
  exact ⟨zs ++ l, r, by simp, by simp [hl]⟩

theorem Window.trans {xs ys zs : List α} {i j : Nat} (h : Window xs i ys) (g : Window ys j zs) :
    Window xs (i+j) zs := by
  obtain ⟨l,r,rfl,hl⟩ := h
  rw [← hl]
  exact (g.right r).left l

theorem Window.drop_take {xs ys : List α} {i : Nat} (h : Window xs i ys) :
    (xs.drop i).take ys.length = ys := by
  obtain ⟨l,r,rfl,rfl⟩ := h
  simp

theorem Window.flatMap (xs : List α) (f : α → List β) (i : Nat) (hi : i < xs.length) :
    Window (xs.flatMap f) ((xs.take i).flatMap f).length (f xs[i]) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => exact (Window.self (f x)).right (xs.flatMap f)
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      simpa only [List.flatMap_cons, List.take_succ_cons, List.length_append, List.getElem_cons_succ]
        using (ih i hi').left (f x)

theorem length_flatMap (xs : List α) (f : α → List β) (n : Nat) (hf : ∀ a, (f a).length = n) :
    (xs.flatMap f).length = n * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons, List.length_append, hf, ih, List.length_cons]; ring

theorem Window.fixed (xs : List α) (f : α → List β) (i n : Nat)
    (hi : i < xs.length) (hf : ∀ a, (f a).length = n) :
    Window (xs.flatMap f) (n * i) (f xs[i]) := by
  have h := Window.flatMap xs f i hi
  rw [length_flatMap _ f n hf, List.length_take, Nat.min_eq_left (by omega)] at h
  exact h

end Window

private theorem packed_read (xs : List Bool) (i n x : Nat) (h : Window xs i (bitsOfNat n x))
    (hx : x < 2 ^ n) : natOfBits (capNodeBits (packBitsLE xs) i n) = x := by
  unfold capNodeBits
  rw [unpackBytesLE_packBitsLE]
  generalize List.replicate _ _ = suffix
  have hslice := (h.right suffix).drop_take
  rw [bitsOfNat_length] at hslice
  rw [hslice, natOfBits_bitsOfNat, Nat.mod_eq_of_lt hx]

theorem capD8_slice (heap : Nat → BitVec 256) (ordered : List Index) (i : Nat)
    (hi : i < (capD8Nodes ordered).length)
    (hbound : (heap ((capD8Nodes ordered).getD i 0)).toNat < 2 ^ 229) :
    BitVec.ofNat 256 (natOfBits (capNodeBits (packBitsLE (c7StreamBits heap ordered))
      (334 * ordered.length + 229 * i) 229)) = heap ((capD8Nodes ordered).getD i 0) := by
  rw [packed_read _ _ _ _ _ hbound, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  unfold c7StreamBits
  rw [List.getD_eq_getElem _ _ hi]
  have h := (Window.fixed (capD8Nodes ordered) (fun n => bitsOfNat 229 (heap n).toNat) i 229 hi
    (fun n => bitsOfNat_length _ _)).left (ordered.flatMap (bandBTailsBits heap))
  rw [length_flatMap _ _ 334 (bandBTailsBits_length heap)] at h
  exact h.right _

theorem capHi_slice (heap : Nat → BitVec 256) (ordered : List Index) (i : Nat)
    (hi : i < (capHiNodes ordered).length)
    (hbound : (heap ((capHiNodes ordered).getD i 0)).toNat < 2 ^ 238) :
    BitVec.ofNat 256 (natOfBits (capNodeBits (packBitsLE (c7StreamBits heap ordered))
      (334 * ordered.length + 229 * (capD8Nodes ordered).length + 238 * i) 238)) =
        heap ((capHiNodes ordered).getD i 0) := by
  rw [packed_read _ _ _ _ _ hbound, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  unfold c7StreamBits
  rw [List.getD_eq_getElem _ _ hi]
  have h := (Window.fixed (capHiNodes ordered) (fun n => bitsOfNat 238 (heap n).toNat) i 238 hi
    (fun n => bitsOfNat_length _ _)).left (ordered.flatMap (bandBTailsBits heap) ++
      (capD8Nodes ordered).flatMap (fun n => bitsOfNat 229 (heap n).toNat))
  rw [List.length_append, length_flatMap _ _ 334 (bandBTailsBits_length heap),
    length_flatMap _ _ 229 (fun n => bitsOfNat_length _ _)] at h
  exact h

theorem tail_slice (heap : Nat → BitVec 256) (ordered : List Index) (i : Nat)
    (hi : i < ordered.length) (j : Nat) (hj : j < 8)
    (hbound : (heap (((4194304 + ordered[i].val / 4) / 2 ^ (6 + j)) ^^^ 1)).toNat <
      2 ^ (192 + tailW.getD j 0)) :
    natOfBits (capNodeBits (packBitsLE (c7StreamBits heap ordered))
      (334 * i + tailOffset j) (tailW.getD j 0)) =
      (heap (((4194304 + ordered[i].val / 4) / 2 ^ (6 + j)) ^^^ 1)).toNat >>> 192 := by
  apply packed_read
  · unfold c7StreamBits
    apply Window.right
    apply Window.right
    apply (Window.fixed ordered (bandBTailsBits heap) i 334 hi (bandBTailsBits_length heap)).trans
    unfold bandBTailsBits
    let f := fun k => bitsOfNat (tailW.getD k 0)
      ((heap (((4194304 + ordered[i].val / 4) / 2 ^ (6 + k)) ^^^ 1)).toNat >>> 192)
    have h := Window.flatMap (List.range 8) f j (by simpa using hj)
    rw [List.getElem_range] at h
    have hlen : (((List.range 8).take j).flatMap f).length = tailOffset j := by
      rw [List.length_flatMap]
      simp only [f, bitsOfNat_length]
      interval_cases j <;> decide
    rw [hlen] at h
    exact h
  · rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by norm_num), Nat.mul_comm, ← Nat.pow_add]
    exact hbound

end CommitGolfCandidate.W64C7.HonestUnpack
