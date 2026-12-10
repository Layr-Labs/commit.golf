import CommitGolfCandidate.C9GDec
import CommitGolfCandidate.C8Cert
import CommitGolfCandidate.C8Cap

/-! # C9 Phase C: the honest split-codec proof in the checker's memory

For the corrected builder's honest view (`C8.honestCheckInput`), the checker's initial memory holds
section A of `c4Proof` word by word from `PRFw` and section B from `PRFw + 52K + 3F`; every
record word, record stream field and frontier field encodes the honest heap value, so `HRec`
holds, the proof has the split-codec length, and the stream ends at the frontier. -/

namespace CommitGolfCandidate.C9
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec CommitGolfCandidate
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open CommitGolfCandidate.C7 CommitGolfCandidate.ShortTree CommitGolfCandidate.C2.T CommitGolfCandidate.C2.T.Rows

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! ### Generic list and number facts -/

theorem length_flatMap_const {α β : Type} (g : α → List β) (W : Nat) :
    ∀ l : List α, (∀ x ∈ l, (g x).length = W) → (l.flatMap g).length = W * l.length
  | [], _ => by simp
  | x :: xs, hw => by
    rw [List.flatMap_cons, List.length_append, hw x (by simp),
      length_flatMap_const g W xs (fun y hy => hw y (by simp [hy])), List.length_cons]
    ring

theorem bval_block {α : Type} (g : α → List Bool) (W : Nat) :
    ∀ l : List α, (∀ x ∈ l, (g x).length = W) →
      ∀ j (hj : j < l.length), bval (l.flatMap g) / 2 ^ (W * j) % 2 ^ W = bval (g (l[j]'hj))
  | [], _, j, hj => absurd hj (by simp)
  | x :: xs, hw, 0, _ => by
    have hx := bval_lt (g x)
    rw [hw x (by simp)] at hx
    rw [List.flatMap_cons, bval_append, hw x (by simp), Nat.mul_zero, pow_zero, Nat.div_one,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, List.getElem_cons_zero]
  | x :: xs, hw, j + 1, hj => by
    have hx := bval_lt (g x)
    rw [hw x (by simp)] at hx
    rw [List.flatMap_cons, bval_append, hw x (by simp), show W * (j + 1) = W + W * j by ring, div_high _ _ _ hx]
    exact bval_block g W xs (fun y hy => hw y (by simp [hy])) j (by simp at hj; omega)

theorem block_off {x y W j a b : Nat} (h : x / 2 ^ (W * j) % 2 ^ W = y) (hab : a + b ≤ W) :
    x / 2 ^ (W * j + a) % 2 ^ b = y / 2 ^ a % 2 ^ b := by
  rw [← h, mod_div_low _ _ _ _ hab, pow_add, Nat.div_div_eq_div_mul]

theorem sum_take_const (c : Nat) : ∀ (l : List Nat), (∀ x ∈ l, x = c) → ∀ i, i ≤ l.length → (l.take i).sum = c * i
  | [], _, i, hi => by simp at hi; subst hi; simp
  | x :: xs, h, 0, _ => by simp
  | x :: xs, h, i + 1, hi => by
    rw [List.take_succ_cons, List.sum_cons, h x (by simp),
      sum_take_const c xs (fun y hy => h y (by simp [hy])) i (by simp at hi; omega)]
    ring

/-! ### Bytes and words of section A followed by section B -/

theorem ab_byte (xs ys : List Bool) (n : Nat) (hx : xs.length = 64 * n) (i : Nat) :
    (C8.bitsToBytes xs ++ C8.bitsToBytes ys)[i]?.getD 0 =
      if i < 8 * n then BitVec.ofNat 8 (bval xs / 2 ^ (8 * i) % 2 ^ 8)
      else BitVec.ofNat 8 (bval ys / 2 ^ (8 * (i - 8 * n)) % 2 ^ 8) := by
  have hl : (C8.bitsToBytes xs).length = 8 * n := by rw [bitsToBytes_length, hx]; omega
  split
  · rw [List.getElem?_append_left (by omega), bitsToBytes_byte]
  · rw [List.getElem?_append_right (by omega), hl, bitsToBytes_byte]

theorem ab_word (xs ys : List Bool) (n : Nat) (hx : xs.length = 64 * n) (t : Nat) :
    (∑ j ∈ Finset.range 8, ((C8.bitsToBytes xs ++ C8.bitsToBytes ys)[8 * t + j]?.getD 0).toNat * 2 ^ (8 * j)) =
      if t < n then bval xs / 2 ^ (64 * t) % 2 ^ 64 else bval ys / 2 ^ (64 * (t - n)) % 2 ^ 64 := by
  split
  · rename_i ht
    rw [← word_of_bytes (bval xs) t]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [ab_byte xs ys n hx]
    split
    · rfl
    · omega
  · rename_i ht
    rw [← word_of_bytes (bval ys) (t - n)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [ab_byte xs ys n hx]
    split
    · omega
    · rw [show 8 * t + j - 8 * n = 8 * (t - n) + j by omega]

/-! ### The proof buffer in the initial memory -/

theorem not_valb (input : CheckInput) {a : Nat} (h : 8321507424 + 256 * input.positions.card ≤ a) :
    ¬ ((fun b : InputBuffer => decide (b.address ≤ a ∧ a < b.address + b.length))
      (valuesBuffer 8321507424 input.positions input.values) = true) := by
  intro e
  obtain ⟨-, h'⟩ := of_decide_eq_true e
  change a < 8321507424 + 256 * (input.positions.attach.sort (fun i j => i.val ≤ j.val)).length at h'
  rw [Finset.length_sort, Finset.card_attach] at h'
  omega

theorem ib_prf (input : CheckInput) {a : Nat} (h1 : 12616474720 ≤ a) (h2 : a < 68719476736) :
    ib input a = input.proof[a - 12616474720]?.getD 0 := by
  have hK := card_le input
  unfold ib
  rw [bufs_eq, List.find?_cons_of_neg (p := fun b : InputBuffer => decide (b.address ≤ a ∧ a < b.address + b.length)) (not_cm input (by omega)),
    List.find?_cons_of_neg (p := fun b : InputBuffer => decide (b.address ≤ a ∧ a < b.address + b.length)) (not_posb input (by omega)),
    List.find?_cons_of_neg (p := fun b : InputBuffer => decide (b.address ≤ a ∧ a < b.address + b.length)) (not_valb input (by omega))]
  by_cases hl : a < 12616474720 + input.proof.length
  · rw [List.find?_cons_of_pos (p := fun b : InputBuffer => decide (b.address ≤ a ∧ a < b.address + b.length))
      (decide_eq_true ⟨h1, hl⟩)]
  · rw [List.find?_cons_of_neg (p := fun b : InputBuffer => decide (b.address ≤ a ∧ a < b.address + b.length))
      (fun e => hl (of_decide_eq_true e).2), List.find?_nil]
    simp only [C6.dataBase_check, show ¬ (68719476736 ≤ a) by omega, ite_false]
    rw [List.getElem?_eq_none (by omega)]
    rfl

theorem view_prf (input : CheckInput) {w : Nat} (h1 : PRFw ≤ w) (h2 : w < 2 ^ 33) :
    memoryView (st0 input) w =
      BitVec.ofNat 64 (∑ j ∈ Finset.range 8, (input.proof[8 * (w - PRFw) + j]?.getD 0).toNat * 2 ^ (8 * j)) := by
  rw [view_eq input w (by omega)]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  unfold PRFw at h1 ⊢
  rw [ib_prf input (by omega) (by omega), show 8 * w + j - 12616474720 = 8 * (w - 1577059340) + j by omega]

/-! ### Words to values -/

theorem W4_of_nat (m : Memory) (st : Nat) (v : Digest)
    (hm : ∀ k < 4, m (st + k) = BitVec.ofNat 64 (v.toNat / 2 ^ (64 * k) % 2 ^ 64)) : W4 m st = v :=
  W4_of fun i => by
    rw [hm i.val i.isLt]
    apply BitVec.eq_of_toNat_eq
    rw [dw_toNat, BitVec.toNat_ofNat, Nat.mod_mod]

theorem sib3_of (m : Memory) (B : Nat) (v : Digest) (w : Nat) (hw1 : 192 ≤ w) (hw2 : w ≤ 256)
    (hv : v.toNat < 2 ^ w) (hm : ∀ k < 3, m (B + k) = BitVec.ofNat 64 (v.toNat / 2 ^ (64 * k) % 2 ^ 64)) :
    sib3 m B (BitVec.ofNat 64 (v.toNat / 2 ^ 192 % 2 ^ (w - 192))) = v := by
  unfold sib3
  refine state_eq_of_words fun i => ?_
  apply BitVec.eq_of_toNat_eq
  rw [dw_toNat]
  split
  · rename_i h3
    rw [h3]
    have hlt : v.toNat / 2 ^ 192 < 2 ^ (w - 192) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show w - 192 + 192 = w by omega]; exact hv
    have hle : 2 ^ (w - 192) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hle)]
  · rename_i h3
    rw [hm i.val (by omega), BitVec.toNat_ofNat, Nat.mod_mod]

/-! ### Heap value widths -/

/-- Width of a heap value by node range. -/
def nW (node : Nat) : Nat :=
  if node < 256 then 238 else if node < 8192 then 231 else if node < 16384 then 232
  else if node < 32768 then 233 else if node < 65536 then 235 else if node < 524288 then 238
  else if node < 8388608 then 240 else 256

theorem pad238_lt (x : BitVec 256) : (Hybrid.pad238 x).toNat < 2 ^ 238 := by
  unfold Hybrid.pad238
  rw [BitVec.toNat_append]
  simpa using (low238 x).isLt

theorem b_hard {node : Nat} (h1 : 256 ≤ node) (h2 : node < 65536) : b (C8.hardIndex node) ≤ nW node := by
  unfold C8.hardIndex nW
  split_ifs <;> first | omega | decide

theorem gH_lt (compress : Compression) (L : DigestTape) {node : Nat} (h1 : 1 ≤ node) (h2 : node < 16777216) :
    (C8.gradedHeap compress L node).toNat < 2 ^ nW node := by
  have hL : (LENGTH : Nat) = 16777216 := rfl
  rw [C8.gradedHeap, dite_eq_left (show 0 < node ∧ node < LENGTH by omega)]
  by_cases hd : 256 ≤ node ∧ node < 65536
  · rw [ite_eq_left hd]
    unfold C8.hardParent
    rw [hardStore_toNat]
    unfold low
    exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) (b_hard hd.1 hd.2))
  · rw [ite_eq_right hd]
    unfold Hybrid.normalize
    have hL2 : (LENGTH : Nat) / 2 = 8388608 := rfl
    rw [hL2]
    split_ifs with c1 c2
    · exact lt_of_lt_of_le (pad238_lt _) (Nat.pow_le_pow_right (by norm_num) (by unfold nW; split_ifs <;> omega))
    · exact lt_of_lt_of_le (padLow_lt _) (Nat.pow_le_pow_right (by norm_num) (by unfold nW; split_ifs <;> omega))
    · exact lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by norm_num) (by unfold nW; split_ifs <;> omega))

set_option maxHeartbeats 4000000 in
/-- Sibling nodes at level `l` (`2 ≤ l < 16`) have the level's field width. -/
theorem nW_level {l node : Nat} (h2 : 2 ≤ l) (h3 : l < 16) (hlo : 2 ^ (24 - l) ≤ node) (hhi : node < 2 ^ (25 - l)) :
    nW node = C8.levelWidth l := by
  interval_cases l <;> (norm_num at hlo hhi; norm_num [C8.levelWidth]; unfold nW; split_ifs <;> omega)

theorem nW_cap {node : Nat} (h1 : 2 ≤ node) (h2 : node < 512) : nW node = C8.capWidth node := by
  unfold nW C8.capWidth; split_ifs <;> omega

end CommitGolfCandidate.C9
