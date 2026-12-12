import CommitGolfCandidate.GradedReference.C7Fr

/-! # C7: the official loader, read as words

The check program starts from `Submission.initialState .check input`. This module reads that
state's memory as aligned 64-bit words: zero below the commitment buffer, the sorted positions at
`IDXw`, the values (in the same order) at `VALw`, the commitment at `CMw`. It also builds the
context `ctxOf input` that the machine invariants speak about. Nothing here is assumed about the
input beyond its type. -/

namespace GradedParent.C7
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open GradedTwoPermutation GradedTwoPermutation.RV64 GradedTwoPermutation.Sampling
open GradedParent.ShortTree GradedParent.C2.T GradedParent.C2.T.Rows

set_option autoImplicit false

/-! ### Sorted positions -/

/-- The positions in increasing order, as the loader writes them. -/
def sortedPos (input : CheckInput) : List Index := input.positions.sort (· ≤ ·)

/-- The positions with membership proofs, in the loader's value order. -/
def sortedAtt (input : CheckInput) : List {i // i ∈ input.positions} :=
  input.positions.attach.sort (fun i j => i.val ≤ j.val)

theorem sortedAtt_map (input : CheckInput) : (sortedAtt input).map Subtype.val = sortedPos input := by
  have h := Finset.map_sort (Function.Embedding.subtype (· ∈ input.positions)) input.positions.attach
    (fun i j : {i // i ∈ input.positions} => i.val ≤ j.val) (fun a b : Index => a ≤ b) (fun _ _ _ _ => Iff.rfl)
  rw [Finset.attach_map_val, Function.Embedding.coe_subtype] at h
  exact h

theorem sortedPos_length (input : CheckInput) : (sortedPos input).length = input.positions.card :=
  Finset.length_sort _

theorem sortedAtt_length (input : CheckInput) : (sortedAtt input).length = input.positions.card := by
  rw [sortedAtt, Finset.length_sort, Finset.card_attach]

theorem card_le (input : CheckInput) : input.positions.card ≤ 2 ^ 24 := by
  have := Finset.card_le_univ input.positions
  rwa [Fintype.card_fin] at this

/-- Index zero. -/
def idx0 : Index := ⟨0, by decide⟩

/-- The `j`-th position. -/
def posOf (input : CheckInput) (j : Nat) : Index := (sortedPos input).getD j idx0

theorem posOf_eq (input : CheckInput) {j : Nat} (hj : j < input.positions.card) :
    (sortedPos input)[j]? = some (posOf input j) := by
  unfold posOf
  rw [List.getD_eq_getElem _ _ (by rw [sortedPos_length]; exact hj), List.getElem?_eq_getElem]

theorem att_val (input : CheckInput) {j : Nat} (hj : j < input.positions.card) :
    ((sortedAtt input)[j]'(by rw [sortedAtt_length]; exact hj)).val = posOf input j := by
  have e := congrArg (fun l => l[j]?) (sortedAtt_map input)
  simp only [List.getElem?_map] at e
  rw [List.getElem?_eq_getElem (by rw [sortedAtt_length]; exact hj), posOf_eq input hj] at e
  simpa using e

theorem posOf_strict (input : CheckInput) {j : Nat} (hj : j + 1 < input.positions.card) :
    (posOf input j).val < (posOf input (j + 1)).val := by
  have s := Finset.sortedLT_sort input.positions
  have hl : j + 1 < (sortedPos input).length := by rw [sortedPos_length]; exact hj
  have := s (show (⟨j, by omega⟩ : Fin (sortedPos input).length) < ⟨j + 1, hl⟩ from Fin.mk_lt_mk.mpr (by omega))
  unfold posOf
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hl]
  exact this

/-- The groups of the opened positions (leaf nodes of the cap tree). -/
def grpSet (input : CheckInput) : Finset Nat :=
  (Finset.range input.positions.card).image fun j => 256 + (posOf input j).val / 2 ^ 16

/-- The frontier list of a mark set. -/
def flList (G : Finset Nat) : List Nat := (C6.fsOrder.take 510).filter (C6.fr G)

/-- **The context of an input.** -/
def ctxOf (input : CheckInput) : Ctx :=
  ⟨input.positions.card, posOf input,
   fun j => ((sortedAtt input)[j]?.map fun i => entryWords (input.values i)).getD 0,
   grpSet input, C6.cntP (grpSet input) 510, fun i => (flList (grpSet input)).getD i 0, input.commitment⟩

theorem ctx_vals (input : CheckInput) {j : Nat} (hj : j < input.positions.card) :
    (ctxOf input).vals j =
      entryWords (input.values ((sortedAtt input)[j]'(by rw [sortedAtt_length]; exact hj))) := by
  show ((sortedAtt input)[j]?.map _).getD 0 = _
  rw [List.getElem?_eq_getElem (by rw [sortedAtt_length]; exact hj)]
  rfl

/-- Every opened index is some `posOf input j`, with its value at `j`. -/
theorem index_at (input : CheckInput) (index : {i // i ∈ input.positions}) :
    ∃ j, j < input.positions.card ∧ (ctxOf input).pos j = index.val ∧
      (ctxOf input).vals j = entryWords (input.values index) := by
  have hm : index ∈ sortedAtt input := (Finset.mem_sort _).mpr (Finset.mem_attach _ _)
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem hm
  have hj' : j < input.positions.card := by rw [← sortedAtt_length]; exact hj
  refine ⟨j, hj', ?_, ?_⟩
  · show posOf input j = index.val
    rw [← att_val input hj']
    exact congrArg Subtype.val e
  · rw [ctx_vals input hj']
    exact congrArg (fun i => entryWords (input.values i)) e

theorem grpSet_mem (input : CheckInput) {j : Nat} (hj : j < input.positions.card) :
    256 + (ctxOf input).grp j ∈ grpSet input :=
  Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩

theorem grpSet_ok (input : CheckInput) : ∀ g ∈ grpSet input, 256 ≤ g ∧ g < 512 := by
  intro g hg
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hg
  have := (posOf input j).isLt
  change (posOf input j).val < 2 ^ 24 at this
  omega

/-! ### Initial memory -/

/-- The initial check state. -/
abbrev st0 (input : CheckInput) : MachineState := GradedReferenceImage.submission.initialState .check input

/-- The loader's byte at an address. -/
def ib (input : CheckInput) (address : Nat) : Byte :=
  match (GradedReferenceImage.submission.inputBuffers .check input).find?
      (fun b => decide (b.address ≤ address ∧ address < b.address + b.length)) with
  | some b => b.byteAt (address - b.address)
  | none => if Riscv.dataBase (GradedReferenceImage.submission.image .check) ≤ address then
      (GradedReferenceImage.submission.image .check).data[address - Riscv.dataBase (GradedReferenceImage.submission.image .check)]?.getD 0
    else 0

theorem init_mem_sum (input : CheckInput) (a : Word) :
    (st0 input).mem a = BitVec.ofNat 64 (∑ j ∈ Finset.range 8, (ib input (a.toNat + j)).toNat * 2 ^ (8 * j)) := by
  unfold st0 Submission.initialState
  simp only [C6.mem_setReg']
  rfl

theorem bufs_eq (input : CheckInput) : GradedReferenceImage.submission.inputBuffers .check input =
    [fixedBuffer 4294971392 input.commitment, positionsBuffer 8187289632 input.positions,
     valuesBuffer 8321507424 input.positions input.values,
     ⟨12616474720, input.proof.length, fun j => input.proof[j]?.getD 0⟩] := rfl

theorem ib_low (input : CheckInput) {a : Nat} (ha : a < 4294971392) : ib input a = 0 := by
  unfold ib
  rw [List.find?_eq_none.mpr (fun b hb => by
    have := C6.init_buffers_high input b hb
    simp only [decide_eq_true_eq, not_and, not_lt]
    omega)]
  simp only [C6.dataBase_check, show ¬ (68719476736 ≤ a) by omega, ite_false]

theorem ib_cm (input : CheckInput) {a : Nat} (h1 : 4294971392 ≤ a) (h2 : a < 4294971424) :
    ib input a = input.commitment.extractLsb' (8 * (a - 4294971392)) 8 := by
  unfold ib
  rw [bufs_eq, List.find?_cons_of_pos (p := fun b : InputBuffer => decide (b.address ≤ a ∧ a < b.address + b.length)) (decide_eq_true ⟨h1, (by show a < 4294971392 + (256 + 7) / 8; omega)⟩)]
  rfl

theorem not_cm (input : CheckInput) {a : Nat} (h : 4294971424 ≤ a) :
    ¬ ((fun b : InputBuffer => decide (b.address ≤ a ∧ a < b.address + b.length))
      (fixedBuffer 4294971392 input.commitment) = true) := by
  intro e
  obtain ⟨-, h'⟩ := of_decide_eq_true e
  change a < 4294971392 + (256 + 7) / 8 at h'
  omega

theorem not_posb (input : CheckInput) {a : Nat} (h : 8187289632 + 8 * input.positions.card ≤ a) :
    ¬ ((fun b : InputBuffer => decide (b.address ≤ a ∧ a < b.address + b.length))
      (positionsBuffer 8187289632 input.positions) = true) := by
  intro e
  obtain ⟨-, h'⟩ := of_decide_eq_true e
  change a < 8187289632 + 8 * (input.positions.sort (· ≤ ·)).length at h'
  rw [Finset.length_sort] at h'
  omega

theorem ib_pos (input : CheckInput) {a : Nat} (h1 : 8187289632 ≤ a) (h2 : a < 8187289632 + 8 * input.positions.card) :
    ib input a = (positionsBuffer 8187289632 input.positions).byteAt (a - 8187289632) := by
  have hK := card_le input
  unfold ib
  rw [bufs_eq, List.find?_cons_of_neg (p := fun b : InputBuffer => decide (b.address ≤ a ∧ a < b.address + b.length)) (not_cm input (by omega)),
    List.find?_cons_of_pos (p := fun b : InputBuffer => decide (b.address ≤ a ∧ a < b.address + b.length)) (decide_eq_true ⟨h1, (by
      show a < 8187289632 + 8 * (input.positions.sort (· ≤ ·)).length
      rw [Finset.length_sort]; omega)⟩)]
  rfl

theorem ib_val (input : CheckInput) {a : Nat} (h1 : 8321507424 ≤ a)
    (h2 : a < 8321507424 + 256 * input.positions.card) :
    ib input a = (valuesBuffer 8321507424 input.positions input.values).byteAt (a - 8321507424) := by
  have hK := card_le input
  unfold ib
  rw [bufs_eq, List.find?_cons_of_neg (p := fun b : InputBuffer => decide (b.address ≤ a ∧ a < b.address + b.length)) (not_cm input (by omega)),
    List.find?_cons_of_neg (p := fun b : InputBuffer => decide (b.address ≤ a ∧ a < b.address + b.length)) (not_posb input (by omega)),
    List.find?_cons_of_pos (p := fun b : InputBuffer => decide (b.address ≤ a ∧ a < b.address + b.length)) (decide_eq_true ⟨h1, (by
      show a < 8321507424 + 256 * (input.positions.attach.sort (fun i j => i.val ≤ j.val)).length
      rw [Finset.length_sort, Finset.card_attach]; omega)⟩)]
  rfl

theorem sum_bytes (x : Nat) : ∀ n, ∑ k ∈ Finset.range n, x / 2 ^ (8 * k) % 2 ^ 8 * 2 ^ (8 * k) = x % 2 ^ (8 * n)
  | 0 => by simp [Nat.mod_one]
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_bytes x n, show 8 * (n + 1) = 8 * n + 8 by ring, pow_add, Nat.mod_mul]
    ring

theorem view_eq (input : CheckInput) (w : Nat) (hw : 8 * w < 2 ^ 64) :
    memoryView (st0 input) w = BitVec.ofNat 64 (∑ j ∈ Finset.range 8, (ib input (8 * w + j)).toNat * 2 ^ (8 * j)) := by
  unfold memoryView wordAddress
  rw [MachineState.getMem, init_mem_sum, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]

/-- Memory below the commitment buffer is zero. -/
theorem view_low (input : CheckInput) {w : Nat} (hw : w < CMw) : memoryView (st0 input) w = 0 := by
  rw [view_eq input w (by unfold CMw at hw; omega), Finset.sum_eq_zero (fun j hj => by
    rw [Finset.mem_range] at hj
    rw [ib_low input (by unfold CMw at hw; omega)]
    simp)]
  rfl

theorem extract_byte_toNat {n : Nat} (v : BitVec n) (s : Nat) : (v.extractLsb' s 8).toNat = v.toNat / 2 ^ s % 2 ^ 8 := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem extract_word {n : Nat} (v : BitVec n) (s : Nat) :
    BitVec.ofNat 64 (∑ k ∈ Finset.range 8, (v.extractLsb' (s + 8 * k) 8).toNat * 2 ^ (8 * k)) = v.extractLsb' s 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rw [Finset.sum_congr rfl (fun k _ => by
    rw [extract_byte_toNat, pow_add, ← Nat.div_div_eq_div_mul]), sum_bytes]
  norm_num

/-- The commitment words. -/
theorem view_cm (input : CheckInput) {i : Nat} (hi : i < 4) :
    memoryView (st0 input) (CMw + i) = input.commitment.extractLsb' (64 * i) 64 := by
  rw [view_eq input _ (by unfold CMw; omega), ← extract_word]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [ib_cm input (by unfold CMw; omega) (by unfold CMw; omega),
    show 8 * (CMw + i) + k - 4294971392 = 8 * i + k by unfold CMw; omega,
    show 8 * (8 * i + k) = 64 * i + 8 * k by ring]

theorem view_W4_cm (input : CheckInput) : W4 (memoryView (st0 input)) CMw = input.commitment := by
  have e : (window (memoryView (st0 input)) CMw : Words 4) = digestWords input.commitment := by
    funext i
    exact view_cm input i.isLt
  unfold W4
  rw [e]
  exact pack_digest_words_digest _

/-- The position words. -/
theorem view_pos (input : CheckInput) {j : Nat} (hj : j < input.positions.card) :
    memoryView (st0 input) (IDXw + j) = BitVec.ofNat 64 (posOf input j).val := by
  have hK := card_le input
  have hP := (posOf input j).isLt
  change (posOf input j).val < 2 ^ 24 at hP
  rw [view_eq input _ (by unfold IDXw; omega)]
  congr 1
  rw [← Nat.mod_eq_of_lt (show (posOf input j).val < 2 ^ (8 * 8) by omega), ← sum_bytes]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [ib_pos input (by unfold IDXw; omega) (by unfold IDXw; omega)]
  simp only [positionsBuffer]
  rw [show 8 * (IDXw + j) + k - 8187289632 = 8 * j + k by unfold IDXw; omega,
    show (8 * j + k) / 8 = j by omega, show (8 * j + k) % 8 = k by omega]
  have e := posOf_eq input hj
  unfold sortedPos at e
  rw [e, BitVec.toNat_ofNat]

/-- The value words. -/
theorem view_val (input : CheckInput) {j : Nat} (hj : j < input.positions.card) {i : Nat} (hi : i < 32) :
    memoryView (st0 input) (VALw + 32 * j + i) = (ctxOf input).vals j ⟨i, hi⟩ := by
  have hK := card_le input
  rw [ctx_vals input hj, view_eq input _ (by unfold VALw; omega)]
  show _ = (input.values _).extractLsb' (64 * i) 64
  rw [← extract_word]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [ib_val input (by unfold VALw; omega) (by unfold VALw; omega)]
  simp only [valuesBuffer, show LEAF_SIZE / 8 = 256 from rfl]
  rw [show 8 * (VALw + 32 * j + i) + k - 8321507424 = 256 * j + (8 * i + k) by unfold VALw; omega,
    show (256 * j + (8 * i + k)) / 256 = j by omega, show (256 * j + (8 * i + k)) % 256 = 8 * i + k by omega]
  have e : (input.positions.attach.sort (fun i j => i.val ≤ j.val))[j]? = some ((sortedAtt input)[j]'
      (by rw [sortedAtt_length]; exact hj)) := List.getElem?_eq_getElem _
  rw [e, show 8 * (8 * i + k) = 64 * i + 8 * k by ring]

end GradedParent.C7
