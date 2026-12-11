import CommitGolfCandidate.GradedReference.C8Br
import CommitGolfCandidate.GradedReference.C7Load

/-! # C8: the official loader of the opening program, read as words

The opening program starts from `Submission.initialState .opening (trapdoor, positions)`. Its
memory, read as aligned 64-bit words: zero below the trapdoor buffer (`TDw`), the trapdoor words
from `TDw`, the sorted positions from `IDXw`. Nothing is assumed about the trapdoor or the
positions beyond their types. -/

namespace GradedParent.C8
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec GradedTwoPermutation.RV64
open GradedParent.C7 (AS Sim MEq sum_bytes extract_word extract_byte_toNat idx0 IDXw mbA)

set_option autoImplicit false

/-- Trapdoors of the candidate. -/
abbrev TD := BitVec (8 * 3892318208)

/-- The initial opening state. -/
abbrev ost0 (td : TD) (P : Positions) : MachineState := GradedReferenceImage.submission.initialState .opening (td, P)

/-- Word index of the trapdoor buffer. -/
def TDw : Nat := 536871428

/-! ### Sorted positions -/

def sortedO (P : Positions) : List Index := P.sort (· ≤ ·)

theorem sortedO_length (P : Positions) : (sortedO P).length = P.card := Finset.length_sort _

theorem cardO_le (P : Positions) : P.card ≤ 2 ^ 24 := by
  have := Finset.card_le_univ P
  rwa [Fintype.card_fin] at this

/-- The `j`-th opened position. -/
def posO (P : Positions) (j : Nat) : Index := (sortedO P).getD j idx0

theorem posO_eq (P : Positions) {j : Nat} (hj : j < P.card) : (sortedO P)[j]? = some (posO P j) := by
  unfold posO
  rw [List.getD_eq_getElem _ _ (by rw [sortedO_length]; exact hj), List.getElem?_eq_getElem]

theorem posO_lt (P : Positions) (j : Nat) : (posO P j).val < 16777216 := (posO P j).isLt

theorem posO_strict (P : Positions) {j : Nat} (hj : j + 1 < P.card) : (posO P j).val < (posO P (j + 1)).val := by
  have s := Finset.sortedLT_sort P
  have hl : j + 1 < (sortedO P).length := by rw [sortedO_length]; exact hj
  have := s (show (⟨j, by omega⟩ : Fin (sortedO P).length) < ⟨j + 1, hl⟩ from Fin.mk_lt_mk.mpr (by omega))
  unfold posO
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hl]
  exact this

theorem posO_mem (P : Positions) {j : Nat} (hj : j < P.card) : posO P j ∈ P := by
  have h := posO_eq P hj
  exact (Finset.mem_sort _).mp (List.mem_of_getElem? h)

/-- Every opened position is some `posO P j`. -/
theorem posO_surj (P : Positions) (i : Index) (hi : i ∈ P) : ∃ j, j < P.card ∧ posO P j = i := by
  have hm : i ∈ sortedO P := (Finset.mem_sort _).mpr hi
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem hm
  refine ⟨j, by rw [← sortedO_length]; exact hj, ?_⟩
  unfold posO
  rw [List.getD_eq_getElem _ _ hj]
  exact e

/-- The occupied cap groups (leaf nodes `256 + p / 2^16` of the cap tree). -/
def grpO (P : Positions) : Finset Nat :=
  (Finset.range P.card).image fun j => 256 + (posO P j).val / 2 ^ 16

theorem grpO_ok (P : Positions) : ∀ g ∈ grpO P, 256 ≤ g ∧ g < 512 := by
  intro g hg
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hg
  have := posO_lt P j
  omega

/-! ### Initial registers and memory -/

theorem odataBase : Riscv.dataBase (GradedReferenceImage.submission.image .opening) = 68719476736 := by
  unfold Riscv.dataBase
  rw [open_image_data]
  rfl

theorem obufs_eq (td : TD) (P : Positions) : GradedReferenceImage.submission.inputBuffers .opening (td, P) =
    [fixedBuffer 4294971424 td, positionsBuffer 8187289632 P] := rfl

/-- The loader's byte at an address. -/
def ibO (td : TD) (P : Positions) (address : Nat) : Byte :=
  match (GradedReferenceImage.submission.inputBuffers .opening (td, P)).find?
      (fun b => decide (b.address ≤ address ∧ address < b.address + b.length)) with
  | some b => b.byteAt (address - b.address)
  | none => if Riscv.dataBase (GradedReferenceImage.submission.image .opening) ≤ address then
      (GradedReferenceImage.submission.image .opening).data[address - Riscv.dataBase (GradedReferenceImage.submission.image .opening)]?.getD 0
    else 0

set_option maxRecDepth 100000 in
theorem oinit_mem_sum (td : TD) (P : Positions) (a : Word) :
    (ost0 td P).mem a = BitVec.ofNat 64 (∑ j ∈ Finset.range 8, (ibO td P (a.toNat + j)).toNat * 2 ^ (8 * j)) := by
  unfold ost0 Submission.initialState
  simp only [C6.mem_setReg']
  rfl

theorem ibO_low (td : TD) (P : Positions) {a : Nat} (ha : a < 4294971424) : ibO td P a = 0 := by
  unfold ibO
  rw [List.find?_eq_none.mpr (fun b hb => by
    have hb' : 4294971424 ≤ b.address := by
      rw [obufs_eq] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> simp [fixedBuffer, positionsBuffer]
    simp only [decide_eq_true_eq, not_and, not_lt]
    omega)]
  simp only [odataBase, show ¬ (68719476736 ≤ a) by omega, ite_false]

theorem not_tdb (td : TD) {a : Nat} (h : 4294971424 + 3892318208 ≤ a) :
    ¬ ((fun b : InputBuffer => decide (b.address ≤ a ∧ a < b.address + b.length)) (fixedBuffer 4294971424 td) = true) := by
  intro e
  obtain ⟨-, h'⟩ := of_decide_eq_true e
  change a < 4294971424 + (8 * 3892318208 + 7) / 8 at h'
  omega

theorem ibO_td (td : TD) (P : Positions) {a : Nat} (h1 : 4294971424 ≤ a) (h2 : a < 4294971424 + 3892318208) :
    ibO td P a = td.extractLsb' (8 * (a - 4294971424)) 8 := by
  unfold ibO
  rw [obufs_eq, List.find?_cons_of_pos (p := fun b : InputBuffer => decide (b.address ≤ a ∧ a < b.address + b.length))
    (decide_eq_true ⟨h1, (by show a < 4294971424 + (8 * 3892318208 + 7) / 8; omega)⟩)]
  rfl

theorem ibO_pos (td : TD) (P : Positions) {a : Nat} (h1 : 8187289632 ≤ a) (h2 : a < 8187289632 + 8 * P.card) :
    ibO td P a = (positionsBuffer 8187289632 P).byteAt (a - 8187289632) := by
  unfold ibO
  rw [obufs_eq, List.find?_cons_of_neg (p := fun b : InputBuffer => decide (b.address ≤ a ∧ a < b.address + b.length))
      (not_tdb td (by omega)),
    List.find?_cons_of_pos (p := fun b : InputBuffer => decide (b.address ≤ a ∧ a < b.address + b.length)) (decide_eq_true ⟨h1, (by
      show a < 8187289632 + 8 * (P.sort (· ≤ ·)).length
      rw [Finset.length_sort]; omega)⟩)]
  rfl

theorem oview_eq (td : TD) (P : Positions) (w : Nat) (hw : 8 * w < 2 ^ 64) :
    memoryView (ost0 td P) w = BitVec.ofNat 64 (∑ j ∈ Finset.range 8, (ibO td P (8 * w + j)).toNat * 2 ^ (8 * j)) := by
  unfold memoryView wordAddress
  rw [MachineState.getMem, oinit_mem_sum, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]

/-- Memory below the trapdoor buffer is zero. -/
theorem oview_low (td : TD) (P : Positions) {w : Nat} (hw : w < TDw) : memoryView (ost0 td P) w = 0 := by
  rw [oview_eq td P w (by unfold TDw at hw; omega), Finset.sum_eq_zero (fun j hj => by
    rw [Finset.mem_range] at hj
    rw [ibO_low td P (by unfold TDw at hw; omega)]
    simp)]
  rfl

/-- The trapdoor words. -/
theorem oview_td (td : TD) (P : Positions) {i : Nat} (hi : i < 486539776) :
    memoryView (ost0 td P) (TDw + i) = td.extractLsb' (64 * i) 64 := by
  rw [oview_eq td P _ (by unfold TDw; omega), ← extract_word]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [ibO_td td P (by unfold TDw; omega) (by unfold TDw; omega),
    show 8 * (TDw + i) + k - 4294971424 = 8 * i + k by unfold TDw; omega,
    show 8 * (8 * i + k) = 64 * i + 8 * k by ring]

/-- The position words. -/
theorem oview_pos (td : TD) (P : Positions) {j : Nat} (hj : j < P.card) :
    memoryView (ost0 td P) (IDXw + j) = BitVec.ofNat 64 (posO P j).val := by
  have hK := cardO_le P
  have hP := posO_lt P j
  rw [oview_eq td P _ (by unfold IDXw; omega)]
  congr 1
  rw [← Nat.mod_eq_of_lt (show (posO P j).val < 2 ^ (8 * 8) by omega), ← sum_bytes]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [ibO_pos td P (by unfold IDXw; omega) (by unfold IDXw; omega)]
  simp only [positionsBuffer]
  rw [show 8 * (IDXw + j) + k - 8187289632 = 8 * j + k by unfold IDXw; omega,
    show (8 * j + k) / 8 = j by omega, show (8 * j + k) % 8 = k by omega]
  have e := posO_eq P hj
  unfold sortedO at e
  rw [e, BitVec.toNat_ofNat]

/-- The initial abstract state. -/
def oa0 (td : TD) (P : Positions) : AS := ⟨fun r => (ost0 td P).getReg r, memoryView (ost0 td P)⟩

theorem oa0_get (td : TD) (P : Positions) (r : Reg) : (oa0 td P).get r = (ost0 td P).getReg r := by
  cases r <;> rfl

theorem osim0 (td : TD) (P : Positions) : Sim (ost0 td P) (oa0 td P) :=
  ⟨fun r => (oa0_get td P r).symm, fun _ _ => rfl⟩

theorem opc0 (td : TD) (P : Positions) : (ost0 td P).pc.toNat = 4096 + 4 * 0 := rfl

theorem oa0_x12 (td : TD) (P : Positions) : (oa0 td P).get .x12 = BitVec.ofNat 64 4294971424 := rfl
theorem oa0_x13 (td : TD) (P : Positions) : (oa0 td P).get .x13 = BitVec.ofNat 64 8187289632 := rfl
theorem oa0_x15 (td : TD) (P : Positions) : (oa0 td P).get .x15 = BitVec.ofNat 64 12616474720 := rfl
theorem oa0_x16 (td : TD) (P : Positions) : (oa0 td P).get .x16 = BitVec.ofNat 64 P.card := rfl

theorem oview_mark0 (td : TD) (P : Positions) {n : Nat} (hn : n < 4096) : mbA (memoryView (ost0 td P)) n = 0 := by
  unfold mbA
  rw [oview_low td P (by unfold TDw; omega), C6.extractByte_zero]

end GradedParent.C8
