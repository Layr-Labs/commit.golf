import CommitGolfCandidate.QOpeningCapPreparation
import CommitGolfCandidate.QOpeningMarks
import RiscvZkvm.Rv64.Bytes

/-! # Byte-wide cap marks

The opener keeps one occupancy *byte* per cap node at `markBase + node` (`markBase = 2040`). The
record tail stores it with `sb x23,2040(x6)`, the parent sweep builds four parents per `ld`, and
every cursor lookup is a single `lbu x28,2040(x6)`.

This module gives the byte view of the machine memory used by those proofs: `getByte` after
`setByte`, the dword holding a mark, and the byte-mark versions of `RecordMarks` and `CapContext`.
-/

namespace TwoPermutationPrototype.QuadOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64
open QOpening (markBase markWord groupsBefore trapdoorBase proofBase)

/-! ### Bytes inside a dword -/

theorem bm_lsb255 (k : Nat) : (255#64).getLsbD k = decide (k < 8) := by
  rcases Nat.lt_or_ge k 8 with h | h
  · interval_cases k <;> rfl
  · simp only [BitVec.getLsbD_ofNat, decide_eq_false (Nat.not_lt.mpr h)]
    have : Nat.testBit 255 k = false := Nat.testBit_lt_two_pow (by
      calc 255 < 2^8 := by decide
        _ ≤ 2^k := Nat.pow_le_pow_right (by decide) h)
    simp [this]

theorem bm_extract_replace_other (w : Word) (p q : Nat) (hq : q < 8) (ne : p ≠ q) (b : BitVec 8) :
    extractByte (replaceByte w p b) q = extractByte w q := by
  unfold extractByte replaceByte
  ext i hi
  simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, bm_lsb255]
  have A : q*8+i < 64 := by omega
  by_cases B : q*8+i < p*8
  · simp [A, B]
  · have D : ¬ (q*8+i-p*8 < 8) := by omega
    simp [A, B, D, BitVec.getLsbD_of_ge b _ (by omega : 8 ≤ q*8+i-p*8)]

theorem bm_extract_replace_same (w : Word) (p : Nat) (hp : p < 8) (b : BitVec 8) :
    extractByte (replaceByte w p b) p = b := by
  unfold extractByte replaceByte
  ext i hi
  simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, bm_lsb255]
  have A : p*8+i < 64 := by omega
  simp [A, hi]
  intro; omega

theorem bm_align_offset (a : Word) : alignToDword a + BitVec.ofNat 64 (byteOffset a) = a := by
  unfold alignToDword byteOffset
  simp
  rw [BitVec.add_eq_or_of_and_eq_zero]
  · ext i hi; simp
    interval_cases i <;> simp
  · ext i hi; simp
    interval_cases i <;> simp

theorem bm_getByte_setByte (s : MachineState) (a a' : Word) (b : BitVec 8) :
    (s.setByte a b).getByte a' = if a' = a then b else s.getByte a' := by
  unfold MachineState.getByte MachineState.setByte
  simp only [MachineState.getMem, MachineState.setMem]
  by_cases al : alignToDword a' = alignToDword a
  · simp only [al, beq_self_eq_true, ite_true]
    by_cases off : byteOffset a' = byteOffset a
    · have : a' = a := by rw [← bm_align_offset a', ← bm_align_offset a, al, off]
      subst this; simp [bm_extract_replace_same _ _ (byteOffset_lt_8 (addr := a'))]
    · have ne : a' ≠ a := fun h => off (h ▸ rfl)
      simp only [ne, ite_false]
      rw [bm_extract_replace_other _ _ _ (byteOffset_lt_8 (addr := a')) (Ne.symm off)]
  · have ne : a' ≠ a := fun h => al (h ▸ rfl)
    simp [al, ne]

/-- `setByte` leaves every dword other than the target's unchanged. -/
theorem bm_getMem_setByte (s : MachineState) (a a' : Word) (b : BitVec 8) (far : a' ≠ alignToDword a) :
    (s.setByte a b).getMem a' = s.getMem a' := by
  simp [MachineState.setByte, MachineState.getMem, MachineState.setMem, far]

theorem bm_setByte_mem (s : MachineState) (a : Word) (b : BitVec 8) :
    (s.setByte a b).mem = (s.setMem (alignToDword a) (replaceByte (s.getMem (alignToDword a)) (byteOffset a) b)).mem :=
  rfl

theorem bm_byte_offset_nat (x : Nat) : byteOffset (BitVec.ofNat 64 x) = x % 8 := by
  unfold byteOffset
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [show (7 : Nat) % 2^64 = 2^3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem bm_align_nat (x : Nat) (small : x < 2^64) :
    alignToDword (BitVec.ofNat 64 x) = BitVec.ofNat 64 (8 * (x / 8)) := by
  have e := bm_align_offset (BitVec.ofNat 64 x)
  rw [bm_byte_offset_nat] at e
  have : alignToDword (BitVec.ofNat 64 x) = BitVec.ofNat 64 x - BitVec.ofNat 64 (x % 8) := by
    exact BitVec.eq_sub_iff_add_eq.mpr e
  rw [this, BitVec.ofNat_sub_ofNat_of_le (w := 64) _ _ (by omega) (Nat.mod_le _ _)]
  congr 1
  omega

/-! ### Mark bytes -/

/-- The mark of cap node `node`: the byte at `markBase + node`, zero-extended. -/
def machineMarks (state : MachineState) (node : Nat) : Word :=
  (state.getByte (BitVec.ofNat 64 (markBase + node))).zeroExtend 64

/-- The dword holding node `node`'s mark. -/
def markDword (node : Nat) : Nat := markBase + 8 * (node / 8)

theorem mark_align (node : Nat) (small : node < 2^32) :
    alignToDword (BitVec.ofNat 64 (markBase + node)) = BitVec.ofNat 64 (markDword node) := by
  rw [bm_align_nat _ (by unfold markBase; omega)]
  unfold markDword markBase
  congr 1
  omega

theorem mark_offset (node : Nat) : byteOffset (BitVec.ofNat 64 (markBase + node)) = node % 8 := by
  rw [bm_byte_offset_nat]; unfold markBase; omega

theorem machine_marks_dword (state : MachineState) (node : Nat) (small : node < 2^32) :
    machineMarks state node =
      (extractByte (state.getMem (BitVec.ofNat 64 (markDword node))) (node % 8)).zeroExtend 64 := by
  unfold machineMarks MachineState.getByte
  rw [mark_align node small, mark_offset]

theorem marks_of_mem {a b : MachineState} (same : a.mem = b.mem) (node : Nat) :
    machineMarks a node = machineMarks b node := by
  unfold machineMarks MachineState.getByte MachineState.getMem
  rw [same]

theorem marks_of_dword {a b : MachineState} (node : Nat) (small : node < 2^32)
    (same : a.getMem (BitVec.ofNat 64 (markDword node)) = b.getMem (BitVec.ofNat 64 (markDword node))) :
    machineMarks a node = machineMarks b node := by
  rw [machine_marks_dword a node small, machine_marks_dword b node small, same]

theorem mark_dword_bounds (node : Nat) (inside : node < 512) :
    markBase ≤ markDword node ∧ markDword node + 8 ≤ markBase + 512 ∧ markDword node % 8 = 0 := by
  unfold markDword markBase; omega

theorem mark_dword_before_trapdoor (node : Nat) (inside : node < 512) : markDword node + 8 ≤ trapdoorBase := by
  have := QOpening.marks_before_trapdoor
  unfold markDword; unfold markBase at *; omega

/-- A mark store changes exactly its own mark. -/
theorem machine_marks_setByte (s : MachineState) (node other : Nat) (b : BitVec 8)
    (small : node < 2^32) (otherSmall : other < 2^32) :
    machineMarks (s.setByte (BitVec.ofNat 64 (markBase + node)) b) other =
      if other = node then b.zeroExtend 64 else machineMarks s other := by
  unfold machineMarks
  rw [bm_getByte_setByte]
  by_cases same : other = node
  · subst same; simp
  · have : BitVec.ofNat 64 (markBase + other) ≠ BitVec.ofNat 64 (markBase + node) := by
      intro e
      have := QOpening.nat_address_injective (by unfold markBase; omega) (by unfold markBase; omega) e
      omega
    simp [same, this]

/-- A mark store leaves every dword outside its own mark dword unchanged. -/
theorem mark_store_frame (s : MachineState) (node : Nat) (b : BitVec 8) (address : Nat)
    (small : node < 2^32) (fit : address < 2^64) (far : address ≠ markDword node) :
    (s.setByte (BitVec.ofNat 64 (markBase + node)) b).getMem (BitVec.ofNat 64 address) =
      s.getMem (BitVec.ofNat 64 address) := by
  apply bm_getMem_setByte
  rw [mark_align node small]
  intro e
  exact far (QOpening.nat_address_injective fit (by unfold markDword markBase; omega) e)

theorem byte_access_valid (address : Nat) (bounded : address + 1 ≤ MEMORY_BYTES) :
    accessValid (BitVec.ofNat 64 address) 1 = true := by
  have small : address < 2^64 := by unfold MEMORY_BYTES at bounded; omega
  simp only [accessValid, rangeValid, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_one,
    Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by omega, trivial⟩

theorem mark_access_valid (node : Nat) (inside : node < 512) :
    accessValid (BitVec.ofNat 64 (markBase + node)) 1 = true :=
  byte_access_valid _ (by unfold markBase MEMORY_BYTES; omega)

/-! ### Record and cap invariants over byte marks -/

def RecordMarks (positions : Positions) (state : MachineState) (ordinal : Nat) : Prop :=
  ∀ node < 512, machineMarks state node = if node ∈ groupsBefore positions ordinal then 1 else 0

structure CapContext (groups : List Nat) (state : MachineState) : Prop where
  heap : state.getReg .x25 = BitVec.ofNat 64 trapdoorBase
  markBaseWord : state.getReg .x26 = BitVec.ofNat 64 markBase
  capLeavesWord : state.getReg .x27 = 256#64
  proofStart : state.getReg .x20 = BitVec.ofNat 64 proofBase
  markValue : ∀ node, 0 < node → node < 512 → machineMarks state node = markWord groups node

/-- The cap blocks preserve the fixed ABI registers and the mark bytes. -/
theorem CapContext.of_preserved {groups : List Nat} {before after : MachineState}
    (context : CapContext groups before)
    (register : ∀ r, r ∈ ([.x25, .x26, .x27, .x20] : List Reg) →
      after.getReg r = before.getReg r)
    (marks : ∀ node, 0 < node → node < 512 → machineMarks after node = machineMarks before node) :
    CapContext groups after :=
  ⟨(register .x25 (by decide)).trans context.heap,
   (register .x26 (by decide)).trans context.markBaseWord,
   (register .x27 (by decide)).trans context.capLeavesWord,
   (register .x20 (by decide)).trans context.proofStart,
   fun node positive bounded => (marks node positive bounded).trans (context.markValue node positive bounded)⟩

/-- Marks are read only from the 64 mark dwords. -/
theorem CapContext.of_dwords {groups : List Nat} {before after : MachineState}
    (context : CapContext groups before)
    (register : ∀ r, r ∈ ([.x25, .x26, .x27, .x20] : List Reg) →
      after.getReg r = before.getReg r)
    (dwords : ∀ node, node < 512 →
      after.getMem (BitVec.ofNat 64 (markDword node)) = before.getMem (BitVec.ofNat 64 (markDword node))) :
    CapContext groups after :=
  context.of_preserved register (fun node _ inside => marks_of_dword node (by omega) (dwords node inside))

end TwoPermutationPrototype.QuadOpening
