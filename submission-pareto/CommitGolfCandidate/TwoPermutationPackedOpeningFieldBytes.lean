import CommitGolfCandidate.WriteMemory
import CommitGolfCandidate.ProjectedHalfword
import RiscvZkvm.Rv64.Logic.ByteOps

/-! Byte-level lemmas used by the shift-merged field copies (`TwoPermutationPackedOpeningFieldOps`).
They are copied verbatim from the pack-pass module `TwoPermutationPackedOpeningPack` of the packed-proof
lineage, keeping its namespace, so that the field-copy proofs also build in this opener, which has no pack pass. -/
namespace TwoPermutationPrototype.PackedOpening.Pack
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64

theorem mem_setReg' (s : MachineState) (r : Reg) (v : Word) : (s.setReg r v).mem = s.mem := by
  cases r <;> rfl

theorem getByte_of_mem {s t : MachineState} (h : s.mem = t.mem) (a : Word) : s.getByte a = t.getByte a := by
  simp only [MachineState.getByte, MachineState.getMem, h]

/-! Word arithmetic on `BitVec.ofNat` values. -/

theorem w_add (a c : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 c = BitVec.ofNat 64 (a + c) := by
  apply BitVec.eq_of_toNat_eq; simp

theorem toNat_w (a : Nat) (ha : a < 2^64) : (BitVec.ofNat 64 a).toNat = a := by
  simp; omega

theorem w_inj (a c : Nat) (ha : a < 2^64) (hc : c < 2^64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 c ↔ a = c := by
  constructor
  · intro e; have := congrArg BitVec.toNat e; rwa [toNat_w a ha, toNat_w c hc] at this
  · intro e; rw [e]

theorem eb_srl (v : Word) (a i : Nat) :
    extractByte (v >>> (8*a)) i = if i + a < 8 then extractByte v (i + a) else 0 := by
  unfold extractByte
  split_ifs with h
  · apply BitVec.eq_of_getLsbD_eq; intro t ht
    simp [BitVec.getLsbD_ushiftRight, ht]
    congr 1; ring
  · apply BitVec.eq_of_getLsbD_eq; intro t ht
    simp [BitVec.getLsbD_ushiftRight, ht]
    apply BitVec.getLsbD_of_ge; omega

theorem eb_sll (v : Word) (a i : Nat) (hi : i < 8) :
    extractByte (v <<< (8*a)) i = if a ≤ i then extractByte v (i - a) else 0 := by
  unfold extractByte
  split_ifs with h
  · apply BitVec.eq_of_getLsbD_eq; intro t ht
    simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, ht]
    rw [show i * 8 + t - 8 * a = (i - a) * 8 + t by omega]
    simp; omega
  · apply BitVec.eq_of_getLsbD_eq; intro t ht
    simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, ht]
    omega

theorem eb_or (v w : Word) (i : Nat) : extractByte (v ||| w) i = extractByte v i ||| extractByte w i := by
  unfold extractByte
  apply BitVec.eq_of_getLsbD_eq; intro t ht
  simp [ht]

theorem eb_trunc16 (v : Word) (j : Nat) (hj : j < 2) :
    ((v.truncate 16) >>> (j * 8)).truncate 8 = extractByte v j := by
  unfold extractByte
  apply BitVec.eq_of_getLsbD_eq; intro t ht
  simp [BitVec.getLsbD_ushiftRight, ht]
  intro _; omega

theorem byteOffset_aligned' (word i : Nat) (small : i < 8) :
    byteOffset (BitVec.ofNat 64 (8*word+i)) = i := by
  unfold byteOffset
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  change ((8*word+i)%2^64) &&& (2^3-1) = i
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem align_word' (word i : Nat) (small : i < 8) :
    alignToDword (BitVec.ofNat 64 (8*word+i)) = BitVec.ofNat 64 (8*word) := by
  have split := alignToDword_add_byteOffset (BitVec.ofNat 64 (8*word+i))
  rw [byteOffset_aligned' word i small] at split
  have joined : BitVec.ofNat 64 (8*word) + BitVec.ofNat 64 i = BitVec.ofNat 64 (8*word+i) := by
    rw [← BitVec.ofNat_add]
  have eq := congrArg (fun v : Word => v-BitVec.ofNat 64 i) (split.trans joined.symm)
  simpa only [BitVec.add_sub_cancel] using eq

theorem word_parts (a : Word) : a = BitVec.ofNat 64 (8*(a.toNat/8) + a.toNat%8) := by
  apply BitVec.eq_of_toNat_eq; rw [toNat_w _ (by omega)]; omega

theorem align_eq (a : Word) : alignToDword a = BitVec.ofNat 64 (8*(a.toNat/8)) := by
  conv_lhs => rw [word_parts a]
  exact align_word' _ _ (by omega)

theorem off_eq (a : Word) : byteOffset a = a.toNat % 8 := by
  conv_lhs => rw [word_parts a]
  exact byteOffset_aligned' _ _ (by omega)

theorem load_dword_byte (s : MachineState) (A i : Nat) (hA : A % 8 = 0) (hi : i < 8) (hA' : A + 8 < 2^64) :
    s.getByte (BitVec.ofNat 64 (A + i)) = extractByte (s.getMem (BitVec.ofNat 64 A)) i := by
  unfold MachineState.getByte
  rw [align_eq, off_eq, toNat_w _ (by omega)]
  congr 2
  · congr 1; omega
  · omega

theorem store_dword_byte (s : MachineState) (A : Nat) (v : Word) (hA : A % 8 = 0) (hA' : A < 2^64) (a : Word) :
    (s.setMem (BitVec.ofNat 64 A) v).getByte a =
      if A ≤ a.toNat ∧ a.toNat < A + 8 then extractByte v (a.toNat - A) else s.getByte a := by
  have ha := a.isLt
  unfold MachineState.getByte
  rw [align_eq, off_eq]
  simp only [MachineState.getMem, MachineState.setMem, beq_iff_eq]
  by_cases h : 8*(a.toNat/8) = A
  · rw [if_pos (by rw [h]), if_pos (by omega)]
    congr 1; omega
  · rw [if_neg (by rw [w_inj _ _ (by omega) hA']; exact h), if_neg (by omega)]

theorem store_half_byte (s : MachineState) (A : Nat) (h : BitVec 16) (hA : A % 2 = 0) (hA' : A + 2 < 2^64)
    (a : Word) :
    (s.setHalfword (BitVec.ofNat 64 A) h).getByte a =
      if A ≤ a.toNat ∧ a.toNat < A + 2 then (h >>> ((a.toNat - A) * 8)).truncate 8 else s.getByte a := by
  have ha := a.isLt
  rw [ProjectedHalfword.store_byte, align_eq a, align_eq (BitVec.ofNat 64 A), off_eq a, off_eq (BitVec.ofNat 64 A),
    toNat_w _ (by omega : A < 2^64)]
  by_cases g : A ≤ a.toNat ∧ a.toNat < A + 2
  · rw [if_pos ⟨by congr 1; omega, by omega⟩, if_pos g]
    congr 2; omega
  · rw [if_neg, if_neg g]
    rintro ⟨h1, h2⟩
    rw [w_inj _ _ (by omega) (by omega)] at h1
    omega

theorem getByte_setPC' (s : MachineState) (p a : Word) : (s.setPC p).getByte a = s.getByte a := rfl

theorem shamt8 : ∀ a : Fin 8, (BitVec.ofNat 6 (8*a.val)).toNat = 8*a.val := by decide

/-! The invariant. -/

end TwoPermutationPrototype.PackedOpening.Pack
