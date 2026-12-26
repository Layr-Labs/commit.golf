import CommitGolfCandidate.FastCommit.Blocks

/-! Lane A, fast S1U1 commit: generic helper lemmas.

Part 1 (proved): helpers ported verbatim from a008ce36 `CommitProof.lean` (made public), plus
`copy4Block_spec` generalised to `dst = .x27` (used by the level copy `fcB_hcopy = copy4Block .x27`).
Part 2 (owner A1, proved): new generic lemmas for the in-place S1U1 code.
Keep every statement of Part 2 as is (other files use them); add more lemmas freely. -/

namespace CommitGolfCandidate
open CommitGolf CommitGolf.Riscv CommitGolf.ArtifactEncoding RiscvZkvm.Rv64 OracleComp OracleSpec

attribute [local irreducible] CommitGolf.Artifact.commitCode CommitGolf.Artifact.commitData

/-! ### Small Arithmetic & Memory Helpers (No Bare `omega` in Deep Contexts) -/

theorem c_se12_0 : signExtend12 0#12 = 0 := by decide
theorem c_se12_1 : signExtend12 1#12 = BitVec.ofNat 64 1 := by decide
theorem c_se12_2 : signExtend12 2#12 = BitVec.ofNat 64 2 := by decide
theorem c_se12_4 : signExtend12 4#12 = BitVec.ofNat 64 4 := by decide
theorem c_se12_8 : signExtend12 8#12 = BitVec.ofNat 64 8 := by decide
theorem c_se12_15 : signExtend12 15#12 = BitVec.ofNat 64 15 := by decide
theorem c_se12_16 : signExtend12 16#12 = BitVec.ofNat 64 16 := by decide
theorem c_se12_17 : signExtend12 17#12 = BitVec.ofNat 64 17 := by decide
theorem c_se12_24 : signExtend12 24#12 = BitVec.ofNat 64 24 := by decide
theorem c_se12_32 : signExtend12 32#12 = BitVec.ofNat 64 32 := by decide
theorem c_se12_64 : signExtend12 64#12 = BitVec.ofNat 64 64 := by decide
theorem c_se12_95 : signExtend12 95#12 = BitVec.ofNat 64 95 := by decide
theorem c_se12_96 : signExtend12 96#12 = BitVec.ofNat 64 96 := by decide
theorem c_se12_119 : signExtend12 119#12 = BitVec.ofNat 64 119 := by decide
theorem c_se12_128 : signExtend12 128#12 = BitVec.ofNat 64 128 := by decide
theorem c_se12_256 : signExtend12 256#12 = BitVec.ofNat 64 256 := by decide

theorem c_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add (n := 64) a b).symm

theorem mem_subset_of_all {α : Type} [DecidableEq α] (l1 l2 : List α)
    (hall : l1.all (fun x => decide (x ∈ l2)) = true) {x : α} (hx : x ∈ l1) : x ∈ l2 := by
  rw [List.all_eq_true] at hall
  exact of_decide_eq_true (hall x hx)

theorem c_mask4 (n : Nat) (_hlt : n < 2 ^ 64) (heven : n % 2 = 0) :
    (BitVec.ofNat 64 n) &&& ~~~1#64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hk, decide_true, Bool.true_and]
  cases k with
  | zero =>
    simp only [show (1#64).getLsbD 0 = true by decide, Bool.not_true, Bool.and_false,
      BitVec.getLsbD_ofNat, hk, decide_true, Bool.true_and, Nat.testBit_zero]
    simp [heven]
  | succ k' =>
    have h1k : (1#64).getLsbD (k' + 1) = false := by
      rw [BitVec.getLsbD, BitVec.toNat_ofNat]
      exact Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
    simp only [h1k, Bool.not_false, Bool.and_true]

theorem bv64_ne_of_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro h
  have hn := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hn
  omega

theorem readBuffer_32_congr (s1 s2 : MachineState) (ptr : Nat) (hal : ptr % 8 = 0)
    (heq : ∀ j < 4, s1.getMem (BitVec.ofNat 64 (ptr + 8 * j)) = s2.getMem (BitVec.ofNat 64 (ptr + 8 * j))) :
    readBuffer s1 ptr 32 = readBuffer s2 ptr 32 := by
  rw [readBuffer_32_eq_ofWords4 s1 ptr hal, readBuffer_32_eq_ofWords4 s2 ptr hal]
  have h0 := heq 0 (by decide)
  have h1 := heq 1 (by decide)
  have h2 := heq 2 (by decide)
  have h3 := heq 3 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero] at h0
  rw [h0, h1, h2, h3]

theorem len_eq : LENGTH = 16777216 := rfl
theorem depth_eq : DEPTH = 24 := rfl
theorem cap_eq : CAP_START = 17 := rfl
theorem mem_eq : MEMORY_BYTES = 68719476736 := rfl
theorem sh1_toNat : (1#6).toNat = 1 := rfl
theorem sh2_toNat : (2#6).toNat = 2 := rfl
theorem sh5_toNat : (5#6).toNat = 5 := rfl
theorem sh6_toNat : (6#6).toNat = 6 := rfl
theorem sh8_toNat : (8#6).toNat = 8 := rfl
theorem sh11_toNat : (11#6).toNat = 11 := rfl

theorem alignToDword_ofNat (a : Nat) (_ha : a < 2 ^ 64) :
    alignToDword (BitVec.ofNat 64 a) = BitVec.ofNat 64 (8 * (a / 8)) := by
  unfold alignToDword
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, hk, decide_true, Bool.true_and]
  have hpow : 8 * (a / 8) = (a >>> 3) <<< 3 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  rw [hpow, Nat.testBit_shiftLeft]
  by_cases h3 : k < 3
  · interval_cases k
    · simp [show Nat.testBit 7 0 = true by decide]
    · simp [show Nat.testBit 7 1 = true by decide]
    · simp [show Nat.testBit 7 2 = true by decide]
  · have h7k : Nat.testBit 7 k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 7 < 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp only [h7k, Bool.not_false, Bool.and_true, show 3 ≤ k by omega, decide_true, Bool.true_and,
      Nat.testBit_shiftRight]
    exact congrArg (Nat.testBit a) (by omega)

theorem getByte_eq_of_getMem_eq (s1 s2 : MachineState) (a : Nat) (ha : a < 2 ^ 64)
    (hm : s1.getMem (BitVec.ofNat 64 (8 * (a / 8))) = s2.getMem (BitVec.ofNat 64 (8 * (a / 8)))) :
    s1.getByte (BitVec.ofNat 64 a) = s2.getByte (BitVec.ofNat 64 a) := by
  simp only [MachineState.getByte, alignToDword_ofNat a ha, hm]

theorem maskSaltByte_eq_of_getMem_eq (s1 s2 : MachineState) (b a : Nat) (ha : a < 2 ^ 64)
    (hm : s1.getMem (BitVec.ofNat 64 (8 * (a / 8))) = s2.getMem (BitVec.ofNat 64 (8 * (a / 8)))) :
    maskSaltByte b (s1.getByte (BitVec.ofNat 64 a)) = maskSaltByte b (s2.getByte (BitVec.ofNat 64 a)) :=
  congrArg (maskSaltByte b) (getByte_eq_of_getMem_eq s1 s2 a ha hm)

theorem c_ofNat_shl (a k : Nat) :
    (BitVec.ofNat 64 a) <<< k = BitVec.ofNat 64 (a * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_mul_mod]

theorem c_ofNat_shr (a k : Nat) (ha : a < 2 ^ 64) :
    (BitVec.ofNat 64 a) >>> k = BitVec.ofNat 64 (a / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

theorem c_ult_of_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a < b) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = true := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    decide_eq_true_eq]
  exact h

theorem c_ult_of_ge {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : b ≤ a) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = false := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    decide_eq_false_iff_not]
  omega

theorem heapSlot_lt_2len {h u : Nat} (hh : h < DEPTH) (hu : u < 2 ^ (DEPTH - h)) :
    heapSlot h u < 2 * LENGTH := by
  unfold heapSlot LENGTH DEPTH LOG_LENGTH at *
  have h1 : 2 ^ (24 - h) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem heapSlot_ne_of_lt {h1 u1 h2 u2 : Nat} (hh : h1 < h2) (hh2 : h2 ≤ DEPTH)
    (hu2 : u2 < 2 ^ (DEPTH - h2)) : heapSlot h1 u1 ≠ heapSlot h2 u2 := by
  unfold heapSlot at *
  have hpow : 2 * 2 ^ (DEPTH - h2) ≤ 2 ^ (DEPTH - h1) := by
    rw [show 2 * 2 ^ (DEPTH - h2) = 2 ^ (DEPTH - h2 + 1) by rw [Nat.pow_succ]; omega]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem heapSlot_ne_same {h u1 u2 : Nat} (hne : u1 ≠ u2) :
    heapSlot h u1 ≠ heapSlot h u2 := by
  unfold heapSlot; omega

theorem heap_word_ne_heap_word {s1 s2 j k : Nat} (hs1 : s1 < 2 * LENGTH) (hs2 : s2 < 2 * LENGTH)
    (hj : j < 4) (hk : k < 4) (hne : s1 ≠ s2) :
    BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * s1 + 8 * j) ≠
      BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * s2 + 8 * k) :=
  bv64_ne_of_lt (by unfold COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
    (by unfold COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega) (by omega)

theorem heap_word_ne_io {s j k : Nat} (hs : s < 2 * LENGTH) (hj : j < 4) (hk : k < 8) :
    BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * s + 8 * j) ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k) :=
  bv64_ne_of_lt (by unfold COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
    (by unfold SCRATCH_IO; omega) (by unfold COMMIT_TRAP_BASE SCRATCH_IO LENGTH LOG_LENGTH at *; omega)

theorem salt_dw_ne_heap_word {i : Index} {b s k : Nat} (hb : b < 15)
    (hs : s < 2 * LENGTH) (hk : k < 4) :
    BitVec.ofNat 64 (8 * ((COMMIT_SALT_BASE + 16 * i.val + b) / 8)) ≠
      BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * s + 8 * k) := by
  have hi := i.isLt
  have hdw : 8 * ((COMMIT_SALT_BASE + 16 * i.val + b) / 8) = COMMIT_SALT_BASE + 16 * i.val + 8 * (b / 8) := by
    unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH; omega
  rw [hdw]
  exact bv64_ne_of_lt (by unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
    (by unfold COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
    (by unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)

theorem salt_dw_ne_io {i : Index} {b k : Nat} (hb : b < 15) (hk : k < 8) :
    BitVec.ofNat 64 (8 * ((COMMIT_SALT_BASE + 16 * i.val + b) / 8)) ≠
      BitVec.ofNat 64 (SCRATCH_IO + 8 * k) := by
  have hi := i.isLt
  have hdw : 8 * ((COMMIT_SALT_BASE + 16 * i.val + b) / 8) = COMMIT_SALT_BASE + 16 * i.val + 8 * (b / 8) := by
    unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH; omega
  rw [hdw]
  exact bv64_ne_of_lt (by unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
    (by unfold SCRATCH_IO; omega)
    (by unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE SCRATCH_IO LENGTH LOG_LENGTH at *; omega)

theorem msg_word_ne_heap_word {u w s k : Nat} (hu : u < LENGTH) (hw : w < 32)
    (hs : s < 2 * LENGTH) (hk : k < 4) :
    BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * w) ≠
      BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * s + 8 * k) :=
  bv64_ne_of_lt (by unfold COMMIT_MSG_BASE LENGTH LOG_LENGTH at *; omega)
    (by unfold COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
    (by unfold COMMIT_MSG_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)

theorem msg_word_ne_io {u w k : Nat} (hu : u < LENGTH) (hw : w < 32) (hk : k < 8) :
    BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * w) ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k) :=
  bv64_ne_of_lt (by unfold COMMIT_MSG_BASE LENGTH LOG_LENGTH at *; omega)
    (by unfold SCRATCH_IO; omega)
    (by unfold COMMIT_MSG_BASE SCRATCH_IO LENGTH LOG_LENGTH at *; omega)

theorem wordOf256_mask248 (d : Digest) (j : Nat) (hj : j < 4) :
    wordOf256 (mask248 d) j =
      if j = 3 then ((wordOf256 d 3) <<< 8) >>> 8 else wordOf256 d j := by
  interval_cases j
  · simp only [show ¬ ((0 : Nat) = 3) by decide, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    simp only [wordOf256, mask248, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      hbit, decide_true, Bool.true_and, Nat.mul_zero, Nat.zero_add,
      show bit < 248 by omega, ↓reduceIte]
  · simp only [show ¬ ((1 : Nat) = 3) by decide, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    simp only [wordOf256, mask248, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      hbit, decide_true, Bool.true_and, Nat.mul_one, Nat.zero_add,
      show 64 + bit < 248 by omega, ↓reduceIte]
  · simp only [show ¬ ((2 : Nat) = 3) by decide, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    simp only [wordOf256, mask248, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      hbit, decide_true, Bool.true_and, Nat.zero_add,
      show 64 * 2 + bit < 248 by omega, ↓reduceIte]
  · simp only [↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    simp only [wordOf256, mask248, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, hbit, decide_true, Bool.true_and, Nat.zero_add]
    by_cases h56 : bit < 56
    · simp only [show 64 * 3 + bit < 248 by omega, show 8 + bit < 64 by omega,
        show ¬ (8 + bit < 8) by omega, show 8 + bit - 8 = bit by omega,
        hbit, ↓reduceIte, decide_true, decide_false, Bool.not_false, Bool.true_and]
    · simp only [show ¬ (64 * 3 + bit < 248) by omega, show ¬ (8 + bit < 64) by omega,
        ↓reduceIte, decide_false, Bool.false_and]
      simp

theorem word64_eq_of_extractByte (a b : Word64)
    (h : ∀ k < 8, extractByte a k = extractByte b k) : a = b := by
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  have hk := congrArg (fun x : Byte => x.getLsbD (bit % 8)) (h (bit / 8) (by omega))
  have hmod : bit % 8 < 8 := Nat.mod_lt bit (by decide)
  have hdiv : bit / 8 * 8 + bit % 8 = bit := by omega
  simp only [extractByte, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    hmod, decide_true, Bool.true_and] at hk
  simpa only [Nat.mul_comm 8 (bit / 8), hdiv] using hk

theorem extractByte_eq_extractLsb' (w : Word64) (k : Nat) (_hk : k < 8) :
    extractByte w k = w.extractLsb' (8 * k) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  simp only [extractByte, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_extractLsb', hbit, decide_true, Bool.true_and, Nat.mul_comm k 8]

theorem salt_word0_eq (state : MachineState) (i : Index) (salt : Salt)
    (hsalts : ∀ b < 15, maskSaltByte b (state.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + b))) =
      ((0#3) ++ salt).extractLsb' (8 * b) 8) :
    state.getMem (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val)) = salt.extractLsb' 0 64 := by
  apply word64_eq_of_extractByte; intro k hk
  have hi := i.isLt
  have hbase : COMMIT_SALT_BASE + 16 * i.val = 8 * ((COMMIT_SALT_BASE + 16 * i.val) / 8) := by
    unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH; omega
  have hgb : state.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + k)) =
      extractByte (state.getMem (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val))) k := by
    have ha := aligned_byte state ((COMMIT_SALT_BASE + 16 * i.val) / 8) k
      (by unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
    rw [← hbase, Nat.div_eq_of_lt hk, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hk] at ha
    exact ha
  have hmb : maskSaltByte k (state.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + k))) =
      state.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + k)) := by
    simp [maskSaltByte, show k < 14 by omega]
  rw [← hgb, ← hmb, hsalts k (by omega), extractByte_eq_extractLsb' _ k hk]
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hbit, decide_true, Bool.true_and,
    Nat.zero_add, show 8 * k + bit < 64 by omega, show 8 * k + bit < 117 by omega, ↓reduceIte]

theorem salt_word1_masked_eq (state : MachineState) (i : Index) (salt : Salt)
    (hsalts : ∀ b < 15, maskSaltByte b (state.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + b))) =
      ((0#3) ++ salt).extractLsb' (8 * b) 8) :
    ((state.getMem (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + 8))) <<< 11) >>> 11 =
      (0#11) ++ salt.extractLsb' 64 53 := by
  apply word64_eq_of_extractByte; intro k hk
  have hi := i.isLt
  have hbase : COMMIT_SALT_BASE + 16 * i.val + 8 = 8 * ((COMMIT_SALT_BASE + 16 * i.val + 8) / 8) := by
    unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH; omega
  by_cases h6 : k < 6
  · have hgb : state.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + (8 + k))) =
        extractByte (state.getMem (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + 8))) k := by
      have ha := aligned_byte state ((COMMIT_SALT_BASE + 16 * i.val + 8) / 8) k
        (by unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
      rw [← hbase, Nat.div_eq_of_lt hk, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hk, Nat.add_assoc] at ha
      exact ha
    have hbyte := hsalts (8 + k) (by omega)
    simp only [maskSaltByte, show 8 + k < 14 by omega, ↓reduceIte, hgb, extractByte_eq_extractLsb' _ k hk] at hbyte
    apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    have hb := congrArg (fun x : Byte => x.getLsbD bit) hbyte
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hbit, decide_true, Bool.true_and,
      show 8 * (8 + k) + bit < 117 by omega, ↓reduceIte] at hb
    simp only [extractByte_eq_extractLsb' _ k hk, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append,
      hbit, decide_true, Bool.true_and, show 11 + (8 * k + bit) < 64 by omega,
      show ¬ (11 + (8 * k + bit) < 11) by omega, show 11 + (8 * k + bit) - 11 = 8 * k + bit by omega,
      show 8 * k + bit < 53 by omega, decide_false, Bool.not_false, ↓reduceIte]
    simpa only [show 8 * (8 + k) + bit = 64 + (8 * k + bit) by omega] using hb
  · by_cases hk6 : k = 6
    · subst hk6
      have hgb : state.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + 14)) =
          extractByte (state.getMem (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + 8))) 6 := by
        have ha := aligned_byte state ((COMMIT_SALT_BASE + 16 * i.val + 8) / 8) 6
          (by unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
        rw [← hbase, Nat.div_eq_of_lt (by decide : 6 < 8), Nat.mul_zero, Nat.add_zero,
            Nat.mod_eq_of_lt (by decide : 6 < 8), Nat.add_assoc] at ha
        exact ha
      have hbyte := hsalts 14 (by decide)
      simp only [maskSaltByte, show ¬ (14 < 14) by decide, ↓reduceIte, hgb, extractByte_eq_extractLsb' _ 6 (by decide)] at hbyte
      apply BitVec.eq_of_getLsbD_eq; intro bit hbit
      by_cases h5 : bit < 5
      · have hb := congrArg (fun x : Byte => x.getLsbD bit) hbyte
        have h31 : (31#8).getLsbD bit = true := by interval_cases bit <;> decide
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
          hbit, h31, Bool.and_true, decide_true, Bool.true_and,
          show 8 * 14 + bit < 117 by omega, ↓reduceIte] at hb
        simp only [extractByte_eq_extractLsb' _ 6 (by decide), BitVec.getLsbD_extractLsb',
          BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append,
          hbit, decide_true, Bool.true_and, show 11 + (8 * 6 + bit) < 64 by omega,
          show ¬ (11 + (8 * 6 + bit) < 11) by omega, show 11 + (8 * 6 + bit) - 11 = 8 * 6 + bit by omega,
          show 8 * 6 + bit < 53 by omega, decide_false, Bool.not_false, ↓reduceIte]
        simpa only [show 8 * 14 + bit = 64 + (8 * 6 + bit) by omega] using hb
      · simp only [extractByte_eq_extractLsb' _ 6 (by decide), BitVec.getLsbD_extractLsb',
          BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append,
          hbit, decide_true, Bool.true_and, show ¬ (11 + (8 * 6 + bit) < 64) by omega,
          decide_false, Bool.false_and, show ¬ (8 * 6 + bit < 53) by omega, ↓reduceIte]
        simp
    · have hk7 : k = 7 := by omega
      subst hk7
      apply BitVec.eq_of_getLsbD_eq; intro bit hbit
      simp only [extractByte_eq_extractLsb' _ 7 (by decide), BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append,
        hbit, decide_true, Bool.true_and, show ¬ (11 + (8 * 7 + bit) < 64) by omega,
        decide_false, Bool.false_and, show ¬ (8 * 7 + bit < 53) by omega, ↓reduceIte]
      simp

theorem initial_commit_msg_word (message : Message) (u : Nat) (hu : u < LENGTH)
    (w : Nat) (hw : w < 32) :
    (submission.initialState .commit message).getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * w)) =
      wordOfEntry (message ⟨u, hu⟩) w := by
  apply word64_eq_of_extractByte; intro k hk
  have hbase : COMMIT_MSG_BASE + 256 * u + 8 * w = 8 * ((COMMIT_MSG_BASE + 256 * u + 8 * w) / 8) := by
    unfold COMMIT_MSG_BASE; omega
  have hgb : (submission.initialState .commit message).getByte
        (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * w + k)) =
      extractByte ((submission.initialState .commit message).getMem
        (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * w))) k := by
    have ha := aligned_byte (submission.initialState .commit message)
      ((COMMIT_MSG_BASE + 256 * u + 8 * w) / 8) k
      (by unfold COMMIT_MSG_BASE LENGTH LOG_LENGTH at *; omega)
    rw [← hbase, Nat.div_eq_of_lt hk, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hk] at ha
    exact ha
  rw [← hgb, initial_input_byte submission .commit message _ (by unfold COMMIT_MSG_BASE LENGTH LOG_LENGTH at *; omega)]
  have hcond : submission.layout.message ≤ COMMIT_MSG_BASE + 256 * u + 8 * w + k ∧
      COMMIT_MSG_BASE + 256 * u + 8 * w + k < submission.layout.message + LENGTH * (LEAF_SIZE / 8) := by
    have hml : submission.layout.message = COMMIT_MSG_BASE := rfl
    rw [hml]
    unfold COMMIT_MSG_BASE LENGTH LOG_LENGTH LEAF_SIZE at *; omega
  have hbyte : inputByte submission .commit message (COMMIT_MSG_BASE + 256 * u + 8 * w + k) =
      (message ⟨u, hu⟩).extractLsb' (8 * (8 * w + k)) 8 := by
    simp only [inputByte, Submission.inputBuffers, messageBuffer, List.find?_cons, hcond, and_self, decide_true]
    have hsub : COMMIT_MSG_BASE + 256 * u + 8 * w + k - submission.layout.message = 256 * u + (8 * w + k) := by
      have hml : submission.layout.message = COMMIT_MSG_BASE := rfl; omega
    have hls : LEAF_SIZE / 8 = 256 := rfl
    rw [hsub, hls]
    have hdiv : (256 * u + (8 * w + k)) / 256 = u := by omega
    have hmod : (256 * u + (8 * w + k)) % 256 = 8 * w + k := by omega
    simp only [hdiv, hmod, hu, ↓reduceDIte]
  rw [hbyte, extractByte_eq_extractLsb' _ k hk]
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  simp only [wordOfEntry, BitVec.getLsbD_extractLsb', hbit, decide_true, Bool.true_and,
    show 8 * k + bit < 64 by omega, show 64 * w + (8 * k + bit) = 8 * (8 * w + k) + bit by omega]

/-! ### Shared 32-Byte Copy Block (`copy4Block`, 8 insns, 8 cy) -/

def copy4Block (dst : Reg) : List Instr :=
  [.LD .x6 .x21 0#12,  .SD dst .x6 0#12,
   .LD .x6 .x21 8#12,  .SD dst .x6 8#12,
   .LD .x6 .x21 16#12, .SD dst .x6 16#12,
   .LD .x6 .x21 24#12, .SD dst .x6 24#12]

theorem copy4Block_spec (dst : Reg) (hdst : dst = .x23 ∨ dst = .x26 ∨ dst = .x27)
    (state : MachineState) (dstPtr : Nat) (d : Digest)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hxdst : state.getReg dst = BitVec.ofNat 64 dstPtr)
    (hal : dstPtr % 8 = 0) (hrg : dstPtr + 32 ≤ MEMORY_BYTES)
    (hdisj : ∀ j < 4, ∀ k < 4, BitVec.ofNat 64 (dstPtr + 8 * j) ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k))
    (hsrc : ∀ k < 4, state.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) = wordOf256 d k) :
    let s' := (copy4Block dst).foldl execInstrBr state
    (∀ (i : Nat) (hi : i < (copy4Block dst).length),
      memoryArgumentsValid (((copy4Block dst).take i).foldl execInstrBr state) (copy4Block dst)[i] = true) ∧
    readBuffer s' dstPtr 32 = d ∧
    (∀ addr, (∀ j < 4, addr ≠ BitVec.ofNat 64 (dstPtr + 8 * j)) → s'.getMem addr = state.getMem addr) ∧
    (∀ r, r ≠ .x6 → s'.getReg r = state.getReg r) := by
  have hdst_ne6 : dst ≠ .x6 := by rcases hdst with rfl | rfl | rfl <;> decide
  have hdst_ne21 : dst ≠ .x21 := by rcases hdst with rfl | rfl | rfl <;> decide
  have hdst_pres : (copy4Block dst).all (fun i => decide (instrDestReg i ≠ some dst)) = true := by
    rcases hdst with rfl | rfl | rfl <;> decide
  have h21_pres : (copy4Block dst).all (fun i => decide (instrDestReg i ≠ some .x21)) = true := by
    rcases hdst with rfl | rfl | rfl <;> decide
  have hval : ∀ (i : Nat) (hi : i < (copy4Block dst).length),
      memoryArgumentsValid (((copy4Block dst).take i).foldl execInstrBr state) (copy4Block dst)[i] = true := by
    apply memValid_foldl_of_preserved
    intro ins hins
    simp only [copy4Block, List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (refine ⟨h21_pres, ?_⟩
         simp only [hx21, c_se12_0, c_se12_8, c_se12_16, c_se12_24, bv64_add_zero, c_ofNat_add]
         exact accessValid_8_of_aligned _ (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO MEMORY_BYTES; omega))
      | (refine ⟨hdst_pres, ?_⟩
         simp only [hxdst, c_se12_0, c_se12_8, c_se12_16, c_se12_24, bv64_add_zero, c_ofNat_add]
         exact accessValid_8_of_aligned _ (by omega) (by omega))
  let b0 : List Instr := [.LD .x6 .x21 0#12, .SD dst .x6 0#12]
  let b1 : List Instr := [.LD .x6 .x21 8#12, .SD dst .x6 8#12]
  let b2 : List Instr := [.LD .x6 .x21 16#12, .SD dst .x6 16#12]
  let b3 : List Instr := [.LD .x6 .x21 24#12, .SD dst .x6 24#12]
  have hsp : copy4Block dst = b0 ++ b1 ++ b2 ++ b3 := rfl
  let s0 := b0.foldl execInstrBr state
  let s1 := b1.foldl execInstrBr s0
  let s2 := b2.foldl execInstrBr s1
  let s3 := b3.foldl execInstrBr s2
  have heq : (copy4Block dst).foldl execInstrBr state = s3 := by
    simp only [hsp, List.foldl_append, s0, s1, s2, s3]
  have hp21_0 : s0.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO :=
    (foldl_execInstrBr_getReg_preserved b0 state .x21 (by rcases hdst with rfl | rfl | rfl <;> decide)).trans hx21
  have hp21_1 : s1.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO :=
    (foldl_execInstrBr_getReg_preserved b1 s0 .x21 (by rcases hdst with rfl | rfl | rfl <;> decide)).trans hp21_0
  have hp21_2 : s2.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO :=
    (foldl_execInstrBr_getReg_preserved b2 s1 .x21 (by rcases hdst with rfl | rfl | rfl <;> decide)).trans hp21_1
  have hpd_0 : s0.getReg dst = BitVec.ofNat 64 dstPtr :=
    (foldl_execInstrBr_getReg_preserved b0 state dst (by rcases hdst with rfl | rfl | rfl <;> decide)).trans hxdst
  have hpd_1 : s1.getReg dst = BitVec.ofNat 64 dstPtr :=
    (foldl_execInstrBr_getReg_preserved b1 s0 dst (by rcases hdst with rfl | rfl | rfl <;> decide)).trans hpd_0
  have hpd_2 : s2.getReg dst = BitVec.ofNat 64 dstPtr :=
    (foldl_execInstrBr_getReg_preserved b2 s1 dst (by rcases hdst with rfl | rfl | rfl <;> decide)).trans hpd_1
  have hm0 : ∀ a, a ≠ BitVec.ofNat 64 (dstPtr + 0) → s0.getMem a = state.getMem a := fun a h =>
    foldl_execInstrBr_getMem_outside_sd dst [0] b0 state a
      (by rcases hdst with rfl | rfl | rfl <;> decide)
      (by intro o ho; simp at ho; subst ho; rw [hxdst, c_ofNat_add]; exact h)
  have hm1 : ∀ a, a ≠ BitVec.ofNat 64 (dstPtr + 8) → s1.getMem a = s0.getMem a := fun a h =>
    foldl_execInstrBr_getMem_outside_sd dst [8] b1 s0 a
      (by rcases hdst with rfl | rfl | rfl <;> decide)
      (by intro o ho; simp at ho; subst ho; rw [hpd_0, c_ofNat_add]; exact h)
  have hm2 : ∀ a, a ≠ BitVec.ofNat 64 (dstPtr + 16) → s2.getMem a = s1.getMem a := fun a h =>
    foldl_execInstrBr_getMem_outside_sd dst [16] b2 s1 a
      (by rcases hdst with rfl | rfl | rfl <;> decide)
      (by intro o ho; simp at ho; subst ho; rw [hpd_1, c_ofNat_add]; exact h)
  have hm3 : ∀ a, a ≠ BitVec.ofNat 64 (dstPtr + 24) → s3.getMem a = s2.getMem a := fun a h =>
    foldl_execInstrBr_getMem_outside_sd dst [24] b3 s2 a
      (by rcases hdst with rfl | rfl | rfl <;> decide)
      (by intro o ho; simp at ho; subst ho; rw [hpd_2, c_ofNat_add]; exact h)
  have hne_dst : ∀ a b : Nat, a < 4 → b < 4 → a ≠ b →
      BitVec.ofNat 64 (dstPtr + 8 * a) ≠ BitVec.ofNat 64 (dstPtr + 8 * b) := fun a b ha hb hne =>
    bv64_ne_of_lt (by unfold MEMORY_BYTES at hrg; omega) (by unfold MEMORY_BYTES at hrg; omega) (by omega)
  have hw0 : s0.getMem (BitVec.ofNat 64 dstPtr) = wordOf256 d 0 := by
    simp only [s0, b0, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, hdst_ne6, ↓reduceIte,
      hx21, hxdst, c_se12_0, bv64_add_zero, MachineState.getMem_setMem_eq]
    simpa only [Nat.mul_zero, Nat.add_zero] using hsrc 0 (by decide)
  have hw1 : s1.getMem (BitVec.ofNat 64 (dstPtr + 8)) = wordOf256 d 1 := by
    simp only [s1, b1, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, hdst_ne6, ↓reduceIte,
      hp21_0, hpd_0, c_se12_8, c_ofNat_add, MachineState.getMem_setMem_eq]
    rw [hm0 _ (Ne.symm (hdisj 0 (by decide) 1 (by decide)))]
    exact hsrc 1 (by decide)
  have hw2 : s2.getMem (BitVec.ofNat 64 (dstPtr + 16)) = wordOf256 d 2 := by
    simp only [s2, b2, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, hdst_ne6, ↓reduceIte,
      hp21_1, hpd_1, c_se12_16, c_ofNat_add, MachineState.getMem_setMem_eq]
    rw [hm1 _ (Ne.symm (hdisj 1 (by decide) 2 (by decide))),
        hm0 _ (Ne.symm (hdisj 0 (by decide) 2 (by decide)))]
    exact hsrc 2 (by decide)
  have hw3 : s3.getMem (BitVec.ofNat 64 (dstPtr + 24)) = wordOf256 d 3 := by
    simp only [s3, b3, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, hdst_ne6, ↓reduceIte,
      hp21_2, hpd_2, c_se12_24, c_ofNat_add, MachineState.getMem_setMem_eq]
    rw [hm2 _ (Ne.symm (hdisj 2 (by decide) 3 (by decide))),
        hm1 _ (Ne.symm (hdisj 1 (by decide) 3 (by decide))),
        hm0 _ (Ne.symm (hdisj 0 (by decide) 3 (by decide)))]
    exact hsrc 3 (by decide)
  have hrb : readBuffer s3 dstPtr 32 = d := by
    rw [readBuffer_32_eq_ofWords4 s3 dstPtr hal]
    have h0' : s3.getMem (BitVec.ofNat 64 dstPtr) = wordOf256 d 0 := by
      have h03 := hne_dst 0 3 (by decide) (by decide) (by decide)
      have h02 := hne_dst 0 2 (by decide) (by decide) (by decide)
      have h01 := hne_dst 0 1 (by decide) (by decide) (by decide)
      simp only [Nat.mul_zero, Nat.add_zero] at h03 h02 h01
      rw [hm3 _ h03, hm2 _ h02, hm1 _ h01, hw0]
    have h1' : s3.getMem (BitVec.ofNat 64 (dstPtr + 8)) = wordOf256 d 1 := by
      rw [hm3 _ (hne_dst 1 3 (by decide) (by decide) (by decide)),
          hm2 _ (hne_dst 1 2 (by decide) (by decide) (by decide)), hw1]
    have h2' : s3.getMem (BitVec.ofNat 64 (dstPtr + 16)) = wordOf256 d 2 := by
      rw [hm3 _ (hne_dst 2 3 (by decide) (by decide) (by decide)), hw2]
    rw [h0', h1', h2', hw3]
    exact ofWords4_wordOf256 d
  have hmem_out : ∀ addr, (∀ j < 4, addr ≠ BitVec.ofNat 64 (dstPtr + 8 * j)) →
      s3.getMem addr = state.getMem addr := fun addr hout => by
    rw [hm3 addr (hout 3 (by decide)), hm2 addr (hout 2 (by decide)),
        hm1 addr (hout 1 (by decide)), hm0 addr (hout 0 (by decide))]
  have hreg_out : ∀ r, r ≠ .x6 → ((copy4Block dst).foldl execInstrBr state).getReg r = state.getReg r :=
    fun r hr => foldl_execInstrBr_getReg_preserved (copy4Block dst) state r
      (reg_not_in_block (copy4Block dst) [.x6] (by rcases hdst with rfl | rfl | rfl <;> decide) r (by simpa using hr))
  exact ⟨hval, heq ▸ hrb, fun a ha => heq ▸ hmem_out a ha, hreg_out⟩


theorem fcB_hcopy_eq : fcB_hcopy = copy4Block .x27 := rfl

/-! ## Part 2 (A1): new generic lemmas -/

/-! ### Byte stores (`SB`) and top-byte tags -/

/-- `SB rs2, imm(rs1)` at byte address `a = base + off` replaces byte `a % 8` of the aligned word
`8 * (a / 8)` with the low byte of `rs2`; no other word or register changes; `pc += 4`. -/
theorem fc_execSB (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 12) (base off : Nat)
    (hbase : s.getReg rs1 = BitVec.ofNat 64 base) (himm : signExtend12 imm = BitVec.ofNat 64 off)
    (hlt : base + off < 2 ^ 64) :
    (execInstrBr s (.SB rs1 rs2 imm)).getMem (BitVec.ofNat 64 (8 * ((base + off) / 8))) =
        replaceByte (s.getMem (BitVec.ofNat 64 (8 * ((base + off) / 8)))) ((base + off) % 8)
          ((s.getReg rs2).truncate 8) ∧
    (∀ addr, addr ≠ BitVec.ofNat 64 (8 * ((base + off) / 8)) →
      (execInstrBr s (.SB rs1 rs2 imm)).getMem addr = s.getMem addr) ∧
    (∀ r, (execInstrBr s (.SB rs1 rs2 imm)).getReg r = s.getReg r) ∧
    (execInstrBr s (.SB rs1 rs2 imm)).pc = s.pc + 4 := by
  have haddr : s.getReg rs1 + signExtend12 imm = BitVec.ofNat 64 (base + off) := by
    rw [hbase, himm, c_ofNat_add]
  have hal : alignToDword (BitVec.ofNat 64 (base + off)) = BitVec.ofNat 64 (8 * ((base + off) / 8)) :=
    alignToDword_ofNat _ hlt
  have hoff : byteOffset (BitVec.ofNat 64 (base + off)) = (base + off) % 8 := by
    unfold byteOffset
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
      show (7#64).toNat = 2 ^ 3 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [execInstrBr, haddr, MachineState.setByte, hal, hoff, MachineState.getMem_setPC,
      MachineState.getMem_setMem_eq]
  · intro addr hne
    simp only [execInstrBr, haddr, MachineState.setByte, hal, MachineState.getMem_setPC]
    exact MachineState.getMem_setMem_ne hne
  · intro r
    simp only [execInstrBr, MachineState.getReg_setPC, MachineState.setByte, setMem_getReg]
  · simp only [execInstrBr, setPC_pc]

theorem fc_mask56 (i : Nat) (hi : i < 64) : (72057594037927935#64)[i] = decide (i < 56) := by
  rw [← BitVec.getLsbD_eq_getElem hi]
  show (BitVec.ofNat 64 (2 ^ 56 - 1)).getLsbD i = _
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]; simp [hi]

theorem fc_mask53 (i : Nat) (hi : i < 64) : (BitVec.ofNat 64 FC_MASK53)[i] = decide (i < 53) := by
  rw [← BitVec.getLsbD_eq_getElem hi, FC_MASK53, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  simp [hi]

/-- Top-byte replacement in shift form. -/
theorem fc_replaceByte7 (w : Word64) (b : BitVec 8) :
    replaceByte w 7 b = ((w <<< 8) >>> 8) ||| (b.zeroExtend 64 <<< 56) := by
  unfold replaceByte
  ext i hi
  simp [fc_mask56 i hi, BitVec.getLsbD_eq_getElem hi]
  by_cases h : i < 56
  · simp [h, show 8 + i < 64 by omega]
  · simp [h, show ¬ 8 + i < 64 by omega]

/-- Replacing the top byte keeps bytes `0..6`. -/
theorem fc_replaceByte7_low56 (w : Word64) (b : BitVec 8) :
    (replaceByte w 7 b).extractLsb' 0 56 = w.extractLsb' 0 56 := by
  rw [fc_replaceByte7]
  ext i hi
  simp [show i < 56 from hi, show 8 + i < 64 by omega, show i < 64 by omega]

/-- Top-byte replacement by the low byte of a constant. -/
theorem fc_replaceByte7_ofNat (X : Word64) (j : Nat) :
    replaceByte X 7 ((BitVec.ofNat 64 j).truncate 8) =
      ((X <<< 8) >>> 8) ||| (BitVec.ofNat 64 j <<< 56) := by
  rw [fc_replaceByte7]
  generalize BitVec.ofNat 64 j = x
  ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.truncate]
  by_cases h : i < 56
  · simp [h]
  · simp [h, show i - 56 < 8 by omega, BitVec.getLsbD_eq_getElem (show i - 56 < 64 by omega)]

/-- Tagging a word whose bytes `0..6` are zero. -/
theorem fc_replaceByte7_tag (w : Word64) (t : Nat) (ht : t < 256) (hw : Low56Zero w) :
    replaceByte w 7 ((BitVec.ofNat 64 t).truncate 8) = BitVec.ofNat 64 t <<< 56 := by
  rw [fc_replaceByte7_ofNat]
  have hz : (w <<< 8) >>> 8 = 0#64 := by
    ext i hi
    simp only [BitVec.getElem_ushiftRight, BitVec.getElem_zero]
    by_cases h : i < 56
    · have := congrArg (fun x : BitVec 56 => x.getLsbD i) hw
      simp [h] at this
      simp [show 8 + i < 64 by omega]
      rw [← BitVec.getLsbD_eq_getElem hi]; exact this
    · simp [show ¬ 8 + i < 64 by omega]
  rw [hz, BitVec.zero_or]

/-- `ZeroUpper` only depends on the four words `base+32 .. base+56`. -/
theorem ZeroUpper.of_frame {s s' : MachineState} {base : Nat} (h : ZeroUpper s base)
    (hf : ∀ k < 4, s'.getMem (BitVec.ofNat 64 (base + 32 + 8 * k)) =
      s.getMem (BitVec.ofNat 64 (base + 32 + 8 * k))) :
    ZeroUpper s' base := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have e0 := hf 0 (by decide); have e1 := hf 1 (by decide)
  have e2 := hf 2 (by decide); have e3 := hf 3 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.reduceMul, Nat.add_assoc,
    Nat.reduceAdd] at e0 e1 e2 e3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e0]; exact h0
  · rw [e1]; exact h1
  · rw [e2]; exact h2
  · rw [e3]; exact h3

/-! ### 64-byte compression inputs read in place -/

/-- 64 bytes at `base`: digest `y` below, zeros in bytes `32..62`, tag `t` in byte 63. -/
theorem fc_readBuffer64_harden (s : MachineState) (base : Nat) (hal : base % 8 = 0)
    (y : Digest) (t : Nat) (ht : t < 256)
    (hy : ∀ j < 4, s.getMem (BitVec.ofNat 64 (base + 8 * j)) = wordOf256 y j)
    (h4 : s.getMem (BitVec.ofNat 64 (base + 32)) = 0)
    (h5 : s.getMem (BitVec.ofNat 64 (base + 40)) = 0)
    (h6 : s.getMem (BitVec.ofNat 64 (base + 48)) = 0)
    (h7 : s.getMem (BitVec.ofNat 64 (base + 56)) = BitVec.ofNat 64 t <<< 56) :
    readBuffer s base 64 = hardenInput y (BitVec.ofNat 8 t) := by
  have y0 := hy 0 (by decide); have y1 := hy 1 (by decide)
  have y2 := hy 2 (by decide); have y3 := hy 3 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.reduceMul] at y0 y1 y2 y3
  rw [readBuffer_64_eq_ofWords8 s base hal, y0, y1, y2, y3, h4, h5, h6, h7]
  unfold ofWords8
  rw [ofWords4_wordOf256]
  exact hardenInput_ofWords4 y t ht

/-- 64 bytes at `base` with a chaining value `y` in the low 32 bytes. -/
theorem fc_readBuffer64_cv (s : MachineState) (base : Nat) (hal : base % 8 = 0) (y : Digest)
    (hy : ∀ j < 4, s.getMem (BitVec.ofNat 64 (base + 8 * j)) = wordOf256 y j) :
    readBuffer s base 64 =
      ofWords4 (s.getMem (BitVec.ofNat 64 (base + 32))) (s.getMem (BitVec.ofNat 64 (base + 40)))
        (s.getMem (BitVec.ofNat 64 (base + 48))) (s.getMem (BitVec.ofNat 64 (base + 56))) ++ y := by
  have y0 := hy 0 (by decide); have y1 := hy 1 (by decide)
  have y2 := hy 2 (by decide); have y3 := hy 3 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.reduceMul] at y0 y1 y2 y3
  rw [readBuffer_64_eq_ofWords8 s base hal, y0, y1, y2, y3]
  unfold ofWords8
  rw [ofWords4_wordOf256]

/-- Leaf call 0 input from the in-place block-1 layout at `M` (words 0..4 message, 5 salt lo,
6 salt hi | idx lo, 7 idx hi). -/
theorem fc_leafCall0_input (s : MachineState) (u : Nat) (hu : u < LENGTH) (entry : Entry) (salt : Salt)
    (M : Nat) (hM : M % 8 = 0)
    (hm : ∀ w < 5, s.getMem (BitVec.ofNat 64 (M + 8 * w)) = wordOfEntry entry w)
    (h5 : s.getMem (BitVec.ofNat 64 (M + 40)) = salt.extractLsb' 0 64)
    (h6 : s.getMem (BitVec.ofNat 64 (M + 48)) =
      ((0#11) ++ salt.extractLsb' 64 53) ||| (BitVec.ofNat 64 u <<< 56))
    (h7 : s.getMem (BitVec.ofNat 64 (M + 56)) = BitVec.ofNat 64 (u / 256)) :
    readBuffer s M 64 = leafCall0Input salt ⟨u, hu⟩ entry := by
  have m0 := hm 0 (by decide); have m1 := hm 1 (by decide)
  have m2 := hm 2 (by decide); have m3 := hm 3 (by decide); have m4 := hm 4 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.reduceMul] at m0 m1 m2 m3 m4
  have hu64 : u < 2 ^ 64 := lt_trans hu (by unfold LENGTH LOG_LENGTH; norm_num)
  rw [show u / 256 = u / 2 ^ 8 from rfl, ← c_ofNat_shr u 8 hu64] at h7
  rw [readBuffer_64_eq_ofWords8 s M hM, m0, m1, m2, m3, m4, h5, h6, h7]
  rfl

/-! ### Leaf tail words (`tail56 || tag` in word 7 of calls 1..7) -/

theorem fc_tail1 (entry : Entry) :
    replaceByte (wordOfEntry entry 26) 7 ((BitVec.ofNat 64 1).truncate 8) =
      BitVec.ofNat 8 1 ++ leafTail56 entry 1 := by
  rw [fc_replaceByte7_ofNat]
  exact leafTail56_word_1 entry

theorem fc_mid_shift (P Q : Word64) (a b : Nat) (ha : 8 ≤ a) :
    (((P >>> a) ||| (Q <<< b)) <<< 8) >>> 8 = (P >>> a) ||| ((Q <<< (b + 8)) >>> 8) := by
  ext i hi
  simp
  by_cases h : i < 56
  · simp [show 8 + i < 64 by omega, show 8 + i - (b + 8) = i - b by omega,
      show (8 + i < b + 8) = (i < b) from propext (by omega), show i < 64 by omega]
  · simp [show ¬ 8 + i < 64 by omega, BitVec.getLsbD_of_ge P (a + i) (by omega)]

theorem fc_shr16_shift (P : Word64) : ((P >>> 16) <<< 8) >>> 8 = P >>> 16 := by
  ext i hi
  simp
  by_cases h : i < 56
  · simp [show 8 + i < 64 by omega]
  · simp [show ¬ 8 + i < 64 by omega, BitVec.getLsbD_of_ge P (16 + i) (by omega)]

/-- Mid block `k` (leaf call `k-1`): `prev >>> 8(10-k) ||| cur <<< 8(k-2)` tagged with `k-1`. -/
theorem fc_tailMid (entry : Entry) (k : Nat) (hk : 3 ≤ k ∧ k ≤ 7) :
    replaceByte ((wordOfEntry entry (23 + k) >>> (8 * (10 - k))) |||
        (wordOfEntry entry (24 + k) <<< (8 * (k - 2)))) 7 ((BitVec.ofNat 64 (k - 1)).truncate 8) =
      BitVec.ofNat 8 (k - 1) ++ leafTail56 entry (k - 1) := by
  have h := leafTail56_word_mid entry (k - 1) (by omega)
  simp only [] at h
  obtain ⟨h1, h2⟩ := hk
  rw [show 24 + (k - 1) = 23 + k by omega, show 25 + (k - 1) = 24 + k by omega,
    show 64 - 8 * (k - 1 - 1) = 8 * (10 - k) by omega, show 8 * (k - 1) = 8 * (k - 2) + 8 by omega] at h
  rw [fc_replaceByte7_ofNat, fc_mid_shift _ _ _ _ (by omega)]
  exact h

theorem fc_tail7 (entry : Entry) :
    replaceByte (wordOfEntry entry 31 >>> 16) 7 ((BitVec.ofNat 64 7).truncate 8) =
      BitVec.ofNat 8 7 ++ leafTail56 entry 7 := by
  rw [fc_replaceByte7_ofNat, fc_shr16_shift]
  exact leafTail56_word_7 entry

/-! ### Mixed-radix reduction by `remu` and index arithmetic -/

/-- `w mod (17 * 2^37)` = low 37 bits plus `((w >> 37) mod 17) << 37`. -/
theorem fc_remu_K (w : Word64) :
    rv64_remu w (BitVec.ofNat 64 FC_K) =
      ((w <<< 27) >>> 27) ||| ((rv64_remu (w >>> 37) 17#64) <<< 37) := by
  have hK : (BitVec.ofNat 64 FC_K == 0#64) = false := by decide
  have h17 : (17#64 == 0#64) = false := by decide
  simp only [rv64_remu, hK, h17, Bool.false_eq_true, ↓reduceIte]
  generalize hr : (w >>> 37) % 17#64 = r
  have hand : ((w <<< 27) >>> 27) &&& (r <<< 37) = 0#64 := by
    ext i hi
    simp
    by_cases h : i < 37
    · simp [h]
    · simp [show ¬ 27 + i < 64 by omega]
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    BitVec.toNat_shiftLeft, ← hr, BitVec.toNat_umod, BitVec.toNat_ushiftRight]
  have hn := w.isLt
  generalize w.toNat = n at *
  have e1 : (BitVec.ofNat 64 FC_K).toNat = 2 ^ 37 * 17 := by decide
  have e2 : (17#64).toNat = 17 := by decide
  rw [e1, e2, Nat.mod_mul]
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [show (2:Nat) ^ 64 = 2 ^ 37 * 2 ^ 27 by norm_num, Nat.mul_mod_mul_right,
    Nat.mul_div_cancel _ (by norm_num)]
  have ha : n % 2 ^ 37 < 2 ^ 37 := Nat.mod_lt _ (by norm_num)
  have hc : n / 2 ^ 37 % 17 < 17 := Nat.mod_lt _ (by norm_num)
  generalize n % 2 ^ 37 = a at *
  generalize n / 2 ^ 37 % 17 = c at *
  norm_num at ha ⊢
  omega

theorem fc_reduce17_of_remu (d : Digest) :
    ofWords4 (wordOf256 d 0) (wordOf256 d 1) (wordOf256 d 2)
      (rv64_remu (wordOf256 d 3) (BitVec.ofNat 64 FC_K)) = reduce17 d := by
  obtain ⟨h0, h1, h2, h3⟩ := reduce17_wordOf256 d
  rw [← ofWords4_wordOf256 (reduce17 d), h0, h1, h2, h3, fc_remu_K]

/-- `x20 += x25` in the leaf loop. -/
theorem fc_x20_step (u : Nat) :
    BitVec.ofNat 64 u <<< 56 + BitVec.ofNat 64 FC_C56 = BitVec.ofNat 64 (u + 1) <<< 56 := by
  rw [← c_ofNat_add u 1, BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow,
    BitVec.add_mul]
  congr 1

theorem fc_salt_mask (x : Word64) : (x <<< 11) >>> 11 = x &&& BitVec.ofNat 64 FC_MASK53 := by
  ext i hi
  rw [BitVec.getElem_and, fc_mask53 i hi]
  simp [BitVec.getLsbD_eq_getElem hi]
  by_cases h : i < 53
  · simp [h, show 11 + i < 64 by omega]
  · simp [h, show ¬ 11 + i < 64 by omega]

/-- Salt word 1 masked with `x19 = 2^53 - 1` (the S1U1 form of `salt_word1_masked_eq`). -/
theorem fc_salt_word1_mask_eq (state : MachineState) (i : Index) (salt : Salt)
    (hsalts : ∀ b < 15, maskSaltByte b (state.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + b))) =
      ((0#3) ++ salt).extractLsb' (8 * b) 8) :
    state.getMem (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + 8)) &&& BitVec.ofNat 64 FC_MASK53 =
      (0#11) ++ salt.extractLsb' 64 53 := by
  rw [← fc_salt_mask, salt_word1_masked_eq state i salt hsalts]

end CommitGolfCandidate
