import CommitGolfCandidate.W64C7CheckCompose

/-! # `W64-C7+d14+d8` per-record leaf layout lemmas and `record_step_run`

Proves the 4 exact byte-layout identities matching `TaggedPinnedModel.lean`:
- `leaf_b_first_eq`, `leaf_b_second_eq` (`isAHead pos = false`)
- `leaf_a_first_eq`, `leaf_a_second_eq` (`isAHead pos = true`)
and chains `unpack_rec_run` -> `leaf_dispatch_run` -> `leaf_a_run`/`leaf_b_run` ->
`quartet_run_exact` -> `level_setup_run` -> `climb_loop_run 14` -> `group_check_run_exact`.
-/
namespace CommitGolfCandidate.W64C7.CheckRecord

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype.Grouped (wordPC)
open GradedParent.C2.T
open GradedTwoPermutation.Sampling GradedTwoPermutation.RV64
open CommitGolfCandidate.W64C7
open CommitGolfCandidate.W64C7.Check
open CommitGolfCandidate.W64C7.CheckCode (cimg)
open CommitGolfCandidate.W64C7.CheckBits (STATE_BUF PROOF_BASE MEM_CAP)
open CommitGolfCandidate.W64C7.CheckUnpack (REC_BUF)
open CommitGolfCandidate.W64C7.CheckHard (OUT_BUF PAIR_BUF readBuf32)
open CommitGolfCandidate.W64C7.CheckCap (MARK_BUF NODE_BUF)
open CommitGolfCandidate.W64C7.CheckRec (SCRATCH_A SALT_BUF QUART_BUF QUART_BASE TAG_OFF_BASE
  INDICES_BASE VALUES_BASE C7Step readEntry readNonce2 entryWords)
open CommitGolfCandidate.W64C7.CheckCompose (level_setup_run climb_loop_run levelCallsSum)

abbrev isAHead := TwoPermutationPrototype.Sampling.isAHead
abbrev pinnedFirstRow := TwoPermutationPrototype.Sampling.pinnedFirstRow
abbrev pinnedSecondRow := TwoPermutationPrototype.Sampling.pinnedSecondRow
abbrev pinnedFirstInput := TwoPermutationPrototype.Sampling.pinnedFirstInput
abbrev pinnedSecondInput := TwoPermutationPrototype.Sampling.pinnedSecondInput
abbrev pinnedPositionTag := TwoPermutationPrototype.Sampling.pinnedPositionTag
abbrev quartetEncode := TwoPermutationPrototype.Sampling.quartetEncode
abbrev quartetNode := TwoPermutationPrototype.Sampling.quartetNode
abbrev outputDigest := TwoPermutationPrototype.Sampling.outputDigest

set_option Elab.async false
set_option autoImplicit false
attribute [local irreducible] execute readBuffer
set_option maxRecDepth 4096

/-! ### Helper: `readBuffer` bit extraction and `packBuffer` equality -/

private theorem byte_sum_lt {n : Nat} (f : Nat → Byte) :
    ∑ j ∈ Finset.range n, (f j).toNat * 2 ^ (8 * j) < 2 ^ (8 * n) := by
  induction n with
  | zero => simp
  | succ m ihm =>
    rw [Finset.sum_range_succ]
    have hm : (f m).toNat < 2 ^ 8 := (f m).isLt
    calc ∑ j ∈ Finset.range m, (f j).toNat * 2 ^ (8 * j) + (f m).toNat * 2 ^ (8 * m)
        < 2 ^ (8 * m) + (f m).toNat * 2 ^ (8 * m) := Nat.add_lt_add_right ihm _
      _ = ((f m).toNat + 1) * 2 ^ (8 * m) := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      _ ≤ 2 ^ 8 * 2 ^ (8 * m) := Nat.mul_le_mul_right _ hm
      _ = 2 ^ (8 * (m + 1)) := by rw [← Nat.pow_add, Nat.add_comm 8 (8 * m), Nat.mul_add, Nat.mul_one]

private theorem testBit_add_mul_pow_lo {a c k b : Nat} (ha : a < 2 ^ k) (hb : b < k) :
    (a + c * 2 ^ k).testBit b = a.testBit b := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ k = 2 ^ (k - b) * 2 ^ b := by rw [← Nat.pow_add]; congr 1; omega
  have hdiv : (a + c * 2 ^ k) / 2 ^ b = a / 2 ^ b + c * 2 ^ (k - b) := by
    rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2))]
  rw [hdiv]
  have heven : 2 ∣ c * 2 ^ (k - b) := by
    have hk : 1 ≤ k - b := by omega
    refine dvd_mul_of_dvd_right ?_ c
    exact Nat.dvd_trans (by decide : 2 ∣ 2 ^ 1) (Nat.pow_dvd_pow 2 hk)
  rcases heven with ⟨q, hq⟩
  rw [hq, Nat.add_mul_mod_self_left]

private theorem testBit_add_mul_pow_hi {a c k b : Nat} (ha : a < 2 ^ k) :
    (a + c * 2 ^ k).testBit (k + b) = c.testBit b := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.pow_add]
  have hdiv : (a + c * 2 ^ k) / (2 ^ k * 2 ^ b) = c / 2 ^ b := by
    rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)),
        Nat.div_eq_of_lt ha, Nat.zero_add]
  rw [hdiv]

private theorem getLsbD_byte_sum {n : Nat} (f : Nat → Byte) (b : Nat) (hb : b < 8 * n) :
    (∑ j ∈ Finset.range n, (f j).toNat * 2 ^ (8 * j)).testBit b = (f (b / 8)).toNat.testBit (b % 8) := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [Finset.sum_range_succ]
    by_cases hlast : b / 8 = k
    · have hb_eq : b = 8 * k + b % 8 := by omega
      rw [hb_eq, testBit_add_mul_pow_hi (byte_sum_lt f)]
      have hdiv : (8 * k + b % 8) / 8 = k := by omega
      have hmod : (8 * k + b % 8) % 8 = b % 8 := by omega
      rw [hdiv, hmod]
    · have hlt : b < 8 * k := by omega
      rw [testBit_add_mul_pow_lo (byte_sum_lt f) hlt]
      exact ih hlt

private theorem readBuffer_getLsbD (s : MachineState) (a n b : Nat) (hb : b < 8 * n) :
    (readBuffer s a n).getLsbD b = (s.getByte (BitVec.ofNat 64 (a + b / 8))).getLsbD (b % 8) := by
  unfold readBuffer
  rw [BitVec.getLsbD_ofNat, decide_eq_true hb, Bool.true_and]
  exact getLsbD_byte_sum (fun j => s.getByte (BitVec.ofNat 64 (a + j))) b hb

private theorem packBuffer_getLsbD (w : Fin 25 → BitVec 64) (b : Nat) (hb : b < 1600) :
    (TwoPermutationPrototype.RV64.packBuffer w).getLsbD b = (w ⟨b / 64, by omega⟩).getLsbD (b % 64) := by
  unfold TwoPermutationPrototype.RV64.packBuffer
  rw [BitVec.getLsbD_ofNat, decide_eq_true hb, Bool.true_and]
  rw [getLsbD_byte_sum (fun j => TwoPermutationPrototype.RV64.bufferByte w j) b hb]
  unfold TwoPermutationPrototype.RV64.bufferByte
  have hlt : b / 8 / 8 < 25 := by omega
  simp only [hlt, ↓reduceDIte]
  unfold RiscvZkvm.Rv64.extractByte
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.testBit_mod_two_pow, show b % 8 < 8 by omega, decide_true, Bool.true_and,
    Nat.testBit_shiftRight, show b / 8 % 8 * 8 + b % 8 = b % 64 by omega]
  have hfin : (⟨b / 8 / 8, hlt⟩ : Fin 25) = ⟨b / 64, by omega⟩ := Fin.ext (show b / 8 / 8 = b / 64 by omega)
  rw [hfin]
  rfl

private theorem readBuffer_slice_getLsbD (s : MachineState) (a n off m b : Nat)
    (hoff : off + m ≤ n) (hb : b < 8 * m) :
    (readBuffer s (a + off) m).getLsbD b = (readBuffer s a n).getLsbD (8 * off + b) := by
  rw [readBuffer_getLsbD s (a + off) m b hb,
      readBuffer_getLsbD s a n (8 * off + b) (by omega)]
  have hdiv : (8 * off + b) / 8 = off + b / 8 := by omega
  have hmod : (8 * off + b) % 8 = b % 8 := by omega
  rw [hdiv, hmod, Nat.add_assoc]

/-! ### Exact 4 leaf byte-layout lemmas (`TaggedPinnedModel.lean`) -/

private theorem readBuffer_getLsbD_eq (s : MachineState) (a n b : Nat) (hb : b < 8 * n) :
    (readBuffer s a n).getLsbD b = (s.getByte (BitVec.ofNat 64 (a + b / 8))).getLsbD (b % 8) :=
  readBuffer_getLsbD s a n b hb

private theorem extract_slice_getLsbD {w : Nat} (v : BitVec w) (lo len b : Nat) (hb : b < len) :
    (v.extractLsb' lo len).getLsbD b = v.getLsbD (lo + b) := by
  rw [BitVec.getLsbD_extractLsb', decide_eq_true hb, Bool.true_and]

private theorem replyWords_getLsbD (r : Block) (i : Fin 25) (b : Nat) (hb : b < 64) :
    (TwoPermutationPrototype.RV64.replyWords r i).getLsbD b = r.getLsbD (64 * i.val + b) := by
  change (r.extractLsb' (64 * i.val) 64).getLsbD b = r.getLsbD (64 * i.val + b)
  exact extract_slice_getLsbD r (64 * i.val) 64 b hb

theorem leaf_b_first_eq (oracle : Oracle) (s : MachineState) (idx : Nat) (pos : Index) (val : Entry)
    (hna : isAHead pos = false)
    (hval : readEntry s (VALUES_BASE + 256 * idx) = val) :
    readBuffer s (VALUES_BASE + 256 * idx) 200 =
      (pinnedFirstRow oracle.permutation pos (CheckRec.entryWords val)).1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  dsimp only [pinnedFirstRow, TwoPermutationPrototype.Sampling.pinnedFirstRow]
  rw [packBuffer_getLsbD _ b hb]
  dsimp only [pinnedFirstInput, TwoPermutationPrototype.Sampling.pinnedFirstInput]
  have hna' : TwoPermutationPrototype.Sampling.isAHead pos = false := hna
  rw [hna']
  simp only [Bool.false_eq_true, ↓reduceIte, CheckRec.entryWords]
  rw [extract_slice_getLsbD val (64 * (b / 64)) 64 (b % 64) (by omega),
      show 64 * (b / 64) + b % 64 = b by omega, ← hval]
  have := readBuffer_slice_getLsbD s (VALUES_BASE + 256 * idx) 256 0 200 b (by omega) hb
  rw [Nat.add_zero, Nat.mul_zero, Nat.zero_add] at this
  exact this

theorem leaf_b_second_eq (oracle : Oracle) (s u : MachineState) (idx : Nat) (pos : Index) (val : Entry)
    (hna : isAHead pos = false)
    (hval : readEntry s (VALUES_BASE + 256 * idx) = val)
    (hsalt : readBuffer u (VALUES_BASE + 256 * idx + 56) 16 = readBuffer s REC_BUF 16)
    (htag : readBuffer u (VALUES_BASE + 256 * idx + 72) 8 = pinnedPositionTag pos)
    (hrep : readBuffer u (VALUES_BASE + 256 * idx + 80) 88 =
      (pinnedFirstRow oracle.permutation pos (CheckRec.entryWords val)).2.extractLsb' 896 704)
    (htail : readBuffer u (VALUES_BASE + 256 * idx + 168) 88 = val.extractLsb' 1344 704) :
    readBuffer u (VALUES_BASE + 256 * idx + 56) 200 =
      (pinnedSecondRow oracle.permutation pos (readNonce2 s REC_BUF)
        (pinnedFirstRow oracle.permutation pos (CheckRec.entryWords val)).2
        (CheckRec.entryWords val)).1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  dsimp only [pinnedSecondRow, TwoPermutationPrototype.Sampling.pinnedSecondRow]
  rw [packBuffer_getLsbD _ b hb]
  dsimp only [pinnedSecondInput, TwoPermutationPrototype.Sampling.pinnedSecondInput]
  have hna' : TwoPermutationPrototype.Sampling.isAHead pos = false := hna
  rw [hna']
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : b / 64 = 2
  · simp only [h2, ↓reduceIte]
    have hl : (readBuffer u (VALUES_BASE + 256 * idx + 56) 200).getLsbD b =
        (readBuffer u (VALUES_BASE + 256 * idx + 72) 8).getLsbD (b - 128) := by
      have := readBuffer_slice_getLsbD u (VALUES_BASE + 256 * idx + 56) 200 16 8 (b - 128) (by omega) (by omega)
      rw [show VALUES_BASE + 256 * idx + 56 + 16 = VALUES_BASE + 256 * idx + 72 by omega,
          show 8 * 16 + (b - 128) = b by omega] at this
      exact this.symm
    rw [hl, htag, show b - 128 = b % 64 by omega]
  · simp only [h2, ↓reduceIte]
    by_cases hlt2 : b / 64 < 2
    · simp only [hlt2, ↓reduceDIte]
      have hl : (readBuffer u (VALUES_BASE + 256 * idx + 56) 200).getLsbD b =
          (readBuffer u (VALUES_BASE + 256 * idx + 56) 16).getLsbD b := by
        rw [readBuffer_getLsbD u _ 200 b hb, readBuffer_getLsbD u _ 16 b (by omega)]
      rw [hl, hsalt, readNonce2, extract_slice_getLsbD _ _ 64 _ (by omega),
          show 64 * (b / 64) + b % 64 = b by omega]
    · simp only [hlt2, ↓reduceDIte]
      by_cases hlt14 : b / 64 < 14
      · simp only [hlt14, ↓reduceDIte]
        have hl : (readBuffer u (VALUES_BASE + 256 * idx + 56) 200).getLsbD b =
            (readBuffer u (VALUES_BASE + 256 * idx + 80) 88).getLsbD (b - 192) := by
          have := readBuffer_slice_getLsbD u (VALUES_BASE + 256 * idx + 56) 200 24 88 (b - 192) (by omega) (by omega)
          rw [show VALUES_BASE + 256 * idx + 56 + 24 = VALUES_BASE + 256 * idx + 80 by omega,
              show 8 * 24 + (b - 192) = b by omega] at this
          exact this.symm
        rw [hl, hrep, extract_slice_getLsbD _ 896 704 (b - 192) (by omega),
            replyWords_getLsbD _ ⟨b / 64 + 11, by omega⟩ (b % 64) (by omega)]
        congr 1; dsimp only; omega
      · simp only [hlt14, ↓reduceDIte]
        have hl : (readBuffer u (VALUES_BASE + 256 * idx + 56) 200).getLsbD b =
            (readBuffer u (VALUES_BASE + 256 * idx + 168) 88).getLsbD (b - 896) := by
          have := readBuffer_slice_getLsbD u (VALUES_BASE + 256 * idx + 56) 200 112 88 (b - 896) (by omega) (by omega)
          rw [show VALUES_BASE + 256 * idx + 56 + 112 = VALUES_BASE + 256 * idx + 168 by omega,
              show 8 * 112 + (b - 896) = b by omega] at this
          exact this.symm
        rw [hl, htail, extract_slice_getLsbD _ 1344 704 (b - 896) (by omega),
            CheckRec.entryWords, extract_slice_getLsbD _ _ 64 _ (by omega)]
        congr 1; dsimp only; omega

theorem leaf_a_first_eq (oracle : Oracle) (s : MachineState) (idx : Nat) (pos : Index) (val : Entry)
    (ha : isAHead pos = true)
    (hval : readEntry s (VALUES_BASE + 256 * idx) = val) :
    readBuffer s (VALUES_BASE + 256 * idx + 56) 200 =
      (pinnedFirstRow oracle.permutation pos (CheckRec.entryWords val)).1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  dsimp only [pinnedFirstRow, TwoPermutationPrototype.Sampling.pinnedFirstRow]
  rw [packBuffer_getLsbD _ b hb]
  dsimp only [pinnedFirstInput, TwoPermutationPrototype.Sampling.pinnedFirstInput]
  have ha' : TwoPermutationPrototype.Sampling.isAHead pos = true := ha
  rw [ha']
  simp only [↓reduceIte, CheckRec.entryWords]
  rw [extract_slice_getLsbD val (64 * (b / 64 + 7)) 64 (b % 64) (by omega),
      show 64 * (b / 64 + 7) + b % 64 = 448 + b by omega, ← hval]
  have := readBuffer_slice_getLsbD s (VALUES_BASE + 256 * idx) 256 56 200 b (by omega) hb
  rw [show 8 * 56 + b = 448 + b by omega] at this
  exact this

theorem leaf_a_second_eq (oracle : Oracle) (s u : MachineState) (idx : Nat) (pos : Index) (val : Entry)
    (ha : isAHead pos = true)
    (hrep1 : readBuffer u (SCRATCH_A + 144) 16 =
      (pinnedFirstRow oracle.permutation pos (CheckRec.entryWords val)).2.extractLsb' 1152 128)
    (htag : readBuffer u (SCRATCH_A + 160) 8 = pinnedPositionTag pos)
    (hrep2 : readBuffer u (SCRATCH_A + 168) 32 =
      (pinnedFirstRow oracle.permutation pos (CheckRec.entryWords val)).2.extractLsb' 1344 256)
    (hbody : readBuffer u (SCRATCH_A + 200) 128 = val.extractLsb' 0 1024)
    (hsalt : readBuffer u (SCRATCH_A + 328) 16 = readBuffer s REC_BUF 16) :
    readBuffer u (SCRATCH_A + 144) 200 =
      (pinnedSecondRow oracle.permutation pos (readNonce2 s REC_BUF)
        (pinnedFirstRow oracle.permutation pos (CheckRec.entryWords val)).2
        (CheckRec.entryWords val)).1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  dsimp only [pinnedSecondRow, TwoPermutationPrototype.Sampling.pinnedSecondRow]
  rw [packBuffer_getLsbD _ b hb]
  dsimp only [pinnedSecondInput, TwoPermutationPrototype.Sampling.pinnedSecondInput]
  have ha' : TwoPermutationPrototype.Sampling.isAHead pos = true := ha
  rw [ha']
  simp only [↓reduceIte]
  by_cases h2 : b / 64 = 2
  · simp only [h2, ↓reduceIte]
    have hl : (readBuffer u (SCRATCH_A + 144) 200).getLsbD b =
        (readBuffer u (SCRATCH_A + 160) 8).getLsbD (b - 128) := by
      have := readBuffer_slice_getLsbD u (SCRATCH_A + 144) 200 16 8 (b - 128) (by omega) (by omega)
      rw [show SCRATCH_A + 144 + 16 = SCRATCH_A + 160 by omega,
          show 8 * 16 + (b - 128) = b by omega] at this
      exact this.symm
    rw [hl, htag, show b - 128 = b % 64 by omega]
  · simp only [h2, ↓reduceIte]
    by_cases hlt7 : b / 64 < 7
    · simp only [hlt7, ↓reduceDIte]
      by_cases hlt2 : b / 64 < 2
      · have hl : (readBuffer u (SCRATCH_A + 144) 200).getLsbD b =
            (readBuffer u (SCRATCH_A + 144) 16).getLsbD b := by
          rw [readBuffer_getLsbD u _ 200 b hb, readBuffer_getLsbD u _ 16 b (by omega)]
        rw [hl, hrep1, extract_slice_getLsbD _ 1152 128 b (by omega),
            replyWords_getLsbD _ ⟨b / 64 + 18, by omega⟩ (b % 64) (by omega)]
        congr 1; dsimp only; omega
      · have hl : (readBuffer u (SCRATCH_A + 144) 200).getLsbD b =
            (readBuffer u (SCRATCH_A + 168) 32).getLsbD (b - 192) := by
          have := readBuffer_slice_getLsbD u (SCRATCH_A + 144) 200 24 32 (b - 192) (by omega) (by omega)
          rw [show SCRATCH_A + 144 + 24 = SCRATCH_A + 168 by omega,
              show 8 * 24 + (b - 192) = b by omega] at this
          exact this.symm
        rw [hl, hrep2, extract_slice_getLsbD _ 1344 256 (b - 192) (by omega),
            replyWords_getLsbD _ ⟨b / 64 + 18, by omega⟩ (b % 64) (by omega)]
        congr 1; dsimp only; omega
    · simp only [hlt7, ↓reduceDIte]
      by_cases hlt23 : b / 64 < 23
      · simp only [hlt23, ↓reduceDIte]
        have hl : (readBuffer u (SCRATCH_A + 144) 200).getLsbD b =
            (readBuffer u (SCRATCH_A + 200) 128).getLsbD (b - 448) := by
          have := readBuffer_slice_getLsbD u (SCRATCH_A + 144) 200 56 128 (b - 448) (by omega) (by omega)
          rw [show SCRATCH_A + 144 + 56 = SCRATCH_A + 200 by omega,
              show 8 * 56 + (b - 448) = b by omega] at this
          exact this.symm
        rw [hl, hbody, extract_slice_getLsbD _ 0 1024 (b - 448) (by omega),
            CheckRec.entryWords, extract_slice_getLsbD _ _ 64 _ (by omega)]
        congr 1; dsimp only; omega
      · simp only [hlt23, ↓reduceDIte]
        have hl : (readBuffer u (SCRATCH_A + 144) 200).getLsbD b =
            (readBuffer u (SCRATCH_A + 328) 16).getLsbD (b - 1472) := by
          have := readBuffer_slice_getLsbD u (SCRATCH_A + 144) 200 184 16 (b - 1472) (by omega) (by omega)
          rw [show SCRATCH_A + 144 + 184 = SCRATCH_A + 328 by omega,
              show 8 * 184 + (b - 1472) = b by omega] at this
          exact this.symm
        rw [hl, hsalt, readNonce2, extract_slice_getLsbD _ (64 * (b / 64 - 23)) 64 (b % 64) (by omega),
            show 64 * (b / 64 - 23) + b % 64 = b - 1472 by omega]

/-! ### Composed `leaf_both_run` (`wordPC 494` -> `wordPC 367`) -/

private theorem exec_step_eval_lift (oracle : Oracle) (s t : MachineState) (steps cyc fuel : Nat)
    (h : execute cimg (steps + fuel) s false =
      (do let z ← execute cimg fuel t false; pure (z.charge cyc 0))) :
    let rest := checkEvaluation oracle (recordRows (execute cimg fuel t false))
    checkEvaluation oracle (recordRows (execute cimg (steps + fuel) s false)) =
      ((rest.1.1.charge cyc 0, rest.1.2), rest.2) := by
  intro rest
  rw [h, record_rows_bind]
  simp only [check_evaluation_bind, record_rows_pure, check_evaluation_pure, List.append_nil]
  rfl

private theorem readBuffer_eq_of_mem_eq {d s : MachineState} (h : d.mem = s.mem) (a n : Nat) :
    readBuffer d a n = readBuffer s a n := by
  unfold readBuffer
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hb : d.getByte (BitVec.ofNat 64 (a + j)) = s.getByte (BitVec.ofNat 64 (a + j)) := by
    simp only [MachineState.getByte, MachineState.getMem, h]
  rw [hb]

theorem leaf_both_run (oracle : Oracle) (s : MachineState) (posPtr idx : Nat) (pos : Index) (val : Entry) (fuel : Nat)
    (hidx : idx < LENGTH)
    (hpc : s.pc = wordPC 494)
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 TAG_OFF_BASE)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 SALT_BUF)
    (hx5 : s.getReg .x5 = 0)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 posPtr)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 (VALUES_BASE + 256 * idx - 40))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 REC_BUF)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 OUT_BUF)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 MARK_BUF)
    (hpos_mem : s.getMem (BitVec.ofNat 64 posPtr) = BitVec.ofNat 64 pos.val)
    (hpos_al : posPtr % 8 = 0) (hpos_fit : posPtr + 8 ≤ MEM_CAP)
    (hval : readEntry s (VALUES_BASE + 256 * idx) = val) :
    let nonce := readNonce2 s REC_BUF
    let r1 := pinnedFirstRow oracle.permutation pos (CheckRec.entryWords val)
    let r2 := pinnedSecondRow oracle.permutation pos nonce r1.2 (CheckRec.entryWords val)
    ∃ (t : MachineState) (steps cyc : Nat),
      t.pc = wordPC 367 ∧
      t.getReg .x6 = BitVec.ofNat 64 pos.val ∧
      t.getReg .x11 = BitVec.ofNat 64 200 ∧
      t.getReg .x13 = 1 ∧
      t.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 16) ∧
      readBuf32 t OUT_BUF = outputDigest r2.2 ∧
      steps ≤ 73 ∧ cyc ≤ 93 ∧
      (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
            r ≠ .x21 → r ≠ .x28 → r ≠ .x29 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
      (∀ b < 2 ^ 64, (b < SCRATCH_A ∨ SCRATCH_A + 344 ≤ b) →
        (b < SALT_BUF ∨ OUT_BUF + 200 ≤ b) →
        (b < VALUES_BASE + 256 * idx - 32 ∨ VALUES_BASE + 256 * idx + 168 ≤ b) →
        t.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b)) ∧
      (let rest := checkEvaluation oracle (recordRows (execute cimg fuel t false))
       checkEvaluation oracle (recordRows (execute cimg (steps + fuel) s false)) =
         ((rest.1.1.charge cyc 2,
           PublicRow.permutation r1.1 r1.2 :: PublicRow.permutation r2.1 r2.2 :: rest.1.2),
          2 + rest.2)) := by
  intro nonce r1 r2
  cases ha : isAHead pos with
  | true =>
    have ha' : TwoPermutationPrototype.Sampling.isAHead pos = true := ha
    obtain ⟨d, stD, cyD, hdp, hd6, hdk, hdm, hstD, hcyD, hdexec⟩ :=
      CheckRec.leaf_dispatch_run s posPtr pos (67 + fuel) hpc hx8 hx26 hpos_mem hpos_al hpos_fit
    rw [show CheckRec.isAHead pos = true from ha] at hdp; simp only [ite_true] at hdp
    have hdeval := exec_step_eval_lift oracle s d stD cyD (67 + fuel) hdexec
    have hd_val : readEntry d (VALUES_BASE + 256 * idx) = val := by
      rw [← hval]; exact readBuffer_eq_of_mem_eq hdm _ 256
    have hd_n : readNonce2 d REC_BUF = readNonce2 s REC_BUF := by
      unfold readNonce2; rw [readBuffer_eq_of_mem_eq hdm REC_BUF 16]
    have hd_x3 := (hdk .x3 (by decide) (by decide) (by decide)).trans hx3
    have hd_x4 := (hdk .x4 (by decide) (by decide) (by decide)).trans hx4
    have hd_x5 := (hdk .x5 (by decide) (by decide) (by decide)).trans hx5
    have hd_x19 := (hdk .x19 (by decide) (by decide) (by decide)).trans hx19
    have hd_x21 := (hdk .x21 (by decide) (by decide) (by decide)).trans hx21
    have hd_x23 := (hdk .x23 (by decide) (by decide) (by decide)).trans hx23
    obtain ⟨t, htpc, ht11, ht13, ht21, htout, htk, htm, htexec⟩ :=
      CheckRec2.leaf_a_run oracle d idx pos val fuel hidx ha' hdp
        hd_x3 hd_x4 hd_x5 hd6 hd_x19 hd_x21 hd_x23 hd_val
        (leaf_a_first_eq oracle d idx pos val ha hd_val)
        (fun u h1 h2 h3 h4 h5 => leaf_a_second_eq oracle d u idx pos val ha h1 h2 h3 h4 h5)
    refine ⟨t, stD + 67, cyD + 81, htpc,
      (htk .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd6,
      ht11, ht13, ht21, by rw [htout, hd_n]; rfl, by omega, by omega,
      fun r a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
        (htk r a3 a4 a5 a6 a7 a8 a10).trans (hdk r a1 a2 a9),
      fun b hb h1 h2 _ => by
        rw [htm b hb h1 h2]; simp only [MachineState.getByte, MachineState.getMem, hdm], ?_⟩
    rw [Nat.add_assoc, hdeval, htexec]
    rcases hres : checkEvaluation oracle (recordRows (execute cimg fuel t false)) with ⟨⟨ex, rs⟩, k⟩
    cases ex
    simp only [Execution.charge, Nat.add_assoc, Nat.zero_add, hd_n]
    exact congrArg (fun x => ((x, _), _)) (by congr 1)
  | false =>
    have hna' : TwoPermutationPrototype.Sampling.isAHead pos = false := ha
    obtain ⟨d, stD, cyD, hdp, hd6, hdk, hdm, hstD, hcyD, hdexec⟩ :=
      CheckRec.leaf_dispatch_run s posPtr pos (37 + fuel) hpc hx8 hx26 hpos_mem hpos_al hpos_fit
    rw [show CheckRec.isAHead pos = false from ha] at hdp; simp only [Bool.false_eq_true, ite_false] at hdp
    have hdeval := exec_step_eval_lift oracle s d stD cyD (37 + fuel) hdexec
    have hd_val : readEntry d (VALUES_BASE + 256 * idx) = val := by
      rw [← hval]; exact readBuffer_eq_of_mem_eq hdm _ 256
    have hd_n : readNonce2 d REC_BUF = readNonce2 s REC_BUF := by
      unfold readNonce2; rw [readBuffer_eq_of_mem_eq hdm REC_BUF 16]
    have hd_x3 := (hdk .x3 (by decide) (by decide) (by decide)).trans hx3
    have hd_x4 := (hdk .x4 (by decide) (by decide) (by decide)).trans hx4
    have hd_x5 := (hdk .x5 (by decide) (by decide) (by decide)).trans hx5
    have hd_x19 := (hdk .x19 (by decide) (by decide) (by decide)).trans hx19
    have hd_x21 := (hdk .x21 (by decide) (by decide) (by decide)).trans hx21
    have hd_x23 := (hdk .x23 (by decide) (by decide) (by decide)).trans hx23
    obtain ⟨t, htpc, ht11, ht13, ht21, htout, htk, htm, htexec⟩ :=
      CheckRec.leaf_b_run oracle d idx pos val fuel hidx hna' hdp
        hd_x3 hd_x4 hd_x5 hd6 hd_x19 hd_x21 hd_x23 hd_val
        (leaf_b_first_eq oracle d idx pos val ha hd_val)
        (fun u h1 h2 h3 h4 => leaf_b_second_eq oracle d u idx pos val ha hd_val h1 h2 h3 h4)
    refine ⟨t, stD + 37, cyD + 51, htpc,
      (htk .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd6,
      ht11, ht13, ht21, by rw [htout, hd_n]; rfl, by omega, by omega,
      fun r a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
        (htk r a3 a4 a5 a6 a7 a8 a10).trans (hdk r a1 a2 a9),
      fun b hb _ h2 h3 => by
        rw [htm b hb h2 h3]; simp only [MachineState.getByte, MachineState.getMem, hdm], ?_⟩
    rw [Nat.add_assoc, hdeval, htexec]
    rcases hres : checkEvaluation oracle (recordRows (execute cimg fuel t false)) with ⟨⟨ex, rs⟩, k⟩
    cases ex
    simp only [Execution.charge, Nat.add_assoc, Nat.zero_add, hd_n]
    exact congrArg (fun x => ((x, _), _)) (by congr 1)

/-! ### Composed `leaf_to_group_run` (`wordPC 494` -> `wordPC 240`, exact `92` oracle calls) -/

/-- Any `execute` prefix whose `checkEvaluation` ends in `.unfinished` composes
cleanly with any remaining `fuel`, eliminating outer-`fuel` duplication across
`leaf_both_run`, `record_step_run`, and `record_loop_run`. -/
theorem checkEval_execute_unfinished_add (oracle : Oracle) (a b : Nat) (s t : MachineState)
    (cyc oc calls : Nat) (rs : List PublicRow)
    (h : checkEvaluation oracle (recordRows (execute cimg a s false)) =
      (({ exit := .unfinished, state := t, cycles := cyc, oracleCalls := oc }, rs), calls)) :
    let rest := checkEvaluation oracle (recordRows (execute cimg b t false))
    checkEvaluation oracle (recordRows (execute cimg (a + b) s false)) =
      ((rest.1.1.charge cyc oc, rs ++ rest.1.2), calls + rest.2) := by
  induction a generalizing s cyc oc calls rs with
  | zero =>
    have h0 : execute cimg 0 s false = pure { exit := .unfinished, state := s, cycles := 0, oracleCalls := 0 } := by
      simp [execute]
    rw [h0, record_rows_pure, check_evaluation_pure] at h
    cases h
    simp only [Nat.zero_add, List.nil_append]
    rcases hrest : checkEvaluation oracle (recordRows (execute cimg b t false)) with ⟨⟨ex, rows⟩, k⟩
    cases ex
    simp only [Execution.charge, Nat.zero_add]
  | succ a ih =>
    rw [Nat.succ_add]
    have hstep_eq : ∀ (n : Nat), execute cimg (n + 1) s false =
        match fetch cimg s with
        | none => (pure { exit := .failure, state := s, cycles := 0, oracleCalls := 0 } : OracleComp World Execution)
        | some (.base .ECALL) =>
          if s.getReg .x5 = 0 then
            match oracleInput s with
            | none => pure { exit := .failure, state := s, cycles := 1, oracleCalls := 0 }
            | some input => do
              let answer ← (liftM (World.query (.inr input)) : OracleComp World _)
              let result ← execute cimg n (writeOracleAnswer s (s.getReg .x12) input answer) false
              return result.charge (oracleCycles input) 1
          else if s.getReg .x5 = 1 then
            pure { exit := if s.getReg .x10 = 0 then .success else .failure, state := s,
                   cycles := 1, oracleCalls := 0 }
          else pure { exit := .failure, state := s, cycles := 1, oracleCalls := 0 }
        | some instruction =>
          match ordinaryStep s instruction with
          | none => pure { exit := .failure, state := s, cycles := 1, oracleCalls := 0 }
          | some next => do
              let result ← execute cimg n next false
              return result.charge (instructionCycles instruction) 0 := fun n => by
      simp [execute]
      cases hf0 : fetch cimg s with
      | none => rfl
      | some ins0 =>
        cases ins0 with
        | base bi0 => cases bi0 <;> rfl
        | _ => rfl
    rw [hstep_eq a] at h
    rw [hstep_eq (a + b)]
    cases hf : fetch cimg s with
    | none =>
      rw [hf] at h
      rw [record_rows_pure, check_evaluation_pure] at h
      cases h
    | some ins =>
      rw [hf] at h
      by_cases hec : ins = .base .ECALL
      · subst hec
        dsimp only at h ⊢
        by_cases hx5 : s.getReg .x5 = 0
        · simp only [hx5, ↓reduceIte] at h ⊢
          cases hi : oracleInput s with
          | none =>
            rw [hi] at h
            rw [record_rows_pure, check_evaluation_pure] at h
            cases h
          | some inp =>
            rw [hi] at h
            rw [record_rows_query, check_evaluation_bind, check_evaluation_public] at h ⊢
            simp only [check_evaluation_map, record_rows_bind, record_rows_pure,
              check_evaluation_pure, check_evaluation_bind, List.append_nil, Nat.add_zero] at h ⊢
            rcases hres : checkEvaluation oracle (recordRows (execute cimg a
                (writeOracleAnswer s (s.getReg .x12) inp (oracle.answer (m := Id) inp)) false)) with
              ⟨⟨ex, rows⟩, k⟩
            rw [hres] at h
            cases h1 : ex.exit
            · simp only [Execution.charge, h1] at h; cases h
            · simp only [Execution.charge, h1] at h; cases h
            · simp only [Execution.charge, h1] at h
              cases h
              have hres' : checkEvaluation oracle (recordRows (execute cimg a
                  (writeOracleAnswer s (s.getReg .x12) inp (oracle.answer (m := Id) inp)) false)) =
                (({ exit := .unfinished, state := ex.state, cycles := ex.cycles, oracleCalls := ex.oracleCalls }, rows), k) := by
                rw [hres]; cases ex; simp only at h1; subst h1; rfl
              rw [ih _ _ _ _ _ hres']
              rcases hrest : checkEvaluation oracle (recordRows (execute cimg b ex.state false)) with ⟨⟨ex2, rows2⟩, k2⟩
              cases ex2
              simp only [Execution.charge, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        · have h10ne : (1 : BitVec 64) ≠ 0 := by decide
          by_cases hx51 : s.getReg .x5 = 1
          · rw [hx51] at h
            simp only [h10ne, ↓reduceIte] at h
            rw [record_rows_pure, check_evaluation_pure] at h
            by_cases h10 : s.getReg .x10 = 0 <;> simp only [h10, ↓reduceIte] at h <;> cases h
          · simp only [hx5, hx51, ↓reduceIte] at h
            rw [record_rows_pure, check_evaluation_pure] at h
            cases h
      · have hmatch : ∀ (n : Nat),
            (match some ins with
            | none => (pure { exit := .failure, state := s, cycles := 0, oracleCalls := 0 } : OracleComp World Execution)
            | some (.base .ECALL) =>
              if s.getReg .x5 = 0 then
                match oracleInput s with
                | none => pure { exit := .failure, state := s, cycles := 1, oracleCalls := 0 }
                | some input => do
                  let answer ← (liftM (World.query (.inr input)) : OracleComp World _)
                  let result ← execute cimg n (writeOracleAnswer s (s.getReg .x12) input answer) false
                  return result.charge (oracleCycles input) 1
              else if s.getReg .x5 = 1 then
                pure { exit := if s.getReg .x10 = 0 then .success else .failure, state := s,
                       cycles := 1, oracleCalls := 0 }
              else pure { exit := .failure, state := s, cycles := 1, oracleCalls := 0 }
            | some instruction =>
              match ordinaryStep s instruction with
              | none => pure { exit := .failure, state := s, cycles := 1, oracleCalls := 0 }
              | some next => do
                  let result ← execute cimg n next false
                  return result.charge (instructionCycles instruction) 0) =
            (match ordinaryStep s ins with
            | none => (pure { exit := .failure, state := s, cycles := 1, oracleCalls := 0 } : OracleComp World Execution)
            | some next => do
                let result ← execute cimg n next false
                return result.charge (instructionCycles ins) 0) := fun n => by
          cases ins with
          | base bi => cases bi <;> first | exact absurd rfl hec | rfl
          | _ => rfl
        rw [hmatch a] at h
        rw [hmatch (a + b)]
        cases ho : ordinaryStep s ins with
        | none =>
          rw [ho] at h
          rw [record_rows_pure, check_evaluation_pure] at h
          cases h
        | some next =>
          rw [ho] at h
          simp only [record_rows_bind, check_evaluation_bind, record_rows_pure,
            check_evaluation_pure, List.append_nil] at h
          rcases hres : checkEvaluation oracle (recordRows (execute cimg a next false)) with
            ⟨⟨ex, rows⟩, k⟩
          rw [hres] at h
          cases h1 : ex.exit
          · simp only [Execution.charge, h1] at h; cases h
          · simp only [Execution.charge, h1] at h; cases h
          · simp only [Execution.charge, h1] at h; cases h
            simp only [record_rows_bind, check_evaluation_bind, record_rows_pure,
              check_evaluation_pure, List.append_nil]
            have hres' : checkEvaluation oracle (recordRows (execute cimg a next false)) =
              (({ exit := .unfinished, state := ex.state, cycles := ex.cycles, oracleCalls := ex.oracleCalls }, rs), k) := by
              rw [hres]; cases ex; simp only at h1; subst h1; rfl
            rw [ih _ _ _ _ _ hres']
            rcases hrest : checkEvaluation oracle (recordRows (execute cimg b ex.state false)) with ⟨⟨ex2, rows2⟩, k2⟩
            cases ex2
            simp only [Execution.charge, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem quartet_div_pow14 (pos : Index) :
    (QUART_BASE + (pos.val / 4 ^^^ 1)) / 2 ^ 14 = 256 + pos.val / 65536 := by
  have hi : pos.val < 2 ^ 24 := by
    have := pos.isLt; unfold LENGTH LOG_LENGTH at this; exact this
  have hqb : QUART_BASE = 256 * 2 ^ 14 := by decide
  have hlt : pos.val / 4 ^^^ 1 < 2 ^ 22 := by
    have h1 : pos.val / 4 < 2 ^ 22 := by omega
    exact Nat.xor_lt_two_pow h1 (by decide : 1 < 2 ^ 22)
  have hdiv_xor : (pos.val / 4 ^^^ 1) / 2 ^ 14 = pos.val / 65536 := by
    rw [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib,
        show (1 : Nat) >>> 14 = 0 by decide, Nat.xor_zero, Nat.shiftRight_eq_div_pow]
    omega
  rw [hqb, Nat.mul_comm 256 (2 ^ 14), Nat.mul_add_div (by decide : 0 < 2 ^ 14), hdiv_xor]

theorem leaf_to_group_run (oracle : Oracle) (s : MachineState) (posPtr idx : Nat) (pos : Index) (val : Entry)
    (fuel : Nat)
    (hidx : idx < LENGTH)
    (hpc : s.pc = wordPC 494)
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 TAG_OFF_BASE)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 SALT_BUF)
    (hx5 : s.getReg .x5 = 0)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 posPtr)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 (VALUES_BASE + 256 * idx - 40))
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 QUART_BASE)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 REC_BUF)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 OUT_BUF)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 PAIR_BUF)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 MARK_BUF)
    (hpos_mem : s.getMem (BitVec.ofNat 64 posPtr) = BitVec.ofNat 64 pos.val)
    (hpos_al : posPtr % 8 = 0) (hpos_fit : posPtr + 8 ≤ MEM_CAP)
    (hval : readEntry s (VALUES_BASE + 256 * idx) = val)
    (hqzero : ∀ j < 72, s.getByte (BitVec.ofNat 64 (QUART_BUF + j)) = 0) :
    let nonce := readNonce2 s REC_BUF
    let r1 := pinnedFirstRow oracle.permutation pos (CheckRec.entryWords val)
    let r2 := pinnedSecondRow oracle.permutation pos nonce r1.2 (CheckRec.entryWords val)
    let qNode := QUART_BASE + (pos.val / 4 ^^^ 1)
    ∃ (t : MachineState) (qPayload : BitVec 1024) (qReply : Block) (rows_c : List PublicRow)
      (steps cyc : Nat),
      t.pc = wordPC 240 ∧
      t.getReg .x6 = BitVec.ofNat 64 (256 + pos.val / 65536) ∧
      qPayload.extractLsb' (256 * (pos.val % 4)) 256 = outputDigest r2.2 ∧
      GradedParent.C2.T.Rows.Path (CheckRec.C7Step rows_c) qNode 0 14
        (quartetNode (pos.val / 4) qReply) (readBuf32 t OUT_BUF) ∧
      GradedParent.C2.T.Rows.Canonical (readBuf32 t OUT_BUF) ∧
      (∀ j < 72, t.getByte (BitVec.ofNat 64 (QUART_BUF + j)) = 0) ∧
      steps ≤ 7489 ∧ cyc ≤ 8636 ∧
      (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
            r ≠ .x21 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
      (∀ b < 2 ^ 64, (b < SCRATCH_A ∨ SCRATCH_A + 344 ≤ b) →
        (b < 12120 ∨ QUART_BUF + 200 ≤ b) →
        (b < VALUES_BASE + 256 * idx - 32 ∨ VALUES_BASE + 256 * idx + 168 ≤ b) →
        t.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b)) ∧
      (let rest := checkEvaluation oracle (recordRows (execute cimg fuel t false))
       checkEvaluation oracle (recordRows (execute cimg (steps + fuel) s false)) =
         ((rest.1.1.charge cyc 92,
           PublicRow.permutation r1.1 r1.2 :: PublicRow.permutation r2.1 r2.2 ::
           PublicRow.permutation (quartetEncode qPayload) qReply :: (rows_c ++ rest.1.2)),
          92 + rest.2)) := by
  intro nonce r1 r2 qNode
  have hpos_lt : pos.val < 2 ^ 24 := by
    have := pos.isLt; unfold LENGTH LOG_LENGTH at this; exact this
  -- Chain `leaf_both_run` directly into `quartet_run_exact` -> `level_setup_run` -> `climb_loop_run 14`
  -- First pick `t1` using the exact remaining bound; `st2`, `st4` depend only on `t1, t2, t3`.
  obtain ⟨t1, st1, cy1, ht1_pc, ht1_6, ht1_11, ht1_13, ht1_21, ht1_out, hst1, hcy1, ht1_k, ht1_m, h1exec⟩ :=
    leaf_both_run oracle s posPtr idx pos val 0 hidx hpc hx3 hx4 hx5 hx8 hx19 hx21 hx23 hx26
      hpos_mem hpos_al hpos_fit hval
  have ht1_x5 := (ht1_k .x5 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx5
  have ht1_x20 := (ht1_k .x20 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx20
  have ht1_x23 := (ht1_k .x23 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx23
  have ht1_x24 := (ht1_k .x24 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx24
  have hq0_1 : ∀ j < 72, t1.getByte (BitVec.ofNat 64 (QUART_BUF + j)) = 0 := fun j hj => by
    have hlo : QUART_BUF + j < 2 ^ 64 := by unfold QUART_BUF; omega
    have h1 : QUART_BUF + j < SCRATCH_A ∨ SCRATCH_A + 344 ≤ QUART_BUF + j := Or.inr (by unfold QUART_BUF SCRATCH_A; omega)
    have h2 : QUART_BUF + j < SALT_BUF ∨ OUT_BUF + 200 ≤ QUART_BUF + j := Or.inr (by unfold QUART_BUF OUT_BUF; omega)
    have h3 : QUART_BUF + j < VALUES_BASE + 256 * idx - 32 ∨ VALUES_BASE + 256 * idx + 168 ≤ QUART_BUF + j :=
      Or.inl (by unfold QUART_BUF VALUES_BASE; omega)
    exact (ht1_m (QUART_BUF + j) hlo h1 h2 h3).trans (hqzero j hj)
  obtain ⟨t2, qPayload, qReply, st2, cy2, ht2_pc, ht2_6, ht2_21, hqpay, ht2_out, hq0_2,
          hst2, hcy2, ht2_k, ht2_m, ht2_exec⟩ :=
    CheckRec2.quartet_run_exact oracle t1 pos (outputDigest r2.2) ht1_pc ht1_x5 ht1_6 ht1_11
      ht1_13 ht1_x20 ht1_21 ht1_x23 ht1_out hq0_1
  obtain ⟨t3, ht3_pc, ht3_11, ht3_13, ht3_29, ht3_k, ht3_m, ht3_exec0⟩ :=
    level_setup_run oracle t2 0 ht2_pc
  have ht3_out : readBuf32 t3 OUT_BUF = quartetNode (pos.val / 4) qReply := by
    have hmem_out : readBuf32 t3 OUT_BUF = readBuf32 t2 OUT_BUF := by
      unfold readBuf32; exact readBuffer_eq_of_mem_eq ht3_m OUT_BUF 32
    exact hmem_out.trans ht2_out
  have ht3_x5 := (ht3_k .x5 (by decide) (by decide) (by decide)).trans
    ((ht2_k .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans ht1_x5)
  have ht3_x6 := (ht3_k .x6 (by decide) (by decide) (by decide)).trans ht2_6
  have ht3_x21 := (ht3_k .x21 (by decide) (by decide) (by decide)).trans ht2_21
  have ht3_x23 := (ht3_k .x23 (by decide) (by decide) (by decide)).trans
    ((ht2_k .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans ht1_x23)
  have ht3_x24 := (ht3_k .x24 (by decide) (by decide) (by decide)).trans
    ((ht2_k .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans ht1_x24)
  have hqnode_lt : qNode < 2 ^ 23 := by
    have hqb : QUART_BASE = 2 ^ 22 := by decide
    have hxor : pos.val / 4 ^^^ 1 < 2 ^ 22 := Nat.xor_lt_two_pow (by omega : pos.val / 4 < 2 ^ 22) (by decide)
    dsimp only [qNode]; omega
  obtain ⟨t4, rows_c, st4, cy4, ht4_pc, ht4_6, _, ht4_path, ht4_can, hst4, hcy4, ht4_k, ht4_m, ht4_exec⟩ :=
    climb_loop_run oracle 14 t3 qNode (by decide) (by decide)
      (fun h => False.elim (by omega)) (fun h => False.elim (by omega))
      ht3_pc ht3_x5 ht3_x6 ht3_11 ht3_13 ht3_x21 ht3_x23 ht3_x24 ht3_29 hqnode_lt
  have ht4_q0 : ∀ j < 72, t4.getByte (BitVec.ofNat 64 (QUART_BUF + j)) = 0 := fun j hj => by
    have h1 := ht4_m (QUART_BUF + j) (by unfold QUART_BUF; omega) (Or.inr (by unfold QUART_BUF PAIR_BUF; omega))
    have h2 : t3.getByte (BitVec.ofNat 64 (QUART_BUF + j)) = t2.getByte (BitVec.ofNat 64 (QUART_BUF + j)) := by
      simp only [MachineState.getByte, MachineState.getMem, ht3_m]
    exact h1.trans (h2.trans (hq0_2 j hj))
  refine ⟨t4, qPayload, qReply, rows_c, st1 + st2 + 3 + st4, cy1 + cy2 + 3 + cy4,
    ht4_pc, ?_, hqpay, ?_, ht4_can, ht4_q0, by omega, by omega, ?_, ?_, ?_⟩
  · rw [ht4_6, quartet_div_pow14 pos]
  · simpa only [Nat.sub_self, ht3_out] using ht4_path
  · intro r a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    have k4 := ht4_k r a1 a2 a3 a5 a7 a8 a9 a10 a11
    have k3 := ht3_k r a4 a6 a9
    have k2 := ht2_k r a1 a2 a3 a4 a5 a6 a7 a8 a11
    have k1 := ht1_k r a1 a2 a3 a4 a5 a6 a7 a8 a9 a11
    exact k4.trans (k3.trans (k2.trans k1))
  · intro b hb h1 h2 h3
    have m4 := ht4_m b hb (by
      rcases h2 with h2l | h2r
      · exact Or.inl (by unfold OUT_BUF; omega)
      · exact Or.inr (by unfold QUART_BUF at h2r; unfold PAIR_BUF; omega))
    have m3 : t3.getByte (BitVec.ofNat 64 b) = t2.getByte (BitVec.ofNat 64 b) := by
      simp only [MachineState.getByte, MachineState.getMem, ht3_m]
    have m2 := ht2_m b hb h2
    have m1 := ht1_m b hb h1 (by
      rcases h2 with h2l | h2r
      · exact Or.inl (by unfold SALT_BUF; omega)
      · exact Or.inr (by unfold QUART_BUF at h2r; unfold OUT_BUF; omega)) h3
    exact m4.trans (m3.trans (m2.trans m1))
  · have hsum14 : levelCallsSum 14 = 89 := CheckCompose.levelCallsSum_14
    have h0_eq : ∀ u : MachineState,
        checkEvaluation oracle (recordRows (execute cimg 0 u false)) =
          (({ exit := .unfinished, state := u, cycles := 0, oracleCalls := 0 }, []), 0) := fun u => by
      have : execute cimg 0 u false = pure { exit := .unfinished, state := u, cycles := 0, oracleCalls := 0 } := by
        simp [execute]
      rw [this, record_rows_pure, check_evaluation_pure]
    have h1exec' : checkEvaluation oracle (recordRows (execute cimg st1 s false)) =
        (({ exit := .unfinished, state := t1, cycles := cy1, oracleCalls := 2 },
          [PublicRow.permutation r1.1 r1.2, PublicRow.permutation r2.1 r2.2]), 2) := by
      simpa only [Nat.add_zero, h0_eq t1, Execution.charge] using h1exec
    have ht3_exec' : checkEvaluation oracle (recordRows (execute cimg 3 t2 false)) =
        (({ exit := .unfinished, state := t3, cycles := 3, oracleCalls := 0 }, []), 0) := by
      simpa only [Nat.add_zero, h0_eq t3, Execution.charge] using ht3_exec0
    rw [show st1 + st2 + 3 + st4 + fuel = st1 + (st2 + (3 + (st4 + fuel))) by omega,
        checkEval_execute_unfinished_add oracle st1 (st2 + (3 + (st4 + fuel))) s t1 cy1 2 2
          [PublicRow.permutation r1.1 r1.2, PublicRow.permutation r2.1 r2.2] h1exec',
        ht2_exec (3 + (st4 + fuel)),
        checkEval_execute_unfinished_add oracle 3 (st4 + fuel) t2 t3 3 0 0 [] ht3_exec',
        ht4_exec fuel]
    rcases hres : checkEvaluation oracle (recordRows (execute cimg fuel t4 false)) with ⟨⟨ex, rs⟩, k⟩
    cases ex
    simp only [Execution.charge, hsum14, Nat.add_assoc, Nat.zero_add, List.cons_append, List.nil_append]
    have hqe : CheckRec2.quartetEncode qPayload = quartetEncode qPayload := rfl
    rw [hqe]
    refine Prod.ext (Prod.ext ?_ rfl) (by omega)
    simp only [Execution.mk.injEq, true_and]; omega

end CommitGolfCandidate.W64C7.CheckRecord
