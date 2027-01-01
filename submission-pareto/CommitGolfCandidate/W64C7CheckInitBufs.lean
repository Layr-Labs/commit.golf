import CommitGolfCandidate.W64C7CheckContracts

/-! # Initial-state input-buffer readers for `Artifact.submission` `.check`

Polymorphic in `s : Submission` so Lean never unfolds `Artifact.submission`'s image arrays.
Proves exact reads for:
- `init_root_eq`: `readBuf32 s₀ ROOT_B = input.commitment`
- `init_positions_mem`: `s₀.getMem (IND_B + 8 * j) = BitVec.ofNat 64 (ordered[j]).val`
- `init_values_read`: `readEntry s₀ (VAL_B + 256 * j) = input.values (orderedAttach[j])`
- `init_proof_bytes`: `s₀.getByte (PRF_B + k) = input.proof.getD k 0` -/
namespace CommitGolfCandidate.W64C7.CheckInitBufs
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open CommitGolfCandidate.W64C7.CheckBits CommitGolfCandidate.W64C7.CheckHard
open CommitGolfCandidate.W64C7.CheckLoop2 CommitGolfCandidate.W64C7.CheckTop

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
attribute [local irreducible] readBuffer ArtifactEncoding.decode
  Artifact.commitCode Artifact.openingCode Artifact.checkCode
  Artifact.commitData Artifact.openingData Artifact.checkData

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

private theorem testBit_add_mul_pow_lo {a c k b : Nat} (_ha : a < 2 ^ k) (hb : b < k) :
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

private theorem fixedBuffer_len (addr : Nat) (d : BitVec DIGEST_BITS) :
    (fixedBuffer addr d).length = DIGEST_BYTES := by
  change (DIGEST_BITS + 7) / 8 = DIGEST_BYTES
  decide

private theorem fixedBuffer_addr {bits : Nat} (addr : Nat) (d : BitVec bits) :
    (fixedBuffer addr d).address = addr := rfl

private theorem positionsBuffer_len (addr : Nat) (p : Positions) :
    (positionsBuffer addr p).length = 8 * p.card := by
  dsimp only [positionsBuffer]
  rw [Finset.length_sort]

private theorem positionsBuffer_addr (addr : Nat) (p : Positions) :
    (positionsBuffer addr p).address = addr := rfl

private theorem valuesBuffer_len (addr : Nat) (p : Positions) (v : Values p) :
    (valuesBuffer addr p v).length = (LEAF_SIZE / 8) * p.card := by
  dsimp only [valuesBuffer]
  rw [Finset.length_sort, Finset.card_attach]

private theorem valuesBuffer_addr (addr : Nat) (p : Positions) (v : Values p) :
    (valuesBuffer addr p v).address = addr := rfl

/-- Reading a byte from `initialState` at any address matching a buffer `b`
with no earlier overlapping buffer yields `b.byteAt (addr - b.address)`. -/
private theorem initialState_getByte_eq (s : Submission) (input : Input s.sizes .check)
    (addr : Nat) (haddr : addr < 2 ^ 64)
    (b : InputBuffer) (hfind : (s.inputBuffers .check input).find?
      (fun (x : InputBuffer) => decide (x.address ≤ addr ∧ addr < x.address + x.length)) = some b) :
    (s.initialState .check input).getByte (BitVec.ofNat 64 addr) = b.byteAt (addr - b.address) := by
  have hal_val : (alignToDword (BitVec.ofNat 64 addr)).toNat = addr - addr % 8 := by
    rw [CheckHard.alignToDword_ofNat_lt addr haddr]
    exact Nat.mod_eq_of_lt (by omega)
  have hsh : (BitVec.ofNat 64 addr &&& (7 : BitVec 64)).toNat * 8 = 8 * (addr % 8) := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    have h7 : (7 : BitVec 64).toNat = 7 := rfl
    rw [h7, Nat.and_two_pow_sub_one_eq_mod _ 3]; omega
  unfold MachineState.getByte Submission.initialState MachineState.getMem
  simp only [mem_setReg]
  change BitVec.setWidth 8
    ((BitVec.ofNat 64 (∑ j ∈ Finset.range 8, _)) >>> ((BitVec.ofNat 64 addr &&& (7 : BitVec 64)).toNat * 8)) = _
  rw [hsh]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat]
  simp only [hk, show 8 * (addr % 8) + k < 64 by omega, decide_true, Bool.true_and]
  rw [show (∑ j ∈ Finset.range 8, _) = _ from rfl] at *
  refine (getLsbD_byte_sum (n := 8) _ (8 * (addr % 8) + k) (by omega)).trans ?_
  have hdiv : (8 * (addr % 8) + k) / 8 = addr % 8 := by omega
  have hmod : (8 * (addr % 8) + k) % 8 = k := by omega
  rw [hdiv, hmod, hal_val, show addr - addr % 8 + addr % 8 = addr by omega, hfind]
  exact BitVec.testBit_toNat _

/-- `find?` helper for the 4 non-overlapping `.check` input buffers. -/
private theorem find_buf_0 (s : Submission) (input : CheckInput)
    (_h1 : s.layout.commitment + DIGEST_BYTES ≤ s.layout.indices)
    (_h2 : s.layout.indices + LENGTH * 8 ≤ s.layout.values)
    (_h3 : s.layout.values + LENGTH * (LEAF_SIZE / 8) ≤ s.layout.proof)
    (k : Nat) (hk : k < DIGEST_BYTES) :
    (s.inputBuffers .check input).find?
      (fun (x : InputBuffer) => decide (x.address ≤ s.layout.commitment + k ∧
        s.layout.commitment + k < x.address + x.length)) =
    some (fixedBuffer s.layout.commitment input.commitment) := by
  simp only [Submission.inputBuffers, List.find?_cons]
  have hok : decide ((fixedBuffer s.layout.commitment input.commitment).address ≤ s.layout.commitment + k ∧
      s.layout.commitment + k < (fixedBuffer s.layout.commitment input.commitment).address +
        (fixedBuffer s.layout.commitment input.commitment).length) = true := by
    rw [fixedBuffer_addr, fixedBuffer_len, decide_eq_true_eq]; omega
  rw [hok]

private theorem find_buf_1 (s : Submission) (input : CheckInput)
    (h1 : s.layout.commitment + DIGEST_BYTES ≤ s.layout.indices)
    (k : Nat) (hk : k < 8 * (input.positions.sort (· ≤ ·)).length) :
    (s.inputBuffers .check input).find?
      (fun (x : InputBuffer) => decide (x.address ≤ s.layout.indices + k ∧
        s.layout.indices + k < x.address + x.length)) =
    some (positionsBuffer s.layout.indices input.positions) := by
  simp only [Submission.inputBuffers, List.find?_cons]
  have hn0 : decide ((fixedBuffer s.layout.commitment input.commitment).address ≤ s.layout.indices + k ∧
      s.layout.indices + k < (fixedBuffer s.layout.commitment input.commitment).address +
        (fixedBuffer s.layout.commitment input.commitment).length) = false := by
    rw [fixedBuffer_addr, fixedBuffer_len, decide_eq_false_iff_not]; omega
  have hok : decide ((positionsBuffer s.layout.indices input.positions).address ≤ s.layout.indices + k ∧
      s.layout.indices + k < (positionsBuffer s.layout.indices input.positions).address +
        (positionsBuffer s.layout.indices input.positions).length) = true := by
    have hlen : (input.positions.sort (· ≤ ·)).length = input.positions.card := Finset.length_sort _
    rw [positionsBuffer_addr, positionsBuffer_len, decide_eq_true_eq]; omega
  rw [hn0, hok]

private theorem find_buf_2 (s : Submission) (input : CheckInput)
    (h1 : s.layout.commitment + DIGEST_BYTES ≤ s.layout.indices)
    (h2 : s.layout.indices + LENGTH * 8 ≤ s.layout.values)
    (k : Nat) (hk : k < (LEAF_SIZE / 8) * (input.positions.attach.sort (fun i j => i.val ≤ j.val)).length) :
    (s.inputBuffers .check input).find?
      (fun (x : InputBuffer) => decide (x.address ≤ s.layout.values + k ∧
        s.layout.values + k < x.address + x.length)) =
    some (valuesBuffer s.layout.values input.positions input.values) := by
  have hcard : (input.positions.sort (· ≤ ·)).length ≤ LENGTH := by
    rw [Finset.length_sort]
    have := Finset.card_le_univ input.positions
    simpa [Fintype.card_fin, LENGTH, LOG_LENGTH] using this
  simp only [Submission.inputBuffers, List.find?_cons]
  have hn0 : decide ((fixedBuffer s.layout.commitment input.commitment).address ≤ s.layout.values + k ∧
      s.layout.values + k < (fixedBuffer s.layout.commitment input.commitment).address +
        (fixedBuffer s.layout.commitment input.commitment).length) = false := by
    rw [fixedBuffer_addr, fixedBuffer_len, decide_eq_false_iff_not]; omega
  have hn1 : decide ((positionsBuffer s.layout.indices input.positions).address ≤ s.layout.values + k ∧
      s.layout.values + k < (positionsBuffer s.layout.indices input.positions).address +
        (positionsBuffer s.layout.indices input.positions).length) = false := by
    have hcard' : input.positions.card ≤ LENGTH := by rwa [Finset.length_sort] at hcard
    rw [positionsBuffer_addr, positionsBuffer_len, decide_eq_false_iff_not]; omega
  have hok : decide ((valuesBuffer s.layout.values input.positions input.values).address ≤ s.layout.values + k ∧
      s.layout.values + k < (valuesBuffer s.layout.values input.positions input.values).address +
        (valuesBuffer s.layout.values input.positions input.values).length) = true := by
    have hlen2 : (input.positions.attach.sort (fun i j => i.val ≤ j.val)).length = input.positions.card := by
      rw [Finset.length_sort, Finset.card_attach]
    have hls : LEAF_SIZE / 8 = 256 := by decide
    rw [valuesBuffer_addr, valuesBuffer_len, hls, decide_eq_true_eq]
    rw [hlen2, hls] at hk
    omega
  rw [hn0, hn1, hok]

private theorem find_buf_3 (s : Submission) (input : CheckInput)
    (h1 : s.layout.commitment + DIGEST_BYTES ≤ s.layout.indices)
    (h2 : s.layout.indices + LENGTH * 8 ≤ s.layout.values)
    (h3 : s.layout.values + LENGTH * (LEAF_SIZE / 8) ≤ s.layout.proof)
    (k : Nat) (hk : k < input.proof.length) :
    (s.inputBuffers .check input).find?
      (fun (x : InputBuffer) => decide (x.address ≤ s.layout.proof + k ∧
        s.layout.proof + k < x.address + x.length)) =
    some ⟨s.layout.proof, input.proof.length, fun j => input.proof[j]?.getD 0⟩ := by
  have hcard : input.positions.card ≤ LENGTH := by
    have := Finset.card_le_univ input.positions
    simpa [Fintype.card_fin, LENGTH, LOG_LENGTH] using this
  have hlen1 : (input.positions.sort (· ≤ ·)).length = input.positions.card := Finset.length_sort _
  have hlen2 : (input.positions.attach.sort (fun i j => i.val ≤ j.val)).length = input.positions.card := by
    rw [Finset.length_sort, Finset.card_attach]
  simp only [Submission.inputBuffers, List.find?_cons]
  have hn0 : decide ((fixedBuffer s.layout.commitment input.commitment).address ≤ s.layout.proof + k ∧
      s.layout.proof + k < (fixedBuffer s.layout.commitment input.commitment).address +
        (fixedBuffer s.layout.commitment input.commitment).length) = false := by
    rw [fixedBuffer_addr, fixedBuffer_len, decide_eq_false_iff_not]; omega
  have hn1 : decide ((positionsBuffer s.layout.indices input.positions).address ≤ s.layout.proof + k ∧
      s.layout.proof + k < (positionsBuffer s.layout.indices input.positions).address +
        (positionsBuffer s.layout.indices input.positions).length) = false := by
    rw [positionsBuffer_addr, positionsBuffer_len, decide_eq_false_iff_not]; omega
  have hn2 : decide ((valuesBuffer s.layout.values input.positions input.values).address ≤ s.layout.proof + k ∧
      s.layout.proof + k < (valuesBuffer s.layout.values input.positions input.values).address +
        (valuesBuffer s.layout.values input.positions input.values).length) = false := by
    have hls : LEAF_SIZE / 8 = 256 := by decide
    rw [valuesBuffer_addr, valuesBuffer_len, hls, decide_eq_false_iff_not]
    rw [hls] at h3
    omega
  have hok : decide (s.layout.proof ≤ s.layout.proof + k ∧ s.layout.proof + k < s.layout.proof + input.proof.length) = true := by
    simp only [decide_eq_true_eq]; omega
  rw [hn0, hn1, hn2, hok]

/-! ### Exact initial buffer reads specialized to `Artifact.submission` -/

theorem init_root_eq (input : CheckInput) :
    readBuf32 (Artifact.submission.initialState .check input) ROOT_B = input.commitment := by
  have hbyte : ∀ k < 32,
      (Artifact.submission.initialState .check input).getByte (BitVec.ofNat 64 (ROOT_B + k)) =
        input.commitment.extractLsb' (8 * k) 8 := fun k hk => by
    have hf := find_buf_0 Artifact.submission input
      (by change ROOT_B + DIGEST_BYTES ≤ IND_B; unfold ROOT_B IND_B DIGEST_BYTES; omega)
      (by change IND_B + LENGTH * 8 ≤ VAL_B; unfold IND_B VAL_B LENGTH LOG_LENGTH; omega)
      (by change VAL_B + LENGTH * (LEAF_SIZE / 8) ≤ PRF_B; unfold VAL_B PRF_B LENGTH LOG_LENGTH LEAF_SIZE; omega)
      k (by unfold DIGEST_BYTES; omega)
    have hgb := initialState_getByte_eq Artifact.submission input (ROOT_B + k)
      (by unfold ROOT_B; omega) _ hf
    rw [hgb]
    change (fixedBuffer ROOT_B input.commitment).byteAt (ROOT_B + k - ROOT_B) = _
    dsimp only [fixedBuffer]
    rw [Nat.add_sub_cancel_left]
  unfold readBuf32 readBuffer
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  have hb' : b < 8 * 32 := by omega
  rw [BitVec.getLsbD_ofNat]
  simp only [hb', decide_true, Bool.true_and]
  rw [getLsbD_byte_sum _ b hb', hbyte (b / 8) (by omega), BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']
  simp only [show b % 8 < 8 by omega, decide_true, Bool.true_and, show 8 * (b / 8) + b % 8 = b by omega]
  rfl

theorem init_proof_bytes (input : CheckInput) (hpl_le : input.proof.length ≤ PROOF_CAP)
    (k : Nat) (hk : k < input.proof.length) :
    (Artifact.submission.initialState .check input).getByte (BitVec.ofNat 64 (PRF_B + k)) =
      input.proof.getD k 0 := by
  have hf := find_buf_3 Artifact.submission input
    (by change ROOT_B + DIGEST_BYTES ≤ IND_B; unfold ROOT_B IND_B DIGEST_BYTES; omega)
    (by change IND_B + LENGTH * 8 ≤ VAL_B; unfold IND_B VAL_B LENGTH LOG_LENGTH; omega)
    (by change VAL_B + LENGTH * (LEAF_SIZE / 8) ≤ PRF_B; unfold VAL_B PRF_B LENGTH LOG_LENGTH LEAF_SIZE; omega)
    k hk
  have hgb := initialState_getByte_eq Artifact.submission input (PRF_B + k)
    (by unfold PRF_B PROOF_CAP at *; omega) _ hf
  rw [hgb]
  change input.proof[PRF_B + k - PRF_B]?.getD 0 = input.proof.getD k 0
  rw [Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD]

theorem init_positions_mem (input : CheckInput) (j : Nat) (hj : j < input.positions.card) :
    let ordered := input.positions.sort (· ≤ ·)
    (Artifact.submission.initialState .check input).getMem (BitVec.ofNat 64 (IND_B + 8 * j)) =
      BitVec.ofNat 64 ((ordered.getD j ⟨0, by unfold LENGTH LOG_LENGTH; omega⟩).val) := by
  intro ordered
  have hcard : input.positions.card ≤ LENGTH := by
    have := Finset.card_le_univ input.positions
    simpa [Fintype.card_fin, LENGTH, LOG_LENGTH] using this
  have hlen : ordered.length = input.positions.card := Finset.length_sort _
  let z : Index := ⟨0, by unfold LENGTH LOG_LENGTH; omega⟩
  have hbyte : ∀ k < 8,
      (Artifact.submission.initialState .check input).getByte (BitVec.ofNat 64 (IND_B + 8 * j + k)) =
        BitVec.ofNat 8 ((ordered.getD j z).val / 2 ^ (8 * k)) := fun k hk => by
    have hf := find_buf_1 Artifact.submission input
      (by change ROOT_B + DIGEST_BYTES ≤ IND_B; unfold ROOT_B IND_B DIGEST_BYTES; omega)
      (8 * j + k) (by change 8 * j + k < 8 * ordered.length; omega)
    have hgb := initialState_getByte_eq Artifact.submission input (IND_B + (8 * j + k))
      (by unfold IND_B LENGTH LOG_LENGTH at *; omega) _ hf
    have hidx_eq : IND_B + 8 * j + k = IND_B + (8 * j + k) := by omega
    rw [hidx_eq, hgb]
    change (positionsBuffer IND_B input.positions).byteAt (IND_B + (8 * j + k) - IND_B) = _
    dsimp only [positionsBuffer]
    rw [Nat.add_sub_cancel_left,
      show (8 * j + k) / 8 = j by omega, show (8 * j + k) % 8 = k by omega]
    have hget : ordered[j]? = some (ordered.getD j z) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < ordered.length)]
    rw [show input.positions.sort (· ≤ ·) = ordered from rfl, hget]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  have hget : ((Artifact.submission.initialState .check input).getMem (BitVec.ofNat 64 (IND_B + 8 * j))).getLsbD b =
      ((Artifact.submission.initialState .check input).getByte (BitVec.ofNat 64 (IND_B + 8 * j + b / 8))).getLsbD (b % 8) := by
    unfold MachineState.getByte
    have hal : alignToDword (BitVec.ofNat 64 (IND_B + 8 * j + b / 8)) = BitVec.ofNat 64 (IND_B + 8 * j) := by
      apply BitVec.eq_of_toNat_eq
      rw [CheckHard.alignToDword_ofNat_lt (IND_B + 8 * j + b / 8) (by unfold IND_B LENGTH LOG_LENGTH at *; omega),
          BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold IND_B LENGTH LOG_LENGTH at *; omega : IND_B + 8 * j + b / 8 - (IND_B + 8 * j + b / 8) % 8 < 2 ^ 64),
          Nat.mod_eq_of_lt (by unfold IND_B LENGTH LOG_LENGTH at *; omega : IND_B + 8 * j < 2 ^ 64)]
      unfold IND_B; omega
    have hsh : (BitVec.ofNat 64 (IND_B + 8 * j + b / 8) &&& (7 : BitVec 64)).toNat * 8 = 8 * (b / 8) := by
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold IND_B LENGTH LOG_LENGTH at *; omega)]
      have h7 : (7 : BitVec 64).toNat = 7 := rfl
      rw [h7, Nat.and_two_pow_sub_one_eq_mod _ 3]; unfold IND_B; omega
    rw [hal]
    change ((Artifact.submission.initialState .check input).getMem (BitVec.ofNat 64 (IND_B + 8 * j))).getLsbD b =
      (BitVec.setWidth 8 ((Artifact.submission.initialState .check input).getMem (BitVec.ofNat 64 (IND_B + 8 * j)) >>>
        ((BitVec.ofNat 64 (IND_B + 8 * j + b / 8) &&& (7 : BitVec 64)).toNat * 8))).getLsbD (b % 8)
    rw [hsh, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
    simp only [show b % 8 < 8 by omega, decide_true, Bool.true_and, show 8 * (b / 8) + b % 8 = b by omega]
  rw [hget, hbyte (b / 8) (by omega), BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
  simp only [show b % 8 < 8 by omega, hb, decide_true, Bool.true_and]
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      Nat.div_div_eq_div_mul, ← Nat.pow_add, show 8 * (b / 8) + b % 8 = b by omega]

theorem init_values_read (input : CheckInput) (j : Nat) (hj : j < input.positions.card) :
    let attached := input.positions.attach.sort (fun i₁ i₂ => i₁.val ≤ i₂.val)
    CheckRec.readEntry (Artifact.submission.initialState .check input) (VAL_B + 256 * j) =
      match attached[j]? with | some i => input.values i | none => 0 := by
  intro attached
  have hcard : input.positions.card ≤ LENGTH := by
    have := Finset.card_le_univ input.positions
    simpa [Fintype.card_fin, LENGTH, LOG_LENGTH] using this
  have hlen : attached.length = input.positions.card := by
    rw [Finset.length_sort, Finset.card_attach]
  have hls : LEAF_SIZE / 8 = 256 := by decide
  have hbyte : ∀ k < 256,
      (Artifact.submission.initialState .check input).getByte (BitVec.ofNat 64 (VAL_B + 256 * j + k)) =
        (match attached[j]? with | some i => input.values i | none => 0).extractLsb' (8 * k) 8 := fun k hk => by
    have hf := find_buf_2 Artifact.submission input
      (by change ROOT_B + DIGEST_BYTES ≤ IND_B; unfold ROOT_B IND_B DIGEST_BYTES; omega)
      (by change IND_B + LENGTH * 8 ≤ VAL_B; unfold IND_B VAL_B LENGTH LOG_LENGTH; omega)
      (256 * j + k) (by
        rw [hls]
        change 256 * j + k < 256 * attached.length
        omega)
    have hgb := initialState_getByte_eq Artifact.submission input (VAL_B + (256 * j + k))
      (by unfold VAL_B LENGTH LOG_LENGTH at *; omega) _ hf
    have hidx_eq : VAL_B + 256 * j + k = VAL_B + (256 * j + k) := by omega
    rw [hidx_eq, hgb]
    change (valuesBuffer VAL_B input.positions input.values).byteAt (VAL_B + (256 * j + k) - VAL_B) = _
    dsimp only [valuesBuffer]
    rw [hls, Nat.add_sub_cancel_left,
      show (256 * j + k) / 256 = j by omega, show (256 * j + k) % 256 = k by omega]
    cases attached[j]? with
    | none =>
      apply BitVec.eq_of_getLsbD_eq; intro t ht
      simp [ht]
    | some i => rfl
  unfold CheckRec.readEntry readBuffer
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  have hb' : b < 8 * 256 := by omega
  rw [BitVec.getLsbD_ofNat]
  simp only [hb', decide_true, Bool.true_and]
  rw [getLsbD_byte_sum _ b hb', hbyte (b / 8) (by omega), BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']
  simp only [show b % 8 < 8 by omega, decide_true, Bool.true_and, show 8 * (b / 8) + b % 8 = b by omega]
  rfl

end CommitGolfCandidate.W64C7.CheckInitBufs
