import CommitGolfCandidate.W64C7CheckHonest
import CommitGolfCandidate.W64C7HonestUnpackStream
import CommitGolfCandidate.W64C7HonestFrontier

/-! Honest cap decoding and exact frontier execution, starting at instruction 1828. -/
namespace CommitGolfCandidate.W64C7.HonestCap
open CommitGolfCandidate.W64C7.CheckMain
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec GradedParent
open TwoPermutationPrototype.Grouped (wordPC)
open GradedTwoPermutation.Sampling GradedTwoPermutation.RV64
open CommitGolfCandidate.W64C7.Format CommitGolfCandidate.W64C7.FormatReal
open CommitGolfCandidate.W64C7.CheckCode CommitGolfCandidate.W64C7.CheckBits
open CommitGolfCandidate.W64C7.CheckHard CommitGolfCandidate.W64C7.CheckRec
open CommitGolfCandidate.W64C7.CheckCompose CommitGolfCandidate.W64C7.CheckRecord
open CommitGolfCandidate.W64C7.CheckLoop CommitGolfCandidate.W64C7.CheckLoop2
open CommitGolfCandidate.W64C7.CheckLoop3 CommitGolfCandidate.W64C7.CheckTop
open CommitGolfCandidate.W64C7.CheckContractsProof CommitGolfCandidate.W64C7.CheckInitBufs
open GradedParent.C2.T (swapW23)

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
attribute [local irreducible] execute readBuffer ArtifactEncoding.decode
  Artifact.commitCode Artifact.openingCode Artifact.checkCode
  Artifact.commitData Artifact.openingData Artifact.checkData
  Artifact.submission

theorem capD8_bound (oracle : Oracle) (base : Nat → BitVec 256)
    (ordered : List Index) (n : Nat) (hn : n ∈ capD8Nodes ordered) :
    (c7HeapFrom oracle.compression base n).toNat < 2 ^ 229 := by
  obtain ⟨i, hi, heq⟩ := List.mem_map.mp (List.mem_filter.mp hn).1
  have hlo : 2 ^ 8 ≤ n := by omega
  have hhi : n < 512 := by have := List.mem_range.mp hi; omega
  have hlog : Nat.log2 n = 8 := by
    rw [Nat.log2_eq_iff (by omega)]; exact ⟨by omega, by omega⟩
  have hhard (h : C2.T.H) (v : BitVec 256) (hz : h.val = 0) :
      (C2.T.Rows.hardStore h v).toNat < 2 ^ 229 := by
    change (swapW23 (C2.T.Rows.hardStore h v)).toNat < 2 ^ 229
    rw [C2.T.Rows.hardStore_swap_toNat, C2.T.low, show C2.T.b h = 229 by simp [C2.T.b, hz]]
    exact Nat.mod_lt _ (by positivity)
  rw [c7HeapFrom, dite_eq_right (by omega), dite_eq_left hlo]
  dsimp only
  apply hhard
  simp [hlog]

theorem capHi_bound (oracle : Oracle) (base : Nat → BitVec 256)
    (ordered : List Index) (n : Nat) (hn : n ∈ capHiNodes ordered) :
    (c7HeapFrom oracle.compression base n).toNat < 2 ^ 238 := by
  obtain ⟨i, hi, heq⟩ := List.mem_map.mp (List.mem_filter.mp hn).1
  have hlo : 1 ≤ n := by omega
  have hhi : n < 256 := by have := List.mem_range.mp hi; omega
  rw [HonestFrontier.c7HeapFrom_parent oracle base n hlo hhi]
  unfold C2.T.Rows.narrowStore swapW23
  rw [BitVec.toNat_append, show (0 : BitVec 18).toNat = 0 from rfl, Nat.zero_shiftLeft, Nat.zero_or]
  exact BitVec.isLt _

theorem check_from_1828_accept (oracle : Oracle) (base : Nat → BitVec 256)
    (input : CheckInput) (t1 : MachineState) (f_rem : Nat)
    (hcnt_le : input.positions.card ≤ LENGTH)
    (hpl_le : input.proof.length ≤ PROOF_CAP)
    (hge : 488 * input.positions.card ≤ input.proof.length)
    (hpos : 1 ≤ input.positions.card)
    (hf_ge : 158134 + 15354 + 255 ≤ f_rem)
    (hbits : 334 * input.positions.card ≤ 8 * (input.proof.length - 488 * input.positions.card))
    (ht1_pc : t1.pc = wordPC 1828)
    (ht1_x1 : t1.getReg .x1 = 0)
    (ht1_x9 : t1.getReg .x9 = BitVec.ofNat 64 ROOT_B)
    (ht1_x15 : t1.getReg .x15 = BitVec.ofNat 64 PRF_B)
    (ht1_x17 : t1.getReg .x17 = BitVec.ofNat 64 input.proof.length)
    (ht1_x25 : t1.getReg .x25 = BitVec.ofNat 64 NODE_BUF)
    (ht1_x26 : t1.getReg .x26 = BitVec.ofNat 64 MARK_BUF)
    (ht1_x27 : t1.getReg .x27 = BitVec.ofNat 64 256)
    (ht1_root : readBuf32 t1 ROOT_B = input.commitment)
    (ht1_sb8 : t1.getMem (BitVec.ofNat 64 (STATE_BUF + 8)) = BitVec.ofNat 64 (PRF_B + 488 * input.positions.card))
    (ht1_sb16 : t1.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = BitVec.ofNat 64 (334 * input.positions.card))
    (ht1_bytes : ∀ k < (input.proof.drop (488 * input.positions.card)).length,
      t1.getByte (BitVec.ofNat 64 (PRF_B + 488 * input.positions.card + k)) =
        (input.proof.drop (488 * input.positions.card)).getD k 0)
    (hmarks_d8 : ∀ g, 256 ≤ g → g < 512 →
      t1.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) = if markOf (input.positions.sort (· ≤ ·)) g then 1 else 0)
    (hcan_t1 : ∀ n, 1 ≤ n → n < 512 → (swapW23 (readBuf32 t1 (NODE_BUF + 32 * n))).extractLsb' 240 16 = 0)
    (hstream : input.proof.drop (488 * input.positions.card) =
      packBitsLE (c7StreamBits (c7HeapFrom oracle.compression base) (input.positions.sort (· ≤ ·))))
    (hroot : input.commitment = c7HeapFrom oracle.compression base 1)
    (hd8 : ∀ n, 256 ≤ n → n < 512 → markOf (input.positions.sort (· ≤ ·)) n = true →
      readBuf32 t1 (NODE_BUF + 32 * n) = c7HeapFrom oracle.compression base n) :
    ∃ (ex : Execution) (rows : List PublicRow),
      checkEvaluation oracle (recordRows (execute cimg f_rem t1 false)) =
        ((ex, rows), ex.oracleCalls) ∧
      ex.exit = .success ∧ ex.oracleCalls ≤ 8 * input.positions.card := by
  let heap := c7HeapFrom oracle.compression base
  let ordered := input.positions.sort (· ≤ ·)
  let count := input.positions.card
  let proofLen := input.proof.length
  let streamBase := PRF_B + 488 * count
  let streamBytes := input.proof.drop (488 * count)
  have hord_len : ordered.length = count := Finset.length_sort _
  have hsb_len : streamBytes.length = proofLen - 488 * count := List.length_drop
  have hstream_end : PRF_B + proofLen = streamBase + streamBytes.length := by omega
  have hend_fit : PRF_B + proofLen + 8 ≤ MEM_CAP := by
    unfold PRF_B PROOF_CAP MEM_CAP at *; omega
  let f3 := f_rem - 158134
  have hcap_f : f_rem = 158134 + f3 := by dsimp only [f3]; omega
  have hcap := CheckCap.unpack_cap_run t1 ordered streamBase (334 * count) PRF_B proofLen 0 streamBytes f3
    ht1_pc ht1_x1 ht1_x15 ht1_x17 ht1_x25 ht1_x26 ht1_sb8 ht1_sb16 hmarks_d8 hstream_end ht1_bytes
    (by dsimp only [streamBase]; unfold PRF_B STATE_BUF; omega) hend_fit (by omega)
  have heq : streamBytes = packBitsLE (c7StreamBits heap ordered) := hstream
  have hok :
      (334 * count + 229 * (capD8Nodes ordered).length + 238 * (capHiNodes ordered).length ≤ 8 * streamBytes.length ∧
       streamBase + (334 * count + 229 * (capD8Nodes ordered).length + 238 * (capHiNodes ordered).length + 7) / 8 = PRF_B + proofLen ∧
       ((334 * count + 229 * (capD8Nodes ordered).length + 238 * (capHiNodes ordered).length) % 8 ≠ 0 →
         (t1.getByte (BitVec.ofNat 64 (streamBase + (334 * count + 229 * (capD8Nodes ordered).length + 238 * (capHiNodes ordered).length) / 8))).toNat >>>
           ((334 * count + 229 * (capD8Nodes ordered).length + 238 * (capHiNodes ordered).length) % 8) = 0)) := by
    have hcond := CheckHonest.c7_stream_ok_cond heap ordered streamBase proofLen
      (by rw [← heq]; exact hstream_end)
    let total := 334 * count + 229 * (capD8Nodes ordered).length + 238 * (capHiNodes ordered).length
    change total ≤ 8 * streamBytes.length ∧ streamBase + (total + 7) / 8 = PRF_B + proofLen ∧
      (total % 8 ≠ 0 → (t1.getByte (BitVec.ofNat 64 (streamBase + total / 8))).toNat >>> (total % 8) = 0)
    dsimp only at hcond
    rw [← heq, hord_len] at hcond
    obtain ⟨hfit, hlen, hpad⟩ := hcond
    refine ⟨hfit, hlen, ?_⟩
    intro hne
    have hidx : total / 8 < streamBytes.length := by dsimp only [total] at *; omega
    change (t1.getByte (BitVec.ofNat 64 (PRF_B + 488 * input.positions.card + total / 8))).toNat >>> (total % 8) = 0
    rw [ht1_bytes (total / 8) hidx]
    exact hpad hne
  obtain ⟨t2, cy2, hcy2, ht2_pc, ht2_x1, ht2_x5, ht2_x11, ht2_x13, ht2_x21, ht2_x22, ht2_x25, ht2_x26,
          ht2_marks, ht2_d8, ht2_hi, ht2_gkeep, ht2_keep_other, ht2_root, ht2_reg, ht2_exec⟩ := hcap.2 hok
  have ht2_x9 : t2.getReg .x9 = BitVec.ofNat 64 ROOT_B :=
    (ht2_reg .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans ht1_x9
  have ht2_x27 : t2.getReg .x27 = BitVec.ofNat 64 256 :=
    (ht2_reg .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans ht1_x27
  have hcan_nodes : ∀ n, 1 ≤ n → n < 512 → (swapW23 (readBuf32 t2 (NODE_BUF + 32 * n))).extractLsb' 240 16 = 0 := by
    intro n hn1 hn2
    by_cases hd : n ∈ capD8Nodes ordered
    · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hd
      have heq := ht2_d8 idx hidx
      rw [List.getD_eq_getElem _ _ hidx, hget] at heq
      change (swapW23 (readBuf32 t2 (CheckCap.NODE_BUF + 32 * n))).extractLsb' 240 16 = 0
      rw [heq]
      apply hi16_zero_of_lt_240
      exact lt_of_lt_of_le (CheckMain.natOfBits_lt _)
        (Nat.pow_le_pow_right (by decide) (le_trans (by unfold CheckCap.capNodeBits; exact List.length_take_le _ _) (by decide)))
    · by_cases hh : n ∈ capHiNodes ordered
      · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hh
        have heq := ht2_hi idx hidx
        rw [List.getD_eq_getElem _ _ hidx, hget] at heq
        change (swapW23 (readBuf32 t2 (CheckCap.NODE_BUF + 32 * n))).extractLsb' 240 16 = 0
        rw [heq]
        apply hi16_zero_of_lt_240
        exact lt_of_lt_of_le (CheckMain.natOfBits_lt _)
          (Nat.pow_le_pow_right (by decide) (le_trans (by unfold CheckCap.capNodeBits; exact List.length_take_le _ _) (by decide)))
      · change (swapW23 (readBuf32 t2 (CheckCap.NODE_BUF + 32 * n))).extractLsb' 240 16 = 0
        rw [ht2_keep_other n hn1 hn2 hd hh]
        exact hcan_t1 n hn1 hn2
  have hcapD8 : ∀ n ∈ capD8Nodes ordered, readBuf32 t2 (CheckCap.NODE_BUF + 32 * n) = heap n := by
    intro n hn
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hn
    have hslice := HonestUnpack.capD8_slice heap ordered idx hidx (by
      rw [List.getD_eq_getElem _ _ hidx, hget]
      exact capD8_bound oracle base ordered n hn)
    have hread := ht2_d8 idx hidx
    rw [List.getD_eq_getElem _ _ hidx, hget, heq] at hread
    rw [List.getD_eq_getElem _ _ hidx, hget, hord_len] at hslice
    exact hread.trans hslice
  have hcapHi : ∀ n ∈ capHiNodes ordered, readBuf32 t2 (CheckCap.NODE_BUF + 32 * n) = heap n := by
    intro n hn
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hn
    have hslice := HonestUnpack.capHi_slice heap ordered idx hidx (by
      rw [List.getD_eq_getElem _ _ hidx, hget]
      exact capHi_bound oracle base ordered n hn)
    have hread := ht2_hi idx hidx
    rw [List.getD_eq_getElem _ _ hidx, hget, heq] at hread
    rw [List.getD_eq_getElem _ _ hidx, hget, hord_len] at hslice
    exact hread.trans hslice
  have hm1 : markOf ordered 1 = true := Check.markOf_root_true (by
    intro ho; rw [ho, List.length_nil] at hord_len; omega)
  have hroot2 : readBuf32 t2 ROOT_B = heap 1 := by
    rw [ht2_root ROOT_B (by decide) (by decide), ht1_root, hroot]
  obtain ⟨rows, cyc, _, hm255, hm8K, hcyc, heval⟩ :=
    HonestFrontier.frontier_walk_accept_all oracle ordered heap t2 ROOT_B
      ht2_pc ht2_x5 ht2_x9 ht2_x11 (ht2_x21.trans ht2_x22.symm) ht2_x25 ht2_x26 ht2_x27
      (by unfold ROOT_B; omega) (by unfold ROOT_B MEM_CAP; omega)
      (Or.inr (by unfold ROOT_B CheckCap.NODE_BUF; omega))
      ht2_marks hcan_nodes hm1 hroot2
      (fun n hn1 hn2 hm => (ht2_gkeep n hn1 hn2 hm).trans (hd8 n hn1 hn2 hm))
      hcapD8 hcapHi (HonestFrontier.c7HeapFrom_parent oracle base)
  let m := CheckFrontier.countMarkedInternal ordered 1
  let spare := f3 + (158134 - cy2) - (cyc + m)
  have hfw_eq : f3 + (158134 - cy2) = cyc + m + spare := by
    dsimp only [spare, f3, m]; omega
  obtain ⟨ex, hrun, _, hoc, hsuccess⟩ := heval spare
  refine ⟨ex.charge cy2 0, rows, ?_, hsuccess, ?_⟩
  · rw [hcap_f, eval_charge_exec_lift oracle t1 t2 _ cy2 _ ht2_exec, hfw_eq, hrun]
    simp only [Execution.charge, hoc, Nat.zero_add]
  · simp only [Execution.charge, hoc, Nat.zero_add]
    rw [hord_len] at hm8K
    exact hm8K

end CommitGolfCandidate.W64C7.HonestCap
