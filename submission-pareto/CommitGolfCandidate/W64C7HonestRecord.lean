import CommitGolfCandidate.W64C7HonestRecordClimb
import CommitGolfCandidate.W64C7HonestRecordQuartet
import CommitGolfCandidate.W64C7HonestSpec

/-! An honestly decoded record computes exactly the depth-eight tree node. -/
namespace CommitGolfCandidate.W64C7.HonestRecord
open CommitGolfCandidate.W64C7.Honest (tree leaves)
open CommitGolfCandidate.W64C7.CheckRecord
open TwoPermutationPrototype.Sampling.Quartet (leafAt quartetPayload)
open TwoPermutationPrototype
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
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
attribute [local irreducible] execute readBuffer
theorem quartet_eq_of_slots (x y : BitVec 1024)
    (slots : ∀ k < 4, x.extractLsb' (256*k) 256 = y.extractLsb' (256*k) 256) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  have slot := congrArg (fun z : BitVec 256 => z.getLsbD (i % 256)) (slots (i/256) (by omega))
  simp only [BitVec.getLsbD_extractLsb', show i % 256 < 256 by omega, decide_true, Bool.true_and] at slot
  rwa [show 256*(i/256) + i % 256 = i by omega] at slot

theorem quartet_payload_slot (leaves : TwoPermutationPrototype.Sampling.DigestTape) (g k : Nat) (small : k < 4) :
    (quartetPayload leaves g).extractLsb' (256*k) 256 = leafAt leaves (4*g+k) := by
  unfold quartetPayload
  interval_cases k
  · change ((leafAt leaves (4*g+3) ++ leafAt leaves (4*g+2) ++ leafAt leaves (4*g+1)) ++ leafAt leaves (4*g)).extractLsb' 0 256 = _
    rw [BitVec.extractLsb'_append_eq_right]; rfl
  · change ((leafAt leaves (4*g+3) ++ leafAt leaves (4*g+2) ++ leafAt leaves (4*g+1)) ++ leafAt leaves (4*g)).extractLsb' 256 256 = _
    rw [BitVec.extractLsb'_append_eq_of_le (by decide : 256 ≤ 256), Nat.sub_self,
      BitVec.extractLsb'_append_eq_right]
  · change ((leafAt leaves (4*g+3) ++ leafAt leaves (4*g+2) ++ leafAt leaves (4*g+1)) ++ leafAt leaves (4*g)).extractLsb' 512 256 = _
    rw [BitVec.extractLsb'_append_eq_of_le (by decide : 256 ≤ 512), show 512-256 = 256 by decide,
      BitVec.extractLsb'_append_eq_of_le (by decide : 256 ≤ 256), Nat.sub_self,
      BitVec.extractLsb'_append_eq_right]
  · change ((leafAt leaves (4*g+3) ++ leafAt leaves (4*g+2) ++ leafAt leaves (4*g+1)) ++ leafAt leaves (4*g)).extractLsb' 768 256 = _
    rw [BitVec.extractLsb'_append_eq_of_le (by decide : 256 ≤ 768), show 768-256 = 512 by decide,
      BitVec.extractLsb'_append_eq_of_le (by decide : 256 ≤ 512), show 512-256 = 256 by decide,
      BitVec.extractLsb'_append_eq_left]

theorem honest_quartet (leaves : TwoPermutationPrototype.Sampling.DigestTape) (i : Nat) (x : BitVec 1024)
    (leaf : x.extractLsb' (256*(i % 4)) 256 = leafAt leaves i)
    (siblings : ∀ j, 1 ≤ j → j ≤ 3 → x.extractLsb' (256*((i % 4) ^^^ j)) 256 = leafAt leaves (4 * (i / 4) + (i % 4 ^^^ j))) :
    x = quartetPayload leaves (i/4) := by
  apply quartet_eq_of_slots
  intro k small
  rw [quartet_payload_slot leaves (i/4) k small]
  have hr : i % 4 < 4 := Nat.mod_lt _ (by decide)
  by_cases same : k = i % 4
  · subst same
    rw [leaf, show 4*(i/4) + i % 4 = i by omega]
  · let j := i % 4 ^^^ k
    have back : i % 4 ^^^ j = k := by
      have cancel : ∀ r < 4, ∀ k < 4, r ^^^ (r ^^^ k) = k := by decide
      exact cancel _ hr _ small
    have jRange : 1 ≤ j ∧ j ≤ 3 := by
      have range : ∀ r < 4, ∀ k < 4, k ≠ r → 1 ≤ r ^^^ k ∧ r ^^^ k ≤ 3 := by decide
      exact range _ hr _ small same
    have sib := siblings j jRange.1 jRange.2
    rw [back] at sib
    exact sib

private theorem readBuffer_eq_of_mem_eq {d s : MachineState} (h : d.mem = s.mem) (a n : Nat) :
    readBuffer d a n = readBuffer s a n := by
  unfold readBuffer
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hb : d.getByte (BitVec.ofNat 64 (a + j)) = s.getByte (BitVec.ofNat 64 (a + j)) := by
    simp only [MachineState.getByte, MachineState.getMem, h]
  rw [hb]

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


theorem leaf_to_group_run : Honest.RecordLaw := by
  intro oracle m salts s posPtr idx pos fuel hidx hpc hx3 hx4 hx5 hx8 hx19 hx20 hx21 hx23 hx24 hx26
    hpos_mem hpos_al hpos_fit hval hqzero contents
  intro nonce r1 r2 qNode
  have hpos_lt : pos.val < 2 ^ 24 := by
    have := pos.isLt; unfold LENGTH LOG_LENGTH at this; exact this
  -- Chain `leaf_both_run` directly into `quartet_run_value` -> `level_setup_run` -> `climb_loop_value 14`
  -- First pick `t1` using the exact remaining bound; `st2`, `st4` depend only on `t1, t2, t3`.
  obtain ⟨t1, st1, cy1, ht1_pc, ht1_6, ht1_11, ht1_13, ht1_21, ht1_out, hst1, hcy1, ht1_k, ht1_m, h1exec⟩ :=
    leaf_both_run oracle s posPtr idx pos (m pos) 0 hidx hpc hx3 hx4 hx5 hx8 hx19 hx21 hx23 hx26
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
  obtain ⟨t2, qPayload, qReply, st2, cy2, ht2_pc, ht2_6, ht2_21, hqpay, hreply, hslots, ht2_out, hq0_2,
          hst2, hcy2, ht2_k, ht2_m, ht2_exec⟩ :=
    HonestSteps.quartet_run_value oracle t1 pos (CheckRecord.outputDigest r2.2) ht1_pc ht1_x5 ht1_6 ht1_11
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
  have hrecord : ∀ a, REC_BUF ≤ a → a + 32 ≤ REC_BUF + 560 → readBuf32 t1 a = readBuf32 s a := by
    intro a ha hb
    apply CheckHard.readBuffer_congr
    intro j hj
    apply ht1_m
    · unfold REC_BUF at hb; omega
    · right; unfold SCRATCH_A; unfold REC_BUF at ha; omega
    · right; unfold OUT_BUF; unfold REC_BUF at ha; omega
    · left; unfold VALUES_BASE; unfold REC_BUF at hb; omega
  have hpayload : qPayload = quartetPayload (leaves oracle m salts) (pos.val / 4) := by
    apply honest_quartet
    · rw [hqpay]
      have hn : nonce = Sampling.saltWords (salts pos) := by
        unfold nonce readNonce2
        rw [contents.nonce]
        rfl
      rw [leafAt, dite_eq_left pos.isLt]
      dsimp only [r2]
      rw [hn]
      rfl
    · intro k h1 h3
      rw [hslots k h1 h3, HonestSteps.REC_BUF, hrecord _ (by omega) (by omega)]
      exact contents.quart _ h1 h3
  have hv : readBuf32 t3 OUT_BUF = tree oracle m salts qNode := by
    rw [ht3_out, hreply, hpayload, tree, Format.c7HeapFrom, dite_eq_left (by
      unfold qNode QUART_BASE; omega)]
    exact (QuartetCommit.physical_heap_leaf_flip oracle m salts (pos.val / 4) (by omega)).symm
  have hsib : ∀ i, 1 ≤ i → i ≤ 14 → readBuf32 t3 (REC_BUF + 112 + 32 * (14 - i)) =
      tree oracle m salts (address pos i ^^^ 1) := by
    intro i hi hi'
    rw [address_sibling pos i hi', ← contents.sib (14 - i) (by omega)]
    refine Eq.trans ?_ (hrecord (REC_BUF + 112 + 32 * (14 - i)) (by omega) (by omega))
    apply CheckHard.readBuffer_congr
    intro j hj
    have h3 : ∀ x, t3.getByte x = t2.getByte x := by
      intro x; simp only [MachineState.getByte, MachineState.getMem, ht3_m]
    rw [h3]
    exact ht2_m _ (by unfold REC_BUF; omega) (Or.inr (by unfold REC_BUF QUART_BUF; omega))
  obtain ⟨t4, rows_c, st4, cy4, ht4_pc, ht4_6, _, ht4_path, ht4_can, ht4_val, hst4, hcy4, ht4_k, ht4_m, ht4_exec⟩ :=
    climb_loop_value oracle m salts pos 14 t3 qNode (by decide) (by decide)
      (fun h => False.elim (by omega)) (fun h => False.elim (by omega))
      ht3_pc ht3_x5 ht3_x6 ht3_11 ht3_13 ht3_x21 ht3_x23 ht3_x24 ht3_29 hqnode_lt (by simp [qNode, address, QUART_BASE]) hv hsib
  have ht4_q0 : ∀ j < 72, t4.getByte (BitVec.ofNat 64 (QUART_BUF + j)) = 0 := fun j hj => by
    have h1 := ht4_m (QUART_BUF + j) (by unfold QUART_BUF; omega) (Or.inr (by unfold QUART_BUF PAIR_BUF; omega))
    have h2 : t3.getByte (BitVec.ofNat 64 (QUART_BUF + j)) = t2.getByte (BitVec.ofNat 64 (QUART_BUF + j)) := by
      simp only [MachineState.getByte, MachineState.getMem, ht3_m]
    exact h1.trans (h2.trans (hq0_2 j hj))
  refine ⟨t4, qPayload, qReply, rows_c, st1 + st2 + 3 + st4, cy1 + cy2 + 3 + cy4,
    ht4_pc, ?_, hqpay, ?_, ht4_can, ?_, ht4_q0, by omega, by omega, ?_, ?_, ?_⟩
  · rw [ht4_6, quartet_div_pow14 pos]
  · simpa only [Nat.sub_self, ht3_out] using ht4_path
  · rw [ht4_val]
    exact congrArg (tree oracle m salts) (quartet_div_pow14 pos)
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
    have hqe : HonestSteps.quartetEncode qPayload = quartetEncode qPayload := rfl
    rw [hqe]
    refine Prod.ext (Prod.ext ?_ rfl) (by omega)
    simp only [Execution.mk.injEq, true_and]; omega


end CommitGolfCandidate.W64C7.HonestRecord
