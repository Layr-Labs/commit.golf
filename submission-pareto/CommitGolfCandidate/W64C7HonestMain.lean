import CommitGolfCandidate.W64C7HonestLoopSpec
import CommitGolfCandidate.W64C7HonestCap

/-! Honest execution from the physical input through the fixed record loop and cap. -/
namespace CommitGolfCandidate.W64C7.Honest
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
set_option maxHeartbeats 500000
section
attribute [local irreducible] execute readBuffer ArtifactEncoding.decode
  Artifact.commitCode Artifact.openingCode Artifact.checkCode
  Artifact.commitData Artifact.openingData Artifact.checkData
  Artifact.submission

private theorem readBuffer_eq_of_bytes_eq {s t : MachineState} {base len : Nat}
    (h : ∀ b, base ≤ b → b < base + len → t.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b)) :
    readBuffer t base len = readBuffer s base len := by
  unfold readBuffer
  congr 1; apply Finset.sum_congr rfl; intro j hj
  have hj_lt : j < len := Finset.mem_range.mp hj
  rw [h (base + j) (Nat.le_add_right _ _) (by omega)]

private theorem readEntry_eq_of_bytes_eq {s t : MachineState} {base : Nat}
    (h : ∀ b, base ≤ b → b < base + 256 → t.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b)) :
    CheckRec.readEntry t base = CheckRec.readEntry s base := by
  unfold CheckRec.readEntry
  exact readBuffer_eq_of_bytes_eq h

private theorem readBuf32_eq_of_bytes_eq {s t : MachineState} {base : Nat}
    (h : ∀ b, base ≤ b → b < base + 32 → t.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b)) :
    readBuf32 t base = readBuf32 s base := by
  unfold readBuf32
  exact readBuffer_eq_of_bytes_eq h

private theorem initialState_reg_x1 (s : Submission) (input : Input s.sizes .check) :
    (s.initialState .check input).getReg .x1 = 0 := by
  simp [Submission.initialState, MachineState.getReg, MachineState.setReg]; rfl

private theorem skipL2Post_x1 (s : MachineState) : (skipL2Post s).getReg .x1 = s.getReg .x1 := by
  unfold skipL2Post execInstrBr
  simp [MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem]

private theorem eval_head_lift (oracle : Oracle) (input : CheckInput) (fuel : Nat) :
    let s := Artifact.submission.initialState .check input
    let t := skipL2Post (execInstrBr s (.JAL .x0 (BitVec.ofNat 21 5188)))
    let rest := checkEvaluation oracle (recordRows (execute cimg fuel t false))
    checkEvaluation oracle (recordRows (execute cimg (10 + fuel) s false)) =
      ((rest.1.1.charge 13 0, rest.1.2), rest.2) := by
  intro s t rest
  have h := Check.entry_head_run s (init_pc input) fuel
  rw [h, record_rows_bind, check_evaluation_bind]
  rcases hres : checkEvaluation oracle (recordRows (execute cimg fuel t false)) with ⟨⟨ex, rs⟩, k⟩
  cases ex
  simp only [rest, hres, record_rows_pure, check_evaluation_pure, pure_bind, List.append_nil,
    Nat.add_zero, Execution.charge]

private theorem check_from_1306_accept (hl : LoopLaw) (oracle : Oracle) (m : Message)
    (salts : TwoPermutationPrototype.Sampling.CompleteSaltTape)
    (input : CheckInput) (s3 : MachineState) (f1 : Nat)
    (hcnt_le : input.positions.card ≤ LENGTH)
    (hpl_le : input.proof.length ≤ PROOF_CAP)
    (hge : 488 * input.positions.card ≤ input.proof.length)
    (hpos : 1 ≤ input.positions.card)
    (hcommit : input.commitment = tree oracle m salts 1)
    (hproof : input.proof = proof oracle m salts (input.positions.sort (· ≤ ·)))
    (hvalues : ∀ i, input.values i = m i.val)
    (hf1_ge : CHECK_STEPS - 32 ≤ f1)
    (hp3 : s3.pc = wordPC 1306)
    (hx1_3 : s3.getReg .x1 = 0)
    (hx3_3 : s3.getReg .x3 = BitVec.ofNat 64 TAG_OFF_BASE)
    (hx4_3 : s3.getReg .x4 = BitVec.ofNat 64 SALT_BUF)
    (hx5_3 : s3.getReg .x5 = 0)
    (hx8_3 : s3.getReg .x8 = BitVec.ofNat 64 IND_B)
    (hx9_3 : s3.getReg .x9 = BitVec.ofNat 64 ROOT_B)
    (hx15_3 : s3.getReg .x15 = BitVec.ofNat 64 PRF_B)
    (hx17_3 : s3.getReg .x17 = BitVec.ofNat 64 input.proof.length)
    (hx18_3 : s3.getReg .x18 = BitVec.ofNat 64 input.positions.card)
    (hx19_3 : s3.getReg .x19 = BitVec.ofNat 64 (VAL_B - 40))
    (hx20_3 : s3.getReg .x20 = BitVec.ofNat 64 QUART_BASE)
    (hx23_3 : s3.getReg .x23 = BitVec.ofNat 64 OUT_BUF)
    (hx24_3 : s3.getReg .x24 = BitVec.ofNat 64 PAIR_BUF)
    (hx25_3 : s3.getReg .x25 = BitVec.ofNat 64 NODE_BUF)
    (hx26_3 : s3.getReg .x26 = BitVec.ofNat 64 MARK_BUF)
    (hx27_3 : s3.getReg .x27 = BitVec.ofNat 64 256)
    (hsb0 : s3.getMem (BitVec.ofNat 64 (STATE_BUF + 0)) = BitVec.ofNat 64 PRF_B)
    (hsb8 : s3.getMem (BitVec.ofNat 64 (STATE_BUF + 8)) = BitVec.ofNat 64 (PRF_B + 488 * input.positions.card))
    (hsb16 : s3.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = 0)
    (hroot : readBuf32 s3 ROOT_B = input.commitment)
    (hpos_init : ∀ j, j < input.positions.card →
      s3.getMem (BitVec.ofNat 64 (IND_B + 8 * j)) =
        BitVec.ofNat 64 (((input.positions.sort (· ≤ ·)).getD j ⟨0, by unfold LENGTH LOG_LENGTH; omega⟩).val))
    (hval_init : ∀ j, j < input.positions.card →
      CheckRec.readEntry s3 (VAL_B + 256 * j) =
        match (input.positions.attach.sort (fun i₁ i₂ => i₁.val ≤ i₂.val))[j]? with
        | some i => input.values i | none => 0)
    (hbytes_init : ∀ k, k < input.proof.length - 488 * input.positions.card →
      s3.getByte (BitVec.ofNat 64 (PRF_B + 488 * input.positions.card + k)) =
        (input.proof.drop (488 * input.positions.card)).getD k 0)
    (hrec_init : ∀ k, k < 488 * input.positions.card →
      s3.getByte (BitVec.ofNat 64 (PRF_B + k)) = input.proof.getD k 0)
    (hqzero : ∀ j, j < 72 → s3.getByte (BitVec.ofNat 64 (QUART_BUF + j)) = 0)
    (hmark_zero : ∀ g, 256 ≤ g → g < 512 → s3.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) = 0)
    (hnode_zero : ∀ n, 1 ≤ n → n < 512 → readBuf32 s3 (NODE_BUF + 32 * n) = 0) :
    ∃ (ex : Execution) (rows : List PublicRow),
      checkEvaluation oracle (recordRows (execute cimg f1 s3 false)) =
        ((ex, rows), ex.oracleCalls) ∧
      ex.exit = .success ∧ ex.oracleCalls ≤ 100 * input.positions.card := by
  let ordered := input.positions.sort (· ≤ ·)
  let attached := input.positions.attach.sort (fun i₁ i₂ => i₁.val ≤ i₂.val)
  let count := input.positions.card
  let proofLen := input.proof.length
  let streamBase := PRF_B + 488 * count
  let streamBytes := input.proof.drop (488 * count)
  have hcnt_lt : count < 2 ^ 64 := by unfold LENGTH LOG_LENGTH at hcnt_le; omega
  have hord_len : ordered.length = count := Finset.length_sort _
  have hsb_len : streamBytes.length = proofLen - 488 * count := List.length_drop
  have hstream_end : PRF_B + proofLen = streamBase + streamBytes.length := by omega
  have hend_fit : PRF_B + proofLen + 8 ≤ MEM_CAP := by
    unfold PRF_B PROOF_CAP MEM_CAP at *; omega
  let zIdx : Index := ⟨0, by unfold LENGTH LOG_LENGTH; omega⟩
  let posFn : Nat → Index := fun j => ordered.getD j zIdx
  let valFn : Nat → Entry := fun j => match attached[j]? with | some i => input.values i | none => 0
  have hf1_eq : f1 = LOOP_STEP_BOUND * count + (f1 - LOOP_STEP_BOUND * count) := by
    have hc : count ≤ 16777216 := hcnt_le
    have hstep_b : LOOP_STEP_BOUND = 8254 := rfl
    have hchk_s : CHECK_STEPS = 2199023255552 := rfl
    rw [hchk_s] at hf1_ge; rw [hstep_b]; omega
  let f2 := f1 - LOOP_STEP_BOUND * count
  have hstream : streamBytes = stream oracle m salts ordered := by
    change input.proof.drop (488 * count) = _
    rw [hproof]
    change ((ordered.flatMap (recBytes oracle m salts)) ++ stream oracle m salts ordered).drop (488 * count) = _
    rw [← hord_len, ← records_len oracle m salts ordered, List.drop_left]
  have hord_eq : attached.map Subtype.val = ordered := order_eq _
  have hval : ∀ j, 0 ≤ j → j < 0 + count → ∀ hj : j < ordered.length,
      posFn j = ordered[j] ∧ valFn j = m (posFn j) := by
    intro j _ hj hjo
    have hat : j < attached.length := by
      have h := congrArg List.length hord_eq
      rw [List.length_map] at h
      omega
    have same := congrArg (fun l : List Index => l[j]?) hord_eq
    simp only [List.getElem?_map, List.getElem?_eq_getElem hat,
      List.getElem?_eq_getElem hjo, Option.map_some, Option.some.injEq] at same
    dsimp only [valFn, posFn]
    rw [List.getD_eq_getElem _ _ hjo, List.getElem?_eq_getElem hat]
    exact ⟨rfl, (hvalues _).trans (congrArg m same)⟩
  have hrec : ∀ j, 0 ≤ j → j < 0 + count → ∀ k < 488,
      s3.getByte (BitVec.ofNat 64 (PRF_B + (488 * j + k))) =
        (recBytes oracle m salts (posFn j)).getD k 0 := by
    intro j _ hj k hk
    have hjo : j < ordered.length := by omega
    rw [hrec_init (488 * j + k) (by omega), hproof, (hval j (Nat.zero_le _) hj hjo).1]
    exact rec_byte oracle m salts ordered j k hjo hk
  unfold LoopLaw at hl
  have hloop := hl oracle m salts ordered count s3 0 PRF_B streamBase 0 proofLen 0
    posFn valFn streamBytes f2 hpos hcnt_lt (by omega) hp3 hx1_3
    hx3_3 hx4_3 hx5_3 (by simpa using hx8_3) hx15_3 hx17_3 hx18_3 (by simpa using hx19_3)
    hx20_3 hx23_3 hx24_3 hx25_3 hx26_3
    (fun j _ hj => ⟨hpos_init j (by omega), hval_init j (by omega)⟩)
    hsb0 hsb8 hsb16 hstream_end
    (fun k hk => hbytes_init k (by omega))
    (by unfold PRF_B; omega)
    (by unfold PRF_B PROOF_CAP MEM_CAP at *; omega)
    (Or.inr (by unfold PRF_B CheckLoop2.REC_B CheckUnpack.REC_BUF; omega))
    (Or.inr (by unfold PRF_B STATE_BUF; omega))
    (by dsimp only [streamBase]; unfold PRF_B STATE_BUF; omega)
    (by dsimp only [streamBase]; unfold PRF_B VAL_B LENGTH LOG_LENGTH; omega)
    (Or.inr (by dsimp only [streamBase]; unfold PRF_B CheckLoop2.REC_B CheckUnpack.REC_BUF; omega))
    hend_fit
    (by unfold LENGTH LOG_LENGTH at hcnt_le; omega)
    (by omega)
    hqzero
    (fun g hg1 hg2 => Or.inl (hmark_zero g hg1 hg2))
    (by omega) rfl hstream hval hrec rfl
    (fun g hg1 hg2 hn => (hn (hmark_zero g hg1 hg2)).elim)
  obtain ⟨hbits, t1, rows1, cy1, ht1_pc, ht1_x1, ht1_x9, ht1_x15, ht1_x17, ht1_x25, ht1_x26,
          ht1_x27, ht1_root, _, ht1_sb8, ht1_sb16, ht1_bytes, ht1_gn, ht1_lo_nd, _, ht1_tree, _,
          slack1, ht1_exec⟩ := hloop
  have hmarks_d8 : ∀ g, 256 ≤ g → g < 512 →
      t1.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) = if markOf ordered g then 1 else 0 := by
    intro g hg1 hg2
    rw [(ht1_gn g hg1 hg2).1]
    have hhit_iff : (∃ j, 0 ≤ j ∧ j < 0 + count ∧ 256 + (posFn j).val / 65536 = g) ↔ markOf ordered g = true := by
      rw [markOf_group_iff ordered g hg1 hg2]
      constructor
      · rintro ⟨j, _, hj2, hje⟩
        exact ⟨posFn j, by dsimp only [posFn]; rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _, hje⟩
      · rintro ⟨i, hi, hie⟩
        obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hi
        exact ⟨j, Nat.zero_le _, by omega, by dsimp only [posFn]; rw [List.getD_eq_getElem _ _ (by omega)]; simpa [hje] using hie⟩
    by_cases hm : markOf ordered g = true
    · rw [ite_eq_left (hhit_iff.mpr hm), ite_eq_left hm]
    · rw [ite_eq_right (fun h => hm (hhit_iff.mp h)), ite_eq_right hm, hmark_zero g hg1 hg2]
  have hf_ge : 158134 + 15354 + 255 ≤ f2 + slack1 := by
    have hc : count ≤ 16777216 := hcnt_le
    have hstep_b : LOOP_STEP_BOUND = 8254 := rfl
    have hchk_s : CHECK_STEPS = 2199023255552 := rfl
    rw [hchk_s] at hf1_ge; dsimp only [f2]; rw [hstep_b]; omega
  have hcan_t1 : ∀ n, 1 ≤ n → n < 512 → (swapW23 (readBuf32 t1 (NODE_BUF + 32 * n))).extractLsb' 240 16 = 0 := by
    intro n hn1 hn2
    by_cases hhi : 256 ≤ n
    · obtain ⟨hmg, hnh, _, hcan_g⟩ := ht1_gn n hhi hn2
      by_cases hhit : ∃ j, 0 ≤ j ∧ j < 0 + count ∧ 256 + (posFn j).val / 65536 = n
      · exact hi16_zero_of_canonical (hcan_g hhit (hmark_zero n hhi hn2))
      · rw [hnh hhit, hnode_zero n hn1 hn2]
        exact hi16_zero_of_lt_240 0 (by decide)
    · rw [ht1_lo_nd n hn1 (by omega), hnode_zero n hn1 hn2]
      exact hi16_zero_of_lt_240 0 (by decide)
  obtain ⟨ex2, rows2, hev2, hacc2, hoc2⟩ :=
    HonestCap.check_from_1828_accept oracle (TwoPermutationPrototype.QuartetCommit.physicalHeap oracle m salts)
      input t1 (f2 + slack1) hcnt_le hpl_le hge hpos hf_ge (by omega)
      ht1_pc ht1_x1 (ht1_x9.trans hx9_3) ht1_x15 ht1_x17 ht1_x25 ht1_x26 (ht1_x27.trans hx27_3)
      (ht1_root.trans hroot) ht1_sb8 (by simpa only [Nat.zero_add] using ht1_sb16)
      ht1_bytes hmarks_d8 hcan_t1 hstream hcommit
      (fun n hlo hhi hm => ht1_tree n hlo hhi (by
        rw [hmarks_d8 n hlo hhi, ite_eq_left hm]; decide))
  refine ⟨ex2.charge cy1 (92 * count), rows1 ++ rows2, ?_, hacc2,
    by simp only [Execution.charge]; omega⟩
  rw [hf1_eq, ht1_exec, hev2]
  rcases ex2 with ⟨ex2e, ex2s, ex2c, ex2o⟩
  simp only [Execution.charge]

private theorem check_nonempty_accept (hl : LoopLaw) (oracle : Oracle) (m : Message)
    (salts : TwoPermutationPrototype.Sampling.CompleteSaltTape) (input : CheckInput)
    (hpl_le : input.proof.length ≤ PROOF_CAP)
    (hge : 488 * input.positions.card ≤ input.proof.length)
    (hpos : 1 ≤ input.positions.card)
    (hcommit : input.commitment = tree oracle m salts 1)
    (hproof : input.proof = proof oracle m salts (input.positions.sort (· ≤ ·)))
    (hvalues : ∀ i, input.values i = m i.val) :
    ∃ (ex : Execution) (rows : List PublicRow),
      checkEvaluation oracle (recordRows (execute cimg CHECK_STEPS
        (Artifact.submission.initialState .check input) false)) =
        ((ex, rows), ex.oracleCalls) ∧
      ex.exit = .success ∧ ex.oracleCalls ≤ 100 * input.positions.card := by
  let s0 := Artifact.submission.initialState .check input
  let s1 := execInstrBr s0 (.JAL .x0 (BitVec.ofNat 21 5188))
  have hcnt_le : input.positions.card ≤ LENGTH := by
    have := Finset.card_le_univ input.positions
    simpa [Fintype.card_fin, LENGTH, LOG_LENGTH] using this
  have hpl_lt : input.proof.length < 2 ^ 64 := by unfold PROOF_CAP at hpl_le; omega
  have p1 : s1.pc = wordPC 1297 := by
    dsimp only [s1, execInstrBr]; rw [pc_setPC, init_pc input]
    exact CheckRec.se21_pos_at 0 5188 1297 (by decide) (by decide) (by decide) (by decide)
  have hjal_reg : ∀ r, s1.getReg r = s0.getReg r := fun r => by
    dsimp only [s1, execInstrBr]; rw [getReg_setPC]
    by_cases h0 : r = .x0
    · subst h0; rfl
    · simp only [MachineState.getReg, MachineState.setReg]
  have hjal_mem : s1.mem = s0.mem := by dsimp only [s1, execInstrBr]; rw [mem_setPC, mem_setReg]
  obtain ⟨tp, tx6, tx11, tx13, tx14, tx15, tx16, tx17, tsb0, tsb8, tsb16, tmem_fr⟩ :=
    skipL2Post_props s1 input.positions.card input.proof.length p1
      ((hjal_reg .x11).trans (init_reg_x11 input))
      ((hjal_reg .x13).trans (init_reg_x13 input))
      ((hjal_reg .x14).trans (init_reg_x14 input))
      ((hjal_reg .x15).trans (init_reg_x15 input))
      ((hjal_reg .x16).trans (init_reg_x16 input))
      ((hjal_reg .x17).trans (init_reg_x17 input))
      hcnt_le
  let f1 := CHECK_STEPS - 32
  have hsteps1 : CHECK_STEPS = 10 + (22 + f1) := by dsimp only [f1]; unfold CHECK_STEPS; omega
  obtain ⟨s3, hp3, hx3_3, hx4_3, hx5_3, hx8_3, hx9_3, hx18_3, hx19_3, hx20_3,
          hx21_3, hx22_3, hx23_3, hx24_3, hx25_3, hx26_3, hx27_3,
          hx15_3, hx16_3, hx17_3, hx1_3, hmem3, heval3⟩ :=
    CheckCompose.entry_ok_run oracle (skipL2Post s1) input.positions.card input.proof.length ROOT_B IND_B VAL_B PRF_B f1
      tp tx6 tx11 tx13 tx14 tx15 tx16 tx17 hcnt_le hpl_lt
      (by unfold VAL_B; omega) (by unfold VAL_B; omega) (by unfold PRF_B PROOF_CAP at *; omega) hge hpos
  have hmem_s3_fr : ∀ a : BitVec 64,
      a ≠ BitVec.ofNat 64 (STATE_BUF + 0) →
      a ≠ BitVec.ofNat 64 (STATE_BUF + 8) →
      a ≠ BitVec.ofNat 64 (STATE_BUF + 16) →
      s3.getMem a = s0.getMem a := fun a h0 h8 h16 => by
    simp only [MachineState.getMem, hmem3]
    exact (tmem_fr a h0 h8 h16).trans (by simp [MachineState.getMem, hjal_mem])
  have hbyte_s3_fr : ∀ b : Nat, b < 2 ^ 64 → (b < STATE_BUF ∨ STATE_BUF + 24 ≤ b) →
      s3.getByte (BitVec.ofNat 64 b) = s0.getByte (BitVec.ofNat 64 b) := fun b hb hdis => by
    unfold MachineState.getByte
    have hne : ∀ off, (off = 0 ∨ off = 8 ∨ off = 16) →
        alignToDword (BitVec.ofNat 64 b) ≠ BitVec.ofNat 64 (STATE_BUF + off) := by
      intro off hoff heq; have := congrArg BitVec.toNat heq
      rw [CheckHard.alignToDword_ofNat_lt b hb, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : b - b % 8 < 2 ^ 64),
          Nat.mod_eq_of_lt (by unfold STATE_BUF; omega : STATE_BUF + off < 2 ^ 64)] at this
      rcases hoff with rfl | rfl | rfl <;> unfold STATE_BUF at this hdis <;> omega
    rw [hmem_s3_fr _ (hne 0 (Or.inl rfl)) (hne 8 (Or.inr (Or.inl rfl))) (hne 16 (Or.inr (Or.inr rfl)))]
  obtain ⟨ex, rows, hev, hacc, hoc⟩ :=
    check_from_1306_accept hl oracle m salts input s3 f1 hcnt_le hpl_le hge hpos
      hcommit hproof hvalues (Nat.le_refl _)
      hp3 (by rw [hx1_3]; exact (skipL2Post_x1 s1).trans ((hjal_reg .x1).trans (initialState_reg_x1 Artifact.submission input)))
      hx3_3 hx4_3 hx5_3 hx8_3 hx9_3 hx15_3 hx17_3 hx18_3 hx19_3 hx20_3 hx23_3 hx24_3 hx25_3 hx26_3 hx27_3
      (by simp only [MachineState.getMem, hmem3]; exact tsb0)
      (by simp only [MachineState.getMem, hmem3]; exact tsb8)
      (by simp only [MachineState.getMem, hmem3]; exact tsb16)
      ((readBuf32_eq_of_bytes_eq (fun b hb1 hb2 => hbyte_s3_fr b (by unfold ROOT_B at *; omega) (Or.inr (by unfold ROOT_B STATE_BUF at *; omega)))).trans (init_root_eq input))
      (fun j hj => by
        have hne : ∀ off, (off = 0 ∨ off = 8 ∨ off = 16) →
            BitVec.ofNat 64 (IND_B + 8 * j) ≠ BitVec.ofNat 64 (STATE_BUF + off) := by
          intro off hoff heq; have := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by unfold IND_B LENGTH LOG_LENGTH at *; omega),
              Nat.mod_eq_of_lt (by unfold STATE_BUF; omega)] at this
          rcases hoff with rfl | rfl | rfl <;> unfold IND_B STATE_BUF at this <;> omega
        rw [hmem_s3_fr _ (hne 0 (Or.inl rfl)) (hne 8 (Or.inr (Or.inl rfl))) (hne 16 (Or.inr (Or.inr rfl)))]
        exact init_positions_mem input j hj)
      (fun j hj =>
        (readEntry_eq_of_bytes_eq (fun b hb1 hb2 => hbyte_s3_fr b (by unfold VAL_B LENGTH LOG_LENGTH at *; omega) (Or.inr (by unfold VAL_B STATE_BUF at *; omega)))).trans
          (init_values_read input j hj))
      (fun k hk => by
        rw [hbyte_s3_fr (PRF_B + 488 * input.positions.card + k) (by unfold PRF_B PROOF_CAP at *; omega) (Or.inr (by unfold STATE_BUF PRF_B; omega))]
        have hgb := init_proof_bytes input hpl_le (488 * input.positions.card + k) (by omega)
        rw [show PRF_B + (488 * input.positions.card + k) = PRF_B + 488 * input.positions.card + k by omega] at hgb
        rw [hgb, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop])
      (fun k hk => by
        rw [hbyte_s3_fr (PRF_B + k) (by unfold PRF_B PROOF_CAP at *; omega)
          (Or.inr (by unfold STATE_BUF PRF_B; omega))]
        exact init_proof_bytes input hpl_le k (by omega))
      (fun j hj => by
        rw [hbyte_s3_fr (QUART_BUF + j) (by unfold QUART_BUF; omega) (Or.inl (by unfold QUART_BUF STATE_BUF; omega))]
        exact init_quart_zero input j hj)
      (fun g _ hg2 => by
        have hne : ∀ off, (off = 0 ∨ off = 8 ∨ off = 16) →
            BitVec.ofNat 64 (MARK_BUF + 8 * g) ≠ BitVec.ofNat 64 (STATE_BUF + off) := by
          intro off hoff heq; have := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by unfold MARK_BUF; omega),
              Nat.mod_eq_of_lt (by unfold STATE_BUF; omega)] at this
          rcases hoff with rfl | rfl | rfl <;> unfold MARK_BUF STATE_BUF at this <;> omega
        rw [hmem_s3_fr _ (hne 0 (Or.inl rfl)) (hne 8 (Or.inr (Or.inl rfl))) (hne 16 (Or.inr (Or.inr rfl)))]
        exact init_mark_zero input g hg2)
      (fun n _ hn2 => by
        rw [readBuf32_eq_of_bytes_eq (fun b hb1 hb2 =>
          hbyte_s3_fr b (by unfold NODE_BUF at hb2; omega)
            (Or.inl (by unfold NODE_BUF at hb2; unfold STATE_BUF; omega)))]
        unfold readBuf32 readBuffer
        have hsum : ∑ j ∈ Finset.range 32, (s0.getByte (BitVec.ofNat 64 (NODE_BUF + 32 * n + j))).toNat * 2 ^ (8 * j) = 0 := by
          apply Finset.sum_eq_zero; intro j hj
          have hjl : j < 32 := Finset.mem_range.mp hj
          have hal : alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 * n + j)) =
              BitVec.ofNat 64 (NODE_BUF + 32 * n + j - (NODE_BUF + 32 * n + j) % 8) := by
            apply BitVec.eq_of_toNat_eq
            rw [CheckHard.alignToDword_ofNat_lt _ (by unfold NODE_BUF; omega), BitVec.toNat_ofNat]
          have hgb : s0.getByte (BitVec.ofNat 64 (NODE_BUF + 32 * n + j)) = 0 := by
            unfold MachineState.getByte
            rw [hal, init_mem_below_root input _ (by unfold NODE_BUF ROOT_B; omega)]
            have h0 : ∀ m : Nat, BitVec.setWidth 8 ((0 : BitVec 64) >>> m) = 0 := fun m => by
              rw [show (0 : BitVec 64) >>> m = (0 : BitVec 64) by apply BitVec.eq_of_toNat_eq; simp]; rfl
            exact h0 _
          simp [hgb]
        rw [hsum]; rfl)
  refine ⟨ex.charge 38 0, rows, ?_, hacc, by simpa [Execution.charge] using hoc⟩
  rw [hsteps1, eval_head_lift oracle input (22 + f1), heval3, hev]
  rcases ex with ⟨ex0, st0, cy0, oc0⟩
  simp only [Execution.charge]
  exact Prod.ext (Prod.ext (by simp [Execution.mk.injEq]; ring) rfl) (by simp)

end

theorem check_main_accept (hl : LoopLaw) (oracle : Oracle) (m : Message) (p : Positions)
    (c : Commitment × Commit.TD) (pf : Proof) (hpos : 1 ≤ p.card)
    (hc : c ∈ support (fixedOracleRun oracle (Artifact.submission.scheme.commit m)))
    (hpf : pf ∈ support (fixedOracleRun oracle (Artifact.submission.scheme.opening c.2 p))) :
    pf.length ≤ PROOF_CAP ∧
    ∃ (ex : Execution) (rows : List PublicRow),
      checkEvaluation oracle (recordRows (execute cimg CHECK_STEPS
        (Artifact.submission.initialState .check ⟨c.1, p, m.restrict p, pf⟩) false)) =
        ((ex, rows), ex.oracleCalls) ∧
      ex.exit = .success ∧ ex.oracleCalls ≤ 100 * p.card := by
  obtain ⟨salts, hroot, hproof, hcap⟩ := honest_data oracle m p c pf hpos hc hpf
  have hge : 488 * p.card ≤ pf.length := by
    rw [hproof, proof, List.length_append, records_len, Finset.length_sort]
    exact Nat.le_add_right _ _
  exact ⟨hcap, check_nonempty_accept hl oracle m salts ⟨c.1, p, m.restrict p, pf⟩
    hcap hge hpos hroot hproof (fun _ => rfl)⟩

end CommitGolfCandidate.W64C7.Honest
