import CommitGolfCandidate.FastCommit.Loops

/-! Design Beta-Clean 298-word commit: prologue, RANDOM, setup, root + HALT and `commit_run_exists`.

Cycle total 3,556,837,847 = prologue 10 + RANDOM (1 + 2^25 = 33,554,433) + setup 34
+ leaf phase 2,566,914,048 + hard5 phase 955,834,665 + hard6 phase 523,914 + cap4 phase 10,615
+ root 127 + HALT 1.
Steps 1,543,525,508 ≤ 7,000,000,000 (fuel after prologue and RANDOM: 6,999,999,989).
Calls 268,442,197 = 11·2^24 + 5·(2^24 - 2^13) + 6·(2^13 - 2^8) + 84 + 1. -/

namespace CommitGolfCandidate
open CommitGolf CommitGolf.Riscv CommitGolf.ArtifactEncoding RiscvZkvm.Rv64 OracleComp OracleSpec

attribute [local irreducible] CommitGolf.Artifact.commitCode CommitGolf.Artifact.commitData

/-- Words 0..9 (`fcB_pro0`) up to the RANDOM ECALL at word 10. Memory above the message buffer is zero. -/
theorem fc_prologue_spec (message : Message) :
    ∃ sPro : MachineState,
      submission.run .commit message =
        (execute (submission.image .commit) (6999999989 + 1) sPro true >>=
          fun result => pure (result.charge 10 0)) ∧
      sPro.pc = fcPC 10 ∧
      sPro.getReg .x5 = 2#64 ∧
      sPro.getReg .x10 = BitVec.ofNat 64 COMMIT_SALT_BASE ∧
      randomArgumentsValid sPro = true ∧
      fetch (submission.image .commit) sPro = some (.base .ECALL) ∧
      (sPro.getReg .x11).toNat = COMMIT_SALT_BYTES ∧
      (∀ v, ∀ hv : v < LENGTH, ∀ w < 32,
        sPro.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * v + 8 * w)) = wordOfEntry (message ⟨v, hv⟩) w) ∧
      (∀ a, a % 8 = 0 → COMMIT_ROOT_BASE ≤ a → a + 8 ≤ MEMORY_BYTES →
        sPro.getMem (BitVec.ofNat 64 a) = 0) := by
  let s0 := submission.initialState .commit message
  let sPro := fcB_pro0.foldl execInstrBr s0
  have h0_pc : s0.pc = BitVec.ofNat 64 (0x1000 + 4 * 0) := by
    simp only [s0, Submission.initialState, Riscv.initialMachine, MachineState.pc_setReg]; rfl
  have h0_x10 : s0.getReg .x10 = BitVec.ofNat 64 COMMIT_MSG_BASE := by
    simp only [s0, Submission.initialState, getReg_setReg_if, reduceCtorEq, ↓reduceIte]; rfl
  have hPro_pc : sPro.pc = fcPC 10 := by
    rw [pc_foldl_linear fcB_pro0 s0 (by decide), h0_pc, ← BitVec.ofNat_add]; rfl
  have hPro_mem : ∀ a, sPro.getMem a = s0.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x0 [] fcB_pro0 s0 a (by decide) (by simp)
  have hPro_regs :
      sPro.getReg .x5 = 2#64 ∧
      sPro.getReg .x10 = BitVec.ofNat 64 COMMIT_SALT_BASE ∧
      sPro.getReg .x11 = BitVec.ofNat 64 COMMIT_SALT_BYTES := by
    refine ⟨?_, ?_, ?_⟩
    all_goals simp only [sPro, fcB_pro0, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, h0_x10]
    all_goals decide
  obtain ⟨r5, r10, r11⟩ := hPro_regs
  have hRand_val : randomArgumentsValid sPro = true := by
    unfold randomArgumentsValid rangeValid
    rw [r10, r11]; decide
  have hRand_fetch : fetch (submission.image .commit) sPro = some (.base .ECALL) :=
    commit_fetch sPro 10 (.base .ECALL) (by decide) hPro_pc
      (by rw [packed_get_eq_getDiv]; exact fc_dec_10)
  have hRand_bytes : (sPro.getReg .x11).toNat = COMMIT_SALT_BYTES := by rw [r11]; decide
  have himg : submission.image .commit =
      ⟨decode 32 CommitGolf.Artifact.commitCode, decode 8 CommitGolf.Artifact.commitData⟩ := rfl
  have hrun : submission.run .commit message =
      (execute (submission.image .commit) (6999999989 + 1) sPro true >>=
        fun result => pure (result.charge 10 0)) := by
    have hrun0 : submission.run .commit message =
        execute (submission.image .commit) (submission.steps .commit) s0 true := by
      simp only [Submission.run, show (Program.commit != Program.check) = true from rfl, ↓reduceIte, s0]
    rw [hrun0, show submission.steps .commit = fcB_pro0.length + (6999999989 + 1) by rfl, himg]
    rw [execute_linear_block CommitGolf.Artifact.commitCode _ 0 fcB_pro0 fc_bm_pro0 (by decide)
      (by decide) s0 h0_pc (fc_no_mem_valid fcB_pro0 (by decide) s0)]
    rw [← himg]; rfl
  have hzero : ∀ a, a % 8 = 0 → COMMIT_ROOT_BASE ≤ a → a + 8 ≤ MEMORY_BYTES →
      sPro.getMem (BitVec.ofNat 64 a) = 0 := by
    intro a ha8 hlo hhi
    rw [hPro_mem]
    apply word64_eq_of_extractByte; intro k hk
    have hM := mem_eq; have hL := len_eq
    have hbase : a = 8 * (a / 8) := by omega
    have hgb : s0.getByte (BitVec.ofNat 64 (a + k)) = extractByte (s0.getMem (BitVec.ofNat 64 a)) k := by
      have ha := aligned_byte s0 (a / 8) k (by omega)
      rw [← hbase, Nat.div_eq_of_lt hk, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hk] at ha
      exact ha
    rw [← hgb, initial_input_byte submission .commit message _ (by omega)]
    have hcond : ¬ (submission.layout.message ≤ a + k ∧ a + k < submission.layout.message + LENGTH * (LEAF_SIZE / 8)) := by
      have hml : submission.layout.message = COMMIT_MSG_BASE := rfl
      have hls : LEAF_SIZE / 8 = 256 := rfl
      rw [hml, hls]; unfold COMMIT_MSG_BASE COMMIT_ROOT_BASE at *; omega
    have hdata : (submission.image .commit).data = [] := rfl
    simp only [inputByte, Submission.inputBuffers, messageBuffer, List.find?_cons, List.find?_nil,
      hcond, decide_false, hdata, List.getElem?_nil, Option.getD_none, ite_self, extractByte_eq_extractLsb' _ k hk]
    simp
  exact ⟨sPro, hrun, hPro_pc, r5, r10, hRand_val, hRand_fetch, hRand_bytes,
    fun v hv w hw => (hPro_mem _).trans (initial_commit_msg_word message v hv w hw), hzero⟩

/-- Words 11..44 (`fcB_setup1 ++ fcB_setup2`): leaf-phase registers for leaf 0. -/
theorem fc_setup_spec (oracle : Oracle) (s : MachineState) (hpc : s.pc = fcPC 11) :
    ∃ s', CommitSeg oracle 34 34 0 s s' ∧ s'.pc = fcPC 45 ∧ LeafRegs s' 0 ∧
      (∀ a, s'.getMem a = s.getMem a) := by
  obtain ⟨s1, seg1, hs1, pc1⟩ := CommitSeg.linear' oracle fcB_setup1 fc_bm_setup1 (by decide) (by decide) s hpc
    (fc_no_mem_valid fcB_setup1 (by decide) s)
  have h1_mem : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1]; exact foldl_execInstrBr_getMem_outside_sd .x0 [] fcB_setup1 s a (by decide) (by simp)
  have h1_regs :
      s1.getReg .x5 = 0#64 ∧
      s1.getReg .x8 = BitVec.ofNat 64 COMMIT_MSG_BASE ∧
      s1.getReg .x18 = BitVec.ofNat 64 COMMIT_SALT_BASE ∧
      s1.getReg .x23 = BitVec.ofNat 64 COMMIT_LEAF_BASE ∧
      s1.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧
      s1.getReg .x22 = BitVec.ofNat 64 FC_K21 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [hs1]; simp only [fcB_setup1, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
  obtain ⟨r5, r8, r18, r23, r21, r22⟩ := h1_regs
  obtain ⟨s2, seg2, hs2, pc2⟩ := CommitSeg.linear' oracle fcB_setup2 fc_bm_setup2 (by decide) (by decide) s1 pc1
    (fc_no_mem_valid fcB_setup2 (by decide) s1)
  have h2_mem : ∀ a, s2.getMem a = s1.getMem a := fun a => by
    rw [hs2]; exact foldl_execInstrBr_getMem_outside_sd .x0 [] fcB_setup2 s1 a (by decide) (by simp)
  have h2_pres : ∀ r, r ∉ [Reg.x19, .x20, .x24, .x1, .x2, .x3, .x14, .x15, .x16, .x17, .x25, .x26, .x27, .x28] →
      s2.getReg r = s1.getReg r := fun r hr => by
    rw [hs2]; exact foldl_execInstrBr_getReg_preserved fcB_setup2 s1 r
      (reg_not_in_block fcB_setup2 [.x19, .x20, .x24, .x1, .x2, .x3, .x14, .x15, .x16, .x17, .x25, .x26, .x27, .x28] (by decide) r hr)
  have h2_regs :
      s2.getReg .x19 = BitVec.ofNat 64 FC_MASK53 ∧
      s2.getReg .x20 = 0#64 ∧
      s2.getReg .x24 = BitVec.ofNat 64 FC_END ∧
      s2.getReg .x1 = 1#64 ∧ s2.getReg .x2 = 200#64 ∧ s2.getReg .x3 = 64#64 ∧
      s2.getReg .x14 = 0x20#64 ∧ s2.getReg .x15 = 0x21#64 ∧
      s2.getReg .x16 = 0x22#64 ∧ s2.getReg .x17 = 0x23#64 ∧
      s2.getReg .x25 = 0x24#64 ∧ s2.getReg .x26 = 0x25#64 ∧
      s2.getReg .x27 = 0x26#64 ∧ s2.getReg .x28 = 0x27#64 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [hs2]; simp only [fcB_setup2, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, r8]; decide
  obtain ⟨r19, r20, r24, r1, r2, r3, r14, r15, r16, r17, r25, r26, r27, r28⟩ := h2_regs
  refine ⟨s2, (seg1.trans seg2).cast (by decide) (by decide) (by decide), pc2, ?_, fun a => (h2_mem a).trans (h1_mem a)⟩
  refine ⟨⟨(h2_pres .x5 (by decide)).trans r5, (h2_pres .x21 (by decide)).trans r21,
    (h2_pres .x22 (by decide)).trans r22, r19, r24, r1, r2, r3, r14, r15, r16, r17, r25, r26, r27, r28⟩,
    (h2_pres .x8 (by decide)).trans r8, (h2_pres .x18 (by decide)).trans r18,
    (h2_pres .x23 (by decide)).trans r23, r20⟩

/-! ### Top Level: RANDOM, Deterministic Suffix, `commit_run_exists` -/

theorem fcR_execute_random_ecall (image : Image) (steps : Nat) (state : MachineState)
    (hfetch : fetch image state = some (.base .ECALL))
    (hx5 : state.getReg .x5 = 2#64)
    (hval : randomArgumentsValid state = true)
    (bytes : Nat) (hbytes : (state.getReg .x11).toNat = bytes) :
    execute image (steps + 1) state true = (do
      let answer ← liftM ($ᵗ BitVec (8 * bytes) : ProbComp (BitVec (8 * bytes)))
      let result ← execute image steps (writeBits state (state.getReg .x10) answer) true
      pure (result.charge (1 + (bytes + 7) / 8) 0)) := by
  subst hbytes
  have h20 : ¬ ((2#64 : Word) = 0) := by decide
  have h21 : ¬ ((2#64 : Word) = 1) := by decide
  have h22 : (true && decide ((2#64 : Word) = 2) && true) = true := by decide
  simp only [execute, hfetch, hx5, hval, h20, h21, h22, ↓reduceIte]

/-- Everything after the RANDOM reply `raw`: setup, leaves, hard5, hard6, cap4, root, HALT. -/
theorem fcR_suffix (oracle : Oracle) (message : Message) (sPro : MachineState)
    (hpc : sPro.pc = fcPC 10)
    (hx10 : sPro.getReg .x10 = BitVec.ofNat 64 COMMIT_SALT_BASE)
    (hmsg0 : ∀ v, ∀ hv : v < LENGTH, ∀ w < 32,
      sPro.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * v + 8 * w)) = wordOfEntry (message ⟨v, hv⟩) w)
    (hzero0 : ∀ a, a % 8 = 0 → COMMIT_ROOT_BASE ≤ a → a + 8 ≤ MEMORY_BYTES →
      sPro.getMem (BitVec.ofNat 64 a) = 0)
    (raw : BitVec (8 * COMMIT_SALT_BYTES)) :
    CommitReach oracle 6999999989 (writeBits sPro (sPro.getReg .x10) raw) (fun exec calls =>
      exec.exit = .success ∧ exec.cycles = 3523283404 ∧ exec.oracleCalls = 268442197 ∧
      calls = 268442197 ∧ HonestCommitted oracle.compression oracle.permutation message (extractSalts raw) exec.state) := by
  have hSB : COMMIT_SALT_BASE = 5368713248 := rfl
  have hBY : COMMIT_SALT_BYTES = 268435456 := rfl
  have hTB : COMMIT_TRAP_BASE = 4294971424 := rfl
  have hRB : COMMIT_ROOT_BASE = 4294971392 := rfl
  have hMB : COMMIT_MSG_BASE = 4096 := rfl
  have hIO : SCRATCH_IO = 17179869184 := rfl
  have hLEN : LENGTH = 16777216 := rfl
  have hMEM : MEMORY_BYTES = 68719476736 := rfl
  set sR := writeBits sPro (sPro.getReg .x10) raw with hsR
  have hR_pc : sR.pc = fcPC 11 := by rw [hsR, writeBits_pc, hpc, pc_add_4]
  have hlen : (8 * COMMIT_SALT_BYTES + 7) / 8 = COMMIT_SALT_BYTES := by rw [hBY]
  have hR_mem : ∀ q, q % 8 = 0 → (q + 8 ≤ COMMIT_SALT_BASE ∨ COMMIT_SALT_BASE + COMMIT_SALT_BYTES ≤ q) →
      q + 8 ≤ MEMORY_BYTES → sR.getMem (BitVec.ofNat 64 q) = sPro.getMem (BitVec.ofNat 64 q) := by
    intro q hq8 hq hqm
    refine writeBits_memory_outside sPro (sPro.getReg .x10) _ raw ?_
    rw [hx10, hlen]
    intro i hi
    rw [c_ofNat_add, alignToDword_ofNat _ (by omega)]
    exact bv64_ne_of_lt (by omega) (by omega) (by omega)
  have hR_salts : SaltsOK sR (extractSalts raw) := by
    intro i b hb
    have hi := i.isLt
    have hwb := write_bits_byte sPro (BitVec.ofNat 64 COMMIT_SALT_BASE) raw (16 * i.val + b)
      (by rw [hlen]; omega) (by rw [hlen, hBY]; decide)
    have haddr : BitVec.ofNat 64 COMMIT_SALT_BASE + BitVec.ofNat 64 (16 * i.val + b) =
        BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + b) := by
      rw [c_ofNat_add, Nat.add_assoc]
    rw [haddr] at hwb
    change maskSaltByte b ((writeBits sPro (sPro.getReg .x10) raw).getByte _) = _
    rw [hx10, hwb]
    by_cases h14 : b < 14
    · simp only [maskSaltByte, h14, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro bit hbit
      simp only [extractSalts, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hbit,
        decide_true, Bool.true_and, show 8 * b + bit < 117 by omega, ↓reduceIte,
        show 128 * i.val + (8 * b + bit) = 8 * (16 * i.val + b) + bit by omega]
    · have hb14 : b = 14 := by omega
      subst hb14
      simp only [maskSaltByte, show ¬ (14 < 14) by decide, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro bit hbit
      by_cases h5 : bit < 5
      · have h31 : (31#8).getLsbD bit = true := by interval_cases bit <;> decide
        simp only [extractSalts, BitVec.getLsbD_and, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
          hbit, h31, Bool.and_true, decide_true, Bool.true_and, show 8 * 14 + bit < 117 by omega,
          ↓reduceIte, show 128 * i.val + (8 * 14 + bit) = 8 * (16 * i.val + 14) + bit by omega]
      · have h31 : (31#8).getLsbD bit = false := by interval_cases bit <;> decide
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
          hbit, h31, Bool.and_false, decide_true, Bool.true_and, show ¬ (8 * 14 + bit < 117) by omega,
          ↓reduceIte]
        simp
  -- 1. Setup (words 11..44)
  obtain ⟨s1, seg1, hpc1, hregs1, hmem1⟩ := fc_setup_spec oracle sR hR_pc
  have hmsg1 : ∀ v, ∀ hv : v < LENGTH, ∀ w < 32,
      s1.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * v + 8 * w)) = wordOfEntry (message ⟨v, hv⟩) w :=
    fun v hv w hw => by
      rw [hmem1, hR_mem _ (by omega) (Or.inl (by omega)) (by omega)]
      exact hmsg0 v hv w hw
  have hsalts1 : SaltsOK s1 (extractSalts raw) := fun i b hb => by
    have hi := i.isLt
    rw [maskSaltByte_eq_of_getMem_eq s1 sR b _ (by omega) (hmem1 _)]
    exact hR_salts i b hb
  have hzeroR : ∀ q, q % 8 = 0 → COMMIT_ROOT_BASE ≤ q →
      (q + 8 ≤ COMMIT_SALT_BASE ∨ COMMIT_SALT_BASE + COMMIT_SALT_BYTES ≤ q) → q + 8 ≤ MEMORY_BYTES →
      s1.getMem (BitVec.ofNat 64 q) = 0 := fun q h8 hr ho hm => by
    rw [hmem1, hR_mem q h8 ho hm]; exact hzero0 q h8 hr hm
  have hH1 : ZeroUpper s1 SCRATCH_IO :=
    ⟨hzeroR _ (by omega) (by omega) (Or.inr (by omega)) (by omega),
     hzeroR _ (by omega) (by omega) (Or.inr (by omega)) (by omega),
     hzeroR _ (by omega) (by omega) (Or.inr (by omega)) (by omega),
     by rw [hzeroR _ (by omega) (by omega) (Or.inr (by omega)) (by omega)]; rfl⟩
  have hzero1 : ∀ t, 1 ≤ t → t < LENGTH → ∀ k < 4,
      s1.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) = 0 := fun t ht1 ht2 k hk =>
    hzeroR _ (by omega) (by omega) (Or.inl (by omega)) (by omega)
  -- 2. Leaf phase (`45..117`)
  obtain ⟨s2, seg2, pc2, abi2, x21_2, leaves2, z2, salts2, H2⟩ :=
    fc_leaf_phase oracle message (extractSalts raw) s1 hpc1 hregs1 hmsg1 hsalts1 hH1 hzero1
  -- 3. Hard5 phase (`118..172`, h = 1..11)
  obtain ⟨s3, seg3, pc3, abi3, x9_3, x21_3, x24_3, x19_3, low3, z3, salts3, H3⟩ :=
    fc_hard5_phase oracle message (extractSalts raw) s2 pc2 abi2 x21_2 leaves2 z2 salts2 H2
  -- 4. Hard6 phase (`173..222`, h = 12..16)
  obtain ⟨s4, seg4, pc4, abi4, x9_4, x21_4, bin4, salts4⟩ :=
    fc_hard6_phase oracle message (extractSalts raw) s3 pc3 abi3 x9_3 x21_3 x24_3 x19_3 low3 z3 salts3 H3
  -- 5. Cap4 phase (`223..266`, l = 0..2)
  obtain ⟨s5, seg5, pc5, abi5, x9_5, x10_5, x12_5, x20_5, x21_5, bin5, cap5, salts5⟩ :=
    fc_cap4_phase oracle message (extractSalts raw) s4 pc4 abi4 x9_4 x21_4 bin4 salts4
  -- 6. Root (`267..296`)
  have hc3 : ∀ c < 4, readBuffer s5 (COMMIT_TRAP_BASE + 128 + 32 * c) 32 =
      cap4Node oracle.permutation (treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message (extractSalts raw)) CAP_START) 3 c := by
    intro c hc
    have hEq : COMMIT_TRAP_BASE + 128 + 32 * c = COMMIT_TRAP_BASE + 32 * heapSlot (CAP_START + 2 * 3) c := by
      unfold heapSlot; rw [depth_eq, cap_eq]; omega
    rw [hEq]; exact cap5 3 (by decide) c (by omega)
  obtain ⟨s6, seg6, pc6, x5_6, x10_6, root6, frame6⟩ :=
    fc_root_spec oracle _ _ _ _ s5 pc5 abi5 x9_5 x10_5 x12_5 x20_5 x21_5
      (by simpa using hc3 0 (by decide)) (hc3 1 (by decide)) (hc3 2 (by decide)) (hc3 3 (by decide))
  -- 7. Compose all 6 segments + HALT at word 297
  have segAll : CommitSeg oracle 1543525496 3523283403 268442197 sR s6 :=
    (((((seg1.trans seg2).trans seg3).trans seg4).trans seg5).trans seg6).cast (by decide) (by decide) (by decide)
  have hsteps : (6999999989 : Nat) = 1543525496 + (5456474492 + 1) := by decide
  rw [hsteps]
  apply segAll.reach
  have hhalt : fetch (submission.image .commit) s6 = some (.base .ECALL) :=
    commit_fetch s6 297 (.base .ECALL) (by decide) pc6 (by rw [packed_get_eq_getDiv]; exact fc_dec_297)
  have h10 : ¬ ((1 : Word) = 0) := by decide
  have hexec_gen : ∀ n : Nat, execute (submission.image .commit) (n + 1) s6 true =
      pure ({ exit := .success, state := s6, cycles := 1, oracleCalls := 0 } : Execution) := fun n => by
    have h1 : (1#64 : Word) = 1 := rfl
    have h0 : (0#64 : Word) = 0 := rfl
    simp only [execute, hhalt, x5_6, x10_6, h1, h0, h10, ↓reduceIte]
  have hexec := hexec_gen 5456474492
  refine ⟨{ exit := .success, state := s6, cycles := 1, oracleCalls := 0 }, 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hexec, oracle_run_pure]
  · rfl
  · rfl
  · rfl
  · rfl
  · dsimp only [Execution.charge]
    have hL := len_eq
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [root6]; rfl
    · intro h hh u hu
      have hsl := heapSlot_lt_2len (show h < DEPTH by rw [depth_eq, cap_eq] at *; omega) hu
      rw [readBuffer_32_congr s6 s5 _ (by unfold COMMIT_TRAP_BASE; omega) (fun j hj =>
        frame6 _ (fun j' hj' => bv64_ne_of_lt (by unfold COMMIT_TRAP_BASE; omega) (by unfold COMMIT_ROOT_BASE; omega)
            (by unfold COMMIT_TRAP_BASE COMMIT_ROOT_BASE; omega))
          (fun k hk => heap_word_ne_io hsl hj hk))]
      exact bin5 h hh u hu
    · intro l hl u hu
      have hsl := heapSlot_lt_2len (show CAP_START + 2 * l < DEPTH by rw [depth_eq, cap_eq]; omega)
        (by rw [depth_eq, cap_eq]; simpa [show 24 - (16 + 2 * l) = 8 - 2 * l by omega] using hu)
      rw [readBuffer_32_congr s6 s5 _ (by unfold COMMIT_TRAP_BASE; omega) (fun j hj =>
        frame6 _ (fun j' hj' => bv64_ne_of_lt (by unfold COMMIT_TRAP_BASE; omega) (by unfold COMMIT_ROOT_BASE; omega)
            (by unfold COMMIT_TRAP_BASE COMMIT_ROOT_BASE; omega))
          (fun k hk => heap_word_ne_io hsl hj hk))]
      exact cap5 l hl u hu
    · intro i b hb
      have hi := i.isLt
      rw [maskSaltByte_eq_of_getMem_eq s6 s5 b _ (by unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE; omega)
        (frame6 _ (fun j' hj' => bv64_ne_of_lt (by unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE; omega) (by unfold COMMIT_ROOT_BASE; omega)
            (by unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE COMMIT_ROOT_BASE; omega))
          (fun k hk => salt_dw_ne_io hb hk))]
      exact salts5 i b hb

/-- Top-level commit theorem consumed by `SecurityBridge.lean`. -/
theorem commit_run_exists (oracle : Oracle) (message : Message) :
    ∃ execFn : BitVec (8 * COMMIT_SALT_BYTES) → Execution,
      oracle.run (submission.run .commit message) =
        (fun raw => (execFn raw, 268442197)) <$>
          ($ᵗ BitVec (8 * COMMIT_SALT_BYTES) : ProbComp (BitVec (8 * COMMIT_SALT_BYTES))) ∧
      ∀ raw, (execFn raw).exit = .success ∧
        (execFn raw).cycles = 3556837847 ∧
        (execFn raw).oracleCalls = 268442197 ∧
        HonestCommitted oracle.compression oracle.permutation message (extractSalts raw) (execFn raw).state := by
  obtain ⟨sPro, hPro_run, hPro_pc, hx5, hx10, hRand_val, hRand_fetch, hRand_bytes, hmsg0, hzero0⟩ :=
    fc_prologue_spec message
  have hsuffix : ∀ raw : BitVec (8 * COMMIT_SALT_BYTES),
      ∃ e : Execution,
        oracle.run (execute (submission.image .commit) 6999999989
          (writeBits sPro (sPro.getReg .x10) raw) true) = pure (e, 268442197) ∧
        e.exit = .success ∧ e.cycles = 3523283404 ∧ e.oracleCalls = 268442197 ∧
        HonestCommitted oracle.compression oracle.permutation message (extractSalts raw) e.state := by
    intro raw
    obtain ⟨e, c, hrun, h1, h2, h3, h4, h5⟩ := fcR_suffix oracle message sPro hPro_pc hx10 hmsg0 hzero0 raw
    subst h4
    exact ⟨e, hrun, h1, h2, h3, h5⟩
  choose baseExec hbase_spec using hsuffix
  refine ⟨fun raw => (baseExec raw).charge 33554443 0, ?_, fun raw => ?_⟩
  · have hrb : 1 + (COMMIT_SALT_BYTES + 7) / 8 = 33554433 := rfl
    rw [hPro_run, fcR_execute_random_ecall _ 6999999989 sPro hRand_fetch hx5 hRand_val
      COMMIT_SALT_BYTES hRand_bytes, hrb]
    simp only [bind_assoc, pure_bind, oracle_run_coins_bind, map_eq_bind_pure_comp, Function.comp_def]
    apply bind_congr; intro raw
    have hfun : (fun x : Execution => pure ((x.charge 33554433 0).charge 10 0)) =
        (fun x : Execution => pure (x.charge 33554443 0) : Execution → OracleComp World Execution) := by
      funext x; rw [charge_charge]
    rw [hfun, oracle_run_bind_pure_charge, (hbase_spec raw).1, map_pure]
  · obtain ⟨_, h1, h2, h3, h5⟩ := hbase_spec raw
    dsimp only [Execution.charge]
    rw [h2, h3]
    exact ⟨h1, rfl, rfl, h5⟩

end CommitGolfCandidate
