import CommitGolfCandidate.FastCommit.Loops

/-! Lane A, fast S1U1 commit: prologue, RANDOM, setup, root + HALT and the top-level theorem.
Owner: A5. `commit_run_exists` is the only declaration used outside the commit side
(`SecurityBridge.lean`); its statement must not change (except the cycle constant, which equals
`claim.json`'s `commitCycles`).

Cycle total 3,600,799,760 = prologue 10 + RANDOM (1 + 2^25) + setup 36 + leaf phase 2,610,954,242
+ hardened phase 956,287,146 + cap phase 3,873 + root 19 + HALT 1.
Steps 1,470,101,271 ≤ 7,000,000,000 (fuel after prologue and RANDOM: 6,999,999,989).
Calls 285,211,647 = 12·2^24 + 5·(2^24 - 2^8) + 254 + 1.
Models: a008ce36 `CommitProof.commit_prologue_spec`, `execute_random_ecall`, `commit_suffix_spec`,
`commit_phase4`, `commit_run_exists` (same shape: `choose` the deterministic suffix per RANDOM reply). -/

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
      sPro.getReg .x8 = BitVec.ofNat 64 COMMIT_MSG_BASE ∧
      sPro.getReg .x18 = BitVec.ofNat 64 COMMIT_SALT_BASE ∧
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
    rw [pc_foldl_linear fcB_pro0 s0 fcB_pro0_facts.2.1, h0_pc, ← BitVec.ofNat_add]; rfl
  have hPro_mem : ∀ a, sPro.getMem a = s0.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x0 [] fcB_pro0 s0 a (by decide) (by simp)
  have hPro_regs :
      sPro.getReg .x5 = 2#64 ∧
      sPro.getReg .x10 = BitVec.ofNat 64 COMMIT_SALT_BASE ∧
      sPro.getReg .x8 = BitVec.ofNat 64 COMMIT_MSG_BASE ∧
      sPro.getReg .x18 = BitVec.ofNat 64 COMMIT_SALT_BASE ∧
      sPro.getReg .x11 = BitVec.ofNat 64 COMMIT_SALT_BYTES := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [sPro, fcB_pro0, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, h0_x10]
    all_goals decide
  obtain ⟨r5, r10, r8, r18, r11⟩ := hPro_regs
  have hRand_val : randomArgumentsValid sPro = true := by
    unfold randomArgumentsValid rangeValid
    rw [r10, r11]
    decide
  have hRand_fetch : fetch (submission.image .commit) sPro = some (.base .ECALL) :=
    commit_fetch sPro 10 (.base .ECALL) (by decide) hPro_pc
      (by rw [packed_get_eq_getDiv]; exact fc_dec_10)
  have hRand_bytes : (sPro.getReg .x11).toNat = COMMIT_SALT_BYTES := by
    rw [r11]; decide
  have himg : submission.image .commit =
      ⟨decode 32 CommitGolf.Artifact.commitCode, decode 8 CommitGolf.Artifact.commitData⟩ := rfl
  have hsteps : submission.steps .commit = fcB_pro0.length + (6999999989 + 1) := by
    rw [fcB_pro0_facts.1]; rfl
  have hrun : submission.run .commit message =
      (execute (submission.image .commit) (6999999989 + 1) sPro true >>=
        fun result => pure (result.charge 10 0)) := by
    have hrun0 : submission.run .commit message =
        execute (submission.image .commit) (submission.steps .commit) s0 true := by
      simp only [Submission.run, show (Program.commit != Program.check) = true from rfl, ↓reduceIte, s0]
    rw [hrun0, hsteps, himg]
    rw [execute_linear_block CommitGolf.Artifact.commitCode _ 0 fcB_pro0 fc_bm_pro0 fcB_pro0_facts.2.1
      (by rw [fcB_pro0_facts.1]; decide) s0 h0_pc (fun i hi => by
        simp only [fcB_pro0, List.length_cons, List.length_nil] at hi
        interval_cases i <;> rfl)]
    rw [← himg, fcB_pro0_facts.2.2]
  have hdata : (submission.image .commit).data = [] := by
    show decode 8 CommitGolf.Artifact.commitData = []
    exact List.eq_nil_of_length_eq_zero (length_decode 8 _)
  have hzero : ∀ a, a % 8 = 0 → COMMIT_ROOT_BASE ≤ a → a + 8 ≤ MEMORY_BYTES →
      sPro.getMem (BitVec.ofNat 64 a) = 0 := by
    intro a _ hroot hend
    have hmb : MEMORY_BYTES = 68719476736 := rfl
    rw [hPro_mem, initial_input_word submission .commit message a (by omega)]
    have hz : ∀ j, inputByte submission .commit message (a + j) = 0 := by
      intro j
      have hml : submission.layout.message = COMMIT_MSG_BASE := rfl
      have hcond : ¬ (submission.layout.message ≤ a + j ∧
          a + j < submission.layout.message + LENGTH * (LEAF_SIZE / 8)) := by
        rw [hml]; unfold COMMIT_ROOT_BASE at hroot; unfold COMMIT_MSG_BASE LENGTH LOG_LENGTH LEAF_SIZE; omega
      simp only [inputByte, Submission.inputBuffers, messageBuffer, List.find?_cons, List.find?_nil,
        hcond, decide_false, hdata, List.getElem?_nil, Option.getD_none, ite_self]
    simp only [hz, BitVec.toNat_zero, Nat.zero_mul, Finset.sum_const_zero]
    rfl
  exact ⟨sPro, hrun, hPro_pc, r5, r10, r8, r18, hRand_val, hRand_fetch, hRand_bytes,
    fun v hv w hw => (hPro_mem _).trans (initial_commit_msg_word message v hv w hw), hzero⟩

/-- Words 11..46 (`fcB_setup`): ABI registers, leaf-phase registers for leaf 0. -/
theorem fc_setup_spec (oracle : Oracle) (s : MachineState) (hpc : s.pc = fcPC 11)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 COMMIT_MSG_BASE)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 COMMIT_SALT_BASE) :
    ∃ s', CommitSeg oracle 36 36 0 s s' ∧ s'.pc = fcPC 47 ∧ LeafRegs s' 0 ∧
      (∀ a, s'.getMem a = s.getMem a) := by
  obtain ⟨hlen, hlin, hcy⟩ := fcB_setup_facts
  obtain ⟨s1, seg1, hs1, pc1⟩ := CommitSeg.linear' oracle fcB_setup fc_bm_setup hlin
    (by rw [hlen]; decide) s hpc (by
      apply memValid_foldl_of_preserved
      intro ins hins
      simp only [fcB_setup, List.mem_cons, List.not_mem_nil, or_false] at hins
      rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals (intro st; rfl))
  rw [hlen, hcy] at seg1
  refine ⟨s1, seg1, by rw [pc1, hlen], ?_, ?_⟩
  · subst hs1
    unfold LeafRegs FastABI LeafTagRegs
    simp only [fcB_setup, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, reduceCtorEq, ↓reduceIte, getReg_x0, hx8, hx18]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals decide
  · subst hs1
    intro a
    simp only [fcB_setup, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getMem_setPC,
      MachineState.getMem_setReg]


/-! ### Top level (A4): RANDOM, the deterministic suffix, `commit_run_exists` -/

/-- Execute the RANDOM ECALL (`t0 = 2`, coins allowed). Copied from a008ce36 `execute_random_ecall`. -/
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

/-- The root equals `specRoot` (one unfolding of `treeNode` at `DEPTH = 23 + 1`). -/
theorem fcR_root_eq (c : Compression) (message : Message) (salts : Index → Salt) :
    parentDigest c DEPTH (treeNode c (honestLeafFn c message salts) 23 0)
      (treeNode c (honestLeafFn c message salts) 23 1) = specRoot c message salts := by
  unfold specRoot
  rw [show DEPTH = 23 + 1 from rfl]
  conv_rhs => rw [treeNode]

/-- Everything after the RANDOM reply `raw`: setup, leaves, hardened levels, cap levels, root, HALT
(2,047,014,659 steps, 4,144,158,716 cycles, 285,211,647 calls). -/
theorem fcR_suffix (oracle : Oracle) (message : Message) (sPro : MachineState)
    (hpc : sPro.pc = fcPC 10)
    (hx10 : sPro.getReg .x10 = BitVec.ofNat 64 COMMIT_SALT_BASE)
    (hx8 : sPro.getReg .x8 = BitVec.ofNat 64 COMMIT_MSG_BASE)
    (hx18 : sPro.getReg .x18 = BitVec.ofNat 64 COMMIT_SALT_BASE)
    (hmsg0 : ∀ v, ∀ hv : v < LENGTH, ∀ w < 32,
      sPro.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * v + 8 * w)) = wordOfEntry (message ⟨v, hv⟩) w)
    (hzero0 : ∀ a, a % 8 = 0 → COMMIT_ROOT_BASE ≤ a → a + 8 ≤ MEMORY_BYTES →
      sPro.getMem (BitVec.ofNat 64 a) = 0)
    (raw : BitVec (8 * COMMIT_SALT_BYTES)) :
    CommitReach oracle 6999999989 (writeBits sPro (sPro.getReg .x10) raw) (fun exec calls =>
      exec.exit = .success ∧ exec.cycles = 3567245317 ∧ exec.oracleCalls = 285211647 ∧
      calls = 285211647 ∧ HonestCommitted oracle.compression message (extractSalts raw) exec.state) := by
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
  have hR_reg : ∀ r, sR.getReg r = sPro.getReg r := fun r => writeBits_register sPro _ raw r
  have hlen : (8 * COMMIT_SALT_BYTES + 7) / 8 = COMMIT_SALT_BYTES := by rw [hBY]
  -- RANDOM writes only the salt area
  have hR_mem : ∀ q, q % 8 = 0 → (q + 8 ≤ COMMIT_SALT_BASE ∨ COMMIT_SALT_BASE + COMMIT_SALT_BYTES ≤ q) →
      q + 8 ≤ MEMORY_BYTES → sR.getMem (BitVec.ofNat 64 q) = sPro.getMem (BitVec.ofNat 64 q) := by
    intro q hq8 hq hqm
    refine writeBits_memory_outside sPro (sPro.getReg .x10) _ raw ?_
    rw [hx10, hlen]
    intro i hi
    rw [c_ofNat_add, alignToDword_ofNat _ (by omega)]
    exact bv64_ne_of_lt (by omega) (by omega) (by omega)
  -- salts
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
  -- setup (words 11..46)
  obtain ⟨s1, seg1, hpc1, hregs1, hmem1⟩ := fc_setup_spec oracle sR hR_pc
    (by rw [hR_reg, hx8]) (by rw [hR_reg, hx18])
  have hmsg1 : ∀ v, ∀ hv : v < LENGTH, ∀ w < 32,
      s1.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * v + 8 * w)) =
        wordOfEntry (message ⟨v, hv⟩) w := fun v hv w hw => by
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
  have hH1 : ZeroUpper s1 SCRATCH_IO := by
    refine ⟨hzeroR _ (by omega) (by omega) (Or.inr (by omega)) (by omega),
      hzeroR _ (by omega) (by omega) (Or.inr (by omega)) (by omega),
      hzeroR _ (by omega) (by omega) (Or.inr (by omega)) (by omega), ?_⟩
    rw [hzeroR _ (by omega) (by omega) (Or.inr (by omega)) (by omega)]
    rfl
  have hzero1 : ∀ t, 1 ≤ t → t < LENGTH → ∀ k < 4,
      s1.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) = 0 := fun t ht1 ht2 k hk =>
    hzeroR _ (by omega) (by omega) (Or.inl (by omega)) (by omega)
  -- leaves, hardened levels, cap levels
  obtain ⟨s2, seg2, hpc2, habi2, hx21_2, hx22_2, hleaves2, hsalts2, hH2, hzero2⟩ :=
    fc_leaf_phase oracle message (extractSalts raw) s1 hpc1 hregs1 hmsg1 hsalts1 hH1 hzero1
  obtain ⟨s3, seg3, hpc3, habi3, hx9_3, hx24_3, hx25_3, hx19_3, hlow3, hsalts3⟩ :=
    fc_hard_phase oracle message (extractSalts raw) s2 hpc2 habi2 hx21_2 hx22_2 hleaves2 hzero2
      hsalts2 hH2
  obtain ⟨s4, seg4, hpc4, habi4, hx9_4, hheap4, hsalts4⟩ :=
    fc_cap_phase oracle message (extractSalts raw) s3 hpc3 habi3 hx9_3 hx24_3 hx25_3 hx19_3 hlow3
      hsalts3
  -- root
  have hL := hheap4 23 (by decide) 0 (by decide)
  rw [show COMMIT_TRAP_BASE + 32 * heapSlot 23 0 = COMMIT_TRAP_BASE + 64 from rfl] at hL
  have hR := hheap4 23 (by decide) 1 (by decide)
  rw [show COMMIT_TRAP_BASE + 32 * heapSlot 23 1 = COMMIT_TRAP_BASE + 96 from rfl] at hR
  obtain ⟨s5, seg5, hpc5, hx5_5, hx10_5, hroot5, hframe5⟩ := fc_root_spec oracle _ _ s4 hpc4 habi4
    hx9_4 hL hR
    (treeNode_clean248 _ _ (honestLeafFn_clean248 _ _ _) 23 (by decide) 0)
    (treeNode_clean248 _ _ (honestLeafFn_clean248 _ _ _) 23 (by decide) 1)
  -- compose and HALT
  rw [show (6999999989 : Nat) = 1470101259 + (5529898729 + 1) by norm_num]
  refine CommitSeg.reach ((((seg1.trans seg2).trans seg3).trans seg4).trans seg5) ?_
  have hfetch : fetch (submission.image .commit) s5 = some (.base .ECALL) :=
    commit_fetch s5 229 _ (by decide) hpc5 (by rw [packed_get_eq_getDiv]; exact fc_dec_229)
  refine ⟨⟨.success, s5, 1, 0⟩, 0, ?_, ?_⟩
  · rw [execute_halt_ecall _ s5 _ true hfetch hx5_5, oracle_run_pure]
    simp only [hx10_5, ↓reduceIte]
  · dsimp only [Execution.charge]
    refine ⟨rfl, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · rw [hroot5]
      exact fcR_root_eq _ _ _
    · intro h hh u hu
      have hslot := heapSlot_lt_2len hh hu
      have hne_root : ∀ j < 4, ∀ k < 4,
          BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * heapSlot h u + 8 * j) ≠
            BitVec.ofNat 64 (COMMIT_ROOT_BASE + 8 * k) :=
        fun j hj k hk => bv64_ne_of_lt (by omega) (by omega) (by omega)
      exact (readBuffer_32_congr s5 s4 _ (by omega)
        (fun j hj => hframe5 _ (hne_root j hj))).trans (hheap4 h hh u hu)
    · intro i b hb
      have hi := i.isLt
      have ha_lt : COMMIT_SALT_BASE + 16 * i.val + b < 2 ^ 64 := by omega
      have hne_root : ∀ k < 4, BitVec.ofNat 64 (8 * ((COMMIT_SALT_BASE + 16 * i.val + b) / 8)) ≠
          BitVec.ofNat 64 (COMMIT_ROOT_BASE + 8 * k) := fun k hk =>
        bv64_ne_of_lt (by omega) (by omega) (by omega)
      exact (maskSaltByte_eq_of_getMem_eq s5 s4 b _ ha_lt (hframe5 _ hne_root)).trans (hsalts4 i b hb)

/-- Complete fixed-oracle execution theorem for `submission.run .commit message` (fast S1U1 image):
exact exit `.success`, cycles `3,600,799,760`, oracle calls `285,211,647`, and `HonestCommitted`
for `extractSalts raw`, as a deterministic function of the single RANDOM reply `raw`. -/
theorem commit_run_exists (oracle : Oracle) (message : Message) :
    ∃ execFn : BitVec (8 * COMMIT_SALT_BYTES) → Execution,
      oracle.run (submission.run .commit message) =
        (fun raw => (execFn raw, 285211647)) <$> ($ᵗ BitVec (8 * COMMIT_SALT_BYTES)) ∧
      ∀ raw,
        (execFn raw).exit = .success ∧
        (execFn raw).cycles = 3600799760 ∧
        (execFn raw).oracleCalls = 285211647 ∧
        HonestCommitted oracle.compression message (extractSalts raw) (execFn raw).state := by
  obtain ⟨sPro, hPro_run, hPro_pc, hx5, hx10, hx8, hx18, hRand_val, hRand_fetch, hRand_bytes,
    hmsg0, hzero0⟩ := fc_prologue_spec message
  have hsuffix : ∀ raw : BitVec (8 * COMMIT_SALT_BYTES),
      ∃ e : Execution,
        oracle.run (execute (submission.image .commit) 6999999989
          (writeBits sPro (sPro.getReg .x10) raw) true) = pure (e, 285211647) ∧
        e.exit = .success ∧ e.cycles = 3567245317 ∧ e.oracleCalls = 285211647 ∧
        HonestCommitted oracle.compression message (extractSalts raw) e.state := by
    intro raw
    obtain ⟨e, c, hrun, h1, h2, h3, h4, h5⟩ := fcR_suffix oracle message sPro hPro_pc hx10 hx8 hx18
      hmsg0 hzero0 raw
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
