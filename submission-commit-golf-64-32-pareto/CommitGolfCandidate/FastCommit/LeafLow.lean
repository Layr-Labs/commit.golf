import CommitGolfCandidate.FastCommit.Helpers

/-! Lane A, fast S1U1 commit: leaf blocks 1, 2, 8, leaf harden and leaf reduction.
Owner: A2. Every statement here is consumed by `LeafBody.lean` (A3): keep statements fixed; if one is
unprovable as stated, strengthen hypotheses only after agreeing with A3.

Leaf `u`, message base `M = COMMIT_MSG_BASE + 256 u` (`x8`), entry words `m w = wordOfEntry entry w`.
In-place MD: block `k ≥ 2` hashes `M + 8(3k-5) .. +64` and writes its CV to `M + 8(3k-2)`.
Models: a008ce36 `LeafSubroutineProof.leafCall0_spec` / `leafCall1_spec` / `leafCall7_spec`,
`SubroutineProofs.sub_harden4_spec` (same pattern, different addresses). -/

namespace CommitGolfCandidate
open CommitGolf CommitGolf.Riscv CommitGolf.ArtifactEncoding RiscvZkvm.Rv64 OracleComp OracleSpec

attribute [local irreducible] CommitGolf.Artifact.commitCode CommitGolf.Artifact.commitData

/-! ### Symbolic-execution helpers (A2; public so that the `a2_simp` macro works in importers) -/

theorem fcA2_se12 (k : Nat) (hk : k < 2048) :
    signExtend12 (BitVec.ofNat 12 k) = BitVec.ofNat 64 k := by
  have hlt : (BitVec.ofNat 12 k).toNat < 2048 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hk
  rw [signExtend12_of_lt_2048 _ hlt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem fcA2_getMem_setMem (s : MachineState) (a a' v : Word) :
    (s.setMem a v).getMem a' = if a' = a then v else s.getMem a' := by
  split_ifs with h
  · subst h; exact MachineState.getMem_setMem_eq
  · exact MachineState.getMem_setMem_ne h

theorem fcA2_ofNat_ne {a b : Nat} (ha : a < 18446744073709551616) (hb : b < 18446744073709551616)
    (h : a ≠ b) : (BitVec.ofNat 64 a = BitVec.ofNat 64 b) = False := by
  simp only [eq_iff_iff, iff_false]; exact bv64_ne_of_lt ha hb h

theorem fcA2_align (x y : Nat) (hx : x < 18446744073709551616) (hy : y = 8 * (x / 8)) :
    alignToDword (BitVec.ofNat 64 x) = BitVec.ofNat 64 y := by
  rw [hy]; exact alignToDword_ofNat x hx

theorem fcA2_boff (x k : Nat) (hx : x < 18446744073709551616) (hk : k = x % 8) :
    byteOffset (BitVec.ofNat 64 x) = k := by
  unfold byteOffset
  rw [hk, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    show (7#64).toNat = 2 ^ 3 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]

-- Symbolic execution simp set: unfold a concrete linear block and resolve register/memory reads.
open Lean Parser Tactic in
macro "a2_simp" "[" ts:simpLemma,* "]" loc:(location)? : tactic => `(tactic| simp (disch := omega) only [List.foldl_cons,
      List.foldl_nil, execInstrBr, MachineState.getReg_setPC, MachineState.getMem_setPC,
      MachineState.getMem_setReg, setMem_getReg, getReg_setReg_if, fcA2_getMem_setMem, fcA2_se12,
      c_ofNat_add, fcA2_ofNat_ne, reduceCtorEq, ↓reduceIte, eq_self_iff_true, ite_true, ite_false,
      setPC_pc, setReg_pc, setMem_pc, $ts,*] $(loc)?)

theorem fcA2_low56_shl (t : Nat) : Low56Zero (BitVec.ofNat 64 t <<< 56) := by
  unfold Low56Zero
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_zero]
  simp; omega

/-- One harden compression call reading `H = SCRATCH_IO` (tag `t` already in byte 63), writing `D ≤ H`. -/
theorem fcA2_hcall (oracle : Oracle) (w : Nat) (hw : w < 1031)
    (hdec : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨w, hw⟩) = some (.base .ECALL))
    (s : MachineState) (hpc : s.pc = fcPC w) (habi : FastABI s) (D t : Nat) (ht : t < 256)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 SCRATCH_IO) (hx12 : s.getReg .x12 = BitVec.ofNat 64 D)
    (hDa : D % 8 = 0) (hDb : D ≤ SCRATCH_IO) (y : Digest)
    (hy : ∀ j < 4, s.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = wordOf256 y j)
    (h4 : s.getMem (BitVec.ofNat 64 (SCRATCH_IO + 32)) = 0)
    (h5 : s.getMem (BitVec.ofNat 64 (SCRATCH_IO + 40)) = 0)
    (h6 : s.getMem (BitVec.ofNat 64 (SCRATCH_IO + 48)) = 0)
    (h7 : s.getMem (BitVec.ofNat 64 (SCRATCH_IO + 56)) = BitVec.ofNat 64 t <<< 56) :
    ∃ s', CommitSeg oracle 1 8 1 s s' ∧ s'.pc = fcPC (w + 1) ∧ (∀ r, s'.getReg r = s.getReg r) ∧
      (∀ j < 4, s'.getMem (BitVec.ofNat 64 (D + 8 * j)) =
        wordOf256 (oracle.compression (hardenInput y (BitVec.ofNat 8 t))) j) ∧
      s'.getMem (BitVec.ofNat 64 (SCRATCH_IO + 32)) = 0 ∧
      s'.getMem (BitVec.ofNat 64 (SCRATCH_IO + 40)) = 0 ∧
      s'.getMem (BitVec.ofNat 64 (SCRATCH_IO + 48)) = 0 ∧
      s'.getMem (BitVec.ofNat 64 (SCRATCH_IO + 56)) = BitVec.ofNat 64 t <<< 56 ∧
      (∀ addr, (∀ j < 4, addr ≠ BitVec.ofNat 64 (D + 8 * j)) → s'.getMem addr = s.getMem addr) := by
  have hHv : SCRATCH_IO = 17179869184 := rfl
  obtain ⟨s', seg, pc', reg', dst', fr'⟩ := CommitSeg.compress oracle hw hdec s hpc habi SCRATCH_IO D
    hx10 hx12 (by omega) (by unfold MEMORY_BYTES; omega) hDa (by unfold MEMORY_BYTES; omega)
  rw [fc_readBuffer64_harden s SCRATCH_IO (by omega) y t ht hy h4 h5 h6 h7] at dst'
  have hout : ∀ k, 32 ≤ k → k < 64 → ∀ j < 4,
      BitVec.ofNat 64 (SCRATCH_IO + k) ≠ BitVec.ofNat 64 (D + 8 * j) := fun k hk1 hk2 j hj =>
    bv64_ne_of_lt (by omega) (by omega) (by omega)
  refine ⟨s', seg, pc', reg', dst', ?_, ?_, ?_, ?_, fr'⟩
  · rw [fr' _ (hout 32 (by omega) (by omega))]; exact h4
  · rw [fr' _ (hout 40 (by omega) (by omega))]; exact h5
  · rw [fr' _ (hout 48 (by omega) (by omega))]; exact h6
  · rw [fr' _ (hout 56 (by omega) (by omega))]; exact h7

/-- Leaf block 1 (words 40..55: `fcB_l1pre`, ECALL 52, `fcB_l1post`; 16 steps, 23 cycles, 1 call).
Call 0 reads `M .. M+64` with words 5..7 temporarily replaced by salt lo, salt hi | idx lo, idx hi,
writes `y0` to words 1..4, then restores words 5..7. -/
theorem fc_leafBlock1_spec (oracle : Oracle) (i : Nat) (hi : i < 8) (u : Nat) (hu : u < LENGTH) (hiu : i ≤ u) (entry : Entry) (salt : Salt)
    (s : MachineState) (hpc : s.pc = fcPC (99 * i + 230)) (habi : FastABI s)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u - 256 * i))
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * u - 16 * i))
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 FC_MASK53)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 u <<< 56)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 (u / 256))
    (hmsg : ∀ w < 32, s.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * w)) = wordOfEntry entry w)
    (hsalt0 : s.getMem (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * u)) = salt.extractLsb' 0 64)
    (hsalt1 : s.getMem (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * u + 8)) &&& BitVec.ofNat 64 FC_MASK53 =
      (0#11) ++ salt.extractLsb' 64 53) :
    ∃ s', CommitSeg oracle 16 23 1 s s' ∧ s'.pc = fcPC (99 * i + 246) ∧
      (∀ j < 4, s'.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * (1 + j))) =
        wordOf256 (oracle.compression (leafCall0Input salt ⟨u, hu⟩ entry)) j) ∧
      (∀ w, 5 ≤ w → w < 32 →
        s'.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * w)) = wordOfEntry entry w) ∧
      (∀ r, r ∉ [.x10, .x12, .x26, .x27, .x28, .x29] → s'.getReg r = s.getReg r) ∧
      (∀ addr, (∀ j < 4, addr ≠ BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * (1 + j))) →
        s'.getMem addr = s.getMem addr) := by
  have hu' : u < 16777216 := hu
  generalize hM : COMMIT_MSG_BASE + 256 * u = M at hx8 hmsg ⊢
  have hMle : 256 * i ≤ M := by rw [← hM]; omega
  generalize hM0 : M - 256 * i = M0 at hx8
  have hn8 : ∀ k, BitVec.ofNat 64 (M0 + (256 * i + k)) = BitVec.ofNat 64 (M + k) :=
    fun k => by congr 1; omega
  have hn8z : BitVec.ofNat 64 (M0 + 256 * i) = BitVec.ofNat 64 M := by congr 1; omega
  generalize hS : COMMIT_SALT_BASE + 16 * u = S at hx18 hsalt0 hsalt1
  have hSle : 16 * i ≤ S := by rw [← hS]; omega
  generalize hS0 : S - 16 * i = S0 at hx18
  have hn18 : ∀ k, BitVec.ofNat 64 (S0 + (16 * i + k)) = BitVec.ofNat 64 (S + k) :=
    fun k => by congr 1; omega
  have hn18z : BitVec.ofNat 64 (S0 + 16 * i) = BitVec.ofNat 64 S := by congr 1; omega
  have hMa : M % 8 = 0 := by rw [← hM]; unfold COMMIT_MSG_BASE; omega
  have hMb : M + 256 ≤ 4294971392 := by rw [← hM]; unfold COMMIT_MSG_BASE; omega
  have hSa : S % 8 = 0 := by rw [← hS]; unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE; rw [len_eq]; omega
  have hSlo : 4294971424 ≤ S := by rw [← hS]; unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE; rw [len_eq]; omega
  have hShi : S + 16 ≤ 68719476736 := by
    rw [← hS]; unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE; rw [len_eq]; omega
  have e5 := hmsg 5 (by omega)
  have e6 := hmsg 6 (by omega)
  have e7 := hmsg 7 (by omega)
  simp only [Nat.reduceMul] at e5 e6 e7
  obtain ⟨s1, seg1, hs1, pc1⟩ := CommitSeg.linear' oracle (fcB_l1pre i) (fc_bm_l1pre i hi) (fcB_l1pre_facts i).2.1
    (by rw [(fcB_l1pre_facts i).1]; omega) s hpc (by
      apply memValid_foldl_of_preserved
      intro ins hins
      simp only [fcB_l1pre, List.mem_cons, List.not_mem_nil, or_false] at hins
      rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | (intro st; rfl)
        | (refine ⟨rfl, ?_⟩
           first
             | (rw [hx8, fcA2_se12 _ (by omega), c_ofNat_add]
                exact accessValid_8_of_aligned _ (by omega) (by unfold MEMORY_BYTES; omega))
             | (rw [hx18, fcA2_se12 _ (by omega), c_ofNat_add]
                exact accessValid_8_of_aligned _ (by omega) (by unfold MEMORY_BYTES; omega))))
  rw [(fcB_l1pre_facts i).1, (fcB_l1pre_facts i).2.2] at seg1
  a2_simp [fcB_l1pre, hx8, hx18, hx19, hx20, hx24, Nat.add_zero, e5, e6, e7, hsalt0, hsalt1, hn8, hn8z, hn18, hn18z] at hs1
  have r1 : ∀ r, r ∉ [.x10, .x12, .x26, .x27, .x28, .x29] → s1.getReg r = s.getReg r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [hs1]; a2_simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2]
  have m1 : ∀ a, a ≠ BitVec.ofNat 64 (M + 40) → a ≠ BitVec.ofNat 64 (M + 48) →
      a ≠ BitVec.ofNat 64 (M + 56) → s1.getMem a = s.getMem a := by
    intro a ha5 ha6 ha7; rw [hs1]; a2_simp [ha5, ha6, ha7]
  have abi1 : FastABI s1 := by
    obtain ⟨a, b, c⟩ := habi
    exact ⟨(r1 _ (by decide)).trans a, (r1 _ (by decide)).trans b, (r1 _ (by decide)).trans c⟩
  have x10_1 : s1.getReg .x10 = BitVec.ofNat 64 M := by rw [hs1]; a2_simp []
  have x12_1 : s1.getReg .x12 = BitVec.ofNat 64 (M + 8) := by rw [hs1]; a2_simp []
  have x26_1 : s1.getReg .x26 = wordOfEntry entry 5 := by rw [hs1]; a2_simp []
  have x27_1 : s1.getReg .x27 = wordOfEntry entry 6 := by rw [hs1]; a2_simp []
  have x28_1 : s1.getReg .x28 = wordOfEntry entry 7 := by rw [hs1]; a2_simp []
  obtain ⟨s2, seg2, pc2, reg2, dst2, fr2⟩ := CommitSeg.compress oracle (by omega) (fc_dec_52 i hi) s1
    (by rw [pc1, (fcB_l1pre_facts i).1]) abi1 M (M + 8) x10_1 x12_1 hMa
    (by unfold MEMORY_BYTES; omega) (by omega) (by unfold MEMORY_BYTES; omega)
  have hin : readBuffer s1 M 64 = leafCall0Input salt ⟨u, hu⟩ entry := by
    apply fc_leafCall0_input s1 u hu entry salt M hMa
    · intro w hw
      rw [m1 _ (bv64_ne_of_lt (by omega) (by omega) (by omega))
        (bv64_ne_of_lt (by omega) (by omega) (by omega)) (bv64_ne_of_lt (by omega) (by omega) (by omega))]
      exact hmsg w (by omega)
    · rw [hs1]; a2_simp []
    · rw [hs1]; a2_simp []
    · rw [hs1]; a2_simp []
  rw [hin] at dst2
  have x8_2 : s2.getReg .x8 = BitVec.ofNat 64 M0 := (reg2 _).trans ((r1 _ (by decide)).trans hx8)
  obtain ⟨s3, seg3, hs3, pc3⟩ := CommitSeg.linear' oracle (fcB_l1post i) (fc_bm_l1post i hi) (fcB_l1post_facts i).2.1
    (by rw [(fcB_l1post_facts i).1]; omega) s2 pc2 (by
      apply memValid_foldl_of_preserved
      intro ins hins
      simp only [fcB_l1post, List.mem_cons, List.not_mem_nil, or_false] at hins
      rcases hins with rfl | rfl | rfl
      all_goals
        refine ⟨rfl, ?_⟩
        rw [x8_2, fcA2_se12 _ (by omega), c_ofNat_add]
        exact accessValid_8_of_aligned _ (by omega) (by unfold MEMORY_BYTES; omega))
  rw [(fcB_l1post_facts i).1, (fcB_l1post_facts i).2.2] at seg3
  a2_simp [fcB_l1post, x8_2, reg2, x26_1, x27_1, x28_1, hn8, hn8z] at hs3
  have r3 : ∀ r, s3.getReg r = s2.getReg r := by intro r; rw [hs3]; a2_simp []
  refine ⟨s3, (seg1.trans seg2).trans seg3, pc3, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [hs3]; a2_simp []
    rw [show M + 8 * (1 + j) = M + 8 + 8 * j by omega]; exact dst2 j hj
  · intro w hw1 hw2
    rcases (by omega : w = 5 ∨ w = 6 ∨ w = 7 ∨ 8 ≤ w) with rfl | rfl | rfl | hw8
    · rw [hs3]; a2_simp []
    · rw [hs3]; a2_simp []
    · rw [hs3]; a2_simp []
    · rw [hs3]; a2_simp []
      rw [fr2 _ (fun j hj => bv64_ne_of_lt (by omega) (by omega) (by omega)),
        m1 _ (bv64_ne_of_lt (by omega) (by omega) (by omega))
          (bv64_ne_of_lt (by omega) (by omega) (by omega)) (bv64_ne_of_lt (by omega) (by omega) (by omega))]
      exact hmsg w hw2
  · intro r hr
    rw [r3, reg2]; exact r1 r hr
  · intro addr hout
    by_cases ha5 : addr = BitVec.ofNat 64 (M + 40)
    · subst ha5; rw [hs3]; a2_simp []; exact e5.symm
    by_cases ha6 : addr = BitVec.ofNat 64 (M + 48)
    · subst ha6; rw [hs3]; a2_simp []; exact e6.symm
    by_cases ha7 : addr = BitVec.ofNat 64 (M + 56)
    · subst ha7; rw [hs3]; a2_simp []; exact e7.symm
    rw [hs3]; a2_simp [ha5, ha6, ha7]
    rw [fr2 _ (fun j hj h => hout j hj (by rw [h, show M + 8 + 8 * j = M + 8 * (1 + j) by omega])),
      m1 _ ha5 ha6 ha7]


/-- Leaf block 2 (words 56..63: `fcB_l2pre`, ECALL 62, `fcB_l2post`; 8 steps, 15 cycles, 1 call).
Call 1 reads words 1..8 (`y0`, `m5..m7`, word 8 := `m26` tagged 1), writes `y1` to words 4..7,
restores word 8; leaves `x26 = m26`. -/
theorem fc_leafBlock2_spec (oracle : Oracle) (i : Nat) (hi : i < 8) (u : Nat) (hu : u < LENGTH) (hiu : i ≤ u) (entry : Entry) (y0 : Digest)
    (s : MachineState) (hpc : s.pc = fcPC (99 * i + 246)) (habi : FastABI s)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u - 256 * i))
    (hx1 : s.getReg .x1 = BitVec.ofNat 64 1)
    (hcv : ∀ j < 4, s.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * (1 + j))) = wordOf256 y0 j)
    (hmsg : ∀ w, 5 ≤ w → w < 32 →
      s.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * w)) = wordOfEntry entry w) :
    ∃ s', CommitSeg oracle 8 15 1 s s' ∧ s'.pc = fcPC (99 * i + 254) ∧
      (∀ j < 4, s'.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * (4 + j))) =
        wordOf256 (oracle.compression (leafCallJInput y0 entry 1)) j) ∧
      (∀ w, 8 ≤ w → w < 32 →
        s'.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * w)) = wordOfEntry entry w) ∧
      s'.getReg .x26 = wordOfEntry entry 26 ∧
      (∀ r, r ∉ [.x10, .x12, .x26, .x29] → s'.getReg r = s.getReg r) ∧
      (∀ addr, (∀ j < 4, addr ≠ BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * (4 + j))) →
        s'.getMem addr = s.getMem addr) := by
  have hu' : u < 16777216 := hu
  generalize hM : COMMIT_MSG_BASE + 256 * u = M at hx8 hcv hmsg ⊢
  have hMle : 256 * i ≤ M := by rw [← hM]; omega
  generalize hM0 : M - 256 * i = M0 at hx8
  have hn8 : ∀ k, BitVec.ofNat 64 (M0 + (256 * i + k)) = BitVec.ofNat 64 (M + k) :=
    fun k => by congr 1; omega
  have hn8z : BitVec.ofNat 64 (M0 + 256 * i) = BitVec.ofNat 64 M := by congr 1; omega
  have hMa : M % 8 = 0 := by rw [← hM]; unfold COMMIT_MSG_BASE; omega
  have hMb : M + 256 ≤ 4294971392 := by rw [← hM]; unfold COMMIT_MSG_BASE; omega
  have hal71 : alignToDword (BitVec.ofNat 64 (M + 71)) = BitVec.ofNat 64 (M + 64) :=
    fcA2_align _ _ (by omega) (by omega)
  have hbo71 : byteOffset (BitVec.ofNat 64 (M + 71)) = 7 := fcA2_boff _ _ (by omega) (by omega)
  have e8 := hmsg 8 (by omega) (by omega)
  have e26 := hmsg 26 (by omega) (by omega)
  simp only [Nat.reduceMul] at e8 e26
  obtain ⟨s1, seg1, hs1, pc1⟩ := CommitSeg.linear' oracle (fcB_l2pre i) (fc_bm_l2pre i hi) (fcB_l2pre_facts i).2.1
    (by rw [(fcB_l2pre_facts i).1]; omega) s hpc (by
      apply memValid_foldl_of_preserved
      intro ins hins
      simp only [fcB_l2pre, List.mem_cons, List.not_mem_nil, or_false] at hins
      rcases hins with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | (intro st; rfl)
        | (refine ⟨rfl, ?_⟩
           rw [hx8, fcA2_se12 _ (by omega), c_ofNat_add]
           first
             | exact accessValid_8_of_aligned _ (by omega) (by unfold MEMORY_BYTES; omega)
             | exact accessValid_1_of_lt _ (by unfold MEMORY_BYTES; omega)))
  rw [(fcB_l2pre_facts i).1, (fcB_l2pre_facts i).2.2] at seg1
  a2_simp [fcB_l2pre, MachineState.setByte, hx8, hx1, hal71, hbo71, e8, e26, fc_tail1, hn8, hn8z] at hs1
  have r1 : ∀ r, r ∉ [.x10, .x12, .x26, .x29] → s1.getReg r = s.getReg r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [hs1]; a2_simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
  have m1 : ∀ a, a ≠ BitVec.ofNat 64 (M + 64) → s1.getMem a = s.getMem a := by
    intro a ha; rw [hs1]; a2_simp [ha]
  have abi1 : FastABI s1 := by
    obtain ⟨a, b, c⟩ := habi
    exact ⟨(r1 _ (by decide)).trans a, (r1 _ (by decide)).trans b, (r1 _ (by decide)).trans c⟩
  have x10_1 : s1.getReg .x10 = BitVec.ofNat 64 (M + 8) := by rw [hs1]; a2_simp []
  have x12_1 : s1.getReg .x12 = BitVec.ofNat 64 (M + 32) := by rw [hs1]; a2_simp []
  have x26_1 : s1.getReg .x26 = wordOfEntry entry 26 := by rw [hs1]; a2_simp []
  have x29_1 : s1.getReg .x29 = wordOfEntry entry 8 := by rw [hs1]; a2_simp []
  obtain ⟨s2, seg2, pc2, reg2, dst2, fr2⟩ := CommitSeg.compress oracle (by omega) (fc_dec_62 i hi) s1
    (by rw [pc1, (fcB_l2pre_facts i).1]) abi1 (M + 8) (M + 32) x10_1 x12_1 (by omega)
    (by unfold MEMORY_BYTES; omega) (by omega) (by unfold MEMORY_BYTES; omega)
  have hin : readBuffer s1 (M + 8) 64 = leafCallJInput y0 entry 1 := by
    rw [fc_readBuffer64_cv s1 (M + 8) (by omega) y0 (fun j hj => by
      have h := hcv j hj
      rw [show M + 8 * (1 + j) = M + 8 + 8 * j by omega] at h
      rw [m1 _ (bv64_ne_of_lt (by omega) (by omega) (by omega))]; exact h)]
    rw [show M + 8 + 32 = M + 40 by omega, show M + 8 + 40 = M + 48 by omega,
      show M + 8 + 48 = M + 56 by omega, show M + 8 + 56 = M + 64 by omega]
    have e5 := hmsg 5 (by omega) (by omega)
    have e6 := hmsg 6 (by omega) (by omega)
    have e7 := hmsg 7 (by omega) (by omega)
    simp only [Nat.reduceMul] at e5 e6 e7
    rw [hs1]; a2_simp [e5, e6, e7]
    rfl
  rw [hin] at dst2
  have x8_2 : s2.getReg .x8 = BitVec.ofNat 64 M0 := (reg2 _).trans ((r1 _ (by decide)).trans hx8)
  obtain ⟨s3, seg3, hs3, pc3⟩ := CommitSeg.linear' oracle (fcB_l2post i) (fc_bm_l2post i hi) (fcB_l2post_facts i).2.1
    (by rw [(fcB_l2post_facts i).1]; omega) s2 pc2 (by
      apply memValid_foldl_of_preserved
      intro ins hins
      simp only [fcB_l2post, List.mem_cons, List.not_mem_nil, or_false] at hins
      subst hins
      refine ⟨rfl, ?_⟩
      rw [x8_2, fcA2_se12 _ (by omega), c_ofNat_add]
      exact accessValid_8_of_aligned _ (by omega) (by unfold MEMORY_BYTES; omega))
  rw [(fcB_l2post_facts i).1, (fcB_l2post_facts i).2.2] at seg3
  a2_simp [fcB_l2post, x8_2, reg2, x29_1, hn8, hn8z] at hs3
  have r3 : ∀ r, s3.getReg r = s2.getReg r := by intro r; rw [hs3]; a2_simp []
  have hdst : ∀ j < 4, ∀ a, a = BitVec.ofNat 64 (M + 8 * (4 + j)) → a = BitVec.ofNat 64 (M + 32 + 8 * j) :=
    fun j _ a ha => by rw [ha, show M + 8 * (4 + j) = M + 32 + 8 * j by omega]
  refine ⟨s3, (seg1.trans seg2).trans seg3, pc3, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [hs3]; a2_simp []
    rw [show M + 8 * (4 + j) = M + 32 + 8 * j by omega]; exact dst2 j hj
  · intro w hw1 hw2
    by_cases hw8 : w = 8
    · subst hw8; rw [hs3]; a2_simp []
    · rw [hs3]; a2_simp []
      rw [fr2 _ (fun j hj => bv64_ne_of_lt (by omega) (by omega) (by omega)),
        m1 _ (bv64_ne_of_lt (by omega) (by omega) (by omega))]
      exact hmsg w (by omega) hw2
  · rw [r3, reg2]; exact x26_1
  · intro r hr
    rw [r3, reg2]; exact r1 r (by simpa using hr)
  · intro addr hout
    by_cases ha : addr = BitVec.ofNat 64 (M + 64)
    · subst ha; rw [hs3]; a2_simp []; exact e8.symm
    · rw [hs3]; a2_simp [ha]
      rw [fr2 _ (fun j hj h => hout j hj (by rw [h, show M + 32 + 8 * j = M + 8 * (4 + j) by omega])),
        m1 _ ha]


/-- Leaf block 8 (words 119..124: `fcB_l8pre`, ECALL 124; 6 steps, 13 cycles, 1 call).
Word 26 := `m31 >>> 16` tagged 7 (not restored), call 7 reads words 19..26 (`y6`, `m23..m25`, tail)
and writes `y7` to `H = SCRATCH_IO`. -/
theorem fc_leafBlock8_spec (oracle : Oracle) (i : Nat) (hi : i < 8) (u : Nat) (hu : u < LENGTH) (hiu : i ≤ u) (entry : Entry) (y6 : Digest)
    (s : MachineState) (hpc : s.pc = fcPC (99 * i + 309)) (habi : FastABI s)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u - 256 * i))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 7)
    (hprev : s.getReg .x27 = wordOfEntry entry 31)
    (hcv : ∀ j < 4, s.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * (19 + j))) = wordOf256 y6 j)
    (hmsg : ∀ w, 23 ≤ w → w < 32 →
      s.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * w)) = wordOfEntry entry w) :
    ∃ s', CommitSeg oracle 6 13 1 s s' ∧ s'.pc = fcPC (99 * i + 315) ∧
      (∀ j < 4, s'.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) =
        wordOf256 (oracle.compression (leafCallJInput y6 entry 7)) j) ∧
      s'.getReg .x12 = BitVec.ofNat 64 SCRATCH_IO ∧
      (∀ r, r ∉ [.x10, .x12, .x30] → s'.getReg r = s.getReg r) ∧
      (∀ addr, (∀ j < 4, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) →
        addr ≠ BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * 26) →
        s'.getMem addr = s.getMem addr) := by
  have hu' : u < 16777216 := hu
  have hHv : SCRATCH_IO = 17179869184 := rfl
  generalize hM : COMMIT_MSG_BASE + 256 * u = M at hx8 hcv hmsg ⊢
  have hMle : 256 * i ≤ M := by rw [← hM]; omega
  generalize hM0 : M - 256 * i = M0 at hx8
  have hn8 : ∀ k, BitVec.ofNat 64 (M0 + (256 * i + k)) = BitVec.ofNat 64 (M + k) :=
    fun k => by congr 1; omega
  have hn8z : BitVec.ofNat 64 (M0 + 256 * i) = BitVec.ofNat 64 M := by congr 1; omega
  have hMa : M % 8 = 0 := by rw [← hM]; unfold COMMIT_MSG_BASE; omega
  have hMb : M + 256 ≤ 4294971392 := by rw [← hM]; unfold COMMIT_MSG_BASE; omega
  have hal215 : alignToDword (BitVec.ofNat 64 (M + 215)) = BitVec.ofNat 64 (M + 208) :=
    fcA2_align _ _ (by omega) (by omega)
  have hbo215 : byteOffset (BitVec.ofNat 64 (M + 215)) = 7 := fcA2_boff _ _ (by omega) (by omega)
  obtain ⟨s1, seg1, hs1, pc1⟩ := CommitSeg.linear' oracle (fcB_l8pre i) (fc_bm_l8pre i hi) (fcB_l8pre_facts i).2.1
    (by rw [(fcB_l8pre_facts i).1]; omega) s hpc (by
      apply memValid_foldl_of_preserved
      intro ins hins
      simp only [fcB_l8pre, List.mem_cons, List.not_mem_nil, or_false] at hins
      rcases hins with rfl | rfl | rfl | rfl | rfl
      all_goals first
        | (intro st; rfl)
        | (refine ⟨rfl, ?_⟩
           rw [hx8, fcA2_se12 _ (by omega), c_ofNat_add]
           first
             | exact accessValid_8_of_aligned _ (by omega) (by unfold MEMORY_BYTES; omega)
             | exact accessValid_1_of_lt _ (by unfold MEMORY_BYTES; omega)))
  rw [(fcB_l8pre_facts i).1, (fcB_l8pre_facts i).2.2] at seg1
  a2_simp [fcB_l8pre, MachineState.setByte, hx8, hx9, hx21, hprev, hal215, hbo215, Nat.add_zero,
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, fc_tail7, hn8, hn8z] at hs1
  have r1 : ∀ r, r ∉ [.x10, .x12, .x30] → s1.getReg r = s.getReg r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [hs1]; a2_simp [hr.1, hr.2.1, hr.2.2]
  have m1 : ∀ a, a ≠ BitVec.ofNat 64 (M + 208) → s1.getMem a = s.getMem a := by
    intro a ha; rw [hs1]; a2_simp [ha]
  have abi1 : FastABI s1 := by
    obtain ⟨a, b, c⟩ := habi
    exact ⟨(r1 _ (by decide)).trans a, (r1 _ (by decide)).trans b, (r1 _ (by decide)).trans c⟩
  have x10_1 : s1.getReg .x10 = BitVec.ofNat 64 (M + 152) := by rw [hs1]; a2_simp []
  have x12_1 : s1.getReg .x12 = BitVec.ofNat 64 SCRATCH_IO := by rw [hs1]; a2_simp []
  obtain ⟨s2, seg2, pc2, reg2, dst2, fr2⟩ := CommitSeg.compress oracle (by omega) (fc_dec_124 i hi) s1
    (by rw [pc1, (fcB_l8pre_facts i).1]) abi1 (M + 152) SCRATCH_IO x10_1 x12_1 (by omega)
    (by unfold MEMORY_BYTES; omega) (by omega) (by unfold MEMORY_BYTES; omega)
  have hin : readBuffer s1 (M + 152) 64 = leafCallJInput y6 entry 7 := by
    rw [fc_readBuffer64_cv s1 (M + 152) (by omega) y6 (fun j hj => by
      have h := hcv j hj
      rw [show M + 8 * (19 + j) = M + 152 + 8 * j by omega] at h
      rw [m1 _ (bv64_ne_of_lt (by omega) (by omega) (by omega))]; exact h)]
    rw [show M + 152 + 32 = M + 184 by omega, show M + 152 + 40 = M + 192 by omega,
      show M + 152 + 48 = M + 200 by omega, show M + 152 + 56 = M + 208 by omega]
    have e23 := hmsg 23 (by omega) (by omega)
    have e24 := hmsg 24 (by omega) (by omega)
    have e25 := hmsg 25 (by omega) (by omega)
    simp only [Nat.reduceMul] at e23 e24 e25
    rw [hs1]; a2_simp [e23, e24, e25]
    rfl
  rw [hin] at dst2
  refine ⟨s2, seg1.trans seg2, pc2, dst2, (reg2 _).trans x12_1, fun r hr => (reg2 r).trans (r1 r hr), ?_⟩
  intro addr hH h208
  rw [fr2 _ hH, m1 _ h208]


/-- Leaf harden (words 125..134: `fcB_h0`, E127, `fcB_h1`, E129, `fcB_h2`, E131, `fcB_h3`, E134;
10 steps, 38 cycles, 4 calls). In place at `H`: `sb tag, 63(H)` then call `H -> H` three times
(tags 32, 33, 34), the fourth call (tag 35) writes the leaf heap slot `x23`. -/
theorem fc_leafHarden_spec (oracle : Oracle) (i : Nat) (hi : i < 8) (u : Nat) (hu : u < LENGTH) (hiu : i ≤ u) (y : Digest)
    (s : MachineState) (hpc : s.pc = fcPC (99 * i + 315)) (habi : FastABI s)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 SCRATCH_IO)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 (COMMIT_LEAF_BASE + 32 * u - 32 * i))
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 32) (hx15 : s.getReg .x15 = BitVec.ofNat 64 33)
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 34) (hx17 : s.getReg .x17 = BitVec.ofNat 64 35)
    (hy : ∀ j < 4, s.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = wordOf256 y j)
    (hH : ZeroUpper s SCRATCH_IO) :
    ∃ s', CommitSeg oracle 10 38 4 s s' ∧ s'.pc = fcPC (99 * i + 325) ∧
      (∀ j < 4, s'.getMem (BitVec.ofNat 64 (COMMIT_LEAF_BASE + 32 * u + 8 * j)) =
        wordOf256 (harden4Raw oracle.compression y 32) j) ∧
      ZeroUpper s' SCRATCH_IO ∧
      (∀ r, r ∉ [.x10, .x12] → s'.getReg r = s.getReg r) ∧
      (∀ addr, (∀ j < 4, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) →
        addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 56) →
        (∀ j < 4, addr ≠ BitVec.ofNat 64 (COMMIT_LEAF_BASE + 32 * u + 8 * j)) →
        s'.getMem addr = s.getMem addr) := by
  have hu' : u < 16777216 := hu
  have hHv : SCRATCH_IO = 17179869184 := rfl
  generalize hL : COMMIT_LEAF_BASE + 32 * u = L at hx23 ⊢
  have hLle : 32 * i ≤ L := by rw [← hL]; omega
  generalize hL0 : L - 32 * i = L0 at hx23
  have hn23 : ∀ k, BitVec.ofNat 64 (L0 + (32 * i + k)) = BitVec.ofNat 64 (L + k) :=
    fun k => by congr 1; omega
  have hn23z : BitVec.ofNat 64 (L0 + 32 * i) = BitVec.ofNat 64 L := by congr 1; omega
  have hLa : L % 8 = 0 := by
    rw [← hL]; unfold COMMIT_LEAF_BASE COMMIT_TRAP_BASE; rw [len_eq]; omega
  have hLb : L + 32 ≤ 17179869184 := by
    rw [← hL]; unfold COMMIT_LEAF_BASE COMMIT_TRAP_BASE; rw [len_eq]; omega
  obtain ⟨hz4, hz5, hz6, hz7⟩ := hH
  have hal63 : alignToDword (BitVec.ofNat 64 (SCRATCH_IO + 63)) = BitVec.ofNat 64 (SCRATCH_IO + 56) :=
    fcA2_align _ _ (by omega) (by omega)
  have hbo63 : byteOffset (BitVec.ofNat 64 (SCRATCH_IO + 63)) = 7 := fcA2_boff _ _ (by omega) (by omega)
  have hvalSB : ∀ (st : MachineState) (r : Reg), st.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO →
      accessValid (st.getReg .x21 + signExtend12 63#12) 1 = true := fun st r h => by
    rw [h, fcA2_se12 63 (by omega), c_ofNat_add]
    exact accessValid_1_of_lt _ (by unfold MEMORY_BYTES; omega)
  -- block h0: a0 := H, H[63] := 32
  obtain ⟨s1, seg1, hs1, pc1⟩ := CommitSeg.linear' oracle (fcB_h0 i) (fc_bm_h0 i hi) (fcB_h0_facts i).2.1
    (by rw [(fcB_h0_facts i).1]; omega) s hpc (by
      apply memValid_foldl_of_preserved
      intro ins hins
      simp only [fcB_h0, List.mem_cons, List.not_mem_nil, or_false] at hins
      rcases hins with rfl | rfl
      · intro st; rfl
      · exact ⟨rfl, hvalSB s .x14 hx21⟩)
  rw [(fcB_h0_facts i).1, (fcB_h0_facts i).2.2] at seg1
  a2_simp [fcB_h0, MachineState.setByte, hx21, hx14, hal63, hbo63, Nat.add_zero,
    fc_replaceByte7_tag _ 32 (by omega) hz7] at hs1
  have hne56 : ∀ k, k < 56 → BitVec.ofNat 64 (SCRATCH_IO + k) ≠ BitVec.ofNat 64 (SCRATCH_IO + 56) :=
    fun k hk => bv64_ne_of_lt (by omega) (by omega) (by omega)
  have r1 : ∀ r, r ≠ .x10 → s1.getReg r = s.getReg r := by intro r hr; rw [hs1]; a2_simp [hr]
  have x10_1 : s1.getReg .x10 = BitVec.ofNat 64 SCRATCH_IO := by rw [hs1]; a2_simp [Nat.add_zero]
  have m1 : ∀ a, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 56) → s1.getMem a = s.getMem a := by
    intro a ha; rw [hs1]; a2_simp [ha]
  have t1 : s1.getMem (BitVec.ofNat 64 (SCRATCH_IO + 56)) = BitVec.ofNat 64 32 <<< 56 := by
    rw [hs1]; a2_simp []
  have abi1 : FastABI s1 := by
    obtain ⟨a, b, c⟩ := habi
    exact ⟨(r1 _ (by decide)).trans a, (r1 _ (by decide)).trans b, (r1 _ (by decide)).trans c⟩
  obtain ⟨s2, seg2, pc2, reg2, dst2, z4_2, z5_2, z6_2, t2, fr2⟩ := fcA2_hcall oracle (99 * i + 317) (by omega)
    (fc_dec_127 i hi) s1 (by rw [pc1, (fcB_h0_facts i).1]) abi1 SCRATCH_IO 32 (by decide) x10_1
    ((r1 _ (by decide)).trans hx12) (by omega) (le_refl _) y
    (fun j hj => by rw [m1 _ (hne56 (8 * j) (by omega))]; exact hy j hj)
    (by rw [m1 _ (hne56 32 (by omega))]; exact hz4) (by rw [m1 _ (hne56 40 (by omega))]; exact hz5)
    (by rw [m1 _ (hne56 48 (by omega))]; exact hz6) t1
  -- block h1: H[63] := 33
  have x21_2 : s2.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO := (reg2 _).trans ((r1 _ (by decide)).trans hx21)
  obtain ⟨s3, seg3, hs3, pc3⟩ := CommitSeg.linear' oracle (fcB_h1 i) (fc_bm_h1 i hi) (fcB_h1_facts i).2.1
    (by rw [(fcB_h1_facts i).1]; omega) s2 pc2 (by
      apply memValid_foldl_of_preserved
      intro ins hins
      simp only [fcB_h1, List.mem_cons, List.not_mem_nil, or_false] at hins
      subst hins
      exact ⟨rfl, hvalSB s2 .x15 x21_2⟩)
  rw [(fcB_h1_facts i).1, (fcB_h1_facts i).2.2] at seg3
  have x15_2 : s2.getReg .x15 = BitVec.ofNat 64 33 := (reg2 _).trans ((r1 _ (by decide)).trans hx15)
  a2_simp [fcB_h1, MachineState.setByte, x21_2, x15_2, hal63, hbo63, t2,
    fc_replaceByte7_tag _ 33 (by omega) (fcA2_low56_shl 32)] at hs3
  have r3 : ∀ r, s3.getReg r = s2.getReg r := by intro r; rw [hs3]; a2_simp []
  have m3 : ∀ a, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 56) → s3.getMem a = s2.getMem a := by
    intro a ha; rw [hs3]; a2_simp [ha]
  have t3 : s3.getMem (BitVec.ofNat 64 (SCRATCH_IO + 56)) = BitVec.ofNat 64 33 <<< 56 := by
    rw [hs3]; a2_simp []
  have abi3 : FastABI s3 := by
    obtain ⟨a, b, c⟩ := abi1
    exact ⟨(r3 _).trans ((reg2 _).trans a), (r3 _).trans ((reg2 _).trans b), (r3 _).trans ((reg2 _).trans c)⟩
  obtain ⟨s4, seg4, pc4, reg4, dst4, z4_4, z5_4, z6_4, t4, fr4⟩ := fcA2_hcall oracle (99 * i + 319) (by omega)
    (fc_dec_129 i hi) s3 (by rw [pc3, (fcB_h1_facts i).1]) abi3 SCRATCH_IO 33 (by decide)
    ((r3 _).trans ((reg2 _).trans x10_1)) ((r3 _).trans ((reg2 _).trans ((r1 _ (by decide)).trans hx12)))
    (by omega) (le_refl _) _
    (fun j hj => by rw [m3 _ (hne56 (8 * j) (by omega))]; exact dst2 j hj)
    (by rw [m3 _ (hne56 32 (by omega))]; exact z4_2) (by rw [m3 _ (hne56 40 (by omega))]; exact z5_2)
    (by rw [m3 _ (hne56 48 (by omega))]; exact z6_2) t3
  -- block h2: H[63] := 34
  have x21_4 : s4.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO := (reg4 _).trans ((r3 _).trans x21_2)
  obtain ⟨s5, seg5, hs5, pc5⟩ := CommitSeg.linear' oracle (fcB_h2 i) (fc_bm_h2 i hi) (fcB_h2_facts i).2.1
    (by rw [(fcB_h2_facts i).1]; omega) s4 pc4 (by
      apply memValid_foldl_of_preserved
      intro ins hins
      simp only [fcB_h2, List.mem_cons, List.not_mem_nil, or_false] at hins
      subst hins
      exact ⟨rfl, hvalSB s4 .x16 x21_4⟩)
  rw [(fcB_h2_facts i).1, (fcB_h2_facts i).2.2] at seg5
  have x16_4 : s4.getReg .x16 = BitVec.ofNat 64 34 :=
    (reg4 _).trans ((r3 _).trans ((reg2 _).trans ((r1 _ (by decide)).trans hx16)))
  a2_simp [fcB_h2, MachineState.setByte, x21_4, x16_4, hal63, hbo63, t4,
    fc_replaceByte7_tag _ 34 (by omega) (fcA2_low56_shl 33)] at hs5
  have r5 : ∀ r, s5.getReg r = s4.getReg r := by intro r; rw [hs5]; a2_simp []
  have m5 : ∀ a, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 56) → s5.getMem a = s4.getMem a := by
    intro a ha; rw [hs5]; a2_simp [ha]
  have t5 : s5.getMem (BitVec.ofNat 64 (SCRATCH_IO + 56)) = BitVec.ofNat 64 34 <<< 56 := by
    rw [hs5]; a2_simp []
  have abi5 : FastABI s5 := by
    obtain ⟨a, b, c⟩ := abi3
    exact ⟨(r5 _).trans ((reg4 _).trans a), (r5 _).trans ((reg4 _).trans b), (r5 _).trans ((reg4 _).trans c)⟩
  obtain ⟨s6, seg6, pc6, reg6, dst6, z4_6, z5_6, z6_6, t6, fr6⟩ := fcA2_hcall oracle (99 * i + 321) (by omega)
    (fc_dec_131 i hi) s5 (by rw [pc5, (fcB_h2_facts i).1]) abi5 SCRATCH_IO 34 (by decide)
    ((r5 _).trans ((reg4 _).trans ((r3 _).trans ((reg2 _).trans x10_1))))
    ((r5 _).trans ((reg4 _).trans ((r3 _).trans ((reg2 _).trans ((r1 _ (by decide)).trans hx12)))))
    (by omega) (le_refl _) _
    (fun j hj => by rw [m5 _ (hne56 (8 * j) (by omega))]; exact dst4 j hj)
    (by rw [m5 _ (hne56 32 (by omega))]; exact z4_4) (by rw [m5 _ (hne56 40 (by omega))]; exact z5_4)
    (by rw [m5 _ (hne56 48 (by omega))]; exact z6_4) t5
  -- block h3: H[63] := 35, a2 := leaf slot
  have x21_6 : s6.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO := (reg6 _).trans ((r5 _).trans x21_4)
  have x23_6 : s6.getReg .x23 = BitVec.ofNat 64 L0 :=
    (reg6 _).trans ((r5 _).trans ((reg4 _).trans ((r3 _).trans ((reg2 _).trans ((r1 _ (by decide)).trans hx23)))))
  obtain ⟨s7, seg7, hs7, pc7⟩ := CommitSeg.linear' oracle (fcB_h3 i) (fc_bm_h3 i hi) (fcB_h3_facts i).2.1
    (by rw [(fcB_h3_facts i).1]; omega) s6 pc6 (by
      apply memValid_foldl_of_preserved
      intro ins hins
      simp only [fcB_h3, List.mem_cons, List.not_mem_nil, or_false] at hins
      rcases hins with rfl | rfl
      · exact ⟨rfl, hvalSB s6 .x17 x21_6⟩
      · intro st; rfl)
  rw [(fcB_h3_facts i).1, (fcB_h3_facts i).2.2] at seg7
  have x17_6 : s6.getReg .x17 = BitVec.ofNat 64 35 :=
    (reg6 _).trans ((r5 _).trans ((reg4 _).trans ((r3 _).trans ((reg2 _).trans ((r1 _ (by decide)).trans hx17)))))
  a2_simp [fcB_h3, MachineState.setByte, x21_6, x17_6, x23_6, hal63, hbo63, t6, Nat.add_zero,
    fc_replaceByte7_tag _ 35 (by omega) (fcA2_low56_shl 34), hn23, hn23z] at hs7
  have r7 : ∀ r, r ≠ .x12 → s7.getReg r = s6.getReg r := by intro r hr; rw [hs7]; a2_simp [hr]
  have x12_7 : s7.getReg .x12 = BitVec.ofNat 64 L := by rw [hs7]; a2_simp []
  have m7 : ∀ a, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 56) → s7.getMem a = s6.getMem a := by
    intro a ha; rw [hs7]; a2_simp [ha]
  have t7 : s7.getMem (BitVec.ofNat 64 (SCRATCH_IO + 56)) = BitVec.ofNat 64 35 <<< 56 := by
    rw [hs7]; a2_simp []
  have abi7 : FastABI s7 := by
    obtain ⟨a, b, c⟩ := abi5
    exact ⟨(r7 _ (by decide)).trans ((reg6 _).trans a), (r7 _ (by decide)).trans ((reg6 _).trans b),
      (r7 _ (by decide)).trans ((reg6 _).trans c)⟩
  obtain ⟨s8, seg8, pc8, reg8, dst8, z4_8, z5_8, z6_8, t8, fr8⟩ := fcA2_hcall oracle (99 * i + 324) (by omega)
    (fc_dec_134 i hi) s7 (by rw [pc7, (fcB_h3_facts i).1]) abi7 L 35 (by decide)
    ((r7 _ (by decide)).trans ((reg6 _).trans ((r5 _).trans ((reg4 _).trans ((r3 _).trans
      ((reg2 _).trans x10_1)))))) x12_7 hLa (by omega) _
    (fun j hj => by rw [m7 _ (hne56 (8 * j) (by omega))]; exact dst6 j hj)
    (by rw [m7 _ (hne56 32 (by omega))]; exact z4_6) (by rw [m7 _ (hne56 40 (by omega))]; exact z5_6)
    (by rw [m7 _ (hne56 48 (by omega))]; exact z6_6) t7
  refine ⟨s8, ((((((seg1.trans seg2).trans seg3).trans seg4).trans seg5).trans seg6).trans seg7).trans seg8,
    pc8, fun j hj => dst8 j hj, ⟨z4_8, z5_8, z6_8, t8 ▸ fcA2_low56_shl 35⟩, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [reg8, r7 _ hr.2, reg6, r5, reg4, r3, reg2, r1 _ hr.1]
  · intro addr hH hH56 hslot
    rw [fr8 _ hslot, m7 _ hH56, fr6 _ hH, m5 _ hH56, fr4 _ hH, m3 _ hH56, fr2 _ hH, m1 _ hH56]


/-- Leaf reduction and index step (words 135..138, `fcB_lred`; 4 steps, 7 cycles, 0 calls):
`ld/remu K/sd` on word 3 of the leaf slot (`reduce17`), then `x20 += x25`. -/
theorem fc_leafReduce_spec (oracle : Oracle) (i : Nat) (hi : i < 8) (u : Nat) (hu : u < LENGTH) (hiu : i ≤ u) (d : Digest)
    (s : MachineState) (hpc : s.pc = fcPC (99 * i + 325))
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 (COMMIT_LEAF_BASE + 32 * u - 32 * i))
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 FC_K)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 u <<< 56)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 FC_C56)
    (hd : ∀ j < 4, s.getMem (BitVec.ofNat 64 (COMMIT_LEAF_BASE + 32 * u + 8 * j)) = wordOf256 d j) :
    ∃ s', CommitSeg oracle 4 7 0 s s' ∧ s'.pc = fcPC (99 * i + 329) ∧
      readBuffer s' (COMMIT_LEAF_BASE + 32 * u) 32 = reduce17 d ∧
      s'.getReg .x20 = BitVec.ofNat 64 (u + 1) <<< 56 ∧
      (∀ r, r ∉ [.x20, .x30] → s'.getReg r = s.getReg r) ∧
      (∀ addr, addr ≠ BitVec.ofNat 64 (COMMIT_LEAF_BASE + 32 * u + 24) → s'.getMem addr = s.getMem addr) := by
  have hu' : u < 16777216 := hu
  generalize hL : COMMIT_LEAF_BASE + 32 * u = L at hx23 hd ⊢
  have hLle : 32 * i ≤ L := by rw [← hL]; omega
  generalize hL0 : L - 32 * i = L0 at hx23
  have hn23 : ∀ k, BitVec.ofNat 64 (L0 + (32 * i + k)) = BitVec.ofNat 64 (L + k) :=
    fun k => by congr 1; omega
  have hn23z : BitVec.ofNat 64 (L0 + 32 * i) = BitVec.ofNat 64 L := by congr 1; omega
  have hLa : L % 8 = 0 := by
    rw [← hL]; unfold COMMIT_LEAF_BASE COMMIT_TRAP_BASE; rw [len_eq]; omega
  have hLb : L + 32 ≤ 68719476736 := by
    rw [← hL]; unfold COMMIT_LEAF_BASE COMMIT_TRAP_BASE; rw [len_eq]; omega
  have hd0 : s.getMem (BitVec.ofNat 64 L) = wordOf256 d 0 := by simpa using hd 0 (by decide)
  have hd1 : s.getMem (BitVec.ofNat 64 (L + 8)) = wordOf256 d 1 := hd 1 (by decide)
  have hd2 : s.getMem (BitVec.ofNat 64 (L + 16)) = wordOf256 d 2 := hd 2 (by decide)
  have hd3 : s.getMem (BitVec.ofNat 64 (L + 24)) = wordOf256 d 3 := hd 3 (by decide)
  obtain ⟨s1, hseg, hs1, hpc1⟩ := CommitSeg.linear' oracle (fcB_lred i) (fc_bm_lred i hi) (fcB_lred_facts i).2.1
    (by rw [(fcB_lred_facts i).1]; omega) s hpc (by
      apply memValid_foldl_of_preserved
      intro ins hins
      simp only [fcB_lred, List.mem_cons, List.not_mem_nil, or_false] at hins
      rcases hins with rfl | rfl | rfl | rfl
      all_goals first
        | (intro s; rfl)
        | (refine ⟨rfl, ?_⟩
           rw [hx23, fcA2_se12 _ (by omega), c_ofNat_add]
           exact accessValid_8_of_aligned _ (by omega) (by unfold MEMORY_BYTES; omega)))
  rw [(fcB_lred_facts i).1, (fcB_lred_facts i).2.2] at hseg
  a2_simp [fcB_lred, hx23, hx22, hx20, hx25, hd3, fc_x20_step, hn23, hn23z] at hs1
  subst hs1
  refine ⟨_, hseg, hpc1, ?_, ?_, ?_, ?_⟩
  · rw [readBuffer_32_eq_ofWords4 _ _ hLa]
    a2_simp [hd0, hd1, hd2]
    exact fc_reduce17_of_remu d
  · a2_simp []
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    a2_simp [hr.1, hr.2]
  · intro addr haddr
    a2_simp [haddr]

end CommitGolfCandidate
