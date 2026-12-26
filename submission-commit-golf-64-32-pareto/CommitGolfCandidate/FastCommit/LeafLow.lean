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
theorem fcA2_hcall (oracle : Oracle) (w : Nat) (hw : w < 780)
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

/-- Leaf harden (words `fcLB i + 55 .. + 64`: `fcB_h0`, E+57, `fcB_h1`, E+59, `fcB_h2`, E+61, `fcB_h3`, E+64;
10 steps, 38 cycles, 4 calls). In place at `H`: `sb tag, 63(H)` then call `H -> H` three times
(tags 32, 33, 34), the fourth call (tag 35) writes the leaf heap slot `x23`. -/
theorem fc_leafHarden_spec (oracle : Oracle) (i : Nat) (hi : i < 8) (u : Nat) (hu : u < LENGTH) (hiu : i ≤ u) (y : Digest)
    (s : MachineState) (hpc : s.pc = fcPC (fcLB i + 55)) (habi : FastABI s)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 SCRATCH_IO)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 (COMMIT_LEAF_BASE + 32 * u - 32 * i))
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 32) (hx15 : s.getReg .x15 = BitVec.ofNat 64 33)
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 34) (hx17 : s.getReg .x17 = BitVec.ofNat 64 35)
    (hy : ∀ j < 4, s.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = wordOf256 y j)
    (hH : ZeroUpper s SCRATCH_IO) :
    ∃ s', CommitSeg oracle 10 38 4 s s' ∧ s'.pc = fcPC (fcLB i + 65) ∧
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
  have hLB : fcLB i ≤ 707 := by unfold fcLB; split_ifs <;> omega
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
  obtain ⟨s2, seg2, pc2, reg2, dst2, z4_2, z5_2, z6_2, t2, fr2⟩ := fcA2_hcall oracle (fcLB i + 57) (by omega)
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
  obtain ⟨s4, seg4, pc4, reg4, dst4, z4_4, z5_4, z6_4, t4, fr4⟩ := fcA2_hcall oracle (fcLB i + 59) (by omega)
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
  obtain ⟨s6, seg6, pc6, reg6, dst6, z4_6, z5_6, z6_6, t6, fr6⟩ := fcA2_hcall oracle (fcLB i + 61) (by omega)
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
  obtain ⟨s8, seg8, pc8, reg8, dst8, z4_8, z5_8, z6_8, t8, fr8⟩ := fcA2_hcall oracle (fcLB i + 64) (by omega)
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


/-- Leaf reduction (words `fcLB i + 65 .. + 67`, `fcB_lred`; 3 steps, 6 cycles, 0 calls):
`ld/remu K/sd` on word 3 of the leaf slot (`reduce17`). -/
theorem fc_leafReduce_spec (oracle : Oracle) (i : Nat) (hi : i < 8) (u : Nat) (hu : u < LENGTH) (hiu : i ≤ u) (d : Digest)
    (s : MachineState) (hpc : s.pc = fcPC (fcLB i + 65))
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 (COMMIT_LEAF_BASE + 32 * u - 32 * i))
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 FC_K)
    (hd : ∀ j < 4, s.getMem (BitVec.ofNat 64 (COMMIT_LEAF_BASE + 32 * u + 8 * j)) = wordOf256 d j) :
    ∃ s', CommitSeg oracle 3 6 0 s s' ∧ s'.pc = fcPC (fcLB i + 68) ∧
      readBuffer s' (COMMIT_LEAF_BASE + 32 * u) 32 = reduce17 d ∧
      (∀ r, r ≠ .x30 → s'.getReg r = s.getReg r) ∧
      (∀ addr, addr ≠ BitVec.ofNat 64 (COMMIT_LEAF_BASE + 32 * u + 24) → s'.getMem addr = s.getMem addr) := by
  have hu' : u < 16777216 := hu
  have hLB : fcLB i ≤ 707 := by unfold fcLB; split_ifs <;> omega
  generalize hL : COMMIT_LEAF_BASE + 32 * u = L at hx23 hd ⊢
  have hLle : 32 * i ≤ L := by rw [← hL]; omega
  generalize hL0 : L - 32 * i = L0 at hx23
  have hn23 : ∀ k, BitVec.ofNat 64 (L0 + (32 * i + k)) = BitVec.ofNat 64 (L + k) :=
    fun k => by congr 1; omega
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
      rcases hins with rfl | rfl | rfl
      all_goals first
        | (intro s; rfl)
        | (refine ⟨rfl, ?_⟩
           rw [hx23, fcA2_se12 _ (by omega), c_ofNat_add]
           exact accessValid_8_of_aligned _ (by omega) (by unfold MEMORY_BYTES; omega)))
  rw [(fcB_lred_facts i).1, (fcB_lred_facts i).2.2] at hseg
  a2_simp [fcB_lred, hx23, hx22, hd3, hn23] at hs1
  subst hs1
  refine ⟨_, hseg, hpc1, ?_, ?_, ?_⟩
  · rw [readBuffer_32_eq_ofWords4 _ _ hLa]
    a2_simp [hd0, hd1, hd2]
    exact fc_reduce17_of_remu d
  · intro r hr
    a2_simp [hr]
  · intro addr haddr
    a2_simp [haddr]

end CommitGolfCandidate
