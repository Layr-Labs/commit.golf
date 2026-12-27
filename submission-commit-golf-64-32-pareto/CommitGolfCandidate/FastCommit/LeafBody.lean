import CommitGolfCandidate.FastCommit.LeafLow

/-! Lane a4, design G commit: the whole leaf body, copy `i < 8` of the unrolled leaf loop
(words `fcLB i .. fcLB i + 67`; 68 steps, 155 cycles, 12 calls).

Layout: `B = COMMIT_MSG_BASE + 256 u - 32` is the window base of call 0; the entry starts at `E = B + 32`.
Call 0 reads `[B, B + 64)` = salt lo | salt hi & mask53 | index | stash, entry words `0..2`,
entry word 3 with byte 7 cleared, and writes `y0` to `E`. Call `j = 1..7` reads `[E + 32 (j-1), +64)`
= `y(j-1)` | entry words `4j .. 4j+2` | entry word `4j+3` tagged `j`, and writes `yj` to `E + 32 j`
(`j < 7`) or `H = SCRATCH_IO` (`j = 7`). Then the four harden calls and `reduce17` (`LeafLow.lean`).
Cycles `26 + 8 + 7 (3 + 8) + 38 + 6 = 155`. -/

namespace CommitGolfCandidate
set_option maxRecDepth 16384
open CommitGolf CommitGolf.Riscv CommitGolf.ArtifactEncoding RiscvZkvm.Rv64 OracleComp OracleSpec

attribute [local irreducible] CommitGolf.Artifact.commitCode CommitGolf.Artifact.commitData

theorem fcLB_le (i : Nat) (hi : i < 8) : fcLB i ≤ 707 := by unfold fcLB; split_ifs <;> omega

/-! ### Call 0 (`fcB_S i` + ECALL; 27 steps, 34 cycles, 1 call) -/

theorem fc_leafS_spec (oracle : Oracle) (i : Nat) (hi : i < 8) (u : Nat) (hu : u < LENGTH) (hiu : i ≤ u)
    (entry : Entry) (salt : Salt) (B : Nat) (hB : COMMIT_MSG_BASE + 256 * u = B + 32)
    (s : MachineState) (hpc : s.pc = fcPC (fcLB i)) (habi : FastABI s)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u - fcD i))
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * u - 16 * i))
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 FC_MASK53)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 u)
    (hmsg : ∀ w < 32, s.getMem (BitVec.ofNat 64 (B + 32 + 8 * w)) = wordOfEntry entry w)
    (hsalt0 : s.getMem (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * u)) = salt.extractLsb' 0 64)
    (hsalt1 : s.getMem (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * u + 8)) &&& BitVec.ofNat 64 FC_MASK53 =
      (0#11) ++ salt.extractLsb' 64 53) :
    ∃ s', CommitSeg oracle 27 34 1 s s' ∧ s'.pc = fcPC (fcLB i + 27) ∧
      (∀ k < 4, s'.getMem (BitVec.ofNat 64 (B + 32 + 8 * k)) =
        wordOf256 (oracle.compression (leafCall0Input salt ⟨u, hu⟩ entry)) k) ∧
      s'.getReg .x20 = BitVec.ofNat 64 (u + 1) ∧
      (∀ r, r ∉ [.x10, .x12, .x20, .x26, .x27, .x28] → s'.getReg r = s.getReg r) ∧
      (∀ addr, (∀ w < 8, addr ≠ BitVec.ofNat 64 (B + 8 * w)) → s'.getMem addr = s.getMem addr) := by
  have hu' : u < 16777216 := hu
  have hLB := fcLB_le i hi
  have hMB : COMMIT_MSG_BASE = 4096 := rfl
  have hD : fcD i = 256 * (i % 4) + 32 := rfl
  have hDle : fcD i ≤ 800 := by rw [hD]; omega
  have hDge : 32 ≤ fcD i := by rw [hD]; omega
  have hDa : fcD i % 8 = 0 := by rw [hD]; omega
  have hDu : fcD i ≤ 256 * u + 32 := by rw [hD]; omega
  have hBa : B % 8 = 0 := by omega
  have hBlo : 4064 ≤ B := by omega
  have hBhi : B + 288 ≤ 4294971392 := by omega
  obtain ⟨X, hX⟩ : ∃ X, X + fcD i = B + 32 := ⟨B + 32 - fcD i, by omega⟩
  have hXa : X % 8 = 0 := by omega
  have hx8' : s.getReg .x8 = BitVec.ofNat 64 X := by rw [hx8]; congr 1; omega
  have hsub : ∀ k, k ≤ 32 → BitVec.ofNat 64 (X + (fcD i - k)) = BitVec.ofNat 64 (B + (32 - k)) :=
    fun k hk => by congr 1; omega
  have hadd : ∀ k, BitVec.ofNat 64 (X + (fcD i + k)) = BitVec.ofNat 64 (B + (32 + k)) :=
    fun k => by congr 1; omega
  have hz : BitVec.ofNat 64 (X + fcD i) = BitVec.ofNat 64 (B + 32) := by rw [hX]
  generalize hS : COMMIT_SALT_BASE + 16 * u = S at hx18 hsalt0 hsalt1
  have hSle : 16 * i ≤ S := by rw [← hS]; omega
  generalize hS0 : S - 16 * i = S0 at hx18
  have hn18 : ∀ k, BitVec.ofNat 64 (S0 + (16 * i + k)) = BitVec.ofNat 64 (S + k) :=
    fun k => by congr 1; omega
  have hn18z : BitVec.ofNat 64 (S0 + 16 * i) = BitVec.ofNat 64 S := by congr 1; omega
  have hSa : S % 8 = 0 := by rw [← hS]; unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE; rw [len_eq]; omega
  have hSlo : 4294971424 ≤ S := by rw [← hS]; unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE; rw [len_eq]; omega
  have hShi : S + 16 ≤ 68719476736 := by
    rw [← hS]; unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE; rw [len_eq]; omega
  have ew : ∀ w < 32, ∀ n, n = 32 + 8 * w → s.getMem (BitVec.ofNat 64 (B + n)) = wordOfEntry entry w := by
    intro w hw n hn; subst hn; rw [← Nat.add_assoc]; exact hmsg w hw
  have e0 := ew 0 (by decide) 32 rfl
  have e1 := ew 1 (by decide) 40 rfl
  have e2 := ew 2 (by decide) 48 rfl
  have e3 := ew 3 (by decide) 56 rfl
  have e7 := ew 7 (by decide) 88 rfl
  have e11 := ew 11 (by decide) 120 rfl
  have e15 := ew 15 (by decide) 152 rfl
  have e19 := ew 19 (by decide) 184 rfl
  have e23 := ew 23 (by decide) 216 rfl
  have e27 := ew 27 (by decide) 248 rfl
  have e31 := ew 31 (by decide) 280 rfl
  have gA : ∀ n, n % 8 = 7 → n < 300 →
      alignToDword (BitVec.ofNat 64 (B + n)) = BitVec.ofNat 64 (B + (n - 7)) :=
    fun n h1 h2 => fcA2_align _ _ (by omega) (by omega)
  have gB : ∀ n, n % 8 = 7 → n < 300 → byteOffset (BitVec.ofNat 64 (B + n)) = 7 :=
    fun n h1 h2 => fcA2_boff _ _ (by omega) (by omega)
  have hA : ∀ n, 24 ≤ n → n < 31 →
      alignToDword (BitVec.ofNat 64 (B + n)) = BitVec.ofNat 64 (B + 24) :=
    fun n h1 h2 => fcA2_align _ _ (by omega) (by omega)
  have hBo : ∀ n, 24 ≤ n → n < 31 → byteOffset (BitVec.ofNat 64 (B + n)) = n - 24 :=
    fun n h1 h2 => fcA2_boff _ _ (by omega) (by omega)
  have t0 := ls_wordOfEntry_top entry 0 (by decide)
  have t1 := ls_wordOfEntry_top entry 1 (by decide)
  have t2 := ls_wordOfEntry_top entry 2 (by decide)
  have t3 := ls_wordOfEntry_top entry 3 (by decide)
  have t4 := ls_wordOfEntry_top entry 4 (by decide)
  have t5 := ls_wordOfEntry_top entry 5 (by decide)
  have t6 := ls_wordOfEntry_top entry 6 (by decide)
  have t7 := ls_wordOfEntry_top entry 7 (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd] at t0 t1 t2 t3 t4 t5 t6 t7
  obtain ⟨s1, seg1, hs1, pc1⟩ := CommitSeg.linear' oracle (fcB_S i) (fc_bm_S i hi) (fcB_S_facts i).2.1
    (by rw [(fcB_S_facts i).1]; omega) s hpc (by
      apply memValid_foldl_of_preserved
      intro ins hins
      simp only [fcB_S, List.mem_cons, List.not_mem_nil, or_false] at hins
      rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | (intro st; rfl)
        | (refine ⟨rfl, ?_⟩
           first
             | (rw [hx8', fcA2_se12 _ (by omega), c_ofNat_add]
                exact ls_acc _ _ (by omega) (fun _ => by omega) (by unfold MEMORY_BYTES; omega))
             | (rw [hx18, fcA2_se12 _ (by omega), c_ofNat_add]
                exact accessValid_8_of_aligned _ (by omega) (by unfold MEMORY_BYTES; omega))))
  rw [(fcB_S_facts i).1, (fcB_S_facts i).2.2] at seg1
  a2_simp [fcB_S, MachineState.setByte, MachineState.getByte, hx8', hx18, hx19, hx20, getReg_x0,
    Nat.add_zero, Nat.reduceAdd, Nat.reduceSub, hsub, hadd, hz, hn18, hn18z, hsalt0, hsalt1,
    e3, e7, e11, e15, e19, e23, e27, e31, gA, gB, hA, hBo, ls_trunc_zext, ls_extractByte7] at hs1
  have r1 : ∀ r, r ∉ [.x10, .x12, .x20, .x26, .x27, .x28] → s1.getReg r = s.getReg r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h10, h12, h20, h26, h27, h28⟩ := hr
    rw [hs1]; a2_simp [h10, h12, h20, h26, h27, h28]
  have m1 : ∀ a, (∀ w < 8, a ≠ BitVec.ofNat 64 (B + 8 * w)) → s1.getMem a = s.getMem a := by
    intro a ha
    have h0 := ha 0 (by decide); have h1 := ha 1 (by decide); have h2 := ha 2 (by decide)
    have h3 := ha 3 (by decide); have h7 := ha 7 (by decide)
    simp only [Nat.reduceMul, Nat.add_zero] at h0 h1 h2 h3 h7
    rw [hs1]; a2_simp [h0, h1, h2, h3, h7]
  have abi1 : FastABI s1 := by
    obtain ⟨a, b, c⟩ := habi
    exact ⟨(r1 _ (by decide)).trans a, (r1 _ (by decide)).trans b, (r1 _ (by decide)).trans c⟩
  have x10_1 : s1.getReg .x10 = BitVec.ofNat 64 B := by rw [hs1]; a2_simp [Nat.add_zero]
  have x12_1 : s1.getReg .x12 = BitVec.ofNat 64 (B + 32) := by rw [hs1]; a2_simp []
  have x20_1 : s1.getReg .x20 = BitVec.ofNat 64 (u + 1) := by rw [hs1]; a2_simp []
  have hin : readBuffer s1 B 64 = leafCall0Input salt ⟨u, hu⟩ entry := by
    rw [readBuffer_64_eq_ofWords8 s1 B hBa, hs1]
    a2_simp [Nat.add_zero, e0, e1, e2]
    rw [ls_stashWord, ls_tagWord _ 0 (by decide), t0, t1, t2, t3, t4, t5, t6, t7]
    rfl
  obtain ⟨s2, seg2, pc2, reg2, dst2, fr2⟩ := CommitSeg.compress oracle (by omega) (fc_dec_E0 i hi) s1
    (by rw [pc1, (fcB_S_facts i).1]) abi1 B (B + 32) x10_1 x12_1 hBa
    (by unfold MEMORY_BYTES; omega) (by omega) (by unfold MEMORY_BYTES; omega)
  rw [hin] at dst2
  refine ⟨s2, seg1.trans seg2, pc2.trans (congrArg (BitVec.ofNat 64) (by omega)), dst2,
    (reg2 _).trans x20_1, fun r hr => (reg2 r).trans (r1 r hr), ?_⟩
  intro a ha
  rw [fr2 a (fun j hj => by
      have := ha (4 + j) (by omega)
      rwa [show B + 8 * (4 + j) = B + 32 + 8 * j by omega] at this),
    m1 a ha]

/-! ### Call `j = 1..7` (`fcB_J i j` + ECALL; 4 steps, 11 cycles, 1 call) -/

theorem fc_leafJ_spec (oracle : Oracle) (i : Nat) (hi : i < 8) (j : Nat) (hj : 1 ≤ j ∧ j ≤ 7)
    (entry : Entry) (y : Digest) (X P : Nat) (hXP : X + fcD i + 32 * (j - 1) = P)
    (hP : P + 64 ≤ 4294971392) (hXa : X % 8 = 0)
    (s : MachineState) (hpc : s.pc = fcPC (fcLB i + 27 + 4 * (j - 1))) (habi : FastABI s)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 X)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (htag : s.getReg (fcTagRegJ j) = BitVec.ofNat 64 j)
    (hy : ∀ k < 4, s.getMem (BitVec.ofNat 64 (P + 8 * k)) = wordOf256 y k)
    (hent : ∀ k < 4, s.getMem (BitVec.ofNat 64 (P + 32 + 8 * k)) = wordOfEntry entry (4 * j + k)) :
    ∃ s', CommitSeg oracle 4 11 1 s s' ∧ s'.pc = fcPC (fcLB i + 27 + 4 * j) ∧
      (∀ k < 4, s'.getMem (BitVec.ofNat 64 ((if j = 7 then SCRATCH_IO else P + 32) + 8 * k)) =
        wordOf256 (oracle.compression (leafCallJInput y entry j)) k) ∧
      s'.getReg .x12 = BitVec.ofNat 64 (if j = 7 then SCRATCH_IO else P + 32) ∧
      (∀ r, r ≠ .x10 → r ≠ .x12 → s'.getReg r = s.getReg r) ∧
      (∀ addr, addr ≠ BitVec.ofNat 64 (P + 56) →
        (∀ k < 4, addr ≠ BitVec.ofNat 64 ((if j = 7 then SCRATCH_IO else P + 32) + 8 * k)) →
        s'.getMem addr = s.getMem addr) := by
  obtain ⟨hj1, hj7⟩ := hj
  have hLB := fcLB_le i hi
  have hD : fcD i = 256 * (i % 4) + 32 := rfl
  have hDle : fcD i ≤ 800 := by rw [hD]; omega
  have hDa : fcD i % 8 = 0 := by rw [hD]; omega
  have hPa : P % 8 = 0 := by omega
  have hIO : SCRATCH_IO = 17179869184 := rfl
  have a1 : BitVec.ofNat 64 (X + (fcD i + 32 * j + 31)) = BitVec.ofNat 64 (P + 63) := by
    congr 1; omega
  have a2 : BitVec.ofNat 64 (X + (fcD i + 32 * (j - 1))) = BitVec.ofNat 64 P := by
    congr 1; omega
  have a3 : BitVec.ofNat 64 (X + (fcD i + 32 * j)) = BitVec.ofNat 64 (P + 32) := by
    congr 1; omega
  have hal : alignToDword (BitVec.ofNat 64 (P + 63)) = BitVec.ofNat 64 (P + 56) :=
    fcA2_align _ _ (by omega) (by omega)
  have hbo : byteOffset (BitVec.ofNat 64 (P + 63)) = 7 := fcA2_boff _ _ (by omega) (by omega)
  have ent0 : s.getMem (BitVec.ofNat 64 (P + 32)) = wordOfEntry entry (4 * j) := by
    simpa using hent 0 (by decide)
  have ent1 : s.getMem (BitVec.ofNat 64 (P + 40)) = wordOfEntry entry (4 * j + 1) := by
    have := hent 1 (by decide); rwa [show P + 32 + 8 * 1 = P + 40 by omega] at this
  have ent2 : s.getMem (BitVec.ofNat 64 (P + 48)) = wordOfEntry entry (4 * j + 2) := by
    have := hent 2 (by decide); rwa [show P + 32 + 8 * 2 = P + 48 by omega] at this
  have ent3 : s.getMem (BitVec.ofNat 64 (P + 56)) = wordOfEntry entry (4 * j + 3) := by
    have := hent 3 (by decide); rwa [show P + 32 + 8 * 3 = P + 56 by omega] at this
  have hvalSB : accessValid (s.getReg .x8 + signExtend12 (BitVec.ofNat 12 (fcD i + 32 * j + 31))) 1 = true := by
    rw [hx8, fcA2_se12 _ (by omega), c_ofNat_add]
    exact accessValid_1_of_lt _ (by unfold MEMORY_BYTES; omega)
  obtain ⟨s1, seg1, hs1, pc1⟩ := CommitSeg.linear' oracle (fcB_J i j) (fc_bm_J i j hi ⟨hj1, hj7⟩)
    (fcB_J_facts i j).2.1 (by rw [(fcB_J_facts i j).1]; omega) s hpc (by
      apply memValid_foldl_of_preserved
      intro ins hins
      by_cases h7 : j = 7
      · simp only [fcB_J, h7, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hins
        subst h7
        rcases hins with rfl | rfl | rfl
        · exact ⟨rfl, hvalSB⟩
        · intro st; rfl
        · intro st; rfl
      · simp only [fcB_J, h7, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hins
        rcases hins with rfl | rfl | rfl
        · exact ⟨by simp [fcB_J, h7, instrDestReg], hvalSB⟩
        · intro st; rfl
        · intro st; rfl)
  rw [(fcB_J_facts i j).1, (fcB_J_facts i j).2.2] at seg1
  have m1 : ∀ a, a ≠ BitVec.ofNat 64 (P + 56) → s1.getMem a = s.getMem a := by
    intro a ha
    rw [hs1]; unfold fcB_J
    split_ifs <;> a2_simp [MachineState.setByte, hx8, a1, hal, ha]
  have t1 : s1.getMem (BitVec.ofNat 64 (P + 56)) = BitVec.ofNat 8 j ++ leafTail56 entry j := by
    rw [hs1]; unfold fcB_J
    split_ifs <;> a2_simp [MachineState.setByte, hx8, a1, hal, hbo, htag, ent3] <;>
      exact ls_tagWord _ j (by omega)
  have r1 : ∀ r, r ≠ .x10 → r ≠ .x12 → s1.getReg r = s.getReg r := by
    intro r h10 h12
    rw [hs1]; unfold fcB_J
    split_ifs <;> a2_simp [MachineState.setByte, h10, h12]
  have x10_1 : s1.getReg .x10 = BitVec.ofNat 64 P := by
    rw [hs1]; unfold fcB_J
    split_ifs <;> a2_simp [MachineState.setByte, hx8, a2]
  have x12_1 : s1.getReg .x12 = BitVec.ofNat 64 (if j = 7 then SCRATCH_IO else P + 32) := by
    rw [hs1]; unfold fcB_J
    split_ifs <;> a2_simp [MachineState.setByte, hx8, hx21, a3, Nat.add_zero]
  have abi1 : FastABI s1 := by
    obtain ⟨a, b, c⟩ := habi
    exact ⟨(r1 _ (by decide) (by decide)).trans a, (r1 _ (by decide) (by decide)).trans b,
      (r1 _ (by decide) (by decide)).trans c⟩
  have hin : readBuffer s1 P 64 = leafCallJInput y entry j := by
    rw [fc_readBuffer64_cv s1 P hPa y (fun k hk => by
      rw [m1 _ (bv64_ne_of_lt (by omega) (by omega) (by omega))]; exact hy k hk)]
    rw [m1 _ (bv64_ne_of_lt (by omega) (by omega) (by omega)),
      m1 _ (bv64_ne_of_lt (by omega) (by omega) (by omega)),
      m1 _ (bv64_ne_of_lt (by omega) (by omega) (by omega)), t1, ent0, ent1, ent2]
    rfl
  have hdst : (if j = 7 then SCRATCH_IO else P + 32) % 8 = 0 ∧
      (if j = 7 then SCRATCH_IO else P + 32) + 32 ≤ MEMORY_BYTES := by
    refine ⟨?_, ?_⟩ <;> by_cases h7 : j = 7 <;> simp only [h7, ↓reduceIte, hIO, MEMORY_BYTES, Nat.reducePow] <;> omega
  obtain ⟨s2, seg2, pc2, reg2, dst2, fr2⟩ := CommitSeg.compress oracle (by omega) (fc_dec_EJ i j hi ⟨hj1, hj7⟩) s1
    (by rw [pc1, (fcB_J_facts i j).1]; try (congr 1; omega)) abi1 P _ x10_1 x12_1 hPa
    (by unfold MEMORY_BYTES; omega) hdst.1 hdst.2
  rw [hin] at dst2
  refine ⟨s2, seg1.trans seg2, pc2.trans (congrArg (BitVec.ofNat 64) (by omega)), dst2,
    (reg2 _).trans x12_1, fun r h10 h12 => (reg2 r).trans (r1 r h10 h12), fun a ha56 had => ?_⟩
  rw [fr2 a had, m1 a ha56]

/-! ### The whole leaf copy -/

private theorem lb_nm {r : Reg} {l1 l2 : List Reg} (h : r ∉ l2) (hsub : ∀ x ∈ l1, x ∈ l2) : r ∉ l1 :=
  fun h1 => h (hsub r h1)

/-- Calls `j = 1..6` with the running invariants (frame relative to the copy's start state `s0`). -/
theorem fc_leafJ_step (oracle : Oracle) (i : Nat) (hi : i < 8) (j : Nat) (hj : 1 ≤ j ∧ j ≤ 6)
    (entry : Entry) (y : Digest) (B X : Nat) (hXB : X + fcD i = B + 32)
    (hB : B + 288 ≤ 4294971392) (hBa : B % 8 = 0)
    (s0 s : MachineState) (hpc : s.pc = fcPC (fcLB i + 27 + 4 * (j - 1)))
    (habi : FastABI s0)
    (hx8 : s0.getReg .x8 = BitVec.ofNat 64 X)
    (hx21 : s0.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (htag : s0.getReg (fcTagRegJ j) = BitVec.ofNat 64 j)
    (hR : ∀ r, r ∉ [.x10, .x12, .x20, .x26, .x27, .x28] → s.getReg r = s0.getReg r)
    (hy : ∀ k < 4, s.getMem (BitVec.ofNat 64 (B + 32 * j + 8 * k)) = wordOf256 y k)
    (hent : ∀ w, 4 * j ≤ w → w < 32 → s.getMem (BitVec.ofNat 64 (B + 32 + 8 * w)) = wordOfEntry entry w)
    (hF : ∀ addr, (∀ w < 36, addr ≠ BitVec.ofNat 64 (B + 8 * w)) → s.getMem addr = s0.getMem addr) :
    ∃ s', CommitSeg oracle 4 11 1 s s' ∧ s'.pc = fcPC (fcLB i + 27 + 4 * j) ∧
      (∀ r, r ∉ [.x10, .x12, .x20, .x26, .x27, .x28] → s'.getReg r = s0.getReg r) ∧
      (∀ r, r ≠ .x10 → r ≠ .x12 → s'.getReg r = s.getReg r) ∧
      (∀ k < 4, s'.getMem (BitVec.ofNat 64 (B + 32 * (j + 1) + 8 * k)) =
        wordOf256 (oracle.compression (leafCallJInput y entry j)) k) ∧
      (∀ w, 4 * (j + 1) ≤ w → w < 32 → s'.getMem (BitVec.ofNat 64 (B + 32 + 8 * w)) = wordOfEntry entry w) ∧
      (∀ addr, (∀ w < 36, addr ≠ BitVec.ofNat 64 (B + 8 * w)) → s'.getMem addr = s0.getMem addr) := by
  obtain ⟨hj1, hj6⟩ := hj
  have hD : fcD i = 256 * (i % 4) + 32 := rfl
  have hj7 : ¬ j = 7 := by omega
  have abi : FastABI s := ⟨(hR _ (by decide)).trans habi.1, (hR _ (by decide)).trans habi.2.1,
    (hR _ (by decide)).trans habi.2.2⟩
  have htag' : s.getReg (fcTagRegJ j) = BitVec.ofNat 64 j := by
    rw [hR _ (by interval_cases j <;> decide)]; exact htag
  obtain ⟨s', seg, pc', out, -, regs, fr⟩ := fc_leafJ_spec oracle i hi j ⟨hj1, by omega⟩ entry y X (B + 32 * j)
    (by omega) (by omega) (by omega) s hpc abi ((hR _ (by decide)).trans hx8)
    ((hR _ (by decide)).trans hx21) htag'
    (fun k hk => hy k hk)
    (fun k hk => by
      have := hent (4 * j + k) (by omega) (by omega)
      rwa [show B + 32 + 8 * (4 * j + k) = B + 32 * j + 32 + 8 * k by omega] at this)
  simp only [hj7, ↓reduceIte] at out fr
  refine ⟨s', seg, pc', fun r hr => ?_, regs, fun k hk => ?_, fun w hw1 hw2 => ?_, fun a ha => ?_⟩
  · have : r ≠ .x10 ∧ r ≠ .x12 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; exact ⟨hr.1, hr.2.1⟩
    rw [regs r this.1 this.2, hR r hr]
  · rw [show B + 32 * (j + 1) + 8 * k = B + 32 * j + 32 + 8 * k by omega]; exact out k hk
  · rw [fr _ (bv64_ne_of_lt (by omega) (by omega) (by omega))
      (fun k hk => bv64_ne_of_lt (by omega) (by omega) (by omega))]
    exact hent w (by omega) hw2
  · have h56 : a ≠ BitVec.ofNat 64 (B + 32 * j + 56) := by
      have := ha (4 * j + 7) (by omega)
      rwa [show B + 8 * (4 * j + 7) = B + 32 * j + 56 by omega] at this
    rw [fr a h56 (fun k hk => by
        have := ha (4 * j + 4 + k) (by omega)
        rwa [show B + 8 * (4 * j + 4 + k) = B + 32 * j + 32 + 8 * k by omega] at this)]
    exact hF a ha

/-- Leaf `u` as copy `i` of the unrolled loop, from word `fcLB i` to word `fcLB i + 68`. The words
`B .. B + 280` (`B = COMMIT_MSG_BASE + 256 u - 32`: the last 32 bytes of the previous entry and
the whole entry `u`) are consumed, `H[0..32)` and `H+56` change (`ZeroUpper H` is preserved), the
leaf heap slot gets `leafDigest`. -/
theorem fc_leafBody_spec (oracle : Oracle) (i : Nat) (hi : i < 8) (u : Nat) (hu : u < LENGTH) (hiu : i ≤ u)
    (entry : Entry) (salt : Salt) (B : Nat) (hB : COMMIT_MSG_BASE + 256 * u = B + 32)
    (s : MachineState) (hpc : s.pc = fcPC (fcLB i)) (hregs : LeafRegsAt s u i)
    (hmsg : ∀ w < 32, s.getMem (BitVec.ofNat 64 (B + 32 + 8 * w)) = wordOfEntry entry w)
    (hsalt0 : s.getMem (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * u)) = salt.extractLsb' 0 64)
    (hsalt1 : s.getMem (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * u + 8)) &&& BitVec.ofNat 64 FC_MASK53 =
      (0#11) ++ salt.extractLsb' 64 53)
    (hH : ZeroUpper s SCRATCH_IO) :
    ∃ s', CommitSeg oracle 68 155 12 s s' ∧ s'.pc = fcPC (fcLB i + 68) ∧
      readBuffer s' (COMMIT_LEAF_BASE + 32 * u) 32 = leafDigest oracle.compression salt ⟨u, hu⟩ entry ∧
      s'.getReg .x20 = BitVec.ofNat 64 (u + 1) ∧
      (∀ r, r ∉ [.x10, .x12, .x20, .x26, .x27, .x28, .x30] → s'.getReg r = s.getReg r) ∧
      ZeroUpper s' SCRATCH_IO ∧
      (∀ addr, (∀ w < 36, addr ≠ BitVec.ofNat 64 (B + 8 * w)) →
        (∀ j < 4, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) →
        addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 56) →
        (∀ j < 4, addr ≠ BitVec.ofNat 64 (COMMIT_LEAF_BASE + 32 * u + 8 * j)) →
        s'.getMem addr = s.getMem addr) := by
  obtain ⟨habi, hx8, hx18, hx23, hx21, hx22, hx19, hx20, hx24, ht1, ht2, ht3, ht4, ht5, ht6, ht7,
    ht32, ht33, ht34, ht35⟩ := hregs
  have hu' : u < 16777216 := hu
  have hMB : COMMIT_MSG_BASE = 4096 := rfl
  have hIO : SCRATCH_IO = 17179869184 := rfl
  have hLBv : COMMIT_LEAF_BASE = 4294971424 + 32 * 16777216 := by
    unfold COMMIT_LEAF_BASE COMMIT_TRAP_BASE; rw [len_eq]
  have hD : fcD i = 256 * (i % 4) + 32 := rfl
  have hBa : B % 8 = 0 := by omega
  have hBhi : B + 288 ≤ 4294971392 := by omega
  have hx8' : s.getReg .x8 = BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u - fcD i) := by
    rw [hx8, hD]; congr 1; split_ifs <;> omega
  obtain ⟨X, hX⟩ : ∃ X, X + fcD i = B + 32 := ⟨B + 32 - fcD i, by omega⟩
  have hx8X : s.getReg .x8 = BitVec.ofNat 64 X := by rw [hx8']; congr 1; omega
  -- call 0
  obtain ⟨s1, seg1, pc1, out1, x20_1, regs1, mem1⟩ :=
    fc_leafS_spec oracle i hi u hu hiu entry salt B hB s hpc habi hx8' hx18 hx19 hx20 hmsg hsalt0 hsalt1
  have F1 : ∀ addr, (∀ w < 36, addr ≠ BitVec.ofNat 64 (B + 8 * w)) → s1.getMem addr = s.getMem addr :=
    fun a ha => mem1 a (fun w hw => ha w (by omega))
  have ent1 : ∀ w, 4 * 1 ≤ w → w < 32 → s1.getMem (BitVec.ofNat 64 (B + 32 + 8 * w)) = wordOfEntry entry w :=
    fun w hw1 hw2 => by
      rw [mem1 _ (fun w' hw' => bv64_ne_of_lt (by omega) (by omega) (by omega))]; exact hmsg w hw2
  have out1' : ∀ k < 4, s1.getMem (BitVec.ofNat 64 (B + 32 * 1 + 8 * k)) =
      wordOf256 (oracle.compression (leafCall0Input salt ⟨u, hu⟩ entry)) k := fun k hk => out1 k hk
  -- calls 1..6
  obtain ⟨s2, seg2, pc2, R2, Q2, out2, ent2, F2⟩ := fc_leafJ_step oracle i hi 1 ⟨le_rfl, by omega⟩ entry _ B X hX
    hBhi hBa s s1 pc1 habi hx8X hx21 ht1 regs1 out1' ent1 F1
  obtain ⟨s3, seg3, pc3, R3, Q3, out3, ent3, F3⟩ := fc_leafJ_step oracle i hi 2 ⟨by omega, by omega⟩ entry _ B X hX
    hBhi hBa s s2 pc2 habi hx8X hx21 ht2 R2 out2 ent2 F2
  obtain ⟨s4, seg4, pc4, R4, Q4, out4, ent4, F4⟩ := fc_leafJ_step oracle i hi 3 ⟨by omega, by omega⟩ entry _ B X hX
    hBhi hBa s s3 pc3 habi hx8X hx21 ht3 R3 out3 ent3 F3
  obtain ⟨s5, seg5, pc5, R5, Q5, out5, ent5, F5⟩ := fc_leafJ_step oracle i hi 4 ⟨by omega, by omega⟩ entry _ B X hX
    hBhi hBa s s4 pc4 habi hx8X hx21 ht4 R4 out4 ent4 F4
  obtain ⟨s6, seg6, pc6, R6, Q6, out6, ent6, F6⟩ := fc_leafJ_step oracle i hi 5 ⟨by omega, by omega⟩ entry _ B X hX
    hBhi hBa s s5 pc5 habi hx8X hx21 ht5 R5 out5 ent5 F5
  obtain ⟨s7, seg7, pc7, R7, Q7, out7, ent7, F7⟩ := fc_leafJ_step oracle i hi 6 ⟨by omega, by omega⟩ entry _ B X hX
    hBhi hBa s s6 pc6 habi hx8X hx21 ht6 R6 out6 ent6 F6
  -- call 7 (to H)
  have abi7 : FastABI s7 := ⟨(R7 _ (by decide)).trans habi.1, (R7 _ (by decide)).trans habi.2.1,
    (R7 _ (by decide)).trans habi.2.2⟩
  obtain ⟨s8, seg8, pc8, out8, x12_8, regs8, fr8⟩ := fc_leafJ_spec oracle i hi 7 ⟨by omega, le_rfl⟩ entry _ X (B + 224)
    (by omega) (by omega) (by omega) s7 pc7 abi7 ((R7 _ (by decide)).trans hx8X)
    ((R7 _ (by decide)).trans hx21) ((R7 _ (by decide)).trans ht7)
    (fun k hk => out7 k hk)
    (fun k hk => by
      have := ent7 (28 + k) (by omega) (by omega)
      rwa [show B + 32 + 8 * (28 + k) = B + 224 + 32 + 8 * k by omega] at this)
  simp only [↓reduceIte] at out8 fr8 x12_8
  have R8 : ∀ r, r ∉ [.x10, .x12, .x20, .x26, .x27, .x28] → s8.getReg r = s.getReg r := fun r hr => by
    have : r ≠ .x10 ∧ r ≠ .x12 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; exact ⟨hr.1, hr.2.1⟩
    rw [regs8 r this.1 this.2, R7 r hr]
  have F8 : ∀ addr, (∀ w < 36, addr ≠ BitVec.ofNat 64 (B + 8 * w)) →
      (∀ k < 4, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) → s8.getMem addr = s.getMem addr := by
    intro a ha hio
    have h56 : a ≠ BitVec.ofNat 64 (B + 224 + 56) := by
      have := ha 35 (by omega); rwa [show B + 8 * 35 = B + 224 + 56 by omega] at this
    rw [fr8 a h56 hio]
    exact F7 a ha
  have hH8 : ZeroUpper s8 SCRATCH_IO := ZeroUpper.of_frame hH (fun k hk => F8 _
    (fun w hw => bv64_ne_of_lt (by omega) (by omega) (by omega))
    (fun j hj => bv64_ne_of_lt (by omega) (by omega) (by omega)))
  have abi8 : FastABI s8 := ⟨(R8 _ (by decide)).trans habi.1, (R8 _ (by decide)).trans habi.2.1,
    (R8 _ (by decide)).trans habi.2.2⟩
  have x20_8 : s8.getReg .x20 = BitVec.ofNat 64 (u + 1) := by
    rw [regs8 .x20 (by decide) (by decide), Q7 .x20 (by decide) (by decide), Q6 .x20 (by decide) (by decide),
      Q5 .x20 (by decide) (by decide), Q4 .x20 (by decide) (by decide), Q3 .x20 (by decide) (by decide),
      Q2 .x20 (by decide) (by decide), x20_1]
  -- leaf harden (4 calls) and reduction
  obtain ⟨s9, seg9, pc9, out9, hH9, regs9, mem9⟩ :=
    fc_leafHarden_spec oracle i hi u hu hiu _ s8 pc8 abi8 ((R8 .x21 (by decide)).trans hx21) x12_8
      ((R8 .x23 (by decide)).trans hx23) ((R8 .x14 (by decide)).trans ht32)
      ((R8 .x15 (by decide)).trans ht33) ((R8 .x16 (by decide)).trans ht34)
      ((R8 .x17 (by decide)).trans ht35) out8 hH8
  have R9 : ∀ r, r ∉ [.x10, .x12, .x20, .x26, .x27, .x28] → s9.getReg r = s.getReg r :=
    fun r hr => (regs9 r (lb_nm hr (by decide))).trans (R8 r hr)
  obtain ⟨s10, seg10, pc10, rb10, regs10, mem10⟩ :=
    fc_leafReduce_spec oracle i hi u hu hiu _ s9 pc9 ((R9 .x23 (by decide)).trans hx23)
      ((R9 .x22 (by decide)).trans hx22) out9
  refine ⟨s10, ?_, pc10, ?_, ?_, ?_, ?_, ?_⟩
  · exact (seg1.trans (seg2.trans (seg3.trans (seg4.trans (seg5.trans (seg6.trans (seg7.trans
      (seg8.trans (seg9.trans seg10))))))))).cast rfl rfl rfl
  · rw [rb10]; rfl
  · rw [regs10 .x20 (by decide), regs9 .x20 (by decide), x20_8]
  · intro r hr
    have h30 : r ≠ .x30 := fun h => hr (by subst h; simp)
    exact (regs10 r h30).trans (R9 r (lb_nm hr (by decide)))
  · exact ZeroUpper.of_frame hH9 (fun k hk => mem10 _ (bv64_ne_of_lt (by omega) (by omega) (by omega)))
  · intro addr hm hh h56 hl
    rw [mem10 addr (hl 3 (by decide)), mem9 addr hh h56 hl, F8 addr hm hh]

end CommitGolfCandidate
