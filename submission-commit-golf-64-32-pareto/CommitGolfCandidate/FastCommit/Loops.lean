import CommitGolfCandidate.FastCommit.LeafBody
import CommitGolfCandidate.FastCommit.Node
import CommitGolfCandidate.FastCommit.Cap

set_option maxRecDepth 16384

/-! Lane A, fast S1U1 commit: loops (leaf loop, hardened levels, cap levels).
Owner: A5. Consumed by `Main.lean` (A5). The phase lemmas' counts are the csim-exact totals:

| phase | words | steps | cycles | calls |
|---|---|---:|---:|---:|
| leaf phase (2^24 leaves, 2^21 groups of 8) | 40, 230..1030 | 797·2^21 + 3·2^16 + 2 = 1,671,626,754 | 1493·2^21 + 3·2^16 + 2 = 3,131,244,546 | 201,326,592 |
| hardened phase (init, h = 1..16, word 199) | 146..199 | 318,762,666 | 956,287,146 | 83,884,800 |
| cap phase (h = 17..23) | 200..216 | 2,095 | 3,873 | 254 |

Leaf phase: JAL 40 (to 230), then per group of 8 leaves the 8 unrolled bodies (copy `i` at word
`230 + 99 i`, 99 steps / 186 cy each, `fc_leafBody_spec`), `fcB_gadv` 4 + BNE 1026 (1), and every 32nd
group `fcB_louter` 2 + BEQ 1029 (1): 797 (+3) steps, 1493 (+3) cycles, 96 calls; finally JAL 1030 (to 146).
Per hardened level `h` (`n = 2^(24-h)` nodes, slots `n .. 2n-1`): `fcB_hlevel` 11, `n-1` times
(node body 18 + BLTU 184), BNE 185 (not taken), `fcB_nlast` + JAL 187, node body at `O = H`, BLTU 184
(not taken), BNE 185 (taken), `fcB_hcopy` 8 (`= copy4Block .x27`, see `copy4Block_spec`), `fcB_hnext` 2,
BLTU 198: `19n + 26` steps, `57n + 26` cycles, `5n` calls. Init `fcB_hinit` 9, `fcB_cinit` 1 (word 199).
Per cap level: `fcB_clevel` 6, `n` times (cap body 7 + BLTU 213), `fcB_cnext` 2, BLTU 216:
`8n + 9` steps, `15n + 9` cycles, `n` calls.
In-place hardening needs zero memory: heap slots of levels `≥ h` are zero before level `h`
(`hzero`, from the zero initial memory and the frames), and `ZeroUpper s H` (H bytes 32..62).
Models: a008ce36 `CommitProof.commit_leaf_step/loop`, `commit_low_inner_step/loop`,
`commit_phase2_outer`, `commit_cap_inner_step/loop`, `commit_phase3_outer`. -/

namespace CommitGolfCandidate
open CommitGolf CommitGolf.Riscv CommitGolf.ArtifactEncoding RiscvZkvm.Rv64 OracleComp OracleSpec

attribute [local irreducible] CommitGolf.Artifact.commitCode CommitGolf.Artifact.commitData

/-! ### Leaf loop -/

/-! #### Local helpers (A5) -/

theorem fc_shl56_eq_zero_iff (n : Nat) : BitVec.ofNat 64 n <<< 56 = 0#64 ↔ n % 256 = 0 := by
  rw [c_ofNat_shl]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega

theorem fc_branch_regs (s : MachineState) (ins : Instr) (h : instrDestReg ins = none) (r : Reg) :
    (execInstrBr s ins).getReg r = s.getReg r :=
  getReg_execInstrBr_of_ne s ins r (by rw [h]; simp)

theorem fc_beq_pc (s : MachineState) (r1 r2 : Reg) (off : BitVec 13) :
    (execInstrBr s (.BEQ r1 r2 off)).pc =
      if s.getReg r1 = s.getReg r2 then s.pc + signExtend13 off else s.pc + 4 := by
  simp only [execInstrBr, beq_iff_eq]; split <;> rfl

theorem fc_bne_pc (s : MachineState) (r1 r2 : Reg) (off : BitVec 13) :
    (execInstrBr s (.BNE r1 r2 off)).pc =
      if s.getReg r1 = s.getReg r2 then s.pc + 4 else s.pc + signExtend13 off := by
  by_cases h : s.getReg r1 = s.getReg r2
  · simp only [execInstrBr, h, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, setPC_pc]
  · have h' : (s.getReg r1 != s.getReg r2) = true := by simpa using h
    simp only [execInstrBr, h', h, ↓reduceIte, setPC_pc]

theorem fc_bltu_pc (s : MachineState) (r1 r2 : Reg) (off : BitVec 13) :
    (execInstrBr s (.BLTU r1 r2 off)).pc =
      if BitVec.ult (s.getReg r1) (s.getReg r2) = true then s.pc + signExtend13 off else s.pc + 4 := by
  simp only [execInstrBr]; split <;> rfl

theorem fc_jal_pc (s : MachineState) (off : BitVec 21) :
    (execInstrBr s (.JAL .x0 off)).pc = s.pc + signExtend21 off := rfl

theorem fc_jal_regs (s : MachineState) (off : BitVec 21) (r : Reg) :
    (execInstrBr s (.JAL .x0 off)).getReg r = s.getReg r := by
  simp only [execInstrBr, MachineState.getReg_setPC, getReg_setReg_if]
  split_ifs with h
  · subst h; rfl
  · rfl

/-- `CommitSeg.linear'` with the block facts (length, linearity, cycles) supplied as one triple. -/
theorem fc_lin (oracle : Oracle) {base n c : Nat} (blk : List Instr)
    (hmatch : BlockMatches CommitGolf.Artifact.commitCode base blk)
    (hfacts : blk.length = n ∧ blk.all isLinearInstr = true ∧ blockCycles blk = c)
    (hbd : base + n ≤ 780)
    (s : MachineState) (hpc : s.pc = fcPC base)
    (hval : ∀ (i : Nat) (hi : i < blk.length),
      memoryArgumentsValid ((blk.take i).foldl execInstrBr s) blk[i] = true) :
    ∃ s', CommitSeg oracle n c 0 s s' ∧ s' = blk.foldl execInstrBr s ∧ s'.pc = fcPC (base + n) := by
  obtain ⟨hl, hlin, hc⟩ := hfacts
  obtain ⟨s', hseg, hs', hpc'⟩ := CommitSeg.linear' oracle blk hmatch hlin (by omega) s hpc hval
  exact ⟨s', hseg.cast hl hc rfl, hs', by rw [hpc', hl]⟩

theorem c_se12_1024 : signExtend12 0x400#12 = BitVec.ofNat 64 1024 := by decide

/-- Leaf group tail branch (word 778): `bne x8, x24` back to 230 unless all leaves are done. -/
theorem fc_group_tail (oracle : Oracle) (u : Nat) (hu : u + 8 ≤ LENGTH)
    (s : MachineState) (hpc : s.pc = fcPC 778)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * (u + 8) - 32))
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 FC_END) :
    ∃ s', CommitSeg oracle 1 1 0 s s' ∧
      s'.pc = fcPC (if u + 8 < LENGTH then 230 else 779) ∧
      (∀ r, s'.getReg r = s.getReg r) ∧ (∀ a, s'.getMem a = s.getMem a) := by
  have hL : LENGTH = 16777216 := len_eq
  have hMB : COMMIT_MSG_BASE = 4096 := rfl
  have hseg1 := CommitSeg.single oracle (.BNE .x8 .x24 0x1770#13) (by decide) fc_dec_778 (by simp) s hpc rfl
  refine ⟨_, hseg1.cast rfl (by simp [instructionCycles]) rfl, ?_, fun r => fc_branch_regs s _ rfl r,
    fun a => getMem_execInstrBr_of_no_write s _ a rfl⟩
  rw [fc_bne_pc, hx8, hx24, hpc]
  by_cases hlt : u + 8 < LENGTH
  · have hne : BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * (u + 8) - 32) ≠ BitVec.ofNat 64 FC_END :=
      bv64_ne_of_lt (by omega) (by unfold FC_END; omega) (by unfold FC_END; omega)
    rw [if_neg hne, if_pos hlt]; decide
  · have heq : BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * (u + 8) - 32) = BitVec.ofNat 64 FC_END := by
      exact congrArg (BitVec.ofNat 64) (by unfold FC_END; omega)
    rw [if_pos heq, if_neg hlt, pc_add_4]

/-- Address disequality by numeric comparison (constants unfolded; `LENGTH` etc. via hypotheses). -/
macro "fc_ne" : tactic => `(tactic| (apply bv64_ne_of_lt <;>
  (try simp only [COMMIT_MSG_BASE, COMMIT_TRAP_BASE, COMMIT_LEAF_BASE, COMMIT_SALT_BASE,
    COMMIT_ROOT_BASE, SCRATCH_IO, MEMORY_BYTES, heapSlot]) <;> omega))

/-- One leaf, copy `i` of the unrolled loop: leaf `u0 + i` of the group starting at `u0`; copy 3 is
followed by the mid-group `addi x8, x8, 1024` (word 502). -/
theorem fc_leaf_istep (oracle : Oracle) (message : Message) (salts : Index → Salt)
    (u0 i : Nat) (hi : i < 8) (hg : u0 % 8 = 0) (hu : u0 + i < LENGTH) (s : MachineState)
    (hpc : s.pc = fcPC (fcLB i)) (hregs : LeafRegsAt s (u0 + i) i)
    (hmsg : ∀ v, u0 + i ≤ v → ∀ hv : v < LENGTH, ∀ w < 32,
      s.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * v + 8 * w)) = wordOfEntry (message ⟨v, hv⟩) w)
    (hleaves : ∀ v < u0 + i, readBuffer s (COMMIT_LEAF_BASE + 32 * v) 32 =
      honestLeafFn oracle.compression message salts v)
    (hsalts : SaltsOK s salts) (hH : ZeroUpper s SCRATCH_IO)
    (hzero : ∀ t, 1 ≤ t → t < LENGTH → ∀ k < 4,
      s.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) = 0) :
    ∃ s', CommitSeg oracle (68 + (if i = 3 then 1 else 0)) (155 + (if i = 3 then 1 else 0)) 12 s s' ∧
      s'.pc = fcPC (fcLB (i + 1)) ∧ LeafRegsAt s' (u0 + (i + 1)) (i + 1) ∧
      (∀ v, u0 + (i + 1) ≤ v → ∀ hv : v < LENGTH, ∀ w < 32,
        s'.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * v + 8 * w)) = wordOfEntry (message ⟨v, hv⟩) w) ∧
      (∀ v < u0 + (i + 1), readBuffer s' (COMMIT_LEAF_BASE + 32 * v) 32 =
        honestLeafFn oracle.compression message salts v) ∧
      SaltsOK s' salts ∧ ZeroUpper s' SCRATCH_IO ∧
      (∀ t, 1 ≤ t → t < LENGTH → ∀ k < 4,
        s'.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) = 0) := by
  have hL : LENGTH = 16777216 := len_eq
  have hMB : COMMIT_MSG_BASE = 4096 := rfl
  obtain ⟨habi, hx8, hx18, hx23, hx21, hx22, hx19, hx20, hx24, htags⟩ := id hregs
  have hsalt0 := salt_word0_eq s ⟨u0 + i, hu⟩ (salts ⟨u0 + i, hu⟩) (hsalts ⟨u0 + i, hu⟩)
  have hsalt1 := fc_salt_word1_mask_eq s ⟨u0 + i, hu⟩ (salts ⟨u0 + i, hu⟩) (hsalts ⟨u0 + i, hu⟩)
  obtain ⟨s1, hseg1, hpc1, hleaf1, hx20_1, hreg1, hH1, hmem1⟩ :=
    fc_leafBody_spec oracle i hi (u0 + i) hu (by omega) (message ⟨u0 + i, hu⟩) (salts ⟨u0 + i, hu⟩)
      (COMMIT_MSG_BASE + 256 * (u0 + i) - 32) (by omega) s hpc hregs
      (fun w hw => by
        rw [show COMMIT_MSG_BASE + 256 * (u0 + i) - 32 + 32 = COMMIT_MSG_BASE + 256 * (u0 + i) by omega]
        exact hmsg (u0 + i) le_rfl hu w hw) hsalt0 hsalt1 hH
  have hp : ∀ r, r ∉ [Reg.x10, .x12, .x20, .x26, .x27, .x28, .x30] →
      s1.getReg r = s.getReg r := hreg1
  obtain ⟨t1, t2, t3, t4, t6, t7, t9, t14, t15, t16, t17⟩ := htags
  -- memory facts after the body (shared by both cases)
  have Hmsg : ∀ v, u0 + (i + 1) ≤ v → ∀ hv : v < LENGTH, ∀ w < 32,
      s1.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * v + 8 * w)) = wordOfEntry (message ⟨v, hv⟩) w := by
    intro v hv hvL w hw
    rw [hmem1 _ (fun w' hw' => by fc_ne) (fun j hj => by fc_ne) (by fc_ne) (fun j hj => by fc_ne)]
    exact hmsg v (by omega) hvL w hw
  have Hleaves : ∀ v < u0 + (i + 1), readBuffer s1 (COMMIT_LEAF_BASE + 32 * v) 32 =
      honestLeafFn oracle.compression message salts v := by
    intro v hv
    have hal : (COMMIT_LEAF_BASE + 32 * v) % 8 = 0 := by simp only [COMMIT_LEAF_BASE, COMMIT_TRAP_BASE]; omega
    by_cases hvu : v = u0 + i
    · subst hvu
      rw [hleaf1]
      unfold honestLeafFn; simp only [hu, ↓reduceDIte]
    · rw [readBuffer_32_congr s1 s _ hal (fun j hj => hmem1 _ (fun w' hw' => by fc_ne)
        (fun j' hj' => by fc_ne) (by fc_ne) (fun j' hj' => by fc_ne))]
      exact hleaves v (by omega)
  have Hsalts : SaltsOK s1 salts := by
    intro i' b hb
    have hi' := i'.isLt
    rw [maskSaltByte_eq_of_getMem_eq s1 s b _ (by simp only [COMMIT_SALT_BASE, COMMIT_TRAP_BASE]; omega)
      (hmem1 _ (fun w' hw' => by fc_ne) (fun j hj => by fc_ne) (by fc_ne) (fun j hj => by fc_ne))]
    exact hsalts i' b hb
  have Hzero : ∀ t, 1 ≤ t → t < LENGTH → ∀ k < 4,
      s1.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) = 0 := by
    intro t ht1 ht2 k hk
    rw [hmem1 _ (fun w' hw' => by fc_ne) (fun j hj => by fc_ne) (by fc_ne) (fun j hj => by fc_ne)]
    exact hzero t ht1 ht2 k hk
  have Hregs : ∀ x8v : Word, x8v = BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * (u0 + (i + 1) - (i + 1)) +
      1024 * (if 4 ≤ i + 1 then 1 else 0) - 32) →
      ∀ s' : MachineState, (∀ r, r ≠ .x8 → s'.getReg r = s1.getReg r) → s'.getReg .x8 = x8v →
      LeafRegsAt s' (u0 + (i + 1)) (i + 1) := by
    intro x8v hx8v s' hs' hx8'
    have hq : ∀ r, r ∉ [Reg.x10, .x12, .x20, .x26, .x27, .x28, .x30] → r ≠ .x8 → s'.getReg r = s.getReg r :=
      fun r h1 h2 => (hs' r h2).trans (hp r h1)
    exact ⟨⟨(hq .x5 (by decide) (by decide)).trans habi.1, (hq .x11 (by decide) (by decide)).trans habi.2.1,
      (hq .x13 (by decide) (by decide)).trans habi.2.2⟩,
      hx8'.trans hx8v,
      (hq .x18 (by decide) (by decide)).trans (hx18.trans (congrArg (BitVec.ofNat 64) (by omega))),
      (hq .x23 (by decide) (by decide)).trans (hx23.trans (congrArg (BitVec.ofNat 64) (by omega))),
      (hq .x21 (by decide) (by decide)).trans hx21, (hq .x22 (by decide) (by decide)).trans hx22,
      (hq .x19 (by decide) (by decide)).trans hx19,
      by rw [hs' .x20 (by decide), hx20_1, Nat.add_assoc],
      (hq .x24 (by decide) (by decide)).trans hx24,
      (hq .x1 (by decide) (by decide)).trans t1, (hq .x2 (by decide) (by decide)).trans t2,
      (hq .x3 (by decide) (by decide)).trans t3, (hq .x4 (by decide) (by decide)).trans t4,
      (hq .x6 (by decide) (by decide)).trans t6, (hq .x7 (by decide) (by decide)).trans t7,
      (hq .x9 (by decide) (by decide)).trans t9, (hq .x14 (by decide) (by decide)).trans t14,
      (hq .x15 (by decide) (by decide)).trans t15, (hq .x16 (by decide) (by decide)).trans t16,
      (hq .x17 (by decide) (by decide)).trans t17⟩
  have hx8_1 : s1.getReg .x8 = s.getReg .x8 := hp .x8 (by decide)
  by_cases h3 : i = 3
  · subst h3
    -- word 502: x8 += 1024
    obtain ⟨s2, hseg2, hs2, hpc2⟩ := fc_lin oracle fcB_mid fc_bm_mid fcB_mid_facts (by decide) s1
      (by rw [hpc1]; rfl) (fun i hi => by simp only [fcB_mid_facts.1] at hi; interval_cases i <;> rfl)
    have hreg2 : ∀ r, r ≠ .x8 → s2.getReg r = s1.getReg r := fun r h8 => by
      rw [hs2]; exact foldl_execInstrBr_getReg_preserved fcB_mid s1 r
        (reg_not_in_block fcB_mid [.x8] (by decide) r (by simp [h8]))
    have hmem2 : ∀ a, s2.getMem a = s1.getMem a := fun a => by
      rw [hs2]; exact foldl_execInstrBr_getMem_outside_sd .x0 [] fcB_mid s1 a (by decide) (by simp)
    have hx8_2 : s2.getReg .x8 = BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * (u0 + (3 + 1) - (3 + 1)) +
        1024 * (if 4 ≤ 3 + 1 then 1 else 0) - 32) := by
      simp only [hs2, fcB_mid, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx8_1, hx8, c_se12_1024,
        c_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by split_ifs <;> omega)
    refine ⟨s2, (hseg1.trans hseg2).cast rfl rfl rfl, by rw [hpc2]; rfl,
      Hregs _ rfl s2 hreg2 hx8_2, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv hvL w hw; rw [hmem2]; exact Hmsg v hv hvL w hw
    · intro v hv
      have hal : (COMMIT_LEAF_BASE + 32 * v) % 8 = 0 := by simp only [COMMIT_LEAF_BASE, COMMIT_TRAP_BASE]; omega
      rw [readBuffer_32_congr s2 s1 _ hal (fun j _ => hmem2 _)]
      exact Hleaves v hv
    · intro i' b hb
      have hi' := i'.isLt
      rw [maskSaltByte_eq_of_getMem_eq s2 s1 b _ (by simp only [COMMIT_SALT_BASE, COMMIT_TRAP_BASE]; omega)
        (hmem2 _)]
      exact Hsalts i' b hb
    · exact ZeroUpper.of_frame hH1 (fun k hk => hmem2 _)
    · intro t ht1 ht2 k hk; rw [hmem2]; exact Hzero t ht1 ht2 k hk
  · have hx8v : s1.getReg .x8 = BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * (u0 + (i + 1) - (i + 1)) +
        1024 * (if 4 ≤ i + 1 then 1 else 0) - 32) := by
      rw [hx8_1, hx8]; congr 1; split_ifs <;> omega
    refine ⟨s1, hseg1.cast (by simp [h3]) (by simp [h3]) rfl, ?_, Hregs _ rfl s1 (fun _ _ => rfl) hx8v,
      Hmsg, Hleaves, Hsalts, hH1, Hzero⟩
    rw [hpc1]; congr 1; unfold fcLB; split_ifs <;> omega

/-- One leaf group (8 leaves `u0 .. u0+7`, words 230..778). -/
theorem fc_leaf_group (oracle : Oracle) (message : Message) (salts : Index → Salt)
    (u0 : Nat) (hg : u0 % 8 = 0) (hu : u0 + 8 ≤ LENGTH) (s : MachineState)
    (hpc : s.pc = fcPC 230) (hregs : LeafRegs s u0)
    (hmsg : ∀ v, u0 ≤ v → ∀ hv : v < LENGTH, ∀ w < 32,
      s.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * v + 8 * w)) = wordOfEntry (message ⟨v, hv⟩) w)
    (hleaves : ∀ v < u0, readBuffer s (COMMIT_LEAF_BASE + 32 * v) 32 =
      honestLeafFn oracle.compression message salts v)
    (hsalts : SaltsOK s salts) (hH : ZeroUpper s SCRATCH_IO)
    (hzero : ∀ t, 1 ≤ t → t < LENGTH → ∀ k < 4,
      s.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) = 0) :
    ∃ s', CommitSeg oracle 549 1245 96 s s' ∧
      s'.pc = fcPC (if u0 + 8 < LENGTH then 230 else 779) ∧ LeafRegs s' (u0 + 8) ∧
      (∀ v, u0 + 8 ≤ v → ∀ hv : v < LENGTH, ∀ w < 32,
        s'.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * v + 8 * w)) = wordOfEntry (message ⟨v, hv⟩) w) ∧
      (∀ v < u0 + 8, readBuffer s' (COMMIT_LEAF_BASE + 32 * v) 32 =
        honestLeafFn oracle.compression message salts v) ∧
      SaltsOK s' salts ∧ ZeroUpper s' SCRATCH_IO ∧
      (∀ t, 1 ≤ t → t < LENGTH → ∀ k < 4,
        s'.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) = 0) := by
  have hL : LENGTH = 16777216 := len_eq
  have hMB : COMMIT_MSG_BASE = 4096 := rfl
  have hin : ∀ i, i ≤ 8 → ∃ s', CommitSeg oracle (68 * i + (if 4 ≤ i then 1 else 0))
      (155 * i + (if 4 ≤ i then 1 else 0)) (12 * i) s s' ∧
      s'.pc = fcPC (fcLB i) ∧ LeafRegsAt s' (u0 + i) i ∧
      (∀ v, u0 + i ≤ v → ∀ hv : v < LENGTH, ∀ w < 32,
        s'.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * v + 8 * w)) = wordOfEntry (message ⟨v, hv⟩) w) ∧
      (∀ v < u0 + i, readBuffer s' (COMMIT_LEAF_BASE + 32 * v) 32 =
        honestLeafFn oracle.compression message salts v) ∧
      SaltsOK s' salts ∧ ZeroUpper s' SCRATCH_IO ∧
      (∀ t, 1 ≤ t → t < LENGTH → ∀ k < 4,
        s'.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) = 0) := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨habi, hx8, hx18, hx23, hx21, hx22, hx19, hx20, hx24, htags⟩ := hregs
      refine ⟨s, CommitSeg.refl oracle s, by rw [hpc]; rfl, ⟨habi, ?_, ?_, ?_, hx21, hx22, hx19, hx20, hx24,
        htags⟩, hmsg, hleaves, hsalts, hH, hzero⟩
      · exact hx8.trans (congrArg (BitVec.ofNat 64) (by simp))
      · exact hx18.trans (congrArg (BitVec.ofNat 64) (by omega))
      · exact hx23.trans (congrArg (BitVec.ofNat 64) (by omega))
    | succ i ih =>
      intro hi
      obtain ⟨s1, hseg1, hpc1, hr1, hm1, hl1, hs1, hH1, hz1⟩ := ih (by omega)
      obtain ⟨s2, hseg2, hpc2, hr2, hm2, hl2, hs2, hH2, hz2⟩ :=
        fc_leaf_istep oracle message salts u0 i (by omega) hg (by omega) s1 hpc1 hr1 hm1 hl1 hs1 hH1 hz1
      exact ⟨s2, (hseg1.trans hseg2).cast (by split_ifs <;> omega) (by split_ifs <;> omega) (by omega),
        hpc2, hr2, hm2, hl2, hs2, hH2, hz2⟩
  obtain ⟨s1, hseg1, hpc1, hr1, hm1, hl1, hs1, hH1, hz1⟩ := hin 8 le_rfl
  rw [show fcLB 8 = 775 from rfl] at hpc1
  obtain ⟨s2, hseg2, hs2, hpc2⟩ := fc_lin oracle fcB_gadv fc_bm_gadv fcB_gadv_facts (by decide) s1 hpc1
    (fun i hi => by simp only [fcB_gadv_facts.1] at hi; interval_cases i <;> rfl)
  have hreg2 : ∀ r, r ≠ .x8 → r ≠ .x18 → r ≠ .x23 → s2.getReg r = s1.getReg r := fun r h1 h2 h3 => by
    rw [hs2]; exact foldl_execInstrBr_getReg_preserved fcB_gadv s1 r
      (reg_not_in_block fcB_gadv [.x8, .x18, .x23] (by decide) r (by simp [h1, h2, h3]))
  have hmem2 : ∀ a, s2.getMem a = s1.getMem a := fun a => by
    rw [hs2]; exact foldl_execInstrBr_getMem_outside_sd .x0 [] fcB_gadv s1 a (by decide) (by simp)
  obtain ⟨habi, hx8, hx18, hx23, hx21, hx22, hx19, hx20, hx24, htags⟩ := hr1
  have hx8_2 : s2.getReg .x8 = BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * (u0 + 8) - 32) := by
    simp only [hs2, fcB_gadv, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx8, c_se12_1024, c_ofNat_add]
    all_goals exact congrArg (BitVec.ofNat 64) (by simp; omega)
  have hx18_2 : s2.getReg .x18 = BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * (u0 + 8)) := by
    simp only [hs2, fcB_gadv, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx18, c_se12_128, c_ofNat_add]
    all_goals exact congrArg (BitVec.ofNat 64) (by omega)
  have hx23_2 : s2.getReg .x23 = BitVec.ofNat 64 (COMMIT_LEAF_BASE + 32 * (u0 + 8)) := by
    simp only [hs2, fcB_gadv, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx23, c_se12_256, c_ofNat_add]
    all_goals exact congrArg (BitVec.ofNat 64) (by omega)
  have hx24_2 : s2.getReg .x24 = BitVec.ofNat 64 FC_END :=
    (hreg2 .x24 (by decide) (by decide) (by decide)).trans hx24
  obtain ⟨s3, hseg3, hpc3, hreg3, hmem3⟩ := fc_group_tail oracle u0 hu s2 (by rw [hpc2]) hx8_2 hx24_2
  have hp : ∀ r, r ≠ .x8 → r ≠ .x18 → r ≠ .x23 → s3.getReg r = s1.getReg r :=
    fun r h8 h18 h23 => by rw [hreg3 r, hreg2 r h8 h18 h23]
  have hm : ∀ a, s3.getMem a = s1.getMem a := fun a => by rw [hmem3, hmem2]
  obtain ⟨t1, t2, t3, t4, t6, t7, t9, t14, t15, t16, t17⟩ := htags
  refine ⟨s3, (hseg1.trans (hseg2.trans hseg3)).cast (by simp) (by simp) (by omega), hpc3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨(hp .x5 (by decide) (by decide) (by decide)).trans habi.1,
      (hp .x11 (by decide) (by decide) (by decide)).trans habi.2.1,
      (hp .x13 (by decide) (by decide) (by decide)).trans habi.2.2⟩,
      (hreg3 .x8).trans hx8_2,
      (hreg3 .x18).trans hx18_2,
      (hreg3 .x23).trans hx23_2,
      (hp .x21 (by decide) (by decide) (by decide)).trans hx21,
      (hp .x22 (by decide) (by decide) (by decide)).trans hx22,
      (hp .x19 (by decide) (by decide) (by decide)).trans hx19,
      (hp .x20 (by decide) (by decide) (by decide)).trans hx20,
      (hreg3 .x24).trans hx24_2,
      (hp .x1 (by decide) (by decide) (by decide)).trans t1,
      (hp .x2 (by decide) (by decide) (by decide)).trans t2,
      (hp .x3 (by decide) (by decide) (by decide)).trans t3,
      (hp .x4 (by decide) (by decide) (by decide)).trans t4,
      (hp .x6 (by decide) (by decide) (by decide)).trans t6,
      (hp .x7 (by decide) (by decide) (by decide)).trans t7,
      (hp .x9 (by decide) (by decide) (by decide)).trans t9,
      (hp .x14 (by decide) (by decide) (by decide)).trans t14,
      (hp .x15 (by decide) (by decide) (by decide)).trans t15,
      (hp .x16 (by decide) (by decide) (by decide)).trans t16,
      (hp .x17 (by decide) (by decide) (by decide)).trans t17⟩
  · intro v hv hvL w hw
    rw [hm]; exact hm1 v hv hvL w hw
  · intro v hv
    have hal : (COMMIT_LEAF_BASE + 32 * v) % 8 = 0 := by simp only [COMMIT_LEAF_BASE, COMMIT_TRAP_BASE]; omega
    rw [readBuffer_32_congr s3 s1 _ hal (fun j _ => hm _)]
    exact hl1 v hv
  · intro i' b hb
    have hi' := i'.isLt
    rw [maskSaltByte_eq_of_getMem_eq s3 s1 b _ (by simp only [COMMIT_SALT_BASE, COMMIT_TRAP_BASE]; omega)
      (hm _)]
    exact hs1 i' b hb
  · exact ZeroUpper.of_frame hH1 (fun k hk => hm _)
  · intro t ht1 ht2 k hk
    rw [hm]; exact hz1 t ht1 ht2 k hk

theorem fc_leaf_loop (oracle : Oracle) (message : Message) (salts : Index → Salt)
    (s : MachineState) (hpc : s.pc = fcPC 230) (hregs : LeafRegs s 0)
    (hmsg : ∀ v, ∀ hv : v < LENGTH, ∀ w < 32,
      s.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * v + 8 * w)) = wordOfEntry (message ⟨v, hv⟩) w)
    (hsalts : SaltsOK s salts) (hH : ZeroUpper s SCRATCH_IO)
    (hzero : ∀ t, 1 ≤ t → t < LENGTH → ∀ k < 4,
      s.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) = 0) :
    ∀ n, 8 * n ≤ LENGTH → ∃ s', CommitSeg oracle (549 * n) (1245 * n) (96 * n) s s' ∧
      s'.pc = fcPC (if 8 * n < LENGTH then 230 else 779) ∧ LeafRegs s' (8 * n) ∧
      (∀ v, 8 * n ≤ v → ∀ hv : v < LENGTH, ∀ w < 32,
        s'.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * v + 8 * w)) = wordOfEntry (message ⟨v, hv⟩) w) ∧
      (∀ v < 8 * n, readBuffer s' (COMMIT_LEAF_BASE + 32 * v) 32 =
        honestLeafFn oracle.compression message salts v) ∧
      SaltsOK s' salts ∧ ZeroUpper s' SCRATCH_IO ∧
      (∀ t, 1 ≤ t → t < LENGTH → ∀ k < 4,
        s'.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) = 0) := by
  have hL : LENGTH = 16777216 := len_eq
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨s, CommitSeg.refl oracle s, ?_, hregs, fun v _ hv w hw => hmsg v hv w hw,
      fun v hv => absurd hv (Nat.not_lt_zero _), hsalts, hH, hzero⟩
    rw [if_pos (by omega)]; exact hpc
  | succ n ih =>
    intro hn
    obtain ⟨s1, hseg1, hpc1, hregs1, hmsg1, hl1, hs1, hH1, hz1⟩ := ih (by omega)
    rw [if_pos (by omega)] at hpc1
    obtain ⟨s2, hseg2, hpc2, hregs2, hmsg2, hl2, hs2, hH2, hz2⟩ :=
      fc_leaf_group oracle message salts (8 * n) (by omega) (by omega) s1 hpc1 hregs1 hmsg1 hl1 hs1 hH1 hz1
    rw [show 8 * (n + 1) = 8 * n + 8 by omega]
    refine ⟨s2, (hseg1.trans hseg2).cast (by omega) (by omega) (by omega),
      hpc2, hregs2, hmsg2, hl2, hs2, hH2, hz2⟩

/-- The whole leaf phase: word 47 (JAL to the unrolled loop, leaf 0) to word 146 (via the JAL at 779). -/
theorem fc_leaf_phase (oracle : Oracle) (message : Message) (salts : Index → Salt)
    (s : MachineState) (hpc : s.pc = fcPC 47) (hregs : LeafRegs s 0)
    (hmsg : ∀ v, ∀ hv : v < LENGTH, ∀ w < 32,
      s.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * v + 8 * w)) = wordOfEntry (message ⟨v, hv⟩) w)
    (hsalts : SaltsOK s salts) (hH : ZeroUpper s SCRATCH_IO)
    (hzero : ∀ t, 1 ≤ t → t < LENGTH → ∀ k < 4,
      s.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) = 0) :
    ∃ s', CommitSeg oracle 1151336450 2610954242 201326592 s s' ∧
      s'.pc = fcPC 146 ∧ FastABI s' ∧
      s'.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧ s'.getReg .x22 = BitVec.ofNat 64 FC_K ∧
      (∀ v < LENGTH, readBuffer s' (COMMIT_TRAP_BASE + 32 * heapSlot 0 v) 32 =
        honestLeafFn oracle.compression message salts v) ∧
      SaltsOK s' salts ∧ ZeroUpper s' SCRATCH_IO ∧
      (∀ t, 1 ≤ t → t < LENGTH → ∀ k < 4,
        s'.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) = 0) := by
  have hL : LENGTH = 16777216 := len_eq
  -- word 47: JAL to the unrolled loop at 230
  have hseg0 := CommitSeg.single oracle (.JAL .x0 0x2dc#21) (by decide) fc_dec_47 (by simp) s hpc rfl
  let s0 := execInstrBr s (.JAL .x0 0x2dc#21)
  have hr0 : ∀ r, s0.getReg r = s.getReg r := fun r => fc_jal_regs s _ r
  have hm0 : ∀ a, s0.getMem a = s.getMem a := fun a => getMem_execInstrBr_of_no_write s _ a rfl
  have hpc0 : s0.pc = fcPC 230 := by simp only [s0]; rw [fc_jal_pc, hpc]; decide
  have hregs0 : LeafRegs s0 0 := by
    simp only [LeafRegs, LeafTagRegs, FastABI, hr0] at hregs ⊢; exact hregs
  have hsalts0 : SaltsOK s0 salts := by
    intro i' b hb
    have hi' := i'.isLt
    rw [maskSaltByte_eq_of_getMem_eq s0 s b _ (by simp only [COMMIT_SALT_BASE, COMMIT_TRAP_BASE]; omega)
      (hm0 _)]
    exact hsalts i' b hb
  obtain ⟨s1, hseg1, hpc1, hregs1, _, hl1, hs1, hH1, hz1⟩ :=
    fc_leaf_loop oracle message salts s0 hpc0 hregs0 (fun v hv w hw => by rw [hm0]; exact hmsg v hv w hw)
      hsalts0 (ZeroUpper.of_frame hH (fun k hk => hm0 _)) (fun t h1 h2 k hk => by rw [hm0]; exact hzero t h1 h2 k hk)
      2097152 (by omega)
  rw [if_neg (by omega)] at hpc1
  -- word 779: JAL back to 146
  have hseg2 := CommitSeg.single oracle (.JAL .x0 0x1ff61c#21) (by decide) fc_dec_779 (by simp) s1 hpc1 rfl
  let s2 := execInstrBr s1 (.JAL .x0 0x1ff61c#21)
  have hr2 : ∀ r, s2.getReg r = s1.getReg r := fun r => fc_jal_regs s1 _ r
  have hm2 : ∀ a, s2.getMem a = s1.getMem a := fun a => getMem_execInstrBr_of_no_write s1 _ a rfl
  have hpc2 : s2.pc = fcPC 146 := by simp only [s2]; rw [fc_jal_pc, hpc1]; decide
  obtain ⟨habi, -, -, -, hx21, hx22, -⟩ := hregs1
  refine ⟨s2, (hseg0.trans (hseg1.trans hseg2)).cast (by norm_num) (by simp [instructionCycles])
    (by norm_num), hpc2, ⟨(hr2 .x5).trans habi.1, (hr2 .x11).trans habi.2.1, (hr2 .x13).trans habi.2.2⟩,
    (hr2 .x21).trans hx21, (hr2 .x22).trans hx22, fun v hv => ?_, ?_,
    ZeroUpper.of_frame hH1 (fun k hk => hm2 _), fun t h1 h2 k hk => by rw [hm2]; exact hz1 t h1 h2 k hk⟩
  · have he : COMMIT_TRAP_BASE + 32 * heapSlot 0 v = COMMIT_LEAF_BASE + 32 * v := by
      simp only [heapSlot, COMMIT_LEAF_BASE, depth_eq, Nat.sub_zero]; rw [hL]; omega
    have hal : (COMMIT_LEAF_BASE + 32 * v) % 8 = 0 := by simp only [COMMIT_LEAF_BASE, COMMIT_TRAP_BASE]; omega
    rw [he, readBuffer_32_congr s2 s1 _ hal (fun j _ => hm2 _)]
    exact hl1 v (by omega)
  · intro i' b hb
    have hi' := i'.isLt
    rw [maskSaltByte_eq_of_getMem_eq s2 s1 b _ (by simp only [COMMIT_SALT_BASE, COMMIT_TRAP_BASE]; omega)
      (hm2 _)]
    exact hs1 i' b hb

/-! ### Hardened levels `h = 1..16` -/

/-! #### Hardened-level helpers (A5) -/

theorem fc_treeNode_succ (c : Compression) (f : Nat → Digest) (h u : Nat) (hh : 1 ≤ h) :
    treeNode c f h u = parentDigest c h (treeNode c f (h - 1) (2 * u)) (treeNode c f (h - 1) (2 * u + 1)) := by
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  rfl

theorem fc_pow_level (h : Nat) (hh : 1 ≤ h) (hD : h ≤ DEPTH) :
    2 ^ (DEPTH - (h - 1)) = 2 * 2 ^ (DEPTH - h) := by
  rw [show DEPTH - (h - 1) = DEPTH - h + 1 by omega, Nat.pow_succ]; omega

/-- A write frame of "four words at slot `o` plus word 3 of slot `o+1`" in slot form. -/
theorem fc_frame_slot {s s' : MachineState} {o : Nat}
    (hframe : ∀ addr, (∀ j < 4, addr ≠ BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * o + 8 * j)) →
      addr ≠ BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * o + 56) → s'.getMem addr = s.getMem addr)
    (ho : o + 1 < 2 * LENGTH) {t k : Nat} (ht : t < 2 * LENGTH) (hk : k < 4) (h1 : t ≠ o)
    (h2 : t ≠ o + 1) :
    s'.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) =
      s.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) :=
  hframe _ (fun j hj => heap_word_ne_heap_word ht (by omega) hk hj h1) (by
    rw [show COMMIT_TRAP_BASE + 32 * o + 56 = COMMIT_TRAP_BASE + 32 * (o + 1) + 8 * 3 by omega]
    exact heap_word_ne_heap_word ht ho hk (by decide) h2)

theorem fc_frame_slot_salts {s s' : MachineState} {o : Nat} {salts : Index → Salt}
    (hframe : ∀ addr, (∀ j < 4, addr ≠ BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * o + 8 * j)) →
      addr ≠ BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * o + 56) → s'.getMem addr = s.getMem addr)
    (ho : o + 1 < 2 * LENGTH) (h : SaltsOK s salts) : SaltsOK s' salts := by
  intro i b hb
  have hi := i.isLt
  have hL : LENGTH = 16777216 := len_eq
  rw [maskSaltByte_eq_of_getMem_eq s' s b _ (by simp only [COMMIT_SALT_BASE, COMMIT_TRAP_BASE]; omega)
    (hframe _ (fun j hj => salt_dw_ne_heap_word hb (by omega) hj) (by
      rw [show COMMIT_TRAP_BASE + 32 * o + 56 = COMMIT_TRAP_BASE + 32 * (o + 1) + 8 * 3 by omega]
      exact salt_dw_ne_heap_word hb ho (by decide)))]
  exact h i b hb

theorem fc_frame_slot_H {s s' : MachineState} {o : Nat}
    (hframe : ∀ addr, (∀ j < 4, addr ≠ BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * o + 8 * j)) →
      addr ≠ BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * o + 56) → s'.getMem addr = s.getMem addr)
    (ho : o + 1 < 2 * LENGTH) (h : ZeroUpper s SCRATCH_IO) : ZeroUpper s' SCRATCH_IO :=
  ZeroUpper.of_frame h (fun k hk => by
    rw [show SCRATCH_IO + 32 + 8 * k = SCRATCH_IO + 8 * (4 + k) by omega]
    exact hframe _ (fun j hj => (heap_word_ne_io (by omega) hj (by omega)).symm) (by
      rw [show COMMIT_TRAP_BASE + 32 * o + 56 = COMMIT_TRAP_BASE + 32 * (o + 1) + 8 * 3 by omega]
      exact (heap_word_ne_io ho (by decide) (by omega)).symm))

/-- A write frame "the four words at `H` plus word `H+56`" (node body with `O = H`). -/
theorem fc_frame_H_slot {s s' : MachineState}
    (hframe : ∀ addr, (∀ j < 4, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) →
      addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 56) → s'.getMem addr = s.getMem addr)
    {t k : Nat} (ht : t < 2 * LENGTH) (hk : k < 4) :
    s'.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) =
      s.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) :=
  hframe _ (fun j hj => heap_word_ne_io ht hk (by omega))
    (by rw [show SCRATCH_IO + 56 = SCRATCH_IO + 8 * 7 by rfl]; exact heap_word_ne_io ht hk (by decide))

theorem fc_frame_H_salts {s s' : MachineState} {salts : Index → Salt}
    (hframe : ∀ addr, (∀ j < 4, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) →
      addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 56) → s'.getMem addr = s.getMem addr)
    (h : SaltsOK s salts) : SaltsOK s' salts := by
  intro i b hb
  have hi := i.isLt
  have hL : LENGTH = 16777216 := len_eq
  rw [maskSaltByte_eq_of_getMem_eq s' s b _ (by simp only [COMMIT_SALT_BASE, COMMIT_TRAP_BASE]; omega)
    (hframe _ (fun j hj => salt_dw_ne_io hb (by omega))
      (by rw [show SCRATCH_IO + 56 = SCRATCH_IO + 8 * 7 by rfl]; exact salt_dw_ne_io hb (by decide)))]
  exact h i b hb

/-- Registers during the node loop of hardened level `h`. -/
def FcHRegs (s : MachineState) (h : Nat) : Prop :=
  FastABI s ∧ s.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE ∧
  s.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧ s.getReg .x22 = BitVec.ofNat 64 FC_K ∧
  s.getReg .x24 = BitVec.ofNat 64 h ∧ s.getReg .x25 = BitVec.ofNat 64 17 ∧
  s.getReg .x19 = BitVec.ofNat 64 (2 ^ (DEPTH - h)) ∧
  s.getReg .x20 = BitVec.ofNat 64 (15 + h) ∧
  s.getReg .x14 = BitVec.ofNat 64 (32 + 4 * h) ∧ s.getReg .x15 = BitVec.ofNat 64 (33 + 4 * h) ∧
  s.getReg .x16 = BitVec.ofNat 64 (34 + 4 * h) ∧ s.getReg .x17 = BitVec.ofNat 64 (35 + 4 * h) ∧
  s.getReg .x27 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * (2 * 2 ^ (DEPTH - h) - 1))

theorem FcHRegs.of_regs {s s' : MachineState} {h : Nat} (hr : FcHRegs s h)
    (hp : ∀ r, r ∉ [.x6, .x7, .x8, .x10, .x12, .x26, .x28, .x29, .x30, .x31] →
      s'.getReg r = s.getReg r) : FcHRegs s' h := by
  obtain ⟨⟨a5, a11, a13⟩, a9, a21, a22, a24, a25, a19, a20, a14, a15, a16, a17, a27⟩ := hr
  exact ⟨⟨(hp .x5 (by decide)).trans a5, (hp .x11 (by decide)).trans a11, (hp .x13 (by decide)).trans a13⟩,
    (hp .x9 (by decide)).trans a9, (hp .x21 (by decide)).trans a21, (hp .x22 (by decide)).trans a22,
    (hp .x24 (by decide)).trans a24, (hp .x25 (by decide)).trans a25, (hp .x19 (by decide)).trans a19,
    (hp .x20 (by decide)).trans a20, (hp .x14 (by decide)).trans a14, (hp .x15 (by decide)).trans a15,
    (hp .x16 (by decide)).trans a16, (hp .x17 (by decide)).trans a17, (hp .x27 (by decide)).trans a27⟩

/-- Memory invariant during the node loop of hardened level `h`, before node `j`. -/
def FcHMem (oracle : Oracle) (message : Message) (salts : Index → Salt) (s : MachineState)
    (h j : Nat) : Prop :=
  (∀ h' < h, ∀ u < 2 ^ (DEPTH - h'), readBuffer s (COMMIT_TRAP_BASE + 32 * heapSlot h' u) 32 =
    treeNode oracle.compression (honestLeafFn oracle.compression message salts) h' u) ∧
  (∀ v < j, readBuffer s (COMMIT_TRAP_BASE + 32 * (2 ^ (DEPTH - h) + v)) 32 =
    treeNode oracle.compression (honestLeafFn oracle.compression message salts) h v) ∧
  (∀ t, 2 ^ (DEPTH - h) + j + 1 ≤ t → t < 2 * 2 ^ (DEPTH - h) → ∀ k < 4,
    s.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) = 0) ∧
  (∀ t, 1 ≤ t → t < 2 ^ (DEPTH - h) → ∀ k < 4,
    s.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) = 0) ∧
  SaltsOK s salts ∧ ZeroUpper s SCRATCH_IO

theorem fc_pow_bounds (h : Nat) (hh : 1 ≤ h ∧ h ≤ 16) :
    256 ≤ 2 ^ (DEPTH - h) ∧ 2 ^ (DEPTH - h) ≤ 2 ^ 23 := by
  have hD : DEPTH = 24 := depth_eq
  constructor
  · calc 256 = 2 ^ 8 := by decide
      _ ≤ 2 ^ (DEPTH - h) := Nat.pow_le_pow_right (by decide) (by omega)
  · exact Nat.pow_le_pow_right (by decide) (by omega)

/-- One in-slot node of hardened level `h` (node `j ≤ n - 2`): words 167..211. -/
theorem fc_hnode_iter (oracle : Oracle) (message : Message) (salts : Index → Salt)
    (h : Nat) (hh : 1 ≤ h ∧ h ≤ 16) (j : Nat) (hj : j + 2 ≤ 2 ^ (DEPTH - h))
    (s : MachineState) (hpc : s.pc = fcPC 166) (hr : FcHRegs s h)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 64 * 2 ^ (DEPTH - h) + 64 * j))
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * (2 ^ (DEPTH - h) + j)))
    (hm : FcHMem oracle message salts s h j) :
    ∃ s', CommitSeg oracle 19 57 5 s s' ∧
      s'.pc = fcPC (if j + 2 < 2 ^ (DEPTH - h) then 166 else 185) ∧ FcHRegs s' h ∧
      s'.getReg .x8 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 64 * 2 ^ (DEPTH - h) + 64 * (j + 1)) ∧
      s'.getReg .x12 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * (2 ^ (DEPTH - h) + (j + 1))) ∧
      FcHMem oracle message salts s' h (j + 1) := by
  have hL : LENGTH = 16777216 := len_eq
  have hD : DEPTH = 24 := depth_eq
  have hC : CAP_START = 17 := cap_eq
  obtain ⟨hn1, hn2⟩ := fc_pow_bounds h hh
  have hpow := fc_pow_level h hh.1 (by omega)
  generalize hn : 2 ^ (DEPTH - h) = n at hj hx8 hx12 hn1 hn2 hpow ⊢
  obtain ⟨hlow, hcur, hzhi, hzlo, hsalts, hH⟩ := hm
  rw [hn] at hcur hzhi hzlo
  obtain ⟨habi, hx9, hx21, hx22, hx24, hx25, hx19, hx20, hx14, hx15, hx16, hx17, hx27⟩ := id hr
  rw [hn] at hx27
  have hLv : readBuffer s (COMMIT_TRAP_BASE + 64 * n + 64 * j) 32 = treeNode oracle.compression (honestLeafFn oracle.compression message salts) (h - 1) (2 * j) := by
    have := hlow (h - 1) (by omega) (2 * j) (by rw [hpow]; omega)
    rw [← this]; congr 1; simp only [heapSlot, hpow]; omega
  have hRv : readBuffer s (COMMIT_TRAP_BASE + 64 * n + 64 * j + 32) 32 = treeNode oracle.compression (honestLeafFn oracle.compression message salts) (h - 1) (2 * j + 1) := by
    have := hlow (h - 1) (by omega) (2 * j + 1) (by rw [hpow]; omega)
    rw [← this]; congr 1; simp only [heapSlot, hpow]; omega
  have hZ : ZeroUpper s (COMMIT_TRAP_BASE + 32 * (n + j)) := by
    have z := fun k hk => hzhi (n + j + 1) le_rfl (by omega) k hk
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := z 0 (by decide); rw [← this]; congr 1
    · have := z 1 (by decide); rw [← this]; congr 1
    · have := z 2 (by decide); rw [← this]; congr 1
    · have := z 3 (by decide)
      rw [show COMMIT_TRAP_BASE + 32 * (n + j) + 56 = COMMIT_TRAP_BASE + 32 * (n + j + 1) + 8 * 3 by omega,
        this]; rfl
  obtain ⟨s1, hseg1, hpc1, hout1, hZ1, hx8_1, hx12_1, hreg1, hmem1⟩ :=
    fc_nodeBody_spec oracle h ⟨hh.1, by omega⟩ (COMMIT_TRAP_BASE + 64 * n + 64 * j)
      (COMMIT_TRAP_BASE + 32 * (n + j)) (treeNode oracle.compression (honestLeafFn oracle.compression message salts) (h - 1) (2 * j)) (treeNode oracle.compression (honestLeafFn oracle.compression message salts) (h - 1) (2 * j + 1))
      s hpc habi hx8 hx12 hx22 hx20 hx14 hx15 hx16 hx17
      ⟨by simp only [COMMIT_TRAP_BASE]; omega, by simp only [COMMIT_TRAP_BASE, MEMORY_BYTES]; omega⟩
      ⟨by simp only [COMMIT_TRAP_BASE]; omega, by simp only [COMMIT_TRAP_BASE, MEMORY_BYTES]; omega⟩
      (Or.inr (by omega)) hLv hRv
      (treeNode_clean248 _ _ (honestLeafFn_clean248 _ _ _) (h - 1) (by omega) _)
      (treeNode_clean248 _ _ (honestLeafFn_clean248 _ _ _) (h - 1) (by omega) _) hZ
  have hr1 : FcHRegs s1 h := hr.of_regs hreg1
  have hseg2 := CommitSeg.single oracle (.BLTU .x12 .x27 0x1fb8#13) (by decide) fc_dec_184 (by simp) s1 hpc1 rfl
  let s2 := execInstrBr s1 (.BLTU .x12 .x27 0x1fb8#13)
  have hreg2 : ∀ r, s2.getReg r = s1.getReg r := fun r => fc_branch_regs s1 _ rfl r
  have hmem2 : ∀ a, s2.getMem a = s1.getMem a := fun a => getMem_execInstrBr_of_no_write s1 _ a rfl
  have hframe : ∀ addr, (∀ j' < 4, addr ≠ BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * (n + j) + 8 * j')) →
      addr ≠ BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * (n + j) + 56) → s2.getMem addr = s.getMem addr :=
    fun addr h1 h2 => (hmem2 addr).trans (hmem1 addr h1 h2)
  have ho : n + j + 1 < 2 * LENGTH := by omega
  refine ⟨s2, (hseg1.trans hseg2).cast rfl (by simp [instructionCycles]) rfl, ?_,
    FcHRegs.of_regs hr1 (fun r _ => hreg2 r), ?_, ?_, ?_⟩
  · have hx12v : s1.getReg .x12 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * (n + j) + 32) := hx12_1
    have hx27v : s1.getReg .x27 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * (2 * n - 1)) :=
      (hreg1 .x27 (by decide)).trans hx27
    rw [fc_bltu_pc, hx12v, hx27v, hpc1]
    by_cases hlt : j + 2 < n
    · rw [c_ult_of_lt (by simp only [COMMIT_TRAP_BASE]; omega) (by simp only [COMMIT_TRAP_BASE]; omega)
        (by omega), if_pos rfl, if_pos hlt]; decide
    · rw [c_ult_of_ge (by simp only [COMMIT_TRAP_BASE]; omega) (by simp only [COMMIT_TRAP_BASE]; omega)
        (by omega), if_neg (by decide), if_neg hlt]; decide
  · rw [hreg2, hx8_1]; all_goals exact congrArg _ (by omega)
  · rw [hreg2, hx12_1]; all_goals exact congrArg _ (by omega)
  · refine ⟨fun h' hh' u hu => ?_, fun v hv => ?_, fun t ht1 ht2 k hk => ?_, fun t ht1 ht2 k hk => ?_,
      fc_frame_slot_salts (o := n + j) hframe ho hsalts, fc_frame_slot_H (o := n + j) hframe ho hH⟩
    · have hsl := heapSlot_lt_2len (show h' < DEPTH by omega) hu
      have hge : 2 * n ≤ heapSlot h' u := by
        have : 2 * n ≤ 2 ^ (DEPTH - h') := by
          rw [← hpow]; exact Nat.pow_le_pow_right (by decide) (by omega)
        simp only [heapSlot]; omega
      rw [read_digest_congr s2 s _ (by simp only [COMMIT_TRAP_BASE]; omega)
        (fun i hi => fc_frame_slot hframe ho hsl hi (by omega) (by omega))]
      exact hlow h' hh' u hu
    · rw [hn]
      by_cases hvj : v = j
      · subst hvj
        rw [read_digest_congr s2 s1 _ (by simp only [COMMIT_TRAP_BASE]; omega) (fun i _ => hmem2 _), hout1,
          fc_treeNode_succ oracle.compression (honestLeafFn oracle.compression message salts) h v hh.1]
      · rw [read_digest_congr s2 s _ (by simp only [COMMIT_TRAP_BASE]; omega)
          (fun i hi => fc_frame_slot hframe ho (by omega) hi (by omega) (by omega))]
        exact hcur v (by omega)
    · rw [hn] at ht1 ht2
      rw [fc_frame_slot hframe ho (by omega) hk (by omega) (by omega)]
      exact hzhi t (by omega) ht2 k hk
    · rw [hn] at ht2
      rw [fc_frame_slot hframe ho (by omega) hk (by omega) (by omega)]
      exact hzlo t ht1 ht2 k hk


theorem fc_se12_3 : signExtend12 3#12 = BitVec.ofNat 64 3 := by decide
theorem fc_se12_m32 : signExtend12 0xfe0#12 = BitVec.ofNat 64 (2 ^ 64 - 32) := by decide

theorem fc_ofNat_eq_of_mod {a b : Nat} (h : a % 2 ^ 64 = b % 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; exact h

theorem fc_saltsOK_of_eq {s s' : MachineState} {salts : Index → Salt}
    (hm : ∀ a, s'.getMem a = s.getMem a) (h : SaltsOK s salts) : SaltsOK s' salts := by
  intro i b hb
  rw [show s'.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + b)) =
    s.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + b)) by simp only [MachineState.getByte, hm]]
  exact h i b hb

theorem fc_zeroUpper_of_eq {s s' : MachineState} {base : Nat}
    (hm : ∀ a, s'.getMem a = s.getMem a) (h : ZeroUpper s base) : ZeroUpper s' base :=
  ZeroUpper.of_frame h (fun _ _ => hm _)

/-- The in-slot nodes `0 .. m-1` of hardened level `h`. -/
theorem fc_hnode_loop (oracle : Oracle) (message : Message) (salts : Index → Salt)
    (h : Nat) (hh : 1 ≤ h ∧ h ≤ 16) (s : MachineState) (hpc : s.pc = fcPC 166) (hr : FcHRegs s h)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 64 * 2 ^ (DEPTH - h)))
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * 2 ^ (DEPTH - h)))
    (hm : FcHMem oracle message salts s h 0) :
    ∀ m, m + 1 ≤ 2 ^ (DEPTH - h) → ∃ s', CommitSeg oracle (19 * m) (57 * m) (5 * m) s s' ∧
      s'.pc = fcPC (if m + 1 < 2 ^ (DEPTH - h) then 166 else 185) ∧ FcHRegs s' h ∧
      s'.getReg .x8 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 64 * 2 ^ (DEPTH - h) + 64 * m) ∧
      s'.getReg .x12 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * (2 ^ (DEPTH - h) + m)) ∧
      FcHMem oracle message salts s' h m := by
  obtain ⟨hn1, hn2⟩ := fc_pow_bounds h hh
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨s, (CommitSeg.refl oracle s).cast rfl rfl rfl, ?_, hr, ?_, ?_, hm⟩
    · rw [if_pos (by omega)]; exact hpc
    · rw [hx8]; congr 1
    · rw [hx12, Nat.add_zero]
  | succ m ih =>
    intro hmn
    obtain ⟨s1, hseg1, hpc1, hr1, hx8_1, hx12_1, hm1⟩ := ih (by omega)
    rw [if_pos (by omega)] at hpc1
    obtain ⟨s2, hseg2, hpc2, hr2, hx8_2, hx12_2, hm2⟩ :=
      fc_hnode_iter oracle message salts h hh m (by omega) s1 hpc1 hr1 hx8_1 hx12_1 hm1
    exact ⟨s2, (hseg1.trans hseg2).cast (by omega) (by omega) (by omega), hpc2, hr2, hx8_2, hx12_2, hm2⟩


/-- One hardened level: word 155 to word 155 (next level) or word 226 (after `h = 16`). -/
theorem fc_hlevel_spec (oracle : Oracle) (message : Message) (salts : Index → Salt)
    (h : Nat) (hh : 1 ≤ h ∧ h ≤ 16) (s : MachineState) (hpc : s.pc = fcPC 155) (habi : FastABI s)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 FC_K)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 h) (hx25 : s.getReg .x25 = BitVec.ofNat 64 17)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 (2 ^ (DEPTH - h)))
    (hlow : ∀ h' < h, ∀ u < 2 ^ (DEPTH - h'), readBuffer s (COMMIT_TRAP_BASE + 32 * heapSlot h' u) 32 =
      treeNode oracle.compression (honestLeafFn oracle.compression message salts) h' u)
    (hzero : ∀ t, 1 ≤ t → t < 2 ^ (DEPTH - h + 1) → ∀ k < 4,
      s.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) = 0)
    (hsalts : SaltsOK s salts) (hH : ZeroUpper s SCRATCH_IO) :
    ∃ s', CommitSeg oracle (19 * 2 ^ (DEPTH - h) + 26) (57 * 2 ^ (DEPTH - h) + 26) (5 * 2 ^ (DEPTH - h)) s s' ∧
      s'.pc = fcPC (if h < 16 then 155 else 199) ∧ FastABI s' ∧
      s'.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE ∧
      s'.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧ s'.getReg .x22 = BitVec.ofNat 64 FC_K ∧
      s'.getReg .x24 = BitVec.ofNat 64 (h + 1) ∧ s'.getReg .x25 = BitVec.ofNat 64 17 ∧
      s'.getReg .x19 = BitVec.ofNat 64 (2 ^ (DEPTH - h - 1)) ∧
      (∀ h' < h + 1, ∀ u < 2 ^ (DEPTH - h'), readBuffer s' (COMMIT_TRAP_BASE + 32 * heapSlot h' u) 32 =
        treeNode oracle.compression (honestLeafFn oracle.compression message salts) h' u) ∧
      (∀ t, 1 ≤ t → t < 2 ^ (DEPTH - h) → ∀ k < 4,
        s'.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) = 0) ∧
      SaltsOK s' salts ∧ ZeroUpper s' SCRATCH_IO := by
  have hL : LENGTH = 16777216 := len_eq
  have hD : DEPTH = 24 := depth_eq
  have hC : CAP_START = 17 := cap_eq
  obtain ⟨hn1, hn2⟩ := fc_pow_bounds h hh
  have hpow := fc_pow_level h hh.1 (by omega)
  have hpow1 : 2 ^ (DEPTH - h + 1) = 2 * 2 ^ (DEPTH - h) := by rw [Nat.pow_succ]; omega
  have hpow2 : 2 ^ (DEPTH - h) = 2 * 2 ^ (DEPTH - h - 1) := by
    have := Nat.pow_succ 2 (DEPTH - h - 1)
    rw [Nat.succ_eq_add_one, show DEPTH - h - 1 + 1 = DEPTH - h by omega] at this; omega
  -- level setup (words 155..166)
  obtain ⟨s1, hseg1, hs1, hpc1⟩ := fc_lin oracle fcB_hlevel fc_bm_hlevel fcB_hlevel_facts (by decide) s hpc
    (fun i hi => by simp only [fcB_hlevel_facts.1] at hi; interval_cases i <;> rfl)
  have hreg1 : ∀ r, r ∉ [.x6, .x8, .x12, .x27, .x20, .x14, .x15, .x16, .x17] → s1.getReg r = s.getReg r :=
    fun r hr => by
      rw [hs1]; exact foldl_execInstrBr_getReg_preserved fcB_hlevel s r
        (reg_not_in_block fcB_hlevel _ (by decide) r hr)
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1]; exact foldl_execInstrBr_getMem_outside_sd .x0 [] fcB_hlevel s a (by decide) (by simp)
  generalize hn : 2 ^ (DEPTH - h) = n at hn1 hn2 hpow hpow1 hpow2 hx19 hzero
  have hv1 : s1.getReg .x8 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 64 * n) ∧
      s1.getReg .x12 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * n) ∧
      s1.getReg .x27 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * (2 * n - 1)) ∧
      s1.getReg .x20 = BitVec.ofNat 64 (15 + h) ∧
      s1.getReg .x14 = BitVec.ofNat 64 (32 + 4 * h) ∧ s1.getReg .x15 = BitVec.ofNat 64 (33 + 4 * h) ∧
      s1.getReg .x16 = BitVec.ofNat 64 (34 + 4 * h) ∧ s1.getReg .x17 = BitVec.ofNat 64 (35 + 4 * h) := by
    simp only [hs1, fcB_hlevel, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx9, hx19, hx24,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, c_ofNat_shl, c_ofNat_add, c_se12_15, c_se12_32,
      c_se12_1, c_se12_2, fc_se12_3, fc_se12_m32]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | (apply congrArg (BitVec.ofNat 64); omega)
      | (apply fc_ofNat_eq_of_mod; simp only [COMMIT_TRAP_BASE]; omega)
  obtain ⟨h1_8, h1_12, h1_27, h1_20, h1_14, h1_15, h1_16, h1_17⟩ := hv1
  have hr1 : FcHRegs s1 h := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, h1_20, h1_14, h1_15, h1_16, h1_17, ?_⟩
    · rw [hreg1 .x5 (by decide)]; exact habi.1
    · rw [hreg1 .x11 (by decide)]; exact habi.2.1
    · rw [hreg1 .x13 (by decide)]; exact habi.2.2
    · rw [hreg1 .x9 (by decide)]; exact hx9
    · rw [hreg1 .x21 (by decide)]; exact hx21
    · rw [hreg1 .x22 (by decide)]; exact hx22
    · rw [hreg1 .x24 (by decide)]; exact hx24
    · rw [hreg1 .x25 (by decide)]; exact hx25
    · rw [hreg1 .x19 (by decide), hx19, hn]
    · rw [h1_27, hn]
  have hm1 : FcHMem oracle message salts s1 h 0 := by
    refine ⟨fun h' hh' u hu => ?_, fun v hv => absurd hv (Nat.not_lt_zero _), fun t ht1 ht2 k hk => ?_,
      fun t ht1 ht2 k hk => ?_, fc_saltsOK_of_eq hmem1 hsalts, fc_zeroUpper_of_eq hmem1 hH⟩
    · rw [read_digest_congr s1 s _ (by simp only [COMMIT_TRAP_BASE]; omega) (fun i _ => hmem1 _)]
      exact hlow h' hh' u hu
    · rw [hn] at ht1 ht2; rw [hmem1]; exact hzero t (by omega) (by omega) k hk
    · rw [hn] at ht2; rw [hmem1]; exact hzero t ht1 (by omega) k hk
  -- in-slot nodes 0 .. n-2 (words 167..211, n - 1 times)
  obtain ⟨s2, hseg2, hpc2, hr2, h2_8, h2_12, hm2⟩ :=
    fc_hnode_loop oracle message salts h hh s1 hpc1 hr1 (by rw [h1_8, hn]) (by rw [h1_12, hn])
      hm1 (n - 1) (by omega)
  rw [hn, if_neg (by omega)] at hpc2
  rw [hn] at h2_8 h2_12
  obtain ⟨habi2, hx9_2, hx21_2, hx22_2, hx24_2, hx25_2, hx19_2, hx20_2, hx14_2, hx15_2, hx16_2, hx17_2,
    hx27_2⟩ := id hr2
  rw [hn] at hx19_2 hx27_2
  obtain ⟨hlow2, hcur2, -, hzlo2, hsalts2, hH2⟩ := hm2
  rw [hn] at hcur2 hzlo2
  -- word 212: BNE (not taken), word 213: a2 := H, word 214: JAL back to the node body
  have hseg3 := CommitSeg.single oracle (.BNE .x12 .x27 0xc#13) (by decide) fc_dec_185 (by simp) s2 hpc2 rfl
  let s3 := execInstrBr s2 (.BNE .x12 .x27 0xc#13)
  have hreg3 : ∀ r, s3.getReg r = s2.getReg r := fun r => fc_branch_regs s2 _ rfl r
  have hmem3 : ∀ a, s3.getMem a = s2.getMem a := fun a => getMem_execInstrBr_of_no_write s2 _ a rfl
  have hpc3 : s3.pc = fcPC 186 := by
    simp only [s3]
    rw [fc_bne_pc, h2_12, hx27_2, if_pos (by congr 1; omega), hpc2, pc_add_4]
  obtain ⟨s4, hseg4, hs4, hpc4⟩ := fc_lin oracle fcB_nlast fc_bm_nlast fcB_nlast_facts (by decide) s3 hpc3
    (fun i hi => by simp only [fcB_nlast_facts.1] at hi; interval_cases i; rfl)
  have hreg4 : ∀ r, r ≠ .x12 → s4.getReg r = s3.getReg r := fun r hr => by
    rw [hs4]; exact foldl_execInstrBr_getReg_preserved fcB_nlast s3 r
      (reg_not_in_block fcB_nlast [.x12] (by decide) r (by simp [hr]))
  have hmem4 : ∀ a, s4.getMem a = s3.getMem a := fun a => by
    rw [hs4]; exact foldl_execInstrBr_getMem_outside_sd .x0 [] fcB_nlast s3 a (by decide) (by simp)
  have h4_12 : s4.getReg .x12 = BitVec.ofNat 64 SCRATCH_IO := by
    simp only [hs4, fcB_nlast, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hreg3, hx21_2, c_se12_0,
      bv64_add_zero]
  have hseg5 := CommitSeg.single oracle (.JAL .x0 0x1fffac#21) (by decide) fc_dec_187 (by simp) s4 hpc4 rfl
  let s5 := execInstrBr s4 (.JAL .x0 0x1fffac#21)
  have hreg5 : ∀ r, s5.getReg r = s4.getReg r := fun r => fc_jal_regs s4 _ r
  have hmem5 : ∀ a, s5.getMem a = s4.getMem a := fun a => getMem_execInstrBr_of_no_write s4 _ a rfl
  have hpc5 : s5.pc = fcPC 166 := by simp only [s5]; rw [fc_jal_pc, hpc4]; decide
  have hreg25 : ∀ r, r ≠ .x12 → s5.getReg r = s2.getReg r := fun r hr => by
    rw [hreg5, hreg4 r hr, hreg3]
  have hmem25 : ∀ a, s5.getMem a = s2.getMem a := fun a => by rw [hmem5, hmem4, hmem3]
  -- last node of the level, output at H (words 167..210)
  have hLv : readBuffer s5 (COMMIT_TRAP_BASE + 64 * n + 64 * (n - 1)) 32 =
      treeNode oracle.compression (honestLeafFn oracle.compression message salts) (h - 1) (2 * (n - 1)) := by
    rw [read_digest_congr s5 s2 _ (by simp only [COMMIT_TRAP_BASE]; omega) (fun i _ => hmem25 _)]
    have := hlow2 (h - 1) (by omega) (2 * (n - 1)) (by rw [hpow]; omega)
    rw [← this]; congr 1; simp only [heapSlot, hpow]; omega
  have hRv : readBuffer s5 (COMMIT_TRAP_BASE + 64 * n + 64 * (n - 1) + 32) 32 =
      treeNode oracle.compression (honestLeafFn oracle.compression message salts) (h - 1) (2 * (n - 1) + 1) := by
    rw [read_digest_congr s5 s2 _ (by simp only [COMMIT_TRAP_BASE]; omega) (fun i _ => hmem25 _)]
    have := hlow2 (h - 1) (by omega) (2 * (n - 1) + 1) (by rw [hpow]; omega)
    rw [← this]; congr 1; simp only [heapSlot, hpow]; omega
  obtain ⟨s6, hseg6, hpc6, hout6, hH6, -, h6_12, hreg6, hmem6⟩ :=
    fc_nodeBody_spec oracle h ⟨hh.1, by omega⟩ (COMMIT_TRAP_BASE + 64 * n + 64 * (n - 1)) SCRATCH_IO
      (treeNode oracle.compression (honestLeafFn oracle.compression message salts) (h - 1) (2 * (n - 1)))
      (treeNode oracle.compression (honestLeafFn oracle.compression message salts) (h - 1) (2 * (n - 1) + 1))
      s5 hpc5 ⟨(hreg25 .x5 (by decide)).trans habi2.1, (hreg25 .x11 (by decide)).trans habi2.2.1,
        (hreg25 .x13 (by decide)).trans habi2.2.2⟩
      ((hreg25 .x8 (by decide)).trans h2_8) (by rw [hreg5, h4_12])
      ((hreg25 .x22 (by decide)).trans hx22_2) ((hreg25 .x20 (by decide)).trans hx20_2)
      ((hreg25 .x14 (by decide)).trans hx14_2) ((hreg25 .x15 (by decide)).trans hx15_2)
      ((hreg25 .x16 (by decide)).trans hx16_2) ((hreg25 .x17 (by decide)).trans hx17_2)
      ⟨by simp only [COMMIT_TRAP_BASE]; omega, by simp only [COMMIT_TRAP_BASE, MEMORY_BYTES]; omega⟩
      ⟨by decide, by decide⟩ (Or.inl (by simp only [COMMIT_TRAP_BASE, SCRATCH_IO]; omega)) hLv hRv
      (treeNode_clean248 _ _ (honestLeafFn_clean248 _ _ _) (h - 1) (by omega) _)
      (treeNode_clean248 _ _ (honestLeafFn_clean248 _ _ _) (h - 1) (by omega) _)
      (fc_zeroUpper_of_eq hmem25 hH2)
  -- word 211: BLTU (not taken), word 212: BNE (taken) to word 215
  have hseg7 := CommitSeg.single oracle (.BLTU .x12 .x27 0x1fb8#13) (by decide) fc_dec_184 (by simp) s6 hpc6 rfl
  let s7 := execInstrBr s6 (.BLTU .x12 .x27 0x1fb8#13)
  have hreg7 : ∀ r, s7.getReg r = s6.getReg r := fun r => fc_branch_regs s6 _ rfl r
  have hmem7 : ∀ a, s7.getMem a = s6.getMem a := fun a => getMem_execInstrBr_of_no_write s6 _ a rfl
  have h6_27 : s6.getReg .x27 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * (2 * n - 1)) := by
    rw [hreg6 .x27 (by decide), hreg25 .x27 (by decide), hx27_2]
  have hpc7 : s7.pc = fcPC 185 := by
    simp only [s7]
    rw [fc_bltu_pc, h6_12, h6_27, c_ult_of_ge (by simp only [SCRATCH_IO]; omega)
      (by simp only [COMMIT_TRAP_BASE]; omega) (by simp only [COMMIT_TRAP_BASE, SCRATCH_IO]; omega),
      if_neg (by decide), hpc6, pc_add_4]
  have hseg8 := CommitSeg.single oracle (.BNE .x12 .x27 0xc#13) (by decide) fc_dec_185 (by simp) s7 hpc7 rfl
  let s8 := execInstrBr s7 (.BNE .x12 .x27 0xc#13)
  have hreg8 : ∀ r, s8.getReg r = s6.getReg r := fun r => (fc_branch_regs s7 _ rfl r).trans (hreg7 r)
  have hmem8 : ∀ a, s8.getMem a = s6.getMem a := fun a =>
    (getMem_execInstrBr_of_no_write s7 _ a rfl).trans (hmem7 a)
  have hpc8 : s8.pc = fcPC 188 := by
    simp only [s8]
    rw [fc_bne_pc, hreg7, hreg7, h6_12, h6_27,
      if_neg (bv64_ne_of_lt (by simp only [SCRATCH_IO]; omega) (by simp only [COMMIT_TRAP_BASE]; omega)
        (by simp only [COMMIT_TRAP_BASE, SCRATCH_IO]; omega)), hpc7]
    decide
  -- words 215..222: copy H to the last slot of the level (slot 2n - 1)
  have hsrc : ∀ k < 4, s8.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) =
      wordOf256 (treeNode oracle.compression (honestLeafFn oracle.compression message salts) h (n - 1)) k := by
    intro k hk
    rw [hmem8, ← read_digest_word s6 SCRATCH_IO k (by decide) hk, hout6,
      fc_treeNode_succ oracle.compression (honestLeafFn oracle.compression message salts) h (n - 1) hh.1]
    rfl
  have hcp := copy4Block_spec .x27 (Or.inr (Or.inr rfl)) s8 (COMMIT_TRAP_BASE + 32 * (2 * n - 1))
    (treeNode oracle.compression (honestLeafFn oracle.compression message salts) h (n - 1))
    (by rw [hreg8, hreg6 .x21 (by decide), hreg25 .x21 (by decide), hx21_2])
    (by rw [hreg8, h6_27]) (by simp only [COMMIT_TRAP_BASE]; omega)
    (by simp only [COMMIT_TRAP_BASE, MEMORY_BYTES]; omega)
    (fun j hj k hk => bv64_ne_of_lt (by simp only [COMMIT_TRAP_BASE]; omega) (by simp only [SCRATCH_IO]; omega)
      (by simp only [COMMIT_TRAP_BASE, SCRATCH_IO]; omega)) hsrc
  obtain ⟨s9, hseg9, hs9, hpc9⟩ := fc_lin oracle fcB_hcopy fc_bm_hcopy fcB_hcopy_facts (by decide) s8 hpc8
    (by rw [fcB_hcopy_eq]; exact hcp.1)
  rw [fcB_hcopy_eq] at hs9
  obtain ⟨-, hout9, hmem9, hreg9⟩ := hcp
  rw [← hs9] at hout9 hmem9 hreg9
  -- words 223..224: h += 1, n >>= 1; word 225: BLTU back to word 155 or on to word 226
  obtain ⟨s10, hseg10, hs10, hpc10⟩ := fc_lin oracle fcB_hnext fc_bm_hnext fcB_hnext_facts (by decide) s9 hpc9
    (fun i hi => by simp only [fcB_hnext_facts.1] at hi; interval_cases i <;> rfl)
  have hreg10 : ∀ r, r ≠ .x24 → r ≠ .x19 → s10.getReg r = s9.getReg r := fun r h1 h2 => by
    rw [hs10]; exact foldl_execInstrBr_getReg_preserved fcB_hnext s9 r
      (reg_not_in_block fcB_hnext [.x24, .x19] (by decide) r (by simp [h1, h2]))
  have hmem10 : ∀ a, s10.getMem a = s9.getMem a := fun a => by
    rw [hs10]; exact foldl_execInstrBr_getMem_outside_sd .x0 [] fcB_hnext s9 a (by decide) (by simp)
  -- registers of s9 back to s2
  have hreg29 : ∀ r, r ∉ [.x6, .x7, .x8, .x10, .x12, .x26, .x28, .x29, .x30, .x31] →
      s9.getReg r = s2.getReg r := fun r hr => by
    rw [hreg9 r (by intro h; subst h; simp at hr), hreg8, hreg6 r hr, hreg25 r (by intro h; subst h; simp at hr)]
  have h10_24 : s10.getReg .x24 = BitVec.ofNat 64 (h + 1) := by
    simp only [hs10, fcB_hnext, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hreg29 .x24 (by decide), hx24_2, c_se12_1, c_ofNat_add]
  have h10_19 : s10.getReg .x19 = BitVec.ofNat 64 (2 ^ (DEPTH - h - 1)) := by
    simp only [hs10, fcB_hnext, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hreg29 .x19 (by decide), hx19_2]
    rw [show (0x1#6).toNat = 1 from rfl, c_ofNat_shr _ _ (by omega)]
    congr 1; omega
  have hseg11 := CommitSeg.single oracle (.BLTU .x24 .x25 0x1f54#13) (by decide) fc_dec_198 (by simp) s10
    hpc10 rfl
  let s11 := execInstrBr s10 (.BLTU .x24 .x25 0x1f54#13)
  have hreg11 : ∀ r, s11.getReg r = s10.getReg r := fun r => fc_branch_regs s10 _ rfl r
  have hmem11 : ∀ a, s11.getMem a = s10.getMem a := fun a => getMem_execInstrBr_of_no_write s10 _ a rfl
  have hpres : ∀ r, r ∉ [.x6, .x7, .x8, .x10, .x12, .x19, .x24, .x26, .x28, .x29, .x30, .x31] →
      s11.getReg r = s2.getReg r := fun r hr => by
    rw [hreg11, hreg10 r (by intro h; subst h; simp at hr) (by intro h; subst h; simp at hr)]
    exact hreg29 r (by intro hm; apply hr; simp only [List.mem_cons, List.not_mem_nil] at hm ⊢; tauto)
  -- memory of s11 against s2 (heap slots other than 2n - 1)
  have hW : ∀ t k, t < 2 * LENGTH → k < 4 → t ≠ 2 * n - 1 →
      s11.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) =
        s2.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) := by
    intro t k ht hk htn
    rw [hmem11, hmem10, hmem9 _ (fun j hj => heap_word_ne_heap_word ht (by omega) hk hj htn), hmem8,
      fc_frame_H_slot hmem6 ht hk, hmem25]
  refine ⟨s11, (hseg1.trans (hseg2.trans (hseg3.trans (hseg4.trans (hseg5.trans (hseg6.trans
    (hseg7.trans (hseg8.trans (hseg9.trans (hseg10.trans hseg11)))))))))).cast ?_ ?_ ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · simp only [instructionCycles]; omega
  · omega
  · simp only [s11]
    rw [fc_bltu_pc, h10_24, hreg10 .x25 (by decide) (by decide), hreg29 .x25 (by decide), hx25_2, hpc10]
    by_cases hlt : h < 16
    · rw [c_ult_of_lt (by omega) (by decide) (by omega), if_pos rfl, if_pos hlt]; decide
    · rw [c_ult_of_ge (by omega) (by decide) (by omega), if_neg (by decide), if_neg hlt]; decide
  · exact ⟨(hpres .x5 (by decide)).trans habi2.1, (hpres .x11 (by decide)).trans habi2.2.1,
      (hpres .x13 (by decide)).trans habi2.2.2⟩
  · exact (hpres .x9 (by decide)).trans hx9_2
  · exact (hpres .x21 (by decide)).trans hx21_2
  · exact (hpres .x22 (by decide)).trans hx22_2
  · rw [hreg11]; exact h10_24
  · exact (hpres .x25 (by decide)).trans hx25_2
  · rw [hreg11]; exact h10_19
  · intro h' hh' u hu
    have hsl := heapSlot_lt_2len (show h' < DEPTH by omega) hu
    by_cases hhh : h' = h
    · subst hhh
      rw [hn] at hu
      by_cases hun : u = n - 1
      · subst hun
        have he : COMMIT_TRAP_BASE + 32 * heapSlot h' (n - 1) = COMMIT_TRAP_BASE + 32 * (2 * n - 1) := by
          simp only [heapSlot, hn]; omega
        rw [he, read_digest_congr s11 s9 _ (by simp only [COMMIT_TRAP_BASE]; omega)
          (fun i _ => by rw [hmem11, hmem10]), hout9]
      · have he : COMMIT_TRAP_BASE + 32 * heapSlot h' u = COMMIT_TRAP_BASE + 32 * (n + u) := by
          simp only [heapSlot, hn]
        rw [he, read_digest_congr s11 s2 _ (by simp only [COMMIT_TRAP_BASE]; omega)
          (fun i hi => hW _ _ (by omega) hi (by omega))]
        exact hcur2 u (by omega)
    · have hge : 2 * n ≤ heapSlot h' u := by
        have : 2 * n ≤ 2 ^ (DEPTH - h') := by
          rw [← hpow]; exact Nat.pow_le_pow_right (by decide) (by omega)
        simp only [heapSlot]; omega
      rw [read_digest_congr s11 s2 _ (by simp only [COMMIT_TRAP_BASE]; omega)
        (fun i hi => hW _ _ hsl hi (by omega))]
      exact hlow2 h' (by omega) u hu
  · intro t ht1 ht2 k hk
    rw [hW t k (by omega) hk (by omega)]
    exact hzlo2 t ht1 ht2 k hk
  · have hs6 : SaltsOK s6 salts := fc_frame_H_salts hmem6 (fc_saltsOK_of_eq hmem25 hsalts2)
    intro i b hb
    have hi := i.isLt
    rw [maskSaltByte_eq_of_getMem_eq s11 s6 b _ (by simp only [COMMIT_SALT_BASE, COMMIT_TRAP_BASE]; omega)
      (by rw [hmem11, hmem10, hmem9 _ (fun j hj => salt_dw_ne_heap_word hb (by omega) hj), hmem8])]
    exact hs6 i b hb
  · refine ZeroUpper.of_frame hH6 (fun k hk => ?_)
    rw [hmem11, hmem10, hmem9 _ (fun j hj => by
      rw [show SCRATCH_IO + 32 + 8 * k = SCRATCH_IO + 8 * (4 + k) by omega]
      exact (heap_word_ne_io (by omega) hj (by omega)).symm), hmem8]

/-- The hardened phase: word 146 (`fcB_hinit`), levels 1..16, word 226 (`fcB_cinit`); ends at word 227. -/
theorem fc_hard_phase (oracle : Oracle) (message : Message) (salts : Index → Salt)
    (s : MachineState) (hpc : s.pc = fcPC 146) (habi : FastABI s)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO) (hx22 : s.getReg .x22 = BitVec.ofNat 64 FC_K)
    (hleaves : ∀ v < LENGTH, readBuffer s (COMMIT_TRAP_BASE + 32 * heapSlot 0 v) 32 =
      honestLeafFn oracle.compression message salts v)
    (hzero : ∀ t, 1 ≤ t → t < LENGTH → ∀ k < 4,
      s.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) = 0)
    (hsalts : SaltsOK s salts) (hH : ZeroUpper s SCRATCH_IO) :
    ∃ s', CommitSeg oracle 318762666 956287146 83884800 s s' ∧
      s'.pc = fcPC 200 ∧ FastABI s' ∧
      s'.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE ∧
      s'.getReg .x24 = BitVec.ofNat 64 CAP_START ∧ s'.getReg .x25 = BitVec.ofNat 64 DEPTH ∧
      s'.getReg .x19 = BitVec.ofNat 64 (2 ^ (DEPTH - CAP_START)) ∧
      (∀ h < CAP_START, ∀ u < 2 ^ (DEPTH - h), readBuffer s' (COMMIT_TRAP_BASE + 32 * heapSlot h u) 32 =
        treeNode oracle.compression (honestLeafFn oracle.compression message salts) h u) ∧
      SaltsOK s' salts := by
  have hTD : COMMIT_TRAP_BASE = 4294971424 := rfl
  have hLEN : LENGTH = 16777216 := len_eq
  -- hardened init (words 146..154)
  obtain ⟨s0, seg0, hs0, pc0⟩ := CommitSeg.linear' oracle fcB_hinit fc_bm_hinit fcB_hinit_facts.2.1
    (by rw [fcB_hinit_facts.1]; decide) s hpc (fun i hi => by
      simp only [fcB_hinit_facts.1] at hi; interval_cases i <;> rfl)
  have regs0 : ∀ r, r ∉ [.x9, .x19, .x24, .x25] → s0.getReg r = s.getReg r := fun r hr => by
    rw [hs0]; exact foldl_execInstrBr_getReg_preserved fcB_hinit s r
      (reg_not_in_block fcB_hinit [.x9, .x19, .x24, .x25] (by decide) r hr)
  have mem0 : ∀ a, s0.getMem a = s.getMem a := fun a => by
    rw [hs0]; exact foldl_execInstrBr_getMem_outside_sd .x0 [] fcB_hinit s a (by decide) (by simp)
  have x9_0 : s0.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE := by
    rw [hs0]
    simp only [fcB_hinit, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, reduceCtorEq, ↓reduceIte, getReg_x0]
    decide
  have x24_0 : s0.getReg .x24 = BitVec.ofNat 64 1 := by
    rw [hs0]
    simp only [fcB_hinit, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, reduceCtorEq, ↓reduceIte, getReg_x0]
    decide
  have x25_0 : s0.getReg .x25 = BitVec.ofNat 64 17 := by
    rw [hs0]
    simp only [fcB_hinit, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, reduceCtorEq, ↓reduceIte, getReg_x0]
    decide
  have x19_0 : s0.getReg .x19 = BitVec.ofNat 64 (2 ^ (DEPTH - 1)) := by
    rw [hs0]
    simp only [fcB_hinit, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, reduceCtorEq, ↓reduceIte, getReg_x0]
    decide
  have abi0 : FastABI s0 := ⟨(regs0 .x5 (by decide)).trans habi.1,
    (regs0 .x11 (by decide)).trans habi.2.1, (regs0 .x13 (by decide)).trans habi.2.2⟩
  have low0 : ∀ h' < 1, ∀ u < 2 ^ (DEPTH - h'), readBuffer s0 (COMMIT_TRAP_BASE + 32 * heapSlot h' u) 32 =
      treeNode oracle.compression (honestLeafFn oracle.compression message salts) h' u := by
    intro h' hh' u hu
    obtain rfl : h' = 0 := by omega
    have hsl := heapSlot_lt_2len (u := u) (by decide) hu
    rw [readBuffer_32_congr _ s _ (by omega) (fun j _ => mem0 _)]
    exact hleaves u hu
  have zero0 : ∀ t, 1 ≤ t → t < 2 ^ (DEPTH - 1 + 1) → ∀ k < 4,
      s0.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * t + 8 * k)) = 0 := fun t h1 h2 k hk => by
    rw [mem0]; exact hzero t h1 h2 k hk
  have salts0 : SaltsOK s0 salts := fun i b hb => by
    have ha_lt : COMMIT_SALT_BASE + 16 * i.val + b < 2 ^ 64 := by
      have := i.isLt; unfold COMMIT_SALT_BASE; omega
    rw [maskSaltByte_eq_of_getMem_eq _ s b _ ha_lt (mem0 _)]
    exact hsalts i b hb
  have hH0 : ZeroUpper s0 SCRATCH_IO := ZeroUpper.of_frame hH (fun k _ => mem0 _)
  -- levels 1..16
  obtain ⟨s1, seg1, pc1, abi1, x9_1, x21_1, x22_1, x24_1, x25_1, x19_1, low1, zero1, salts1, hH1⟩ :=
    fc_hlevel_spec oracle message salts 1 (by decide) s0 (by rw [pc0, fcB_hinit_facts.1]) abi0 x9_0
      ((regs0 .x21 (by decide)).trans hx21) ((regs0 .x22 (by decide)).trans hx22) x24_0 x25_0 x19_0
      low0 zero0 salts0 hH0
  obtain ⟨s2, seg2, pc2, abi2, x9_2, x21_2, x22_2, x24_2, x25_2, x19_2, low2, zero2, salts2, hH2⟩ :=
    fc_hlevel_spec oracle message salts 2 (by decide) s1 pc1 abi1 x9_1 x21_1 x22_1 x24_1 x25_1 x19_1
      low1 zero1 salts1 hH1
  obtain ⟨s3, seg3, pc3, abi3, x9_3, x21_3, x22_3, x24_3, x25_3, x19_3, low3, zero3, salts3, hH3⟩ :=
    fc_hlevel_spec oracle message salts 3 (by decide) s2 pc2 abi2 x9_2 x21_2 x22_2 x24_2 x25_2 x19_2
      low2 zero2 salts2 hH2
  obtain ⟨s4, seg4, pc4, abi4, x9_4, x21_4, x22_4, x24_4, x25_4, x19_4, low4, zero4, salts4, hH4⟩ :=
    fc_hlevel_spec oracle message salts 4 (by decide) s3 pc3 abi3 x9_3 x21_3 x22_3 x24_3 x25_3 x19_3
      low3 zero3 salts3 hH3
  obtain ⟨s5, seg5, pc5, abi5, x9_5, x21_5, x22_5, x24_5, x25_5, x19_5, low5, zero5, salts5, hH5⟩ :=
    fc_hlevel_spec oracle message salts 5 (by decide) s4 pc4 abi4 x9_4 x21_4 x22_4 x24_4 x25_4 x19_4
      low4 zero4 salts4 hH4
  obtain ⟨s6, seg6, pc6, abi6, x9_6, x21_6, x22_6, x24_6, x25_6, x19_6, low6, zero6, salts6, hH6⟩ :=
    fc_hlevel_spec oracle message salts 6 (by decide) s5 pc5 abi5 x9_5 x21_5 x22_5 x24_5 x25_5 x19_5
      low5 zero5 salts5 hH5
  obtain ⟨s7, seg7, pc7, abi7, x9_7, x21_7, x22_7, x24_7, x25_7, x19_7, low7, zero7, salts7, hH7⟩ :=
    fc_hlevel_spec oracle message salts 7 (by decide) s6 pc6 abi6 x9_6 x21_6 x22_6 x24_6 x25_6 x19_6
      low6 zero6 salts6 hH6
  obtain ⟨s8, seg8, pc8, abi8, x9_8, x21_8, x22_8, x24_8, x25_8, x19_8, low8, zero8, salts8, hH8⟩ :=
    fc_hlevel_spec oracle message salts 8 (by decide) s7 pc7 abi7 x9_7 x21_7 x22_7 x24_7 x25_7 x19_7
      low7 zero7 salts7 hH7
  obtain ⟨s9, seg9, pc9, abi9, x9_9, x21_9, x22_9, x24_9, x25_9, x19_9, low9, zero9, salts9, hH9⟩ :=
    fc_hlevel_spec oracle message salts 9 (by decide) s8 pc8 abi8 x9_8 x21_8 x22_8 x24_8 x25_8 x19_8
      low8 zero8 salts8 hH8
  obtain ⟨s10, seg10, pc10, abi10, x9_10, x21_10, x22_10, x24_10, x25_10, x19_10, low10, zero10, salts10,
      hH10⟩ :=
    fc_hlevel_spec oracle message salts 10 (by decide) s9 pc9 abi9 x9_9 x21_9 x22_9 x24_9 x25_9 x19_9
      low9 zero9 salts9 hH9
  obtain ⟨s11, seg11, pc11, abi11, x9_11, x21_11, x22_11, x24_11, x25_11, x19_11, low11, zero11, salts11,
      hH11⟩ :=
    fc_hlevel_spec oracle message salts 11 (by decide) s10 pc10 abi10 x9_10 x21_10 x22_10 x24_10 x25_10
      x19_10 low10 zero10 salts10 hH10
  obtain ⟨s12, seg12, pc12, abi12, x9_12, x21_12, x22_12, x24_12, x25_12, x19_12, low12, zero12, salts12,
      hH12⟩ :=
    fc_hlevel_spec oracle message salts 12 (by decide) s11 pc11 abi11 x9_11 x21_11 x22_11 x24_11 x25_11
      x19_11 low11 zero11 salts11 hH11
  obtain ⟨s13, seg13, pc13, abi13, x9_13, x21_13, x22_13, x24_13, x25_13, x19_13, low13, zero13, salts13,
      hH13⟩ :=
    fc_hlevel_spec oracle message salts 13 (by decide) s12 pc12 abi12 x9_12 x21_12 x22_12 x24_12 x25_12
      x19_12 low12 zero12 salts12 hH12
  obtain ⟨s14, seg14, pc14, abi14, x9_14, x21_14, x22_14, x24_14, x25_14, x19_14, low14, zero14, salts14,
      hH14⟩ :=
    fc_hlevel_spec oracle message salts 14 (by decide) s13 pc13 abi13 x9_13 x21_13 x22_13 x24_13 x25_13
      x19_13 low13 zero13 salts13 hH13
  obtain ⟨s15, seg15, pc15, abi15, x9_15, x21_15, x22_15, x24_15, x25_15, x19_15, low15, zero15, salts15,
      hH15⟩ :=
    fc_hlevel_spec oracle message salts 15 (by decide) s14 pc14 abi14 x9_14 x21_14 x22_14 x24_14 x25_14
      x19_14 low14 zero14 salts14 hH14
  obtain ⟨s16, seg16, pc16, abi16, x9_16, -, -, x24_16, -, x19_16, low16, -, salts16, -⟩ :=
    fc_hlevel_spec oracle message salts 16 (by decide) s15 pc15 abi15 x9_15 x21_15 x22_15 x24_15 x25_15
      x19_15 low15 zero15 salts15 hH15
  -- word 226: `x25 := 24`
  obtain ⟨s17, seg17, hs17, pc17⟩ := CommitSeg.linear' oracle fcB_cinit fc_bm_cinit fcB_cinit_facts.2.1
    (by rw [fcB_cinit_facts.1]; decide) s16 pc16 (fun i hi => by
      simp only [fcB_cinit_facts.1] at hi; interval_cases i; rfl)
  have regs17 : ∀ r, r ≠ .x25 → s17.getReg r = s16.getReg r := fun r hr => by
    rw [hs17]; exact foldl_execInstrBr_getReg_preserved fcB_cinit s16 r
      (reg_not_in_block fcB_cinit [.x25] (by decide) r (by simpa using hr))
  have mem17 : ∀ a, s17.getMem a = s16.getMem a := fun a => by
    rw [hs17]; exact foldl_execInstrBr_getMem_outside_sd .x0 [] fcB_cinit s16 a (by decide) (by simp)
  refine ⟨s17, (seg0.trans (seg1.trans (seg2.trans (seg3.trans (seg4.trans (seg5.trans (seg6.trans
      (seg7.trans (seg8.trans (seg9.trans (seg10.trans (seg11.trans (seg12.trans (seg13.trans
      (seg14.trans (seg15.trans (seg16.trans seg17))))))))))))))))).cast
      (by rw [fcB_hinit_facts.1, fcB_cinit_facts.1]; decide)
      (by rw [fcB_hinit_facts.2.2, fcB_cinit_facts.2.2]; decide) (by decide),
    by rw [pc17, fcB_cinit_facts.1], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨(regs17 .x5 (by decide)).trans abi16.1, (regs17 .x11 (by decide)).trans abi16.2.1,
      (regs17 .x13 (by decide)).trans abi16.2.2⟩
  · exact (regs17 .x9 (by decide)).trans x9_16
  · exact (regs17 .x24 (by decide)).trans x24_16
  · rw [hs17]
    simp only [fcB_cinit, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, reduceCtorEq, ↓reduceIte, getReg_x0]
    decide
  · exact (regs17 .x19 (by decide)).trans x19_16
  · intro h' hh' u hu
    have hsl := heapSlot_lt_2len (u := u) (by have := cap_eq; have := depth_eq; omega) hu
    rw [readBuffer_32_congr _ s16 _ (by omega) (fun j _ => mem17 _)]
    exact low16 h' hh' u hu
  · intro i b hb
    have ha_lt : COMMIT_SALT_BASE + 16 * i.val + b < 2 ^ 64 := by
      have := i.isLt; unfold COMMIT_SALT_BASE; omega
    rw [maskSaltByte_eq_of_getMem_eq _ s16 b _ ha_lt (mem17 _)]
    exact salts16 i b hb

/-! ### Cap levels `h = 17..23` -/

/-! ### Cap-level helpers (A3) -/

/-- A `BLTU` on two registers holding small naturals: one step, one cycle, no state change but `pc`. -/
private theorem a3c_bltu (oracle : Oracle) {idx : Nat} (tgt : Nat) (r1 r2 : Reg) (off : BitVec 13)
    (hi : idx < 780)
    (hdec : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨idx, hi⟩) =
      some (.base (.BLTU r1 r2 off)))
    (htgt : fcPC idx + signExtend13 off = fcPC tgt)
    (s : MachineState) (hpc : s.pc = fcPC idx) (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h1 : s.getReg r1 = BitVec.ofNat 64 a) (h2 : s.getReg r2 = BitVec.ofNat 64 b) :
    CommitSeg oracle 1 1 0 s (execInstrBr s (.BLTU r1 r2 off)) ∧
      (execInstrBr s (.BLTU r1 r2 off)).pc = fcPC (if a < b then tgt else idx + 1) ∧
      (∀ r, (execInstrBr s (.BLTU r1 r2 off)).getReg r = s.getReg r) ∧
      (∀ addr, (execInstrBr s (.BLTU r1 r2 off)).getMem addr = s.getMem addr) := by
  refine ⟨CommitSeg.single oracle (.BLTU r1 r2 off) hi hdec (by simp) s hpc rfl, ?_,
    fun r => getReg_execInstrBr_of_ne s _ r (by simp [instrDestReg]),
    fun addr => getMem_execInstrBr_of_no_write s _ addr rfl⟩
  by_cases hab : a < b
  · simp only [execInstrBr, h1, h2, c_ult_of_lt ha hb hab, ↓reduceIte, setPC_pc, hpc, hab]
    exact htgt
  · simp only [execInstrBr, h1, h2, c_ult_of_ge ha hb (by omega), Bool.false_eq_true, ↓reduceIte,
      setPC_pc, hpc, hab, pc_add_4]
    exact congrArg (BitVec.ofNat 64) (by omega)

/-- One cap-node iteration at level `g + 1` (words 234..267: cap body and `BLTU x12, x27`). -/
private theorem a3c_cap_iter (oracle : Oracle) (message : Message) (salts : Index → Salt)
    (g : Nat) (hg : CAP_START ≤ g + 1 ∧ g + 1 < DEPTH) (u : Nat) (hu : u < 2 ^ (DEPTH - (g + 1)))
    (s : MachineState) (hpc : s.pc = fcPC 206) (habi : FastABI s)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * heapSlot g (2 * u)))
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * heapSlot (g + 1) u))
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 64 * 2 ^ (DEPTH - (g + 1))))
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 (95 + (g + 1)))
    (hlow : ∀ h' < g + 1, ∀ v < 2 ^ (DEPTH - h'), readBuffer s (COMMIT_TRAP_BASE + 32 * heapSlot h' v) 32 =
      treeNode oracle.compression (honestLeafFn oracle.compression message salts) h' v)
    (hcur : ∀ v < u, readBuffer s (COMMIT_TRAP_BASE + 32 * heapSlot (g + 1) v) 32 =
      treeNode oracle.compression (honestLeafFn oracle.compression message salts) (g + 1) v)
    (hsalts : SaltsOK s salts) :
    ∃ s', CommitSeg oracle 8 15 1 s s' ∧
      s'.pc = fcPC (if u + 1 < 2 ^ (DEPTH - (g + 1)) then 206 else 214) ∧ FastABI s' ∧
      s'.getReg .x8 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * heapSlot g (2 * (u + 1))) ∧
      s'.getReg .x12 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * heapSlot (g + 1) (u + 1)) ∧
      (∀ r, r ∉ [.x6, .x7, .x8, .x10, .x12, .x26, .x28, .x29, .x30, .x31] → s'.getReg r = s.getReg r) ∧
      (∀ h' < g + 1, ∀ v < 2 ^ (DEPTH - h'), readBuffer s' (COMMIT_TRAP_BASE + 32 * heapSlot h' v) 32 =
        treeNode oracle.compression (honestLeafFn oracle.compression message salts) h' v) ∧
      (∀ v < u + 1, readBuffer s' (COMMIT_TRAP_BASE + 32 * heapSlot (g + 1) v) 32 =
        treeNode oracle.compression (honestLeafFn oracle.compression message salts) (g + 1) v) ∧
      SaltsOK s' salts := by
  have hD : DEPTH = 24 := depth_eq
  have hC : CAP_START = 17 := cap_eq
  have hTD : COMMIT_TRAP_BASE = 4294971424 := rfl
  have hMEM : MEMORY_BYTES = 68719476736 := mem_eq
  have hLEN : LENGTH = 16777216 := len_eq
  have hng : 2 ^ (DEPTH - g) = 2 * 2 ^ (DEPTH - (g + 1)) := by
    rw [show DEPTH - g = DEPTH - (g + 1) + 1 by omega, Nat.pow_succ]; omega
  have hnb : 2 ^ (DEPTH - (g + 1)) ≤ 128 :=
    (Nat.pow_le_pow_right (by decide) (by omega : DEPTH - (g + 1) ≤ 7)).trans (by decide)
  have hn1 : 1 ≤ 2 ^ (DEPTH - (g + 1)) := Nat.one_le_two_pow
  let leafFn := honestLeafFn oracle.compression message salts
  have hclean : ∀ v, (treeNode oracle.compression leafFn g v).extractLsb' 248 8 = 0#8 := fun v =>
    treeNode_clean248 _ _ (honestLeafFn_clean248 _ _ _) g (by omega) v
  have hslot : ∀ h' v, heapSlot h' v = 2 ^ (DEPTH - h') + v := fun _ _ => rfl
  have hslotL : heapSlot g (2 * u) = 2 * 2 ^ (DEPTH - (g + 1)) + 2 * u := by rw [hslot, hng]
  have hslotO : heapSlot (g + 1) u = 2 ^ (DEPTH - (g + 1)) + u := rfl
  -- the cap body
  obtain ⟨s1, seg1, pc1, rb1, x8_1, x12_1, regs1, mem1⟩ :=
    fc_capBody_spec oracle (g + 1) hg (COMMIT_TRAP_BASE + 32 * heapSlot g (2 * u))
      (COMMIT_TRAP_BASE + 32 * heapSlot (g + 1) u)
      (treeNode oracle.compression leafFn g (2 * u)) (treeNode oracle.compression leafFn g (2 * u + 1))
      s hpc habi hx8 hx12 (by rw [hx20])
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (Or.inr (by omega))
      (hlow g (by omega) (2 * u) (by omega))
      (by
        rw [show COMMIT_TRAP_BASE + 32 * heapSlot g (2 * u) + 32 =
          COMMIT_TRAP_BASE + 32 * heapSlot g (2 * u + 1) by rw [hslotL, hslot, hng]; omega]
        exact hlow g (by omega) (2 * u + 1) (by omega))
      (hclean _) (hclean _)
  -- the loop branch
  obtain ⟨seg2, pc2, regs2, mem2⟩ := a3c_bltu oracle 206 .x12 .x27 0x1fe4#13 (by decide) fc_dec_213
    (by decide) s1 pc1 (COMMIT_TRAP_BASE + 32 * heapSlot (g + 1) u + 32)
    (COMMIT_TRAP_BASE + 64 * 2 ^ (DEPTH - (g + 1))) (by omega) (by omega) x12_1
    ((regs1 .x27 (by decide)).trans hx27)
  have hframe : ∀ addr, (∀ j < 4, addr ≠ BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * heapSlot (g + 1) u + 8 * j)) →
      (execInstrBr s1 (.BLTU .x12 .x27 0x1fe4#13)).getMem addr = s.getMem addr := fun addr h =>
    (mem2 addr).trans (mem1 addr h)
  have hslot_lt : heapSlot (g + 1) u < 2 * LENGTH := heapSlot_lt_2len (by omega) hu
  refine ⟨_, (seg1.trans seg2).cast rfl rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pc2]
    by_cases hlt : u + 1 < 2 ^ (DEPTH - (g + 1))
    · simp only [hlt, ↓reduceIte, show COMMIT_TRAP_BASE + 32 * heapSlot (g + 1) u + 32 <
        COMMIT_TRAP_BASE + 64 * 2 ^ (DEPTH - (g + 1)) by omega]
    · simp only [hlt, ↓reduceIte, show ¬ (COMMIT_TRAP_BASE + 32 * heapSlot (g + 1) u + 32 <
        COMMIT_TRAP_BASE + 64 * 2 ^ (DEPTH - (g + 1))) by omega]
  · exact ⟨(regs2 _).trans ((regs1 .x5 (by decide)).trans habi.1),
      (regs2 _).trans ((regs1 .x11 (by decide)).trans habi.2.1),
      (regs2 _).trans ((regs1 .x13 (by decide)).trans habi.2.2)⟩
  · rw [regs2, x8_1]; exact congrArg (BitVec.ofNat 64) (by simp only [hslot, hng]; omega)
  · rw [regs2, x12_1]; exact congrArg (BitVec.ofNat 64) (by simp only [hslot]; omega)
  · intro r hr; rw [regs2, regs1 r hr]
  · intro h' hh' v hv
    have hne := heapSlot_ne_of_lt (u1 := v) hh' (by omega) hu
    have hsl := heapSlot_lt_2len (u := v) (by omega) hv
    rw [readBuffer_32_congr _ s _ (by omega) (fun j hj => hframe _
      (fun k hk => heap_word_ne_heap_word hsl hslot_lt hj hk hne))]
    exact hlow h' hh' v hv
  · intro v hv
    by_cases hvu : v = u
    · subst hvu
      rw [readBuffer_32_congr _ s1 _ (by omega) (fun j hj => mem2 _), rb1]
      rfl
    · have hne := heapSlot_ne_same (h := g + 1) hvu
      have hsl := heapSlot_lt_2len (u := v) (by omega) (by omega : v < 2 ^ (DEPTH - (g + 1)))
      rw [readBuffer_32_congr _ s _ (by omega) (fun j hj => hframe _
        (fun k hk => heap_word_ne_heap_word hsl hslot_lt hj hk hne))]
      exact hcur v (by omega)
  · intro i b hb
    have ha_lt : COMMIT_SALT_BASE + 16 * i.val + b < 2 ^ 64 := by
      have := i.isLt; unfold COMMIT_SALT_BASE; omega
    rw [maskSaltByte_eq_of_getMem_eq _ s b _ ha_lt
      (hframe _ (fun k hk => salt_dw_ne_heap_word hb hslot_lt hk))]
    exact hsalts i b hb

/-- The inner cap loop: `rem` iterations from node `u` (word 234) to word 268. -/
private theorem a3c_cap_loop (oracle : Oracle) (message : Message) (salts : Index → Salt)
    (g : Nat) (hg : CAP_START ≤ g + 1 ∧ g + 1 < DEPTH) :
    ∀ rem u, 1 ≤ rem → u + rem = 2 ^ (DEPTH - (g + 1)) → ∀ s : MachineState,
    s.pc = fcPC 206 → FastABI s →
    s.getReg .x8 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * heapSlot g (2 * u)) →
    s.getReg .x12 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * heapSlot (g + 1) u) →
    s.getReg .x27 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 64 * 2 ^ (DEPTH - (g + 1))) →
    s.getReg .x20 = BitVec.ofNat 64 (95 + (g + 1)) →
    (∀ h' < g + 1, ∀ v < 2 ^ (DEPTH - h'), readBuffer s (COMMIT_TRAP_BASE + 32 * heapSlot h' v) 32 =
      treeNode oracle.compression (honestLeafFn oracle.compression message salts) h' v) →
    (∀ v < u, readBuffer s (COMMIT_TRAP_BASE + 32 * heapSlot (g + 1) v) 32 =
      treeNode oracle.compression (honestLeafFn oracle.compression message salts) (g + 1) v) →
    SaltsOK s salts →
    ∃ s', CommitSeg oracle (8 * rem) (15 * rem) rem s s' ∧ s'.pc = fcPC 214 ∧ FastABI s' ∧
      (∀ r, r ∉ [.x6, .x7, .x8, .x10, .x12, .x26, .x28, .x29, .x30, .x31] → s'.getReg r = s.getReg r) ∧
      (∀ h' < g + 1 + 1, ∀ v < 2 ^ (DEPTH - h'), readBuffer s' (COMMIT_TRAP_BASE + 32 * heapSlot h' v) 32 =
        treeNode oracle.compression (honestLeafFn oracle.compression message salts) h' v) ∧
      SaltsOK s' salts := by
  intro rem
  induction rem with
  | zero => intro u h0; omega
  | succ rem' ih =>
    intro u _ hsum s hpc habi hx8 hx12 hx27 hx20 hlow hcur hsalts
    obtain ⟨s1, seg1, pc1, abi1, x8_1, x12_1, regs1, low1, cur1, salts1⟩ :=
      a3c_cap_iter oracle message salts g hg u (by omega) s hpc habi hx8 hx12 hx27 hx20 hlow hcur hsalts
    rcases Nat.eq_zero_or_pos rem' with h0 | hpos
    · subst h0
      have hnot : ¬ (u + 1 < 2 ^ (DEPTH - (g + 1))) := by omega
      simp only [hnot, ↓reduceIte] at pc1
      refine ⟨s1, seg1, pc1, abi1, regs1, fun h' hh' v hv => ?_, salts1⟩
      by_cases heq : h' = g + 1
      · subst heq; exact cur1 v (by omega)
      · exact low1 h' (by omega) v hv
    · have hlt : u + 1 < 2 ^ (DEPTH - (g + 1)) := by omega
      simp only [hlt, ↓reduceIte] at pc1
      obtain ⟨s2, seg2, pc2, abi2, regs2, low2, salts2⟩ := ih (u + 1) hpos (by omega) s1 pc1 abi1 x8_1 x12_1
        ((regs1 .x27 (by decide)).trans hx27) ((regs1 .x20 (by decide)).trans hx20) low1 cur1 salts1
      exact ⟨s2, (seg1.trans seg2).cast (by ring) (by ring) (by ring), pc2, abi2,
        fun r hr => (regs2 r hr).trans (regs1 r hr), low2, salts2⟩


/-- One cap level: word 227 to word 227 (next level) or word 271 (after `h = 23`). -/
theorem fc_clevel_spec (oracle : Oracle) (message : Message) (salts : Index → Salt)
    (h : Nat) (hh : CAP_START ≤ h ∧ h < DEPTH) (s : MachineState) (hpc : s.pc = fcPC 200) (habi : FastABI s)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 h) (hx25 : s.getReg .x25 = BitVec.ofNat 64 DEPTH)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 (2 ^ (DEPTH - h)))
    (hlow : ∀ h' < h, ∀ u < 2 ^ (DEPTH - h'), readBuffer s (COMMIT_TRAP_BASE + 32 * heapSlot h' u) 32 =
      treeNode oracle.compression (honestLeafFn oracle.compression message salts) h' u)
    (hsalts : SaltsOK s salts) :
    ∃ s', CommitSeg oracle (8 * 2 ^ (DEPTH - h) + 9) (15 * 2 ^ (DEPTH - h) + 9) (2 ^ (DEPTH - h)) s s' ∧
      s'.pc = fcPC (if h + 1 < DEPTH then 200 else 217) ∧ FastABI s' ∧
      s'.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE ∧
      s'.getReg .x24 = BitVec.ofNat 64 (h + 1) ∧ s'.getReg .x25 = BitVec.ofNat 64 DEPTH ∧
      s'.getReg .x19 = BitVec.ofNat 64 (2 ^ (DEPTH - h - 1)) ∧
      (∀ h' < h + 1, ∀ u < 2 ^ (DEPTH - h'), readBuffer s' (COMMIT_TRAP_BASE + 32 * heapSlot h' u) 32 =
        treeNode oracle.compression (honestLeafFn oracle.compression message salts) h' u) ∧
      SaltsOK s' salts := by
  obtain ⟨hh1, hh2⟩ := hh
  obtain ⟨g, rfl⟩ : ∃ g, h = g + 1 := ⟨h - 1, by have := cap_eq; omega⟩
  have hD : DEPTH = 24 := depth_eq
  have hC : CAP_START = 17 := cap_eq
  have hTD : COMMIT_TRAP_BASE = 4294971424 := rfl
  have hLEN : LENGTH = 16777216 := len_eq
  have hng : 2 ^ (DEPTH - g) = 2 * 2 ^ (DEPTH - (g + 1)) := by
    rw [show DEPTH - g = DEPTH - (g + 1) + 1 by omega, Nat.pow_succ]; omega
  have hnb : 2 ^ (DEPTH - (g + 1)) ≤ 128 :=
    (Nat.pow_le_pow_right (by decide) (by omega : DEPTH - (g + 1) ≤ 7)).trans (by decide)
  have hn1 : 1 ≤ 2 ^ (DEPTH - (g + 1)) := Nat.one_le_two_pow
  have hslot : ∀ h' v, heapSlot h' v = 2 ^ (DEPTH - h') + v := fun _ _ => rfl
  -- level setup (words 227..233)
  obtain ⟨s1, seg1, hs1, pc1⟩ := CommitSeg.linear' oracle fcB_clevel fc_bm_clevel fcB_clevel_facts.2.1
    (by rw [fcB_clevel_facts.1]; decide) s hpc (fun i hi => by
      simp only [fcB_clevel_facts.1] at hi; interval_cases i <;> rfl)
  have regs1 : ∀ r, r ∉ [.x6, .x8, .x12, .x20, .x27] → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1]; exact foldl_execInstrBr_getReg_preserved fcB_clevel s r
      (reg_not_in_block fcB_clevel [.x6, .x8, .x12, .x20, .x27] (by decide) r hr)
  have mem1 : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1]; exact foldl_execInstrBr_getMem_outside_sd .x0 [] fcB_clevel s a (by decide) (by simp)
  have x8_1 : s1.getReg .x8 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * heapSlot g (2 * 0)) := by
    rw [hs1]
    simp only [fcB_clevel, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx9, hx19, sh6_toNat, c_ofNat_shl, c_ofNat_add]
    congr 1; rw [hslot, hng]; omega
  have x12_1 : s1.getReg .x12 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * heapSlot (g + 1) 0) := by
    rw [hs1]
    simp only [fcB_clevel, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx9, hx19, sh5_toNat, c_ofNat_shl, c_ofNat_add]
    congr 1; rw [hslot]; omega
  have x27_1 : s1.getReg .x27 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 64 * 2 ^ (DEPTH - (g + 1))) := by
    rw [hs1]
    simp only [fcB_clevel, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx9, hx19, sh6_toNat, c_ofNat_shl, c_ofNat_add,
      c_se12_0, bv64_add_zero]
    congr 1; omega
  have x20_1 : s1.getReg .x20 = BitVec.ofNat 64 (95 + (g + 1)) := by
    rw [hs1]
    simp only [fcB_clevel, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx24, c_se12_95, c_ofNat_add]
    rw [Nat.add_comm (g + 1) 95]
  have abi1 : FastABI s1 := ⟨(regs1 .x5 (by decide)).trans habi.1,
    (regs1 .x11 (by decide)).trans habi.2.1, (regs1 .x13 (by decide)).trans habi.2.2⟩
  have low1 : ∀ h' < g + 1, ∀ v < 2 ^ (DEPTH - h'), readBuffer s1 (COMMIT_TRAP_BASE + 32 * heapSlot h' v) 32 =
      treeNode oracle.compression (honestLeafFn oracle.compression message salts) h' v := fun h' hh' v hv => by
    have hsl := heapSlot_lt_2len (u := v) (by omega) hv
    rw [readBuffer_32_congr _ s _ (by unfold COMMIT_TRAP_BASE; omega) (fun j _ => mem1 _)]
    exact hlow h' hh' v hv
  have salts1 : SaltsOK s1 salts := fun i b hb => by
    have ha_lt : COMMIT_SALT_BASE + 16 * i.val + b < 2 ^ 64 := by
      have := i.isLt; unfold COMMIT_SALT_BASE; omega
    rw [maskSaltByte_eq_of_getMem_eq _ s b _ ha_lt (mem1 _)]
    exact hsalts i b hb
  -- the nodes of the level (words 234..267, `2^(DEPTH-h)` times)
  obtain ⟨s2, seg2, pc2, abi2, regs2, low2, salts2⟩ :=
    a3c_cap_loop oracle message salts g ⟨hh1, hh2⟩ (2 ^ (DEPTH - (g + 1))) 0 hn1 (by omega) s1
      (by rw [pc1, fcB_clevel_facts.1]) abi1 x8_1 x12_1 x27_1 x20_1 low1
      (fun v hv => absurd hv (Nat.not_lt_zero _)) salts1
  have R2 : ∀ r, r ∉ [.x6, .x7, .x8, .x10, .x12, .x20, .x26, .x27, .x28, .x29, .x30, .x31] →
      s2.getReg r = s.getReg r := fun r hr =>
    (regs2 r (fun hm => hr (mem_subset_of_all _ _ (by decide) hm))).trans
      (regs1 r (fun hm => hr (mem_subset_of_all _ _ (by decide) hm)))
  -- level advance (words 268..269) and the level branch (word 270)
  obtain ⟨s3, seg3, hs3, pc3⟩ := CommitSeg.linear' oracle fcB_cnext fc_bm_cnext fcB_cnext_facts.2.1
    (by rw [fcB_cnext_facts.1]; decide) s2 pc2 (fun i hi => by
      simp only [fcB_cnext_facts.1] at hi; interval_cases i <;> rfl)
  have regs3 : ∀ r, r ∉ [.x19, .x24] → s3.getReg r = s2.getReg r := fun r hr => by
    rw [hs3]; exact foldl_execInstrBr_getReg_preserved fcB_cnext s2 r
      (reg_not_in_block fcB_cnext [.x19, .x24] (by decide) r hr)
  have mem3 : ∀ a, s3.getMem a = s2.getMem a := fun a => by
    rw [hs3]; exact foldl_execInstrBr_getMem_outside_sd .x0 [] fcB_cnext s2 a (by decide) (by simp)
  have x24_3 : s3.getReg .x24 = BitVec.ofNat 64 (g + 1 + 1) := by
    rw [hs3]
    simp only [fcB_cnext, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, reduceCtorEq, ↓reduceIte, R2 .x24 (by decide), hx24, c_se12_1, c_ofNat_add]
  have x19_3 : s3.getReg .x19 = BitVec.ofNat 64 (2 ^ (DEPTH - (g + 1) - 1)) := by
    rw [hs3]
    simp only [fcB_cnext, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, reduceCtorEq, ↓reduceIte, R2 .x19 (by decide), hx19, sh1_toNat,
      c_ofNat_shr _ 1 (by omega : 2 ^ (DEPTH - (g + 1)) < 2 ^ 64)]
    rw [Nat.pow_div (by omega : 1 ≤ DEPTH - (g + 1)) (by decide : 0 < 2)]
  have x25_3 : s3.getReg .x25 = BitVec.ofNat 64 DEPTH :=
    (regs3 .x25 (by decide)).trans ((R2 .x25 (by decide)).trans hx25)
  obtain ⟨seg4, pc4, regs4, mem4⟩ := a3c_bltu oracle 200 .x24 .x25 0x1fc0#13 (by decide) fc_dec_216
    (by decide) s3 (by rw [pc3, fcB_cnext_facts.1]) (g + 1 + 1) DEPTH (by omega) (by omega) x24_3 x25_3
  refine ⟨_, (seg1.trans (seg2.trans (seg3.trans seg4))).cast
      (by rw [fcB_clevel_facts.1, fcB_cnext_facts.1]; omega)
      (by rw [fcB_clevel_facts.2.2, fcB_cnext_facts.2.2]; omega) (by omega),
    pc4, ?_, ?_, ?_, (regs4 .x25).trans x25_3, ?_, ?_, ?_⟩
  · exact ⟨(regs4 _).trans ((regs3 .x5 (by decide)).trans abi2.1),
      (regs4 _).trans ((regs3 .x11 (by decide)).trans abi2.2.1),
      (regs4 _).trans ((regs3 .x13 (by decide)).trans abi2.2.2)⟩
  · rw [regs4, regs3 .x9 (by decide), R2 .x9 (by decide), hx9]
  · rw [regs4, x24_3]
  · rw [regs4, x19_3]
  · intro h' hh' v hv
    have hsl := heapSlot_lt_2len (u := v) (by omega) hv
    rw [readBuffer_32_congr _ s2 _ (by unfold COMMIT_TRAP_BASE; omega)
      (fun j _ => (mem4 _).trans (mem3 _))]
    exact low2 h' hh' v hv
  · intro i b hb
    have ha_lt : COMMIT_SALT_BASE + 16 * i.val + b < 2 ^ 64 := by
      have := i.isLt; unfold COMMIT_SALT_BASE; omega
    rw [maskSaltByte_eq_of_getMem_eq _ s2 b _ ha_lt ((mem4 _).trans (mem3 _))]
    exact salts2 i b hb

/-- The cap phase: word 227 (`h = 17`) to word 271. -/
theorem fc_cap_phase (oracle : Oracle) (message : Message) (salts : Index → Salt)
    (s : MachineState) (hpc : s.pc = fcPC 200) (habi : FastABI s)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 CAP_START) (hx25 : s.getReg .x25 = BitVec.ofNat 64 DEPTH)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 (2 ^ (DEPTH - CAP_START)))
    (hlow : ∀ h < CAP_START, ∀ u < 2 ^ (DEPTH - h), readBuffer s (COMMIT_TRAP_BASE + 32 * heapSlot h u) 32 =
      treeNode oracle.compression (honestLeafFn oracle.compression message salts) h u)
    (hsalts : SaltsOK s salts) :
    ∃ s', CommitSeg oracle 2095 3873 254 s s' ∧
      s'.pc = fcPC 217 ∧ FastABI s' ∧
      s'.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE ∧
      (∀ h < DEPTH, ∀ u < 2 ^ (DEPTH - h), readBuffer s' (COMMIT_TRAP_BASE + 32 * heapSlot h u) 32 =
        treeNode oracle.compression (honestLeafFn oracle.compression message salts) h u) ∧
      SaltsOK s' salts := by
  obtain ⟨s1, seg1, pc1, abi1, x9_1, x24_1, x25_1, x19_1, low1, salts1⟩ :=
    fc_clevel_spec oracle message salts 17 (by decide) s hpc habi hx9 hx24 hx25 hx19 hlow hsalts
  obtain ⟨s2, seg2, pc2, abi2, x9_2, x24_2, x25_2, x19_2, low2, salts2⟩ :=
    fc_clevel_spec oracle message salts 18 (by decide) s1 pc1 abi1 x9_1 x24_1 x25_1 x19_1 low1 salts1
  obtain ⟨s3, seg3, pc3, abi3, x9_3, x24_3, x25_3, x19_3, low3, salts3⟩ :=
    fc_clevel_spec oracle message salts 19 (by decide) s2 pc2 abi2 x9_2 x24_2 x25_2 x19_2 low2 salts2
  obtain ⟨s4, seg4, pc4, abi4, x9_4, x24_4, x25_4, x19_4, low4, salts4⟩ :=
    fc_clevel_spec oracle message salts 20 (by decide) s3 pc3 abi3 x9_3 x24_3 x25_3 x19_3 low3 salts3
  obtain ⟨s5, seg5, pc5, abi5, x9_5, x24_5, x25_5, x19_5, low5, salts5⟩ :=
    fc_clevel_spec oracle message salts 21 (by decide) s4 pc4 abi4 x9_4 x24_4 x25_4 x19_4 low4 salts4
  obtain ⟨s6, seg6, pc6, abi6, x9_6, x24_6, x25_6, x19_6, low6, salts6⟩ :=
    fc_clevel_spec oracle message salts 22 (by decide) s5 pc5 abi5 x9_5 x24_5 x25_5 x19_5 low5 salts5
  obtain ⟨s7, seg7, pc7, abi7, x9_7, -, -, -, low7, salts7⟩ :=
    fc_clevel_spec oracle message salts 23 (by decide) s6 pc6 abi6 x9_6 x24_6 x25_6 x19_6 low6 salts6
  exact ⟨s7, (seg1.trans (seg2.trans (seg3.trans (seg4.trans (seg5.trans (seg6.trans seg7)))))).cast
    (by decide) (by decide) (by decide), pc7, abi7, x9_7, low7, salts7⟩

end CommitGolfCandidate
