import CommitGolfCandidate.FastCommit.Node

/-! Lane A, fast S1U1 commit: cap node body (levels `h = 17..23`) and the root (`h = 24`).
Owner: A4. Consumed by `Loops.lean` / `Main.lean` (A5).

Cap node = words 234..266 (`fcB_cpack` 24, E258, `fcB_cpost` 8); 33 steps, 40 cycles, 1 call: the same
in-place `packPair31` as the node (tag `x20 = (95+h) <<< 56`, i.e. `0x70 + h - 17`), call `P -> O`,
restore, `sb x0, 31(O)` (= `mask248`), `O += 32`, `P += 64`.
Root = words 271..309 (`fcB_root` 31, E302, `fcB_rpost` 7); 39 steps, 46 cycles, 1 call:
`P := TD + 64`, tag `0x77`, `a2 := COMMIT_ROOT_BASE`, pack, call, restore, `x5 := 1`, `x10 := 0`;
word 310 is the HALT ECALL (1 cycle, handled in `Main.lean`).
Models: a008ce36 `CommitProof.commit_cap_inner_step` / `commit_phase4`, `sub_pack_pair31_spec`. -/

namespace CommitGolfCandidate
open CommitGolf CommitGolf.Riscv CommitGolf.ArtifactEncoding RiscvZkvm.Rv64 OracleComp OracleSpec

attribute [local irreducible] CommitGolf.Artifact.commitCode CommitGolf.Artifact.commitData

/-- Four words at `O` determine the digest read there. -/
theorem fcN_readBuffer_of_words (s : MachineState) (O : Nat) (hal : O % 8 = 0) (d : Digest)
    (hw : ∀ j < 4, s.getMem (BitVec.ofNat 64 (O + 8 * j)) = wordOf256 d j) :
    readBuffer s O 32 = d := by
  have h0 := hw 0 (by decide)
  have h1 := hw 1 (by decide)
  have h2 := hw 2 (by decide)
  have h3 := hw 3 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero] at h0
  rw [readBuffer_32_eq_ofWords4 s O hal, h0, h1, h2, h3, ofWords4_wordOf256]

theorem fcN_replaceByte7_zero (w : Word64) : replaceByte w 7 0#8 = (w <<< 8) >>> 8 := by
  rw [fc_replaceByte7]
  simp

theorem fc_capBody_spec (oracle : Oracle) (h : Nat) (hh : CAP_START ≤ h ∧ h < DEPTH)
    (P O : Nat) (L R : Digest)
    (s : MachineState) (hpc : s.pc = fcPC 234) (habi : FastABI s)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 P) (hx12 : s.getReg .x12 = BitVec.ofNat 64 O)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 (95 + h) <<< 56)
    (hP : P % 8 = 0 ∧ P + 64 ≤ MEMORY_BYTES) (hO : O % 8 = 0 ∧ O + 32 ≤ MEMORY_BYTES)
    (hdisj : P + 64 ≤ O ∨ O + 32 ≤ P)
    (hL : readBuffer s P 32 = L) (hR : readBuffer s (P + 32) 32 = R)
    (hLc : L.extractLsb' 248 8 = 0#8) (hRc : R.extractLsb' 248 8 = 0#8) :
    ∃ s', CommitSeg oracle 33 40 1 s s' ∧ s'.pc = fcPC 267 ∧
      readBuffer s' O 32 = parentDigest oracle.compression h L R ∧
      s'.getReg .x8 = BitVec.ofNat 64 (P + 64) ∧ s'.getReg .x12 = BitVec.ofNat 64 (O + 32) ∧
      (∀ r, r ∉ [.x6, .x7, .x8, .x10, .x12, .x26, .x28, .x29, .x30, .x31] → s'.getReg r = s.getReg r) ∧
      (∀ addr, (∀ j < 4, addr ≠ BitVec.ofNat 64 (O + 8 * j)) → s'.getMem addr = s.getMem addr) := by
  have hcap : CAP_START = 17 := rfl
  have hdep : DEPTH = 24 := rfl
  have hOlt : O + 32 < 2 ^ 64 := fcN_mem_lt _ hO.2
  have hOne : ∀ a b, a < 32 → b < 32 → a ≠ b →
      BitVec.ofNat 64 (O + a) ≠ BitVec.ofNat 64 (O + b) := fun a b ha hb hab =>
    bv64_ne_of_lt (by omega) (by omega) (by omega)
  have hcpack : fcB_cpack = fcB_npack := rfl
  have bm_pack := fc_bm_cpack
  rw [hcpack] at bm_pack
  have hcpost : fcB_cpost = fcN_restore ++ ([.SB .x12 .x0 0x1f#12] ++
      [.ADDI .x12 .x12 0x20#12, .ADDI .x8 .x8 0x40#12]) := rfl
  have bm_post := fc_bm_cpost
  rw [hcpost] at bm_post
  obtain ⟨bm_rest, bm_post2⟩ := fcN_bm_split bm_post
  obtain ⟨bm_sb, bm_adv⟩ := fcN_bm_split bm_post2
  change BlockMatches _ 264 _ at bm_sb
  change BlockMatches _ 265 _ at bm_adv
  -- pack + call + restore
  obtain ⟨s3, seg3, hpc3, hout3, hframe3, -, hregs3⟩ := fcN_packCall oracle 234 (by decide)
    (by decide) bm_pack fc_dec_258 bm_rest P O (95 + h) (by omega) L R s hpc habi hx8 hx12 hx20
    hP hO hdisj hL hR hLc hRc
  generalize hd : oracle.compression (packPair31 L R (BitVec.ofNat 8 (95 + h))) = d at hout3
  have hx12_3 : s3.getReg .x12 = BitVec.ofNat 64 O := (hregs3 _ (by decide)).trans hx12
  -- sb x0, 31(O): mask248
  have hval4 : ∀ (i : Nat) (hi : i < [Instr.SB .x12 .x0 0x1f#12].length),
      memoryArgumentsValid (([Instr.SB .x12 .x0 0x1f#12].take i).foldl execInstrBr s3)
        [Instr.SB .x12 .x0 0x1f#12][i] = true := by
    apply memValid_foldl_of_preserved
    intro ins hins
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
    subst hins
    refine ⟨by decide, ?_⟩
    rw [hx12_3, fcN_se12_31, c_ofNat_add]
    exact accessValid_1_of_lt _ (by omega)
  obtain ⟨s4, seg4, hs4, hpc4⟩ := CommitSeg.linear' oracle [Instr.SB .x12 .x0 0x1f#12] bm_sb rfl
    (by decide) s3 (by rw [hpc3]) hval4
  have hs4' : s4 = execInstrBr s3 (.SB .x12 .x0 0x1f#12) := hs4
  have hsb := fc_execSB s3 .x12 .x0 0x1f#12 O 31 hx12_3 fcN_se12_31 (by omega)
  rw [show 8 * ((O + 31) / 8) = O + 24 by omega, show (O + 31) % 8 = 7 by omega, ← hs4',
    getReg_x0] at hsb
  obtain ⟨hsb24, hsbmem, hsbreg, -⟩ := hsb
  -- advance pointers
  obtain ⟨s5, seg5, hs5, hpc5⟩ := CommitSeg.linear' oracle _ bm_adv rfl (by decide) s4
    (by rw [hpc4]; rfl) (by intro i hi; simp at hi; interval_cases i <;> rfl)
  have h5mem : ∀ a, s5.getMem a = s4.getMem a := fun a => by rw [hs5]; rfl
  have h5reg : ∀ r, r ≠ .x8 → r ≠ .x12 → s5.getReg r = s4.getReg r := fun r h8 h12 => by
    rw [hs5]
    exact foldl_execInstrBr_getReg_preserved _ s4 r
      (reg_not_in_block _ [.x12, .x8] (by decide) r (by simp [h8, h12]))
  have hpd : parentDigest oracle.compression h L R = mask248 d := by
    have h1 : 0x70 + (h - 17) = 95 + h := by omega
    simp only [parentDigest, hcap, hdep, show ¬ h < 17 by omega, show h < 24 by omega, ↓reduceIte, h1]
    rw [hd]
  refine ⟨s5, ((seg3.trans seg4).trans seg5).cast rfl (by simp [blockCycles, instructionCycles]) rfl,
    by rw [hpc5]; rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpd]
    apply fcN_readBuffer_of_words s5 O hO.1
    intro j hj
    obtain ⟨m0, m1, m2, m3⟩ := mask248_wordOf256 d
    rw [h5mem]
    interval_cases j
    · rw [hsbmem _ (by simpa using hOne 0 24 (by omega) (by omega) (by omega)), m0]
      simpa using hout3 0 (by decide)
    · rw [hsbmem _ (hOne 8 24 (by omega) (by omega) (by omega)), m1]
      exact hout3 1 (by decide)
    · rw [hsbmem _ (hOne 16 24 (by omega) (by omega) (by omega)), m2]
      exact hout3 2 (by decide)
    · rw [show O + 8 * 3 = O + 24 by omega, hsb24, m3, show (0#64 : Word).truncate 8 = 0#8 from rfl,
        fcN_replaceByte7_zero]
      have := hout3 3 (by decide)
      rw [show O + 8 * 3 = O + 24 by omega] at this
      rw [this]
  · rw [hs5]
    simp only [List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, reduceCtorEq, ↓reduceIte]
    rw [hsbreg, hregs3 _ (by decide), hx8, c_se12_64, c_ofNat_add]
  · rw [hs5]
    simp only [List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, reduceCtorEq, ↓reduceIte]
    rw [hsbreg, hx12_3, c_se12_32, c_ofNat_add]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [h5reg r hr.2.2.1 hr.2.2.2.2.1, hsbreg, hregs3 r (by simp [hr])]
  · intro addr hout
    rw [h5mem, hsbmem _ (by simpa using hout 3 (by decide)), hframe3 _ hout]

/-- Root (words 271..309), ending just before the HALT ECALL at word 310. -/
theorem fc_root_spec (oracle : Oracle) (L R : Digest)
    (s : MachineState) (hpc : s.pc = fcPC 271) (habi : FastABI s)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE)
    (hL : readBuffer s (COMMIT_TRAP_BASE + 64) 32 = L) (hR : readBuffer s (COMMIT_TRAP_BASE + 96) 32 = R)
    (hLc : L.extractLsb' 248 8 = 0#8) (hRc : R.extractLsb' 248 8 = 0#8) :
    ∃ s', CommitSeg oracle 39 46 1 s s' ∧ s'.pc = fcPC 310 ∧
      s'.getReg .x5 = 1 ∧ s'.getReg .x10 = 0 ∧
      readBuffer s' COMMIT_ROOT_BASE 32 = parentDigest oracle.compression DEPTH L R ∧
      (∀ addr, (∀ j < 4, addr ≠ BitVec.ofNat 64 (COMMIT_ROOT_BASE + 8 * j)) →
        s'.getMem addr = s.getMem addr) := by
  have hcap : CAP_START = 17 := rfl
  have hdep : DEPTH = 24 := rfl
  have hroot : fcB_root = [.ADDI .x8 .x9 0x40#12, .ADDI .x6 .x0 0x77#12, .SLLI .x20 .x6 0x38#6,
      .ADDI .x12 .x0 0x400#12, .SLLI .x12 .x12 0xb#6, .ADDI .x12 .x12 0x2#12, .SLLI .x12 .x12 0xb#6] ++
      fcB_npack := rfl
  have bm_root := fc_bm_root
  rw [hroot] at bm_root
  obtain ⟨bm_pre, bm_pack⟩ := fcN_bm_split bm_root
  change BlockMatches _ 278 _ at bm_pack
  have hrpost : fcB_rpost = fcN_restore ++ [.ADDI .x5 .x0 0x1#12, .ADDI .x10 .x0 0x0#12] := rfl
  have bm_post := fc_bm_rpost
  rw [hrpost] at bm_post
  obtain ⟨bm_rest, bm_fin⟩ := fcN_bm_split bm_post
  change BlockMatches _ 308 _ at bm_fin
  -- prefix: P := TD + 64, tag 0x77, a2 := COMMIT_ROOT_BASE
  obtain ⟨s0, seg0, hs0, hpc0⟩ := CommitSeg.linear' oracle _ bm_pre rfl (by decide) s hpc
    (by intro i hi; simp at hi; interval_cases i <;> rfl)
  have h0mem : ∀ a, s0.getMem a = s.getMem a := fun a => by rw [hs0]; rfl
  have h0reg : ∀ r, r ∉ [.x8, .x6, .x20, .x12] → s0.getReg r = s.getReg r := fun r hr => by
    rw [hs0]
    exact foldl_execInstrBr_getReg_preserved _ s r
      (reg_not_in_block _ [.x8, .x6, .x20, .x12] (by decide) r hr)
  have hx8_0 : s0.getReg .x8 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 64) := by
    rw [hs0]
    simp only [List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, reduceCtorEq, ↓reduceIte]
    rw [hx9, c_se12_64, c_ofNat_add]
  have hx20_0 : s0.getReg .x20 = BitVec.ofNat 64 119 <<< 56 := by
    rw [hs0]
    simp only [List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, reduceCtorEq, ↓reduceIte, getReg_x0]
    rfl
  have hx12_0 : s0.getReg .x12 = BitVec.ofNat 64 COMMIT_ROOT_BASE := by
    rw [hs0]
    simp only [List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, reduceCtorEq, ↓reduceIte, getReg_x0]
    rfl
  have habi0 : FastABI s0 := habi.of_regs (h0reg _ (by decide)) (h0reg _ (by decide))
    (h0reg _ (by decide))
  have hrd : ∀ p, p % 8 = 0 → readBuffer s0 p 32 = readBuffer s p 32 := fun p hp =>
    readBuffer_32_congr s0 s p hp (fun j _ => h0mem _)
  have hTB : COMMIT_TRAP_BASE = 4294971424 := rfl
  have hRB : COMMIT_ROOT_BASE = 4294971392 := rfl
  have hmem : MEMORY_BYTES = 68719476736 := rfl
  -- pack + call + restore
  obtain ⟨s3, seg3, hpc3, hout3, hframe3, -, hregs3⟩ := fcN_packCall oracle 278 (by decide)
    (by decide) bm_pack fc_dec_302 bm_rest (COMMIT_TRAP_BASE + 64) COMMIT_ROOT_BASE 119 (by decide)
    L R s0 hpc0 habi0 hx8_0 hx12_0 hx20_0 (by rw [hTB, hmem]; omega) (by rw [hRB, hmem]; omega)
    (by rw [hTB, hRB]; omega) (by rw [hrd _ (by rw [hTB])]; exact hL)
    (by rw [show COMMIT_TRAP_BASE + 64 + 32 = COMMIT_TRAP_BASE + 96 by omega,
      hrd _ (by rw [hTB])]; exact hR) hLc hRc
  -- x5 := 1, x10 := 0
  obtain ⟨s5, seg5, hs5, hpc5⟩ := CommitSeg.linear' oracle _ bm_fin rfl (by decide) s3
    (by rw [hpc3]) (by intro i hi; simp at hi; interval_cases i <;> rfl)
  have h5mem : ∀ a, s5.getMem a = s3.getMem a := fun a => by rw [hs5]; rfl
  have hpd : parentDigest oracle.compression DEPTH L R =
      oracle.compression (packPair31 L R (BitVec.ofNat 8 119)) := by
    simp only [parentDigest, hcap, hdep]
    rfl
  refine ⟨s5, ((seg0.trans seg3).trans seg5).cast rfl (by simp [blockCycles, instructionCycles]) rfl,
    by rw [hpc5]; rfl, ?_, ?_, ?_, ?_⟩
  · rw [hs5]
    simp only [List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, reduceCtorEq, ↓reduceIte, getReg_x0]
    rfl
  · rw [hs5]
    simp only [List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, reduceCtorEq, ↓reduceIte, getReg_x0]
    rfl
  · rw [hpd]
    apply fcN_readBuffer_of_words s5 COMMIT_ROOT_BASE (by rw [hRB])
    intro j hj
    rw [h5mem]; exact hout3 j hj
  · intro addr hout
    rw [h5mem, hframe3 _ hout, h0mem]

end CommitGolfCandidate
