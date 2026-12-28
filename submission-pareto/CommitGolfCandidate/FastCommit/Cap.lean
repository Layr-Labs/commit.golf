import CommitGolfCandidate.FastCommit.Helpers

/-! Design Beta-Clean 298-word commit: 4-ary permutation cap node (`235..263`: `119` st, `126` cy,
`1` perm call) and root (`267..296`: `120` st, `127` cy, `1` perm call). -/

namespace CommitGolfCandidate
open CommitGolf CommitGolf.Riscv CommitGolf.ArtifactEncoding RiscvZkvm.Rv64 OracleComp OracleSpec

attribute [local irreducible] CommitGolf.Artifact.commitCode CommitGolf.Artifact.commitData

/-! ### Shared 16-Word Copy Loop (`P + 0..120` → `SCRATCH_IO + 72..192`, `96` steps, `96` cy) -/

private theorem fcC_se13_neg (k : Nat) (hk1 : 0 < k) (hk2 : k ≤ 2048) :
    signExtend13 (BitVec.ofNat 13 (8192 - k)) = BitVec.ofNat 64 (2 ^ 64 - k) := by
  apply BitVec.eq_of_toInt_eq
  unfold signExtend13
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [show ¬ (2 * (8192 - k) < 2 ^ 13) by omega, show ¬ (2 * (2 ^ 64 - k) < 2 ^ 64) by omega, ↓reduceIte]
  omega

private theorem fcC_se13_neg20 : signExtend13 0x1fec#13 = BitVec.ofNat 64 (2 ^ 64 - 20) :=
  fcC_se13_neg 20 (by decide) (by decide)
private theorem fcC_se12_72 : signExtend12 0x48#12 = BitVec.ofNat 64 72 := by decide
private theorem fcC_se12_32_neg : signExtend12 0xfe0#12 = BitVec.ofNat 64 (2 ^ 64 - 32) := by
  apply BitVec.eq_of_toInt_eq; unfold signExtend12
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4064 < 2 ^ 12),
    Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 32 < 2 ^ 64),
    show ¬ (2 * 4064 < 2 ^ 12) by omega, show ¬ (2 * (2 ^ 64 - 32) < 2 ^ 64) by omega, ↓reduceIte]; omega
private theorem fcC_se13_neg112 : signExtend13 0x1f90#13 = BitVec.ofNat 64 (2 ^ 64 - 112) :=
  fcC_se13_neg 112 (by decide) (by decide)
private theorem fcC_pc_back20 (loopBase : Nat) (hbd : loopBase + 6 ≤ 298) :
    BitVec.ofNat 64 (0x1000 + 4 * (loopBase + 5)) + BitVec.ofNat 64 (2 ^ 64 - 20) = fcPC loopBase := by
  rw [c_ofNat_add]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, fcPC]
  have h1 : 0x1000 + 4 * (loopBase + 5) + (2 ^ 64 - 20) = 2 ^ 64 + (0x1000 + 4 * loopBase) := by omega
  rw [h1, Nat.add_mod_left]
private theorem fcC_pc_back112 :
    BitVec.ofNat 64 (0x1000 + 4 * (261 + 2)) + BitVec.ofNat 64 (2 ^ 64 - 112) = fcPC 235 := by
  rw [c_ofNat_add]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, fcPC]
  have h1 : 0x1000 + 4 * (261 + 2) + (2 ^ 64 - 112) = 2 ^ 64 + (0x1000 + 4 * 235) := by omega
  rw [h1, Nat.add_mod_left]

private theorem fcC_copy_iter (oracle : Oracle) (loopBase : Nat) (hbd : loopBase + 6 ≤ 298)
    (hbm : BlockMatches CommitGolf.Artifact.commitCode loopBase fcB_cap_cp)
    (hbr : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨loopBase + 5, by omega⟩) =
      some (.base (.BLTU .x15 .x16 0x1fec#13)))
    (P : Nat) (hP : P % 8 = 0 ∧ P + 128 ≤ SCRATCH_IO)
    (m : Nat) (hm : m < 16)
    (s : MachineState) (hpc : s.pc = fcPC loopBase)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 P)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (8 * m))
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 128) :
    ∃ s', CommitSeg oracle 6 6 0 s s' ∧
      s'.pc = fcPC (if m + 1 < 16 then loopBase else loopBase + 6) ∧
      s'.getReg .x15 = BitVec.ofNat 64 (8 * (m + 1)) ∧
      (∀ r, r ∉ [.x6, .x7, .x15] → s'.getReg r = s.getReg r) ∧
      s'.getMem (BitVec.ofNat 64 (SCRATCH_IO + 72 + 8 * m)) = s.getMem (BitVec.ofNat 64 (P + 8 * m)) ∧
      (∀ a, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 72 + 8 * m) → s'.getMem a = s.getMem a) := by
  have hio_lt : SCRATCH_IO + 200 ≤ MEMORY_BYTES := by unfold SCRATCH_IO MEMORY_BYTES; omega
  have hval : ∀ (i : Nat) (hi : i < fcB_cap_cp.length),
      memoryArgumentsValid ((fcB_cap_cp.take i).foldl execInstrBr s) fcB_cap_cp[i] = true := by
    intro i hi; simp only [fcB_cap_cp, List.length_cons, List.length_nil] at hi
    interval_cases i
    · rfl
    · simp only [List.take, List.foldl_cons, List.foldl_nil, fcB_cap_cp, List.getElem_cons_succ,
        List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr, MachineState.getReg_setPC,
        getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx8, hx15, c_se12_0, bv64_add_zero, c_ofNat_add]
      exact accessValid_8_of_aligned (P + 8 * m) (by omega) (by unfold SCRATCH_IO MEMORY_BYTES at *; omega)
    · rfl
    · simp only [List.take, List.foldl_cons, List.foldl_nil, fcB_cap_cp, List.getElem_cons_succ,
        List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr, MachineState.getReg_setPC,
        getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx21, hx15, fcC_se12_72, c_ofNat_add]
      exact accessValid_8_of_aligned (SCRATCH_IO + 8 * m + 72) (by unfold SCRATCH_IO; omega) (by omega)
    · rfl
  obtain ⟨s1, seg1, hs1, hpc1⟩ := CommitSeg.linear' oracle fcB_cap_cp hbm (by decide) (by simp [fcB_cap_cp]; omega) s hpc hval
  have h1_reg : ∀ r, r ∉ [Reg.x6, .x7, .x15] → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1]; exact foldl_execInstrBr_getReg_preserved fcB_cap_cp s r (reg_not_in_block fcB_cap_cp _ (by decide) r hr)
  have h1_x15 : s1.getReg .x15 = BitVec.ofNat 64 (8 * (m + 1)) := by
    rw [hs1]; simp only [fcB_cap_cp, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, setMem_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hx15, c_se12_8, c_ofNat_add]; congr 1
  have h1_x16 : s1.getReg .x16 = BitVec.ofNat 64 128 := (h1_reg .x16 (by decide)).trans hx16
  have h1_eq : s1.getMem (BitVec.ofNat 64 (SCRATCH_IO + 72 + 8 * m)) = s.getMem (BitVec.ofNat 64 (P + 8 * m)) := by
    rw [hs1]; simp only [fcB_cap_cp, List.foldl_cons, List.foldl_nil, execInstrBr,
      setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq,
      ↓reduceIte, hx8, hx21, hx15, c_se12_0, bv64_add_zero, fcC_se12_72, c_ofNat_add,
      show SCRATCH_IO + 8 * m + 72 = SCRATCH_IO + 72 + 8 * m by omega, MachineState.getMem_setMem_eq]
  have h1_out : ∀ a, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 72 + 8 * m) → s1.getMem a = s.getMem a := fun a ha => by
    rw [hs1]; simp only [fcB_cap_cp, List.foldl_cons, List.foldl_nil, execInstrBr,
      setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq,
      ↓reduceIte, hx21, hx15, fcC_se12_72, c_ofNat_add,
      show SCRATCH_IO + 8 * m + 72 = SCRATCH_IO + 72 + 8 * m by omega]
    exact MachineState.getMem_setMem_ne ha
  have seg2 := CommitSeg.single oracle (.BLTU .x15 .x16 0x1fec#13) (by omega) hbr (by simp) s1 (by rw [hpc1]; rfl) rfl
  let s2 := execInstrBr s1 (.BLTU .x15 .x16 0x1fec#13)
  clear hbm hbr
  have h2_reg : ∀ r, s2.getReg r = s1.getReg r := fun r => getReg_execInstrBr_of_ne s1 _ r (by simp [instrDestReg])
  have h2_mem : ∀ a, s2.getMem a = s1.getMem a := fun a => getMem_execInstrBr_of_no_write s1 _ a rfl
  have h2_pc : s2.pc = fcPC (if m + 1 < 16 then loopBase else loopBase + 6) := by
    dsimp only [s2, execInstrBr]
    rw [h1_x15, h1_x16, hpc1, fcC_se13_neg20]
    have hult : BitVec.ult (BitVec.ofNat 64 (8 * (m + 1))) (BitVec.ofNat 64 128) = decide (m + 1 < 16) := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * (m + 1) < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 128 < 2 ^ 64)]
      by_cases hlt : m + 1 < 16 <;> simp [hlt, show (8 * (m + 1) < 128) ↔ (m + 1 < 16) by omega]
    rw [hult]
    by_cases hlt : m + 1 < 16
    · simp only [hlt, decide_true, ↓reduceIte, fcB_cap_cp, List.length_cons, List.length_nil]
      exact fcC_pc_back20 loopBase hbd
    · simp only [hlt, decide_false, ↓reduceIte, setPC_pc, pc_add_4, fcB_cap_cp, List.length_cons, List.length_nil, fcPC]
      exact congrArg (BitVec.ofNat 64) (show 0x1000 + 4 * (loopBase + 5) + 4 = 0x1000 + 4 * (loopBase + 6) by omega)
  refine ⟨s2, (seg1.trans seg2).cast (by simp [fcB_cap_cp]) (by simp [fcB_cap_cp, blockCycles, instructionCycles]) (by decide),
    h2_pc, (h2_reg .x15).trans h1_x15, fun r hr => (h2_reg r).trans (h1_reg r hr),
    (h2_mem _).trans h1_eq, fun a ha => (h2_mem a).trans (h1_out a ha)⟩

private theorem fcC_copy_loop (oracle : Oracle) (loopBase : Nat) (hbd : loopBase + 6 ≤ 298)
    (hbm : BlockMatches CommitGolf.Artifact.commitCode loopBase fcB_cap_cp)
    (hbr : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨loopBase + 5, by omega⟩) =
      some (.base (.BLTU .x15 .x16 0x1fec#13)))
    (P : Nat) (hP : P % 8 = 0 ∧ P + 128 ≤ SCRATCH_IO)
    (s : MachineState) (hpc : s.pc = fcPC loopBase)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 P)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 0)
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 128) :
    ∃ s', CommitSeg oracle 96 96 0 s s' ∧
      s'.pc = fcPC (loopBase + 6) ∧
      (∀ r, r ∉ [.x6, .x7, .x15] → s'.getReg r = s.getReg r) ∧
      (∀ m < 16, s'.getMem (BitVec.ofNat 64 (SCRATCH_IO + 72 + 8 * m)) = s.getMem (BitVec.ofNat 64 (P + 8 * m))) ∧
      (∀ a, (∀ m < 16, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 72 + 8 * m)) → s'.getMem a = s.getMem a) := by
  have hstep := fun m hm => fcC_copy_iter oracle loopBase hbd hbm hbr P hP m hm
  clear hbm hbr
  have hgo : ∀ rem m, m < 16 → m + rem = 16 → ∀ st,
      st.pc = fcPC loopBase → st.getReg .x8 = BitVec.ofNat 64 P →
      st.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO →
      st.getReg .x15 = BitVec.ofNat 64 (8 * m) → st.getReg .x16 = BitVec.ofNat 64 128 →
      ∃ st', CommitSeg oracle (6 * rem) (6 * rem) 0 st st' ∧
        st'.pc = fcPC (loopBase + 6) ∧
        (∀ r, r ∉ [.x6, .x7, .x15] → st'.getReg r = st.getReg r) ∧
        (∀ k, m ≤ k → k < 16 → st'.getMem (BitVec.ofNat 64 (SCRATCH_IO + 72 + 8 * k)) = st.getMem (BitVec.ofNat 64 (P + 8 * k))) ∧
        (∀ a, (∀ k, m ≤ k → k < 16 → a ≠ BitVec.ofNat 64 (SCRATCH_IO + 72 + 8 * k)) → st'.getMem a = st.getMem a) := by
    intro rem
    induction rem with
    | zero =>
      intro m hmlt hm st hst_pc _ _ _ _
      omega
    | succ r ih =>
      intro m hmlt hm st hst_pc hst8 hst21 hst15 hst16
      obtain ⟨st1, seg1, pc1, x15_1, reg1, eq1, out1⟩ :=
        hstep m (by omega) st hst_pc hst8 hst21 hst15 hst16
      cases r with
      | zero =>
        simp only [show ¬ (m + 1 < 16) by omega, ↓reduceIte] at pc1
        refine ⟨st1, seg1.cast (by omega) (by omega) rfl, pc1, reg1, fun k hk1 hk2 => ?_, fun a ha => ?_⟩
        · have hkm : k = m := by omega
          subst hkm; exact eq1
        · exact out1 a (ha m (le_refl _) (by omega))
      | succ r' =>
        simp only [show m + 1 < 16 by omega, ↓reduceIte] at pc1
        obtain ⟨st2, seg2, pc2, reg2, eq2, out2⟩ := ih (m + 1) (by omega) (by omega) st1 pc1
          ((reg1 .x8 (by decide)).trans hst8) ((reg1 .x21 (by decide)).trans hst21)
          x15_1 ((reg1 .x16 (by decide)).trans hst16)
        refine ⟨st2, (seg1.trans seg2).cast (by omega) (by omega) rfl, pc2,
          fun reg hr => (reg2 reg hr).trans (reg1 reg hr), ?_, ?_⟩
        · intro k hk1 hk2
          by_cases hkm : k = m
          · subst hkm
            rw [out2 _ (fun j hj1 hj2 => bv64_ne_of_lt (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO; omega) (by omega)), eq1]
          · rw [eq2 k (by omega) hk2, out1 _ (bv64_ne_of_lt (by unfold SCRATCH_IO at *; omega) (by unfold SCRATCH_IO; omega) (by omega))]
        · intro a ha
          rw [out2 a (fun k hk1 hk2 => ha k (by omega) hk2), out1 a (ha m (le_refl _) (by omega))]
  obtain ⟨s', seg, pc, reg, eq, out⟩ := hgo 16 0 (by decide) rfl s hpc hx8 hx21 hx15 hx16
  exact ⟨s', seg.cast (by decide) (by decide) rfl, pc, reg, fun m hm => eq m (Nat.zero_le _) hm,
    fun a ha => out a (fun k _ hk => ha k hk)⟩

/-! ### Helper: Zeroing `SCRATCH_IO + 0..56` + Writing Cap Tag at `+64` -/

private theorem fcC_zero_tag (s : MachineState) (l : Nat)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 (0x10 + l)) :
    let s1 := fcB_cap_zero.foldl execInstrBr s
    (∀ (i : Nat) (hi : i < fcB_cap_zero.length),
      memoryArgumentsValid ((fcB_cap_zero.take i).foldl execInstrBr s) fcB_cap_zero[i] = true) ∧
    s1.getReg .x15 = 0#64 ∧ s1.getReg .x16 = 128#64 ∧
    (∀ r, r ∉ [.x15, .x16] → s1.getReg r = s.getReg r) ∧
    (∀ j < 8, s1.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = 0#64) ∧
    s1.getMem (BitVec.ofNat 64 (SCRATCH_IO + 64)) = BitVec.ofNat 64 (0x10 + l) ∧
    (∀ a, (∀ j < 9, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) → s1.getMem a = s.getMem a) := by
  have hval : ∀ (i : Nat) (hi : i < fcB_cap_zero.length),
      memoryArgumentsValid ((fcB_cap_zero.take i).foldl execInstrBr s) fcB_cap_zero[i] = true := by
    apply memValid_foldl_of_preserved
    intro ins hins
    simp only [fcB_cap_zero, List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by rw [hx21, c_se12_0, bv64_add_zero]; exact accessValid_8_of_aligned _ (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO MEMORY_BYTES; omega)⟩
    · exact ⟨by decide, by rw [hx21, c_se12_8, c_ofNat_add]; exact accessValid_8_of_aligned _ (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO MEMORY_BYTES; omega)⟩
    · exact ⟨by decide, by rw [hx21, c_se12_16, c_ofNat_add]; exact accessValid_8_of_aligned _ (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO MEMORY_BYTES; omega)⟩
    · exact ⟨by decide, by rw [hx21, c_se12_24, c_ofNat_add]; exact accessValid_8_of_aligned _ (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO MEMORY_BYTES; omega)⟩
    · exact ⟨by decide, by rw [hx21, c_se12_32, c_ofNat_add]; exact accessValid_8_of_aligned _ (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO MEMORY_BYTES; omega)⟩
    · exact ⟨by decide, by rw [hx21, show signExtend12 0x28#12 = BitVec.ofNat 64 40 by decide, c_ofNat_add]; exact accessValid_8_of_aligned _ (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO MEMORY_BYTES; omega)⟩
    · exact ⟨by decide, by rw [hx21, show signExtend12 0x30#12 = BitVec.ofNat 64 48 by decide, c_ofNat_add]; exact accessValid_8_of_aligned _ (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO MEMORY_BYTES; omega)⟩
    · exact ⟨by decide, by rw [hx21, show signExtend12 0x38#12 = BitVec.ofNat 64 56 by decide, c_ofNat_add]; exact accessValid_8_of_aligned _ (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO MEMORY_BYTES; omega)⟩
    · exact ⟨by decide, by rw [hx21, c_se12_64, c_ofNat_add]; exact accessValid_8_of_aligned _ (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO MEMORY_BYTES; omega)⟩
    all_goals (intro _; rfl)
  let bZ : List Instr := [.SD .x21 .x0 0#12, .SD .x21 .x0 8#12, .SD .x21 .x0 16#12, .SD .x21 .x0 24#12,
    .SD .x21 .x0 32#12, .SD .x21 .x0 40#12, .SD .x21 .x0 48#12, .SD .x21 .x0 56#12]
  let bR : List Instr := [.ADDI .x15 .x0 0#12, .ADDI .x16 .x0 128#12]
  let sZ := bZ.foldl execInstrBr s
  let sT := execInstrBr sZ (.SD .x21 .x20 64#12)
  have hsp_list : fcB_cap_zero = bZ ++ [.SD .x21 .x20 64#12] ++ bR := rfl
  have hsp : fcB_cap_zero.foldl execInstrBr s = bR.foldl execInstrBr sT := by
    simp only [sT, sZ, hsp_list, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hZ_reg : ∀ r, sZ.getReg r = s.getReg r := fun r =>
    foldl_execInstrBr_getReg_preserved bZ s r (reg_not_in_block bZ [] (by decide) r (by simp))
  have hT_reg : ∀ r, sT.getReg r = s.getReg r := fun r => by
    simp only [sT, execInstrBr, MachineState.getReg_setPC, setMem_getReg, hZ_reg]
  have hR_mem : ∀ a, (fcB_cap_zero.foldl execInstrBr s).getMem a = sT.getMem a := fun a => by
    rw [hsp]; exact foldl_execInstrBr_getMem_outside_sd .x0 [] bR sT a (by decide) (by simp)
  have hT_64 : sT.getMem (BitVec.ofNat 64 (SCRATCH_IO + 64)) = BitVec.ofNat 64 (0x10 + l) := by
    simp only [sT, execInstrBr, setPC_getMem, hZ_reg, hx21, hx20, c_se12_64, c_ofNat_add,
      MachineState.getMem_setMem_eq]
  have hT_ne64 : ∀ a, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 64) → sT.getMem a = sZ.getMem a := fun a ha => by
    simp only [sT, execInstrBr, setPC_getMem, hZ_reg, hx21, c_se12_64, c_ofNat_add]
    exact MachineState.getMem_setMem_ne ha
  have hZ_step : ∀ (offs : List Nat) (st : MachineState),
      st.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO → (∀ o ∈ offs, o < 64) →
      (∀ o ∈ offs, ((offs.map fun k => Instr.SD .x21 .x0 (BitVec.ofNat 12 k)).foldl execInstrBr st).getMem (BitVec.ofNat 64 (SCRATCH_IO + o)) = 0#64) ∧
      (∀ a, (∀ o ∈ offs, a ≠ BitVec.ofNat 64 (SCRATCH_IO + o)) →
        ((offs.map fun k => Instr.SD .x21 .x0 (BitVec.ofNat 12 k)).foldl execInstrBr st).getMem a = st.getMem a) := by
    intro offs
    induction offs with
    | nil => intro st _ _; exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl⟩
    | cons o rest ih =>
      intro st h21 hlt
      simp only [List.map_cons, List.foldl_cons]
      have ho : o < 64 := hlt o (by simp)
      have hse : signExtend12 (BitVec.ofNat 12 o) = BitVec.ofNat 64 o := by
        rw [signExtend12_of_lt_2048 _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      let st1 := execInstrBr st (.SD .x21 .x0 (BitVec.ofNat 12 o))
      have h1_21 : st1.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO := by
        simp only [st1, execInstrBr, MachineState.getReg_setPC, setMem_getReg, h21]
      have h1_eq : st1.getMem (BitVec.ofNat 64 (SCRATCH_IO + o)) = 0#64 := by
        simp only [st1, execInstrBr, setPC_getMem, getReg_x0, h21, hse, c_ofNat_add, MachineState.getMem_setMem_eq]
      have h1_ne : ∀ a, a ≠ BitVec.ofNat 64 (SCRATCH_IO + o) → st1.getMem a = st.getMem a := fun a ha => by
        simp only [st1, execInstrBr, setPC_getMem, h21, hse, c_ofNat_add]; exact MachineState.getMem_setMem_ne ha
      obtain ⟨hih_m, hih_o⟩ := ih st1 h1_21 (fun k hk => hlt k (by simp [hk]))
      refine ⟨?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hrest
        · by_cases hdup : ∃ k ∈ rest, BitVec.ofNat 64 (SCRATCH_IO + q) = BitVec.ofNat 64 (SCRATCH_IO + k)
          · obtain ⟨k, hk, heq⟩ := hdup; rw [heq]; exact hih_m k hk
          · push_neg at hdup; rw [hih_o _ hdup]; exact h1_eq
        · exact hih_m q hrest
      · intro a ha
        rw [hih_o a (fun k hk => ha k (by simp [hk]))]
        exact h1_ne a (ha o (by simp))
  have hbZ_eq : bZ = ([0, 8, 16, 24, 32, 40, 48, 56].map fun k => Instr.SD .x21 .x0 (BitVec.ofNat 12 k)) := rfl
  obtain ⟨hZ_m, hZ_o⟩ := hZ_step [0, 8, 16, 24, 32, 40, 48, 56] s hx21 (by decide)
  refine ⟨hval, ?_, ?_, ?_, ?_, (hR_mem _).trans hT_64, ?_⟩
  · rw [hsp]; simp only [bR, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
  · rw [hsp]; simp only [bR, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
  · intro r hr
    exact foldl_execInstrBr_getReg_preserved fcB_cap_zero s r (reg_not_in_block fcB_cap_zero _ (by decide) r hr)
  · intro j hj
    rw [hR_mem, hT_ne64 _ (bv64_ne_of_lt (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO; omega) (by omega))]
    dsimp only [sZ]; rw [hbZ_eq]
    interval_cases j
    · exact hZ_m 0 (by decide)
    · exact hZ_m 8 (by decide)
    · exact hZ_m 16 (by decide)
    · exact hZ_m 24 (by decide)
    · exact hZ_m 32 (by decide)
    · exact hZ_m 40 (by decide)
    · exact hZ_m 48 (by decide)
    · exact hZ_m 56 (by decide)
  · intro a ha
    rw [hR_mem, hT_ne64 a (ha 8 (by decide))]
    dsimp only [sZ]; rw [hbZ_eq]
    apply hZ_o a
    intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ha 0 (by decide)
    · exact ha 1 (by decide)
    · exact ha 2 (by decide)
    · exact ha 3 (by decide)
    · exact ha 4 (by decide)
    · exact ha 5 (by decide)
    · exact ha 6 (by decide)
    · exact ha 7 (by decide)

/-! ### 4-Ary Cap Node Body (`235..263`: `119` steps, `126` cycles, `1` perm call) -/

theorem fc_capNode_spec (oracle : Oracle) (l : Nat) (hl : l < 3)
    (P O endO : Nat) (c0 c1 c2 c3 : Digest)
    (s : MachineState) (hpc : s.pc = fcPC 235)
    (habi : PermABI s)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 P)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 SCRATCH_IO)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 SCRATCH_IO)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 O)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 (0x10 + l))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 endO)
    (hP : P % 8 = 0 ∧ P + 128 ≤ SCRATCH_IO)
    (hO : O % 8 = 0 ∧ O + 32 ≤ SCRATCH_IO) (hend : endO ≤ SCRATCH_IO)
    (hC0 : readBuffer s P 32 = c0) (hC1 : readBuffer s (P + 32) 32 = c1)
    (hC2 : readBuffer s (P + 64) 32 = c2) (hC3 : readBuffer s (P + 96) 32 = c3) :
    ∃ s', CommitSeg oracle 119 126 1 s s' ∧
      s'.pc = fcPC (if O + 32 < endO then 235 else 264) ∧
      readBuffer s' O 32 = cap4Digest oracle.permutation l c0 c1 c2 c3 ∧
      s'.getReg .x8 = BitVec.ofNat 64 (P + 128) ∧
      s'.getReg .x14 = BitVec.ofNat 64 (O + 32) ∧
      (∀ r, r ∉ [.x6, .x7, .x8, .x14, .x15, .x16] → s'.getReg r = s.getReg r) ∧
      (∀ a, (∀ j < 4, a ≠ BitVec.ofNat 64 (O + 8 * j)) →
        (∀ k < 25, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) → s'.getMem a = s.getMem a) := by
  have hio_lt : SCRATCH_IO + 200 ≤ MEMORY_BYTES := by unfold SCRATCH_IO MEMORY_BYTES; omega
  obtain ⟨hval1, h1_15, h1_16, h1_reg, h1_z, h1_64, h1_out⟩ := fcC_zero_tag s l hx21 hx20
  obtain ⟨s1, seg1, hs1, hpc1⟩ := CommitSeg.linear' oracle fcB_cap_zero fc_bm_cap_zero (by decide) (by decide) s hpc hval1
  rw [← hs1] at h1_15 h1_16 h1_reg h1_z h1_64 h1_out
  obtain ⟨s2, seg2, hpc2, h2_reg, h2_cp, h2_out⟩ := fcC_copy_loop oracle 246 (by decide) fc_bm_cap_cp fc_dec_251
    P hP s1 hpc1 ((h1_reg .x8 (by decide)).trans hx8) ((h1_reg .x21 (by decide)).trans hx21) h1_15 h1_16
  have h2_rb : readBuffer s2 SCRATCH_IO 200 = cap4Input l c0 c1 c2 c3 := by
    apply readBuffer_200_eq_of_words s2 SCRATCH_IO scratch_io_al (cap4Input l c0 c1 c2 c3)
    intro j hj
    rw [wordOf1600_cap4Input l c0 c1 c2 c3 j hj]
    have hP_src : ∀ m < 16, s1.getMem (BitVec.ofNat 64 (P + 8 * m)) = s.getMem (BitVec.ofNat 64 (P + 8 * m)) :=
      fun m hm => h1_out _ (fun k hk => bv64_ne_of_lt (by unfold SCRATCH_IO at *; omega) (by unfold SCRATCH_IO; omega) (by omega))
    by_cases h8 : j < 8
    · simp only [h8, ↓reduceIte]
      rw [h2_out _ (fun m hm => bv64_ne_of_lt (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO; omega) (by omega))]
      exact h1_z j h8
    · by_cases heq8 : j = 8
      · subst heq8
        simp only [show ¬ (8 < 8) by decide, ↓reduceIte]
        rw [h2_out _ (fun m hm => bv64_ne_of_lt (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO; omega) (by omega))]
        exact h1_64
      · have hcp_j := (h2_cp (j - 9) (by omega)).trans (hP_src (j - 9) (by omega))
        rw [show SCRATCH_IO + 72 + 8 * (j - 9) = SCRATCH_IO + 8 * j by omega] at hcp_j
        rw [hcp_j]
        by_cases h13 : j < 13
        · simp only [h8, heq8, h13, ↓reduceIte, ← hC0]
          exact (read_digest_word s P (j - 9) hP.1 (by omega)).symm
        · by_cases h17 : j < 17
          · simp only [h8, heq8, h13, h17, ↓reduceIte, ← hC1]
            rw [show P + 8 * (j - 9) = P + 32 + 8 * (j - 13) by omega]
            exact (read_digest_word s (P + 32) (j - 13) (by omega) (by omega)).symm
          · by_cases h21 : j < 21
            · simp only [h8, heq8, h13, h17, h21, ↓reduceIte, ← hC2]
              rw [show P + 8 * (j - 9) = P + 64 + 8 * (j - 17) by omega]
              exact (read_digest_word s (P + 64) (j - 17) (by omega) (by omega)).symm
            · simp only [h8, heq8, h13, h17, h21, ↓reduceIte, ← hC3]
              rw [show P + 8 * (j - 9) = P + 96 + 8 * (j - 21) by omega]
              exact (read_digest_word s (P + 96) (j - 21) (by omega) (by omega)).symm
  have hr2 : ∀ r, r ∉ [Reg.x6, .x7, .x15, .x16] → s2.getReg r = s.getReg r := fun r hr =>
    (h2_reg r (by intro h; exact hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> decide))).trans
    (h1_reg r (by intro h; exact hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> decide)))
  have habi2 : PermABI s2 := ⟨(hr2 .x5 (by decide)).trans habi.1, (hr2 .x11 (by decide)).trans habi.2.1, (hr2 .x13 (by decide)).trans habi.2.2⟩
  obtain ⟨s3, seg3, hpc3, h3_reg, h3_mem, h3_out⟩ := CommitSeg.permute oracle (by decide) fc_dec_252 s2 hpc2
    habi2 SCRATCH_IO SCRATCH_IO ((hr2 .x10 (by decide)).trans hx10) ((hr2 .x12 (by decide)).trans hx12)
    scratch_io_al hio_lt scratch_io_al hio_lt
  rw [h2_rb] at h3_mem
  have hr3 : ∀ r, r ∉ [Reg.x6, .x7, .x15, .x16] → s3.getReg r = s.getReg r := fun r hr => (h3_reg r).trans (hr2 r hr)
  -- copy4Block .x14 (fcB_cap_out, 253..260)
  have hcp4 := copy4Block_spec .x14 (Or.inl rfl) s3 O (cap4Digest oracle.permutation l c0 c1 c2 c3)
    ((hr3 .x21 (by decide)).trans hx21) ((hr3 .x14 (by decide)).trans hx14) hO.1 (by unfold SCRATCH_IO MEMORY_BYTES at *; omega)
    (fun j hj k hk => bv64_ne_of_lt (by unfold SCRATCH_IO at *; omega) (by unfold SCRATCH_IO; omega) (by omega))
    (fun k hk => (h3_mem k (by omega)).trans (wordOf256_out256 _ k hk).symm)
  rw [← fcB_cap_out_eq] at hcp4
  obtain ⟨s4, seg4, hs4, hpc4⟩ := CommitSeg.linear' oracle fcB_cap_out fc_bm_cap_out (by decide) (by decide) s3 hpc3 hcp4.1
  rw [← hs4] at hcp4
  -- advance x14 += 32, x8 += 128 (fcB_cap_adv, 261..262)
  obtain ⟨s5, seg5, hs5, hpc5⟩ := CommitSeg.linear' oracle fcB_cap_adv fc_bm_cap_adv (by decide) (by decide) s4 hpc4
    (by intro i hi; simp [fcB_cap_adv] at hi; interval_cases i <;> rfl)
  have h5_mem : ∀ a, s5.getMem a = s4.getMem a := fun a => by rw [hs5]; rfl
  have h5_reg : ∀ r, r ≠ .x14 → r ≠ .x8 → s5.getReg r = s4.getReg r := fun r h14 h8 => by
    rw [hs5]; exact foldl_execInstrBr_getReg_preserved fcB_cap_adv s4 r (reg_not_in_block fcB_cap_adv [.x14, .x8] (by decide) r (by simp [h14, h8]))
  have h5_x14 : s5.getReg .x14 = BitVec.ofNat 64 (O + 32) := by
    rw [hs5]; simp only [fcB_cap_adv, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hcp4.2.2.2 .x14 (by decide), hr3 .x14 (by decide), hx14, c_se12_32, c_ofNat_add]
  have h5_x8 : s5.getReg .x8 = BitVec.ofNat 64 (P + 128) := by
    rw [hs5]; simp only [fcB_cap_adv, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hcp4.2.2.2 .x8 (by decide), hr3 .x8 (by decide), hx8, c_se12_128, c_ofNat_add]
  have h5_x27 : s5.getReg .x27 = BitVec.ofNat 64 endO :=
    (h5_reg .x27 (by decide) (by decide)).trans ((hcp4.2.2.2 .x27 (by decide)).trans ((hr3 .x27 (by decide)).trans hx27))
  -- BLTU x14 x27 -112 (263)
  have seg6 := CommitSeg.single oracle (.BLTU .x14 .x27 0x1f90#13) (by decide) fc_dec_263 (by simp) s5 hpc5 rfl
  let s6 := execInstrBr s5 (.BLTU .x14 .x27 0x1f90#13)
  have h6_reg : ∀ r, s6.getReg r = s5.getReg r := fun r => getReg_execInstrBr_of_ne s5 _ r (by simp [instrDestReg])
  have h6_mem : ∀ a, s6.getMem a = s5.getMem a := fun a => getMem_execInstrBr_of_no_write s5 _ a rfl
  have h6_pc : s6.pc = fcPC (if O + 32 < endO then 235 else 264) := by
    dsimp only [s6, execInstrBr]
    rw [h5_x14, h5_x27, hpc5, fcC_se13_neg112]
    have hult : BitVec.ult (BitVec.ofNat 64 (O + 32)) (BitVec.ofNat 64 endO) = decide (O + 32 < endO) := by
      simp only [BitVec.ult, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold SCRATCH_IO at *; omega : O + 32 < 2 ^ 64),
        Nat.mod_eq_of_lt (by unfold SCRATCH_IO at *; omega : endO < 2 ^ 64)]
    rw [hult]
    by_cases hlt : O + 32 < endO
    · simp only [hlt, decide_true, ↓reduceIte, fcB_cap_adv, List.length_cons, List.length_nil]
      exact fcC_pc_back112
    · simp only [hlt, decide_false, ↓reduceIte, setPC_pc]
      have hlen : fcB_cap_adv.length = 2 := rfl
      rw [hlen, pc_add_4]; rfl
  have hAll := ((((seg1.trans seg2).trans seg3).trans seg4).trans seg5).trans seg6
  have hcl1 : fcB_cap_zero.length = 11 := rfl
  have hcl2 : fcB_cap_out.length = 8 := rfl
  have hcl3 : fcB_cap_adv.length = 2 := rfl
  have hcc1 : blockCycles fcB_cap_zero = 11 := rfl
  have hcc2 : blockCycles fcB_cap_out = 8 := rfl
  have hcc3 : blockCycles fcB_cap_adv = 2 := rfl
  have hcc4 : instructionCycles (.base (.BLTU .x14 .x27 0x1f90#13)) = 1 := rfl
  refine ⟨s6, hAll.cast (by rw [hcl1, hcl2, hcl3]) (by rw [hcc1, hcc2, hcc3, hcc4]) (by decide),
    h6_pc, (readBuffer_32_congr s6 s4 O hO.1 (fun j _ => (h6_mem _).trans (h5_mem _))).trans hcp4.2.1,
    (h6_reg .x8).trans h5_x8, (h6_reg .x14).trans h5_x14, ?_, ?_⟩
  · intro r hr
    rw [h6_reg, h5_reg r (fun h => hr (by simp [h])) (fun h => hr (by simp [h])),
        hcp4.2.2.2 r (fun h => hr (by simp [h])),
        hr3 r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> decide))]
  · intro a haO haIO
    rw [h6_mem, h5_mem, hcp4.2.2.1 a haO, h3_out a haIO,
        h2_out a (fun m hm => by simpa only [show SCRATCH_IO + 8 * (9 + m) = SCRATCH_IO + 72 + 8 * m by omega] using haIO (9 + m) (by omega)),
        h1_out a (fun j hj => haIO j (by omega))]

/-! ### 4-Ary Root (`267..296`: `120` steps, `127` cycles, `1` perm call) -/

theorem fc_root_spec (oracle : Oracle) (c0 c1 c2 c3 : Digest)
    (s : MachineState) (hpc : s.pc = fcPC 267)
    (habi : PermABI s)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 SCRATCH_IO)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 SCRATCH_IO)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 0x13)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hC0 : readBuffer s (COMMIT_TRAP_BASE + 128) 32 = c0)
    (hC1 : readBuffer s (COMMIT_TRAP_BASE + 160) 32 = c1)
    (hC2 : readBuffer s (COMMIT_TRAP_BASE + 192) 32 = c2)
    (hC3 : readBuffer s (COMMIT_TRAP_BASE + 224) 32 = c3) :
    ∃ s', CommitSeg oracle 120 127 1 s s' ∧ s'.pc = fcPC 297 ∧
      s'.getReg .x5 = 1#64 ∧ s'.getReg .x10 = 0#64 ∧
      readBuffer s' COMMIT_ROOT_BASE 32 = cap4Digest oracle.permutation 3 c0 c1 c2 c3 ∧
      (∀ a, (∀ j < 4, a ≠ BitVec.ofNat 64 (COMMIT_ROOT_BASE + 8 * j)) →
        (∀ k < 25, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) → s'.getMem a = s.getMem a) := by
  have hio_lt : SCRATCH_IO + 200 ≤ MEMORY_BYTES := by unfold SCRATCH_IO MEMORY_BYTES; omega
  have hrt_eq : COMMIT_TRAP_BASE - 32 = COMMIT_ROOT_BASE := by unfold COMMIT_TRAP_BASE COMMIT_ROOT_BASE; omega
  have htd_gt : 32 ≤ COMMIT_TRAP_BASE := by unfold COMMIT_TRAP_BASE; omega
  -- Split fcB_root_zero = [ADDI x8 x9 128, ADDI x14 x9 -32] ++ fcB_cap_zero
  let bPtr : List Instr := [.ADDI .x8 .x9 0x80#12, .ADDI .x14 .x9 0xfe0#12]
  have hrz_eq : fcB_root_zero = bPtr ++ fcB_cap_zero := rfl
  let sP := bPtr.foldl execInstrBr s
  have hP_reg : ∀ r, r ∉ [Reg.x8, .x14] → sP.getReg r = s.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved bPtr s r (reg_not_in_block bPtr _ (by decide) r hr)
  have hP_mem : ∀ a, sP.getMem a = s.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x0 [] bPtr s a (by decide) (by simp)
  have hP_x8 : sP.getReg .x8 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 128) := by
    simp only [sP, bPtr, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx9, c_se12_128, c_ofNat_add]
  have hP_x14 : sP.getReg .x14 = BitVec.ofNat 64 COMMIT_ROOT_BASE := by
    simp only [sP, bPtr, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx9, fcC_se12_32_neg, c_ofNat_add]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; unfold COMMIT_TRAP_BASE COMMIT_ROOT_BASE; omega
  obtain ⟨hvalZ, h1_15, h1_16, h1_reg, h1_z, h1_64, h1_out⟩ :=
    fcC_zero_tag sP 3 ((hP_reg .x21 (by decide)).trans hx21) ((hP_reg .x20 (by decide)).trans hx20)
  have hval1 : ∀ (i : Nat) (hi : i < fcB_root_zero.length),
      memoryArgumentsValid ((fcB_root_zero.take i).foldl execInstrBr s) fcB_root_zero[i] = true := by
    intro i hi
    by_cases h2 : i < 2
    · interval_cases i <;> rfl
    · have hi2 : bPtr.length ≤ i := by show 2 ≤ i; omega
      have htake : (fcB_root_zero.take i).foldl execInstrBr s = (fcB_cap_zero.take (i - 2)).foldl execInstrBr sP := by
        rw [hrz_eq, List.take_append, List.take_of_length_le hi2, List.foldl_append]; rfl
      have hget : fcB_root_zero[i] = fcB_cap_zero[i - 2]'(by simp [fcB_root_zero, fcB_cap_zero] at hi ⊢; omega) := by
        have h1 : (bPtr ++ fcB_cap_zero)[i]'(by rw [← hrz_eq]; exact hi) = fcB_cap_zero[i - bPtr.length]'(by simp [bPtr, fcB_root_zero, fcB_cap_zero] at hi ⊢; omega) :=
          List.getElem_append_right hi2
        simpa [hrz_eq, bPtr] using h1
      rw [htake, hget]; exact hvalZ (i - 2) (by simp [fcB_root_zero, fcB_cap_zero] at hi ⊢; omega)
  obtain ⟨s1, seg1, hs1, hpc1⟩ := CommitSeg.linear' oracle fcB_root_zero fc_bm_root_zero (by decide) (by decide) s hpc hval1
  have hs1_eq : s1 = fcB_cap_zero.foldl execInstrBr sP := by rw [hs1, hrz_eq, List.foldl_append]
  rw [← hs1_eq] at h1_15 h1_16 h1_reg h1_z h1_64 h1_out
  have hrcp_eq : fcB_root_cp = fcB_cap_cp := rfl
  have hbm_rcp : BlockMatches CommitGolf.Artifact.commitCode 280 fcB_cap_cp := fc_bm_root_cp
  obtain ⟨s2, seg2, hpc2, h2_reg, h2_cp, h2_out⟩ := fcC_copy_loop oracle 280 (by decide) hbm_rcp fc_dec_285
    (COMMIT_TRAP_BASE + 128) (by unfold COMMIT_TRAP_BASE SCRATCH_IO; omega) s1 hpc1 ((h1_reg .x8 (by decide)).trans hP_x8)
    ((h1_reg .x21 (by decide)).trans ((hP_reg .x21 (by decide)).trans hx21)) h1_15 h1_16
  clear hbm_rcp
  have h2_rb : readBuffer s2 SCRATCH_IO 200 = cap4Input 3 c0 c1 c2 c3 := by
    apply readBuffer_200_eq_of_words s2 SCRATCH_IO scratch_io_al (cap4Input 3 c0 c1 c2 c3)
    intro j hj
    rw [wordOf1600_cap4Input 3 c0 c1 c2 c3 j hj]
    have hP_src : ∀ m < 16, s1.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 128 + 8 * m)) =
        s.getMem (BitVec.ofNat 64 (COMMIT_TRAP_BASE + 128 + 8 * m)) := fun m hm =>
      (h1_out _ (fun k hk => bv64_ne_of_lt (by unfold COMMIT_TRAP_BASE; omega) (by unfold SCRATCH_IO; omega) (by unfold COMMIT_TRAP_BASE SCRATCH_IO; omega))).trans (hP_mem _)
    by_cases h8 : j < 8
    · simp only [h8, ↓reduceIte]
      rw [h2_out _ (fun m hm => bv64_ne_of_lt (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO; omega) (by omega))]
      exact h1_z j h8
    · by_cases heq8 : j = 8
      · subst heq8
        simp only [show ¬ (8 < 8) by decide, ↓reduceIte]
        rw [h2_out _ (fun m hm => bv64_ne_of_lt (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO; omega) (by omega))]
        exact h1_64
      · have hcp_j := (h2_cp (j - 9) (by omega)).trans (hP_src (j - 9) (by omega))
        rw [show SCRATCH_IO + 72 + 8 * (j - 9) = SCRATCH_IO + 8 * j by omega] at hcp_j
        rw [hcp_j]
        by_cases h13 : j < 13
        · simp only [h8, heq8, h13, ↓reduceIte, ← hC0]
          exact (read_digest_word s (COMMIT_TRAP_BASE + 128) (j - 9) (by unfold COMMIT_TRAP_BASE; omega) (by omega)).symm
        · by_cases h17 : j < 17
          · simp only [h8, heq8, h13, h17, ↓reduceIte, ← hC1]
            rw [show COMMIT_TRAP_BASE + 128 + 8 * (j - 9) = COMMIT_TRAP_BASE + 160 + 8 * (j - 13) by omega]
            exact (read_digest_word s (COMMIT_TRAP_BASE + 160) (j - 13) (by unfold COMMIT_TRAP_BASE; omega) (by omega)).symm
          · by_cases h21 : j < 21
            · simp only [h8, heq8, h13, h17, h21, ↓reduceIte, ← hC2]
              rw [show COMMIT_TRAP_BASE + 128 + 8 * (j - 9) = COMMIT_TRAP_BASE + 192 + 8 * (j - 17) by omega]
              exact (read_digest_word s (COMMIT_TRAP_BASE + 192) (j - 17) (by unfold COMMIT_TRAP_BASE; omega) (by omega)).symm
            · simp only [h8, heq8, h13, h17, h21, ↓reduceIte, ← hC3]
              rw [show COMMIT_TRAP_BASE + 128 + 8 * (j - 9) = COMMIT_TRAP_BASE + 224 + 8 * (j - 21) by omega]
              exact (read_digest_word s (COMMIT_TRAP_BASE + 224) (j - 21) (by unfold COMMIT_TRAP_BASE; omega) (by omega)).symm
  have hr2 : ∀ r, r ∉ [Reg.x6, .x7, .x8, .x14, .x15, .x16] → s2.getReg r = s.getReg r := fun r hr =>
    (h2_reg r (by intro h; exact hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> decide))).trans
    ((h1_reg r (by intro h; exact hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> decide))).trans
     (hP_reg r (by intro h; exact hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> decide))))
  have habi2 : PermABI s2 := ⟨(hr2 .x5 (by decide)).trans habi.1, (hr2 .x11 (by decide)).trans habi.2.1, (hr2 .x13 (by decide)).trans habi.2.2⟩
  obtain ⟨s3, seg3, hpc3, h3_reg, h3_mem, h3_out⟩ := CommitSeg.permute oracle (by decide) fc_dec_286 s2 hpc2
    habi2 SCRATCH_IO SCRATCH_IO ((hr2 .x10 (by decide)).trans hx10) ((hr2 .x12 (by decide)).trans hx12)
    scratch_io_al hio_lt scratch_io_al hio_lt
  rw [h2_rb] at h3_mem
  have h3_x14 : s3.getReg .x14 = BitVec.ofNat 64 COMMIT_ROOT_BASE :=
    (h3_reg .x14).trans ((h2_reg .x14 (by decide)).trans ((h1_reg .x14 (by decide)).trans hP_x14))
  have hcp4 := copy4Block_spec .x14 (Or.inl rfl) s3 COMMIT_ROOT_BASE (cap4Digest oracle.permutation 3 c0 c1 c2 c3)
    ((h3_reg .x21).trans ((hr2 .x21 (by decide)).trans hx21)) h3_x14 (by unfold COMMIT_ROOT_BASE; omega) (by unfold COMMIT_ROOT_BASE MEMORY_BYTES; omega)
    (fun j hj k hk => bv64_ne_of_lt (by unfold COMMIT_ROOT_BASE; omega) (by unfold SCRATCH_IO; omega) (by unfold COMMIT_ROOT_BASE SCRATCH_IO; omega))
    (fun k hk => (h3_mem k (by omega)).trans (wordOf256_out256 _ k hk).symm)
  rw [← fcB_root_out_eq] at hcp4
  obtain ⟨s4, seg4, hs4, hpc4⟩ := CommitSeg.linear' oracle fcB_root_out fc_bm_root_out (by decide) (by decide) s3 hpc3 hcp4.1
  rw [← hs4] at hcp4
  obtain ⟨s5, seg5, hs5, hpc5⟩ := CommitSeg.linear' oracle fcB_root_haltprep fc_bm_root_haltprep (by decide) (by decide) s4 hpc4
    (by intro i hi; simp [fcB_root_haltprep] at hi; interval_cases i <;> rfl)
  have h5_mem : ∀ a, s5.getMem a = s4.getMem a := fun a => by rw [hs5]; rfl
  have h5_x5 : s5.getReg .x5 = 1#64 := by
    rw [hs5]; simp only [fcB_root_haltprep, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
  have h5_x10 : s5.getReg .x10 = 0#64 := by
    rw [hs5]; simp only [fcB_root_haltprep, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
  have hAll := (((seg1.trans seg2).trans seg3).trans seg4).trans seg5
  have hrl1 : fcB_root_zero.length = 13 := rfl
  have hrl2 : fcB_root_out.length = 8 := rfl
  have hrl3 : fcB_root_haltprep.length = 2 := rfl
  have hrc1 : blockCycles fcB_root_zero = 13 := rfl
  have hrc2 : blockCycles fcB_root_out = 8 := rfl
  have hrc3 : blockCycles fcB_root_haltprep = 2 := rfl
  refine ⟨s5, hAll.cast (by rw [hrl1, hrl2, hrl3]) (by rw [hrc1, hrc2, hrc3]) (by decide),
    by rw [hpc5]; rfl, h5_x5, h5_x10,
    (readBuffer_32_congr s5 s4 COMMIT_ROOT_BASE (by unfold COMMIT_ROOT_BASE; omega) (fun _ _ => h5_mem _)).trans hcp4.2.1, ?_⟩
  intro a haR haIO
  rw [h5_mem, hcp4.2.2.1 a haR, h3_out a haIO,
      h2_out a (fun m hm => by simpa only [show SCRATCH_IO + 8 * (9 + m) = SCRATCH_IO + 72 + 8 * m by omega] using haIO (9 + m) (by omega)),
      h1_out a (fun j hj => haIO j (by omega)), hP_mem]

end CommitGolfCandidate
