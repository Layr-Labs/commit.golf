import CommitGolfCandidate.FastCommit.Helpers

/-! Lane A, fast S1U1 commit: the parameterised leaf mid block (`k = 3..7`, leaf call `k-1`).
Owner: A3. Consumed by `LeafBody.lean` (also A3).

Mid block `k` = words `fcMidBase i k .. fcMidBase i k + 10` (`fcMidPre i k` (9 insns), ECALL at
`fcMidBase i k + 9`, `fcMidPost i k` (1 insn)); 11 steps, 18 cycles, 1 call. With `M = COMMIT_MSG_BASE + 256 u`:
  * `cur := m(24+k)` (`fcCurReg k`), save word `3k+2` in `x29`,
  * tail := `prev >>> 8(10-k) ||| cur <<< 8(k-2)` (`prev = fcPrevReg k = m(23+k)`), stored at word
    `3k+2`, then `sb` tag `k-1` (`fcTagReg k`) into byte 7 of word `3k+2`,
  * call: input words `3k-5 .. 3k+2` (= CV `y`, `m(3k-1)`, `m(3k)`, `m(3k+1)`, tail), output to
    words `3k-2 .. 3k+1`, then restore word `3k+2`.
Model: a008ce36 `LeafSubroutineProof.leafCallMid_spec` (same parameterisation over prev/next registers).
Use `fc_bm_midPre`, `fc_dec_midEcall`, `fc_bm_midPost`, `fcMidPre_facts`, `fc_tailMid`,
`fc_readBuffer64_cv`, `CommitSeg.linear/compress/trans`. -/

namespace CommitGolfCandidate
open CommitGolf CommitGolf.Riscv CommitGolf.ArtifactEncoding RiscvZkvm.Rv64 OracleComp OracleSpec

attribute [local irreducible] CommitGolf.Artifact.commitCode CommitGolf.Artifact.commitData

private theorem lm_se12 (n : Nat) (hn : n < 2048) :
    signExtend12 (BitVec.ofNat 12 n) = BitVec.ofNat 64 n := by
  have hlt : (BitVec.ofNat 12 n).toNat < 2048 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hn
  rw [signExtend12_of_lt_2048 _ hlt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem lm_sh (n : Nat) (hn : n < 64) : (BitVec.ofNat 6 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem fc_leafMid_spec (oracle : Oracle) (i : Nat) (hi : i < 8) (k : Nat) (hk : 3 ≤ k ∧ k ≤ 7)
    (u : Nat) (hu : u < LENGTH) (hiu : i ≤ u) (entry : Entry) (y : Digest)
    (s : MachineState) (hpc : s.pc = fcPC (fcMidBase i k)) (habi : FastABI s)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u - 256 * i))
    (htag : s.getReg (fcTagReg k) = BitVec.ofNat 64 (k - 1))
    (hprev : s.getReg (fcPrevReg k) = wordOfEntry entry (23 + k))
    (hcv : ∀ j < 4, s.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * (3 * k - 5 + j))) =
      wordOf256 y j)
    (hmsg : ∀ w, 3 * k - 1 ≤ w → w < 32 →
      s.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * w)) = wordOfEntry entry w) :
    ∃ s', CommitSeg oracle 11 18 1 s s' ∧ s'.pc = fcPC (fcMidBase i k + 11) ∧
      (∀ j < 4, s'.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * (3 * k - 2 + j))) =
        wordOf256 (oracle.compression (leafCallJInput y entry (k - 1))) j) ∧
      (∀ w, 3 * k + 2 ≤ w → w < 32 →
        s'.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * w)) = wordOfEntry entry w) ∧
      s'.getReg (fcCurReg k) = wordOfEntry entry (24 + k) ∧
      (∀ r, r ∉ [.x10, .x12, .x29, .x30, .x31, fcCurReg k] → s'.getReg r = s.getReg r) ∧
      (∀ addr, (∀ j < 4, addr ≠ BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * (3 * k - 2 + j))) →
        s'.getMem addr = s.getMem addr) := by
  obtain ⟨hk3, hk7⟩ := hk
  have hLEN : LENGTH = 16777216 := len_eq
  have hMB : COMMIT_MSG_BASE = 4096 := rfl
  have hMEM : MEMORY_BYTES = 68719476736 := mem_eq
  -- register facts (the only place where `k` is case-split)
  have hcurR : fcCurReg k = .x26 ∨ fcCurReg k = .x27 := by unfold fcCurReg; split <;> simp
  have hprevR : fcPrevReg k = .x26 ∨ fcPrevReg k = .x27 := by unfold fcPrevReg; split <;> simp
  have pc_ne : fcPrevReg k ≠ fcCurReg k := by unfold fcPrevReg fcCurReg; split <;> simp
  have htagR : fcTagReg k = .x2 ∨ fcTagReg k = .x3 ∨ fcTagReg k = .x4 ∨ fcTagReg k = .x6 ∨
      fcTagReg k = .x7 := by
    interval_cases k <;> simp [fcTagReg]
  have c0 : fcCurReg k ≠ .x0 := by rcases hcurR with h | h <;> rw [h] <;> decide
  have c5 : fcCurReg k ≠ .x5 := by rcases hcurR with h | h <;> rw [h] <;> decide
  have c8 : fcCurReg k ≠ .x8 := by rcases hcurR with h | h <;> rw [h] <;> decide
  have c10 : fcCurReg k ≠ .x10 := by rcases hcurR with h | h <;> rw [h] <;> decide
  have c11 : fcCurReg k ≠ .x11 := by rcases hcurR with h | h <;> rw [h] <;> decide
  have c12 : fcCurReg k ≠ .x12 := by rcases hcurR with h | h <;> rw [h] <;> decide
  have c13 : fcCurReg k ≠ .x13 := by rcases hcurR with h | h <;> rw [h] <;> decide
  have c29 : fcCurReg k ≠ .x29 := by rcases hcurR with h | h <;> rw [h] <;> decide
  have c30 : fcCurReg k ≠ .x30 := by rcases hcurR with h | h <;> rw [h] <;> decide
  have c31 : fcCurReg k ≠ .x31 := by rcases hcurR with h | h <;> rw [h] <;> decide
  have p29 : fcPrevReg k ≠ .x29 := by rcases hprevR with h | h <;> rw [h] <;> decide
  have t_c : fcTagReg k ≠ fcCurReg k := by
    rcases htagR with h | h | h | h | h <;> rcases hcurR with h' | h' <;> rw [h, h'] <;> decide
  have t29 : fcTagReg k ≠ .x29 := by rcases htagR with h | h | h | h | h <;> rw [h] <;> decide
  have t30 : fcTagReg k ≠ .x30 := by rcases htagR with h | h | h | h | h <;> rw [h] <;> decide
  have t31 : fcTagReg k ≠ .x31 := by rcases htagR with h | h | h | h | h <;> rw [h] <;> decide
  -- address facts
  have hne_msg : ∀ w1 w2, w1 < 32 → w2 < 32 → w1 ≠ w2 →
      BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * w1) ≠
        BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * w2) := fun w1 w2 h1 h2 h12 =>
    bv64_ne_of_lt (by omega) (by omega) (by omega)
  -- the pre block, split as 6 insns, `SB`, 2 insns
  let iA : List Instr :=
    [.LD (fcCurReg k) .x8 (BitVec.ofNat 12 (256 * i + 8 * (24 + k))), .LD .x29 .x8 (BitVec.ofNat 12 (256 * i + 8 * (3 * k + 2))),
     .SRLI .x30 (fcPrevReg k) (BitVec.ofNat 6 (8 * (10 - k))),
     .SLLI .x31 (fcCurReg k) (BitVec.ofNat 6 (8 * (k - 2))),
     .OR .x30 .x30 .x31, .SD .x8 .x30 (BitVec.ofNat 12 (256 * i + 8 * (3 * k + 2)))]
  let iSB : Instr := .SB .x8 (fcTagReg k) (BitVec.ofNat 12 (256 * i + (8 * (3 * k + 2) + 7)))
  let iB : List Instr :=
    [.ADDI .x10 .x8 (BitVec.ofNat 12 (256 * i + 8 * (3 * k - 5))), .ADDI .x12 .x8 (BitVec.ofNat 12 (256 * i + 8 * (3 * k - 2)))]
  let sA := iA.foldl execInstrBr s
  let s7 := execInstrBr sA iSB
  let sB := iB.foldl execInstrBr s7
  have hfold : (fcMidPre i k).foldl execInstrBr s = sB := by
    show (iA ++ iSB :: iB).foldl execInstrBr s = _
    rw [List.foldl_append, List.foldl_cons]
  have se_cur : signExtend12 (BitVec.ofNat 12 (256 * i + 8 * (24 + k))) = BitVec.ofNat 64 (256 * i + 8 * (24 + k)) :=
    lm_se12 _ (by omega)
  have se_W : signExtend12 (BitVec.ofNat 12 (256 * i + 8 * (3 * k + 2))) = BitVec.ofNat 64 (256 * i + 8 * (3 * k + 2)) :=
    lm_se12 _ (by omega)
  have se_src : signExtend12 (BitVec.ofNat 12 (256 * i + 8 * (3 * k - 5))) = BitVec.ofNat 64 (256 * i + 8 * (3 * k - 5)) :=
    lm_se12 _ (by omega)
  have se_dst : signExtend12 (BitVec.ofNat 12 (256 * i + 8 * (3 * k - 2))) = BitVec.ofNat 64 (256 * i + 8 * (3 * k - 2)) :=
    lm_se12 _ (by omega)
  have sh1 : (BitVec.ofNat 6 (8 * (10 - k))).toNat = 8 * (10 - k) := lm_sh _ (by omega)
  have sh2 : (BitVec.ofNat 6 (8 * (k - 2))).toNat = 8 * (k - 2) := lm_sh _ (by omega)
  have hx8a : ∀ n, s.getReg .x8 + BitVec.ofNat 64 (256 * i + n) =
      BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + n) := by
    intro n; rw [hx8, c_ofNat_add]; congr 1; omega
  -- block A
  have hA_regs : ∀ r, r ∉ [fcCurReg k, .x29, .x30, .x31] → sA.getReg r = s.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved iA s r
      (reg_not_in_block iA [fcCurReg k, .x29, .x30, .x31] (by simp [iA, instrDestReg]) r hr)
  have hA_x8 : sA.getReg .x8 = BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u - 256 * i) :=
    (hA_regs .x8 (by simp [Ne.symm c8])).trans hx8
  have hA_cur : sA.getReg (fcCurReg k) = wordOfEntry entry (24 + k) := by
    simp only [sA, iA, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      setMem_getReg, getReg_setReg_if, c0, c29, c30, c31, ite_true, ite_false, se_cur, hx8a]
    exact hmsg _ (by omega) (by omega)
  have hA_x29 : sA.getReg .x29 = s.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * (3 * k + 2))) := by
    simp only [sA, iA, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      setMem_getReg, getReg_setReg_if, Ne.symm c29, Ne.symm c8, reduceCtorEq, ite_true, ite_false, se_W, hx8a,
      MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hA_W : sA.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * (3 * k + 2))) =
      (wordOfEntry entry (23 + k) >>> (8 * (10 - k))) ||| (wordOfEntry entry (24 + k) <<< (8 * (k - 2))) := by
    simp only [sA, iA, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, Ne.symm c8, Ne.symm c30, Ne.symm c31, c0, c29, c30, p29, pc_ne, reduceCtorEq,
      ite_true, ite_false,
      se_W, se_cur, hx8a, MachineState.getMem_setPC, MachineState.getMem_setReg,
      MachineState.getMem_setMem_eq, sh1, sh2, hprev]
    rw [hmsg (24 + k) (by omega) (by omega)]
  have hA_mem : ∀ a, a ≠ BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * (3 * k + 2)) →
      sA.getMem a = s.getMem a := by
    intro a ha
    simp only [sA, iA, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, Ne.symm c8, reduceCtorEq, ite_true, ite_false,
      se_W, hx8a, MachineState.getMem_setPC, MachineState.getMem_setReg, MachineState.getMem_setMem_ne ha]
  -- the tag byte
  obtain ⟨h7W, h7ne, h7regs, -⟩ := fc_execSB sA .x8 (fcTagReg k) (BitVec.ofNat 12 (256 * i + (8 * (3 * k + 2) + 7)))
    (COMMIT_MSG_BASE + 256 * u - 256 * i) (256 * i + (8 * (3 * k + 2) + 7)) hA_x8 (lm_se12 _ (by omega)) (by omega)
  have e1 : 8 * ((COMMIT_MSG_BASE + 256 * u - 256 * i + (256 * i + (8 * (3 * k + 2) + 7))) / 8) =
      COMMIT_MSG_BASE + 256 * u + 8 * (3 * k + 2) := by omega
  have e2 : (COMMIT_MSG_BASE + 256 * u - 256 * i + (256 * i + (8 * (3 * k + 2) + 7))) % 8 = 7 := by omega
  rw [e1, e2] at h7W
  rw [e1] at h7ne
  have h7_x8 : s7.getReg .x8 = BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u - 256 * i) := (h7regs _).trans hA_x8
  have h7a : ∀ n, s7.getReg .x8 + BitVec.ofNat 64 (256 * i + n) =
      BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + n) := by
    intro n; rw [h7_x8, c_ofNat_add]; congr 1; omega
  -- block B
  have hB7_regs : ∀ r, r ∉ [.x10, .x12] → sB.getReg r = s7.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved iB s7 r
      (reg_not_in_block iB [.x10, .x12] (by simp [iB, instrDestReg]) r hr)
  have hB_mem7 : ∀ a, sB.getMem a = s7.getMem a := by
    intro a
    simp only [sB, iB, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getMem_setPC,
      MachineState.getMem_setReg]
  have hB_regs : ∀ r, r ∉ [.x10, .x12, .x29, .x30, .x31, fcCurReg k] → sB.getReg r = s.getReg r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h10, h12, h29, h30, h31, hc⟩ := hr
    rw [hB7_regs r (by simp [h10, h12]), h7regs r, hA_regs r (by simp [h29, h30, h31, hc])]
  have hB_cur : sB.getReg (fcCurReg k) = wordOfEntry entry (24 + k) := by
    rw [hB7_regs _ (by simp [c10, c12]), h7regs, hA_cur]
  have hB_x8 : sB.getReg .x8 = BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u - 256 * i) :=
    (hB_regs .x8 (by simp [Ne.symm c8])).trans hx8
  have hBa : ∀ n, sB.getReg .x8 + BitVec.ofNat 64 (256 * i + n) =
      BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + n) := by
    intro n; rw [hB_x8, c_ofNat_add]; congr 1; omega
  have hB_x29 : sB.getReg .x29 = s.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * (3 * k + 2))) := by
    rw [hB7_regs _ (by simp), h7regs, hA_x29]
  have hB_x10 : sB.getReg .x10 = BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * (3 * k - 5)) := by
    simp only [sB, iB, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, reduceCtorEq, ite_true, ite_false, se_src, h7a]
  have hB_x12 : sB.getReg .x12 = BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * (3 * k - 2)) := by
    simp only [sB, iB, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, reduceCtorEq, ite_true, ite_false, se_dst, h7a]
  have hB_abi : FastABI sB :=
    ⟨(hB_regs .x5 (by simp [Ne.symm c5])).trans habi.1,
     (hB_regs .x11 (by simp [Ne.symm c11])).trans habi.2.1,
     (hB_regs .x13 (by simp [Ne.symm c13])).trans habi.2.2⟩
  have hB_mem : ∀ a, a ≠ BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * (3 * k + 2)) →
      sB.getMem a = s.getMem a := fun a ha => by
    rw [hB_mem7, h7ne a ha, hA_mem a ha]
  have hB_W : sB.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * (3 * k + 2))) =
      BitVec.ofNat 8 (k - 1) ++ leafTail56 entry (k - 1) := by
    rw [hB_mem7, h7W, hA_W, hA_regs _ (by simp [t_c, t29, t30, t31]), htag]
    exact fc_tailMid entry k ⟨hk3, hk7⟩
  -- the compression input
  have hinput : readBuffer sB (COMMIT_MSG_BASE + 256 * u + 8 * (3 * k - 5)) 64 =
      leafCallJInput y entry (k - 1) := by
    rw [fc_readBuffer64_cv sB _ (by omega) y (fun j hj => by
      rw [show COMMIT_MSG_BASE + 256 * u + 8 * (3 * k - 5) + 8 * j =
          COMMIT_MSG_BASE + 256 * u + 8 * (3 * k - 5 + j) by omega,
        hB_mem _ (hne_msg _ _ (by omega) (by omega) (by omega))]
      exact hcv j hj)]
    simp only [leafCallJInput]
    rw [show 5 + 3 * (k - 1 - 1) = 3 * k - 1 by omega,
      show COMMIT_MSG_BASE + 256 * u + 8 * (3 * k - 5) + 32 = COMMIT_MSG_BASE + 256 * u + 8 * (3 * k - 1) by omega,
      show COMMIT_MSG_BASE + 256 * u + 8 * (3 * k - 5) + 40 = COMMIT_MSG_BASE + 256 * u + 8 * (3 * k - 1 + 1) by omega,
      show COMMIT_MSG_BASE + 256 * u + 8 * (3 * k - 5) + 48 = COMMIT_MSG_BASE + 256 * u + 8 * (3 * k - 1 + 2) by omega,
      show COMMIT_MSG_BASE + 256 * u + 8 * (3 * k - 5) + 56 = COMMIT_MSG_BASE + 256 * u + 8 * (3 * k + 2) by omega,
      hB_W, hB_mem _ (hne_msg _ _ (by omega) (by omega) (by omega)),
      hB_mem _ (hne_msg _ _ (by omega) (by omega) (by omega)),
      hB_mem _ (hne_msg _ _ (by omega) (by omega) (by omega)),
      hmsg (3 * k - 1) (by omega) (by omega), hmsg (3 * k - 1 + 1) (by omega) (by omega),
      hmsg (3 * k - 1 + 2) (by omega) (by omega)]
  -- segment 1: pre block
  have hfacts := fcMidPre_facts i k
  have hval : ∀ (j : Nat) (hj : j < (fcMidPre i k).length),
      memoryArgumentsValid (((fcMidPre i k).take j).foldl execInstrBr s) (fcMidPre i k)[j] = true := by
    have hno8 : (fcMidPre i k).all (fun i => decide (instrDestReg i ≠ some .x8)) = true := by
      simp [fcMidPre, instrDestReg, c8]
    apply memValid_foldl_of_preserved
    intro ins hins
    simp only [fcMidPre, List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hno8, by rw [se_cur, hx8a]; exact accessValid_8_of_aligned _ (by omega) (by omega)⟩
    · exact ⟨hno8, by rw [se_W, hx8a]; exact accessValid_8_of_aligned _ (by omega) (by omega)⟩
    · intro s; rfl
    · intro s; rfl
    · intro s; rfl
    · exact ⟨hno8, by rw [se_W, hx8a]; exact accessValid_8_of_aligned _ (by omega) (by omega)⟩
    · exact ⟨hno8, by rw [lm_se12 _ (by omega), hx8a]; exact accessValid_1_of_lt _ (by omega)⟩
    · intro s; rfl
    · intro s; rfl
  obtain ⟨sB', hsegB, hsB', hpcB⟩ := CommitSeg.linear' oracle (fcMidPre i k) (fc_bm_midPre i k hi ⟨hk3, hk7⟩)
    hfacts.2.1 (by rw [hfacts.1]; unfold fcMidBase; omega) s hpc hval
  rw [hsB', hfold] at hsegB hpcB
  rw [hfacts.1] at hpcB
  -- segment 2: the compression call
  obtain ⟨sC, hsegC, hpcC, hregC, houtC, hframeC⟩ := CommitSeg.compress oracle (idx := fcMidBase i k + 9)
    (by unfold fcMidBase; omega) (fc_dec_midEcall i k hi ⟨hk3, hk7⟩) sB hpcB hB_abi
    (COMMIT_MSG_BASE + 256 * u + 8 * (3 * k - 5)) (COMMIT_MSG_BASE + 256 * u + 8 * (3 * k - 2))
    hB_x10 hB_x12 (by omega) (by omega) (by omega) (by omega)
  rw [hinput] at houtC
  -- segment 3: the restore
  have hpfacts := fcMidPost_facts i k
  have hC_x8 : sC.getReg .x8 = BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u - 256 * i) := (hregC _).trans hB_x8
  have hCa : ∀ n, sC.getReg .x8 + BitVec.ofNat 64 (256 * i + n) =
      BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + n) := by
    intro n; rw [hC_x8, c_ofNat_add]; congr 1; omega
  have hvalD : ∀ (j : Nat) (hj : j < (fcMidPost i k).length),
      memoryArgumentsValid (((fcMidPost i k).take j).foldl execInstrBr sC) (fcMidPost i k)[j] = true := by
    apply memValid_foldl_of_preserved
    intro ins hins
    simp only [fcMidPost, List.mem_cons, List.not_mem_nil, or_false] at hins
    subst hins
    refine ⟨by simp [fcMidPost, instrDestReg], ?_⟩
    rw [se_W, hCa]
    exact accessValid_8_of_aligned _ (by omega) (by omega)
  obtain ⟨sD, hsegD, hsD, hpcD⟩ := CommitSeg.linear' oracle (fcMidPost i k) (fc_bm_midPost i k hi ⟨hk3, hk7⟩)
    hpfacts.2.1 (by rw [hpfacts.1]; unfold fcMidBase; omega) sC
    (hpcC.trans (congrArg (BitVec.ofNat 64) (by omega))) hvalD
  have hD_W : sD.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * (3 * k + 2))) =
      s.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * (3 * k + 2))) := by
    rw [hsD]
    simp only [fcMidPost, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getMem_setPC, se_W,
      hCa, MachineState.getMem_setMem_eq, hregC, hBa, hB_x29]
  have hD_mem : ∀ a, a ≠ BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * (3 * k + 2)) →
      sD.getMem a = sC.getMem a := by
    intro a ha
    rw [hsD]
    simp only [fcMidPost, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getMem_setPC, se_W,
      hCa]
    exact MachineState.getMem_setMem_ne ha
  have hD_regs : ∀ r, sD.getReg r = sC.getReg r := by
    intro r
    rw [hsD]
    simp only [fcMidPost, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      setMem_getReg]
  -- the memory frame
  have hframe : ∀ addr, (∀ j < 4, addr ≠ BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * (3 * k - 2 + j))) →
      sD.getMem addr = s.getMem addr := by
    intro addr haddr
    by_cases hW : addr = BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * (3 * k + 2))
    · rw [hW, hD_W]
    · rw [hD_mem addr hW, hframeC addr (fun j hj => by
          rw [show COMMIT_MSG_BASE + 256 * u + 8 * (3 * k - 2) + 8 * j =
            COMMIT_MSG_BASE + 256 * u + 8 * (3 * k - 2 + j) by omega]
          exact haddr j hj), hB_mem addr hW]
  refine ⟨sD, ?_, ?_, ?_, ?_, ?_, ?_, hframe⟩
  · exact (hsegB.trans (hsegC.trans hsegD)).cast (by rw [hfacts.1, hpfacts.1])
      (by rw [hfacts.2.2, hpfacts.2.2]) rfl
  · rw [hpcD, hpfacts.1]
  · intro j hj
    rw [hD_mem _ (hne_msg _ _ (by omega) (by omega) (by omega)),
      show COMMIT_MSG_BASE + 256 * u + 8 * (3 * k - 2 + j) =
        COMMIT_MSG_BASE + 256 * u + 8 * (3 * k - 2) + 8 * j by omega]
    exact houtC j hj
  · intro w hw1 hw2
    rw [hframe _ (fun j hj => hne_msg _ _ (by omega) (by omega) (by omega))]
    exact hmsg w (by omega) hw2
  · rw [hD_regs, hregC, hB_cur]
  · intro r hr
    rw [hD_regs, hregC, hB_regs r hr]

end CommitGolfCandidate
