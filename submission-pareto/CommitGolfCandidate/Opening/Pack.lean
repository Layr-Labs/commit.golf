import CommitGolfCandidate.Opening.Base

/-! Opening Phase 5a (`pack5` at `437..455`, `pack3` at `456..473`) and Phase 5b (32-byte cap
siblings at `199..221`). -/

namespace CommitGolfCandidate
open CommitGolf CommitGolf.Riscv CommitGolf.ArtifactEncoding RiscvZkvm.Rv64 OracleComp

attribute [local irreducible] CommitGolf.Artifact.openingCode CommitGolf.Artifact.openingData

/-! ### Phase 5b & Phase 6: Emit `32 * mHigh` Cap Sibling Bytes and Halt (`195..217`) -/

theorem open_phase5b_loop (capSibs : List Digest) (preBytes : List Byte)
    (t rem : Nat) (hsum : t + rem = capSibs.length)
    (hcap_len : capSibs.length < 128)
    (hpre_len : preBytes.length + 32 * capSibs.length ≤ 48 * LENGTH)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 205))
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 t)
    (hx25 : state.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length + 32 * t))
    (hx26 : state.getReg .x26 = BitVec.ofNat 64 OPEN_PROOF_BASE)
    (hx30 : state.getReg .x30 = BitVec.ofNat 64 OPEN_SCRATCH_CAP)
    (hx31 : state.getReg .x31 = BitVec.ofNat 64 capSibs.length)
    (hpre : ∀ j (hj : j < preBytes.length),
      state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = preBytes[j])
    (hdone : ∀ s (hs : s < t), ∀ b < 32,
      state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length + 32 * s + b)) =
        (capSibs[s]'(by omega)).extractLsb' (8 * b) 8)
    (hcap : ∀ s (hs : s < capSibs.length),
      readBuffer state (OPEN_SCRATCH_CAP + 32 * s) 32 = capSibs[s]) :
    OpenReachLe (199 * rem + 5) state (fun e =>
      e.exit = .success ∧ e.oracleCalls = 0 ∧ e.cycles ≤ 199 * rem + 5 ∧
      (e.state.getReg .x11).toNat = preBytes.length + 32 * capSibs.length ∧
      (∀ j (hj : j < (preBytes ++ capSibs.flatMap (digestToBytes 32)).length),
        e.state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) =
          (preBytes ++ capSibs.flatMap (digestToBytes 32))[j])) := by
  have hM := o_mem_eq; have hL := o_len_eq
  induction rem generalizing t state with
  | zero =>
    have ht_eq : t = capSibs.length := by omega
    let sBr := execInstrBr state (.BGEU .x20 .x31 0x0034#13)
    let sHt := openFinalHaltBlock.foldl execInstrBr sBr
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 218) := by
      have hult : BitVec.ult (BitVec.ofNat 64 t) (BitVec.ofNat 64 capSibs.length) = false :=
        o_ult_of_ge (by omega) (by omega) (by omega)
      simp only [sBr, execInstrBr, hx20, hx31, hpc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0x0034#13 = BitVec.ofNat 64 52 by decide, o_ofNat_add]
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    have hHt_pc : sHt.pc = BitVec.ofNat 64 (0x1000 + 4 * 221) := by
      rw [pc_foldl_linear openFinalHaltBlock sBr (by decide), hBr_pc, ← BitVec.ofNat_add]; rfl
    have hHt_mem : ∀ a, sHt.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] openFinalHaltBlock sBr a (by decide) (by simp)).trans (hBr_mem a)
    have hHt_x5 : sHt.getReg .x5 = 1 := by
      simp only [sHt, openFinalHaltBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_1, BitVec.zero_add]; rfl
    have hHt_x10 : sHt.getReg .x10 = 0 := by
      simp only [sHt, openFinalHaltBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]
    have hHt_x11 : sHt.getReg .x11 = BitVec.ofNat 64 (preBytes.length + 32 * capSibs.length) := by
      have hx25' : sBr.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length + 32 * capSibs.length) := by
        rw [getReg_execInstrBr_of_ne state _ .x25 (by decide), hx25, ht_eq]
      have hx26' : sBr.getReg .x26 = BitVec.ofNat 64 OPEN_PROOF_BASE :=
        (getReg_execInstrBr_of_ne state _ .x26 (by decide)).trans hx26
      simp only [sHt, openFinalHaltBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx25', hx26']
      rw [o_ofNat_sub (by omega) (by unfold OPEN_PROOF_BASE; omega)]
      exact congrArg (BitVec.ofNat 64) (by omega)
    rw [show 199 * 0 + 5 = 1 + (openFinalHaltBlock.length + 1) by rfl]
    apply openReachLe_single (.BGEU .x20 .x31 0x0034#13) (by decide) odm_201_bgeu (by simp) state hpc rfl
    apply openReachLe_linear openFinalHaltBlock obm_final_halt (by decide) (by decide) sBr hBr_pc
      (fun i hi => by simp only [openFinalHaltBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply openReachLe_halt (by decide) odm_217_ecall sHt hHt_pc hHt_x5 hHt_x10
    have hcy : blockCycles openFinalHaltBlock = 3 := rfl
    simp only [hcy, instructionCycles, Execution.charge, Nat.zero_add]
    refine ⟨trivial, trivial, by decide, ?_, ?_⟩
    · rw [hHt_x11, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · intro j hj
      have hcap_bytes_len : (capSibs.flatMap (digestToBytes 32)).length = 32 * capSibs.length := by
        rw [List.length_flatMap]
        have hm : (capSibs.map fun d => (digestToBytes 32 d).length) = capSibs.map (fun _ => 32) :=
          List.map_congr_left fun _ _ => by simp [digestToBytes]
        rw [hm, o_list_sum_const]; omega
      by_cases hlt : j < preBytes.length
      · rw [List.getElem_append_left hlt, o_getByte_of_getMem_eq sHt state _ (hHt_mem _)]
        exact hpre j hlt
      · have hj2 : j - preBytes.length < (capSibs.flatMap (digestToBytes 32)).length := by
          rw [List.length_append] at hj; omega
        rw [List.getElem_append_right (by omega)]
        let s := (j - preBytes.length) / 32
        let b := (j - preBytes.length) % 32
        have hs : s < capSibs.length := by rw [hcap_bytes_len] at hj2; omega
        have hb : b < 32 := Nat.mod_lt _ (by decide)
        have hfm_elem : (capSibs.flatMap (digestToBytes 32))[j - preBytes.length]'hj2 =
            (capSibs[s]'hs).extractLsb' (8 * b) 8 := by
          -- Flatmap indexing over uniform 32-byte chunks
          have hgen : ∀ (ds : List Digest) (idx : Nat) (hidx : idx < (ds.flatMap (digestToBytes 32)).length),
              (ds.flatMap (digestToBytes 32))[idx]'hidx =
                (ds[idx / 32]'(by
                  rw [List.length_flatMap] at hidx
                  have hm : (ds.map fun d => (digestToBytes 32 d).length) = ds.map (fun _ => 32) :=
                    List.map_congr_left fun _ _ => by simp [digestToBytes]
                  rw [hm, o_list_sum_const] at hidx; omega)).extractLsb' (8 * (idx % 32)) 8 := by
            intro ds
            induction ds with
            | nil => intro idx hidx; simp at hidx
            | cons d rest ihds =>
              intro idx hidx
              simp only [List.flatMap_cons]
              by_cases h31 : idx < 32
              · rw [List.getElem_append_left (by simpa [digestToBytes] using h31)]
                simp only [digestToBytes, List.getElem_map, List.getElem_range,
                  Nat.div_eq_of_lt h31, List.getElem_cons_zero, Nat.mod_eq_of_lt h31]
              · rw [List.getElem_append_right (by simp [digestToBytes]; omega)]
                have hlen31 : (digestToBytes 32 d).length = 32 := by simp [digestToBytes]
                have hidx' : idx - 32 < (rest.flatMap (digestToBytes 32)).length := by
                  simp only [List.flatMap_cons, List.length_append, hlen31] at hidx; omega
                have hres := ihds (idx - 32) hidx'
                simp only [hlen31]
                rw [hres]
                have hdiv : idx / 32 = (idx - 32) / 32 + 1 := by omega
                have hmod : idx % 32 = (idx - 32) % 32 := by omega
                simp only [hdiv, hmod, List.getElem_cons_succ]
          exact hgen capSibs (j - preBytes.length) hj2
        rw [hfm_elem, o_getByte_of_getMem_eq sHt state _ (hHt_mem _)]
        have haddr : OPEN_PROOF_BASE + j = OPEN_PROOF_BASE + preBytes.length + 32 * s + b := by omega
        rw [haddr]
        exact hdone s (by omega) b hb
  | succ rem' ih =>
    let sBr := execInstrBr state (.BGEU .x20 .x31 0x0034#13)
    let sPre := openPhase5bPreCopyBlock.foldl execInstrBr sBr
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 206) := by
      have hult : BitVec.ult (BitVec.ofNat 64 t) (BitVec.ofNat 64 capSibs.length) = true :=
        o_ult_of_lt (by omega) (by omega) (by omega)
      simp only [sBr, execInstrBr, hx20, hx31, hpc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    have hPre_pc : sPre.pc = BitVec.ofNat 64 (0x1000 + 4 * 210) := by
      rw [pc_foldl_linear openPhase5bPreCopyBlock sBr (by decide), hBr_pc, ← BitVec.ofNat_add]; rfl
    have hPre_mem : ∀ a, sPre.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] openPhase5bPreCopyBlock sBr a (by decide) (by simp)).trans (hBr_mem a)
    have hPre_reg : ∀ r, r ∉ [.x6, .x10, .x11, .x12] → sPre.getReg r = state.getReg r := fun r hr =>
      (foldl_execInstrBr_getReg_preserved openPhase5bPreCopyBlock sBr r
        (reg_not_in_block openPhase5bPreCopyBlock [.x6, .x10, .x11, .x12] (by decide) r hr)).trans
        (getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg]))
    have hPre_x10 : sPre.getReg .x10 = BitVec.ofNat 64 (OPEN_SCRATCH_CAP + 32 * t) := by
      have hx20' : sBr.getReg .x20 = BitVec.ofNat 64 t := (getReg_execInstrBr_of_ne state _ .x20 (by decide)).trans hx20
      have hx30' : sBr.getReg .x30 = BitVec.ofNat 64 OPEN_SCRATCH_CAP := (getReg_execInstrBr_of_ne state _ .x30 (by decide)).trans hx30
      simp only [sPre, openPhase5bPreCopyBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx20', hx30',
        o_sh5, o_ofNat_shl, o_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hPre_x11 : sPre.getReg .x11 = BitVec.ofNat 64 0 := by
      simp only [sPre, openPhase5bPreCopyBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]; rfl
    have hPre_x12 : sPre.getReg .x12 = BitVec.ofNat 64 32 := by
      simp only [sPre, openPhase5bPreCopyBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_32, BitVec.zero_add]
    rw [show 199 * (rem' + 1) + 5 = 1 + (openPhase5bPreCopyBlock.length + (6 * 32 + (1 + (1 + (199 * rem' + 5))))) by
      change 199 * (rem' + 1) + 5 = 1 + (4 + (192 + (1 + (1 + (199 * rem' + 5))))); omega]
    apply openReachLe_single (.BGEU .x20 .x31 0x0034#13) (by decide) odm_201_bgeu (by simp) state hpc rfl
    apply openReachLe_linear openPhase5bPreCopyBlock obm_p5b_pre (by decide) (by decide) sBr hBr_pc
      (fun i hi => by simp only [openPhase5bPreCopyBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply open_copy_bytes_loop obm_p5b_copy (by decide) odm_211_bltu
      (OPEN_SCRATCH_CAP + 32 * t) (OPEN_PROOF_BASE + preBytes.length + 32 * t) 32 0 32
      (by decide) (by decide)
      (by unfold OPEN_SCRATCH_CAP; omega) (by unfold OPEN_PROOF_BASE; omega)
      (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_CAP; omega))
      sPre hPre_pc (by simpa using hPre_x10)
      (by simpa using (hPre_reg .x25 (by decide)).trans hx25) hPre_x11 hPre_x12
    intro sCp hCp_pc _hCp_x10 hCp_x25 hCp_reg hCp_bytes hCp_out hCp_mem
    let sInc := execInstrBr sCp (.ADDI .x20 .x20 1#12)
    let sJ := execInstrBr sInc (.JAL .x0 0x1fffd0#21)
    apply openReachLe_single (.ADDI .x20 .x20 1#12) (by decide) odm_212_inc (by simp) sCp hCp_pc rfl
    have hInc_pc : sInc.pc = BitVec.ofNat 64 (0x1000 + 4 * 217) := by
      simp only [sInc, execInstrBr, setPC_pc, hCp_pc, pc_add_4]
    apply openReachLe_single (.JAL .x0 0x1fffd0#21) (by decide) odm_213_jal (by simp) sInc hInc_pc rfl
    have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 205) := by
      simp only [sJ, execInstrBr, setPC_pc, hInc_pc]
      rw [show signExtend21 0x1fffd0#21 = BitVec.ofNat 64 (2 ^ 64 - 48) by decide, o_ofNat_add]
      apply BitVec.eq_of_toNat_eq; decide
    have hJ_mem : ∀ a, sJ.getMem a = sCp.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write sInc _ a rfl).trans (getMem_execInstrBr_of_no_write sCp _ a rfl)
    have hJ_x20 : sJ.getReg .x20 = BitVec.ofNat 64 (t + 1) := by
      rw [getReg_execInstrBr_of_ne sInc _ .x20 (by decide)]
      simp only [sInc, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hCp_reg .x20 (by decide), hPre_reg .x20 (by decide), hx20, o_se12_1, o_ofNat_add]
    have hJ_x25 : sJ.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length + 32 * (t + 1)) := by
      rw [getReg_execInstrBr_of_ne sInc _ .x25 (by decide), getReg_execInstrBr_of_ne sCp _ .x25 (by decide), hCp_x25]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hJ_x26 : sJ.getReg .x26 = BitVec.ofNat 64 OPEN_PROOF_BASE :=
      (getReg_execInstrBr_of_ne sInc _ .x26 (by decide)).trans ((getReg_execInstrBr_of_ne sCp _ .x26 (by decide)).trans
        ((hCp_reg .x26 (by decide)).trans ((hPre_reg .x26 (by decide)).trans hx26)))
    have hJ_x30 : sJ.getReg .x30 = BitVec.ofNat 64 OPEN_SCRATCH_CAP :=
      (getReg_execInstrBr_of_ne sInc _ .x30 (by decide)).trans ((getReg_execInstrBr_of_ne sCp _ .x30 (by decide)).trans
        ((hCp_reg .x30 (by decide)).trans ((hPre_reg .x30 (by decide)).trans hx30)))
    have hJ_x31 : sJ.getReg .x31 = BitVec.ofNat 64 capSibs.length :=
      (getReg_execInstrBr_of_ne sInc _ .x31 (by decide)).trans ((getReg_execInstrBr_of_ne sCp _ .x31 (by decide)).trans
        ((hCp_reg .x31 (by decide)).trans ((hPre_reg .x31 (by decide)).trans hx31)))
    refine openReachLe_mono (ih (t + 1) (by omega) sJ hJ_pc hJ_x20 hJ_x25 hJ_x26 hJ_x30 hJ_x31
      (fun j hj => by
        rw [o_getByte_of_getMem_eq sJ sCp _ (hJ_mem _),
            hCp_out (OPEN_PROOF_BASE + j) (by unfold OPEN_PROOF_BASE; omega) (Or.inl (by omega)),
            o_getByte_of_getMem_eq sPre state _ (hPre_mem _)]
        exact hpre j hj)
      (fun s hs b hb => by
        rw [o_getByte_of_getMem_eq sJ sCp _ (hJ_mem _)]
        by_cases hst : s = t
        · subst hst
          have hcb := hCp_bytes b hb
          simp only [Nat.add_zero] at hcb
          rw [hcb, o_getByte_of_getMem_eq sPre state _ (hPre_mem _),
              o_readBuffer_32_byte state (OPEN_SCRATCH_CAP + 32 * s) b (by omega), hcap s (by omega)]
        · rw [hCp_out (OPEN_PROOF_BASE + preBytes.length + 32 * s + b) (by unfold OPEN_PROOF_BASE; omega) (Or.inl (by omega)),
              o_getByte_of_getMem_eq sPre state _ (hPre_mem _)]
          exact hdone s (by omega) b hb)
      (fun s hs => by
        rw [read_digest_congr sJ state (OPEN_SCRATCH_CAP + 32 * s) (by unfold OPEN_SCRATCH_CAP; omega)
          (fun j hj => (hJ_mem _).trans ((hCp_mem (OPEN_SCRATCH_CAP + 32 * s + 8 * j) OPEN_PROOF_BASE (OPEN_PROOF_BASE + 48 * LENGTH)
            (by unfold OPEN_SCRATCH_CAP; omega) (by unfold OPEN_PROOF_BASE; omega)
            (by omega) (by omega) (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_CAP; omega))).trans (hPre_mem _)))]
        exact hcap s hs)) le_rfl ?_
    intro e ⟨h1, h2, h3, h4, h5⟩
    have hcy : blockCycles openPhase5bPreCopyBlock = 4 := rfl
    have hlen_p : openPhase5bPreCopyBlock.length = 4 := rfl
    simp only [hcy, hlen_p, instructionCycles, Execution.charge, Nat.zero_add]
    exact ⟨h1, h2, by omega, h4, h5⟩


/-! ### D1 Phase 5a, second stream: `pack3` loop (`311..328`), then `jal` to Phase 5b (`199`) -/

theorem open_phase5a3_loop (vals : List Nat) (hvals : ∀ v ∈ vals, v < 256)
    (capSibs : List Digest) (preBytes : List Byte)
    (hcap_len : capSibs.length < 128)
    (h5_len : vals.length ≤ 3 * LENGTH)
    (pos : Nat) (buf bits : Nat) (hbits : bits < 8) (hbuf : buf < 2 ^ 16)
    (hpos : pos ≤ vals.length)
    (hbuf_bound : preBytes.length + (pack3Loop (vals.drop pos) buf bits).length + 32 * capSibs.length ≤ 48 * LENGTH)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 456))
    (hx10 : state.getReg .x10 = BitVec.ofNat 64 buf)
    (hx11 : state.getReg .x11 = BitVec.ofNat 64 bits)
    (hx12 : state.getReg .x12 = 8#64)
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + pos))
    (hx24 : state.getReg .x24 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + vals.length))
    (hx25 : state.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length))
    (hx26 : state.getReg .x26 = BitVec.ofNat 64 OPEN_PROOF_BASE)
    (hx31 : state.getReg .x31 = BitVec.ofNat 64 capSibs.length)
    (hpre : ∀ j (hj : j < preBytes.length),
      state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = preBytes[j])
    (h5bit : ∀ i (hi : i < vals.length),
      state.getByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + i)) = BitVec.ofNat 8 vals[i])
    (hcap : ∀ s (hs : s < capSibs.length),
      readBuffer state (OPEN_SCRATCH_CAP + 32 * s) 32 = capSibs[s]) :
    OpenReachLe (13 * (vals.length - pos) + 12 + (199 * capSibs.length + 5)) state (fun e =>
      e.exit = .success ∧ e.oracleCalls = 0 ∧
      e.cycles ≤ 8 * (vals.length - pos) + 5 * (pack3Loop (vals.drop pos) buf bits).length + 12 + (199 * capSibs.length + 5) ∧
      (e.state.getReg .x11).toNat =
        preBytes.length + (pack3Loop (vals.drop pos) buf bits).length + 32 * capSibs.length ∧
      (∀ j (hj : j < ((preBytes ++ pack3Loop (vals.drop pos) buf bits) ++ capSibs.flatMap (digestToBytes 32)).length),
        e.state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) =
          ((preBytes ++ pack3Loop (vals.drop pos) buf bits) ++ capSibs.flatMap (digestToBytes 32))[j])) := by
  have hM := o_mem_eq; have hL := o_len_eq
  -- Induct on `rem = vals.length - pos`
  suffices hgen : ∀ rem pos buf bits preBytes state,
      pos + rem = vals.length → bits < 8 → buf < 2 ^ 16 →
      preBytes.length + (pack3Loop (vals.drop pos) buf bits).length + 32 * capSibs.length ≤ 48 * LENGTH →
      state.pc = BitVec.ofNat 64 (0x1000 + 4 * 456) →
      state.getReg .x10 = BitVec.ofNat 64 buf →
      state.getReg .x11 = BitVec.ofNat 64 bits →
      state.getReg .x12 = 8#64 →
      state.getReg .x20 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + pos) →
      state.getReg .x24 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + vals.length) →
      state.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length) →
      state.getReg .x26 = BitVec.ofNat 64 OPEN_PROOF_BASE →
      state.getReg .x31 = BitVec.ofNat 64 capSibs.length →
      (∀ j (hj : j < preBytes.length), state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = preBytes[j]) →
      (∀ i (hi : i < vals.length), state.getByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + i)) = BitVec.ofNat 8 vals[i]) →
      (∀ s (hs : s < capSibs.length), readBuffer state (OPEN_SCRATCH_CAP + 32 * s) 32 = capSibs[s]) →
      OpenReachLe (13 * rem + 12 + (199 * capSibs.length + 5)) state (fun e =>
        e.exit = .success ∧ e.oracleCalls = 0 ∧
        e.cycles ≤ 8 * rem + 5 * (pack3Loop (vals.drop pos) buf bits).length + 12 + (199 * capSibs.length + 5) ∧
        (e.state.getReg .x11).toNat =
          preBytes.length + (pack3Loop (vals.drop pos) buf bits).length + 32 * capSibs.length ∧
        (∀ j (hj : j < ((preBytes ++ pack3Loop (vals.drop pos) buf bits) ++ capSibs.flatMap (digestToBytes 32)).length),
          e.state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) =
            ((preBytes ++ pack3Loop (vals.drop pos) buf bits) ++ capSibs.flatMap (digestToBytes 32))[j])) by
    exact hgen (vals.length - pos) pos buf bits preBytes state (by omega) hbits hbuf hbuf_bound
      hpc hx10 hx11 hx12 hx20 hx24 hx25 hx26 hx31 hpre h5bit hcap
  intro rem
  induction rem with
  | zero =>
    intro pos buf bits preBytes state hsum hbits hbuf hbd hpc hx10 hx11 hx12 hx20 hx24 hx25 hx26 hx31 hpre h5bit hcap
    have hdrop : vals.drop pos = [] := List.drop_eq_nil_of_le (by omega)
    let sBr := execInstrBr state (.BGEU .x20 .x24 0x0034#13)
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 469) := by
      have hult : BitVec.ult (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + pos)) (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + vals.length)) = false :=
        o_ult_of_ge (by unfold OPEN_SCRATCH_5BIT; omega) (by unfold OPEN_SCRATCH_5BIT; omega) (by omega)
      simp only [sBr, execInstrBr, hx20, hx24, hpc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0x0034#13 = BitVec.ofNat 64 52 by decide, o_ofNat_add]
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    let sEq := execInstrBr sBr (.BEQ .x11 .x0 0x1bc8#13)
    have hEq_mem : ∀ a, sEq.getMem a = state.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write sBr _ a rfl).trans (hBr_mem a)
    -- Helper to finish Phase 5b from pc = 195
    have hgo5b : ∀ (s195 : MachineState) (outBytes : List Byte),
        s195.pc = BitVec.ofNat 64 (0x1000 + 4 * 199) →
        s195.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + outBytes.length) →
        s195.getReg .x26 = BitVec.ofNat 64 OPEN_PROOF_BASE →
        s195.getReg .x31 = BitVec.ofNat 64 capSibs.length →
        outBytes.length + 32 * capSibs.length ≤ 48 * LENGTH →
        (∀ j (hj : j < outBytes.length), s195.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = outBytes[j]) →
        (∀ s (hs : s < capSibs.length), readBuffer s195 (OPEN_SCRATCH_CAP + 32 * s) 32 = capSibs[s]) →
        OpenReachLe (6 + (199 * capSibs.length + 5)) s195 (fun e =>
          e.exit = .success ∧ e.oracleCalls = 0 ∧
          e.cycles ≤ 6 + (199 * capSibs.length + 5) ∧
          (e.state.getReg .x11).toNat = outBytes.length + 32 * capSibs.length ∧
          (∀ j (hj : j < (outBytes ++ capSibs.flatMap (digestToBytes 32)).length),
            e.state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) =
              (outBytes ++ capSibs.flatMap (digestToBytes 32))[j])) := by
      intro s195 outBytes hpc195 hx25_195 hx26_195 hx31_195 hout_bd hout_bytes hcap195
      let sI := openPhase5bInitBlock.foldl execInstrBr s195
      have hI_pc : sI.pc = BitVec.ofNat 64 (0x1000 + 4 * 205) := by
        rw [pc_foldl_linear openPhase5bInitBlock s195 (by decide), hpc195, ← BitVec.ofNat_add]; rfl
      have hI_mem : ∀ a, sI.getMem a = s195.getMem a := fun a =>
        foldl_execInstrBr_getMem_outside_sd .x0 [] openPhase5bInitBlock s195 a (by decide) (by simp)
      have hI_reg : ∀ r, r ∉ [.x20, .x30] → sI.getReg r = s195.getReg r := fun r hr =>
        foldl_execInstrBr_getReg_preserved openPhase5bInitBlock s195 r
          (reg_not_in_block openPhase5bInitBlock [.x20, .x30] (by decide) r hr)
      have hI_x20 : sI.getReg .x20 = BitVec.ofNat 64 0 := by
        simp only [sI, openPhase5bInitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]; rfl
      have hI_x30 : sI.getReg .x30 = BitVec.ofNat 64 OPEN_SCRATCH_CAP := by
        simp only [sI, openPhase5bInitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
      rw [show 6 + (199 * capSibs.length + 5) = openPhase5bInitBlock.length + (199 * capSibs.length + 5) by rfl]
      apply openReachLe_linear openPhase5bInitBlock obm_p5b_init (by decide) (by decide) s195 hpc195
        (fun i hi => by simp only [openPhase5bInitBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
      refine openReachLe_mono (open_phase5b_loop capSibs outBytes 0 capSibs.length (by omega) hcap_len hout_bd
        sI hI_pc hI_x20 (by simpa using (hI_reg .x25 (by decide)).trans hx25_195)
        ((hI_reg .x26 (by decide)).trans hx26_195) hI_x30 ((hI_reg .x31 (by decide)).trans hx31_195)
        (fun j hj => (o_getByte_of_getMem_eq sI s195 _ (hI_mem _)).trans (hout_bytes j hj))
        (fun _ hs => absurd hs (Nat.not_lt_zero _))
        (fun s hs => (read_digest_congr sI s195 _ (by unfold OPEN_SCRATCH_CAP; omega) (fun _ _ => hI_mem _)).trans (hcap195 s hs)))
        le_rfl ?_
      intro e ⟨h1, h2, h3, h4, h5⟩
      have hcy : blockCycles openPhase5bInitBlock = 6 := rfl
      have hlen_i : openPhase5bInitBlock.length = 6 := rfl
      simp only [hcy, hlen_i, Execution.charge, Nat.zero_add]
      exact ⟨h1, h2, by omega, h4, h5⟩
    have hgo473 : ∀ (s473 : MachineState) (outBytes : List Byte),
        s473.pc = BitVec.ofNat 64 (0x1000 + 4 * 473) →
        s473.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + outBytes.length) →
        s473.getReg .x26 = BitVec.ofNat 64 OPEN_PROOF_BASE →
        s473.getReg .x31 = BitVec.ofNat 64 capSibs.length →
        outBytes.length + 32 * capSibs.length ≤ 48 * LENGTH →
        (∀ j (hj : j < outBytes.length), s473.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = outBytes[j]) →
        (∀ s (hs : s < capSibs.length), readBuffer s473 (OPEN_SCRATCH_CAP + 32 * s) 32 = capSibs[s]) →
        OpenReachLe (1 + (6 + (199 * capSibs.length + 5))) s473 (fun e =>
          e.exit = .success ∧ e.oracleCalls = 0 ∧
          e.cycles ≤ 1 + (6 + (199 * capSibs.length + 5)) ∧
          (e.state.getReg .x11).toNat = outBytes.length + 32 * capSibs.length ∧
          (∀ j (hj : j < (outBytes ++ capSibs.flatMap (digestToBytes 32)).length),
            e.state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) =
              (outBytes ++ capSibs.flatMap (digestToBytes 32))[j])) := by
      intro s473 outBytes hpc473 hx25_473 hx26_473 hx31_473 hout_bd hout_bytes hcap473
      let sJ0 := execInstrBr s473 (.JAL .x0 0x1ffbb8#21)
      have hJ0_pc : sJ0.pc = BitVec.ofNat 64 (0x1000 + 4 * 199) := by
        simp only [sJ0, execInstrBr, setPC_pc, hpc473]
        rw [o_se21_neg 1096 (by decide) (by decide), show (0x1000 + 4 * 473 : Nat) = (0x1000 + 4 * 199) + 1096 by decide, o_add_neg _ _ (by decide)]
      have hJ0_mem : ∀ a, sJ0.getMem a = s473.getMem a := fun a => getMem_execInstrBr_of_no_write s473 _ a rfl
      apply openReachLe_single (.JAL .x0 0x1ffbb8#21) (by decide) od3_473_jal (by simp) s473 hpc473 rfl
      refine openReachLe_mono (hgo5b sJ0 outBytes hJ0_pc
        ((getReg_execInstrBr_of_ne s473 _ .x25 (by decide)).trans hx25_473)
        ((getReg_execInstrBr_of_ne s473 _ .x26 (by decide)).trans hx26_473)
        ((getReg_execInstrBr_of_ne s473 _ .x31 (by decide)).trans hx31_473)
        hout_bd
        (fun j hj => (o_getByte_of_getMem_eq sJ0 s473 _ (hJ0_mem _)).trans (hout_bytes j hj))
        (fun s hs => (read_digest_congr sJ0 s473 _ (by unfold OPEN_SCRATCH_CAP; omega) (fun _ _ => hJ0_mem _)).trans (hcap473 s hs)))
        le_rfl ?_
      intro e ⟨h1, h2, h3, h4, h5⟩
      simp only [instructionCycles, Execution.charge, Nat.zero_add]
      exact ⟨h1, h2, by omega, h4, h5⟩
    by_cases hbz : bits = 0
    · subst hbz
      have hEq_pc : sEq.pc = BitVec.ofNat 64 (0x1000 + 4 * 199) := by
        have hx11' : sBr.getReg .x11 = BitVec.ofNat 64 0 := (getReg_execInstrBr_of_ne state _ .x11 (by decide)).trans hx11
        simp only [sEq, execInstrBr, hx11', getReg_x0, hBr_pc]
        have heq0 : (BitVec.ofNat 64 0 == 0#64) = true := by decide
        simp only [heq0, ↓reduceIte, setPC_pc]
        rw [o_se13_neg 1080 (by decide) (by decide), show (0x1000 + 4 * 469 : Nat) = (0x1000 + 4 * 199) + 1080 by decide, o_add_neg _ _ (by decide)]
      refine openReachLe_mono (b1 := 1 + (1 + (6 + (199 * capSibs.length + 5)))) ?_ (by omega) (fun e hp => hp)
      apply openReachLe_single (.BGEU .x20 .x24 0x0034#13) (by decide) od3_456_bgeu (by simp) state hpc rfl
      apply openReachLe_single (.BEQ .x11 .x0 0x1bc8#13) (by decide) od3_469_beq (by simp) sBr hBr_pc rfl
      have hp5 : pack3Loop (vals.drop pos) buf 0 = [] := by rw [hdrop]; simp [pack3Loop]
      refine openReachLe_mono (hgo5b sEq preBytes hEq_pc
        ((getReg_execInstrBr_of_ne sBr _ .x25 (by decide)).trans ((getReg_execInstrBr_of_ne state _ .x25 (by decide)).trans hx25))
        ((getReg_execInstrBr_of_ne sBr _ .x26 (by decide)).trans ((getReg_execInstrBr_of_ne state _ .x26 (by decide)).trans hx26))
        ((getReg_execInstrBr_of_ne sBr _ .x31 (by decide)).trans ((getReg_execInstrBr_of_ne state _ .x31 (by decide)).trans hx31))
        (by rw [hp5, List.length_nil, Nat.add_zero] at hbd; exact hbd)
        (fun j hj => (o_getByte_of_getMem_eq sEq state _ (hEq_mem _)).trans (hpre j hj))
        (fun s hs => (read_digest_congr sEq state _ (by unfold OPEN_SCRATCH_CAP; omega) (fun _ _ => hEq_mem _)).trans (hcap s hs)))
        le_rfl ?_
      intro e ⟨h1, h2, h3, h4, h5⟩
      simp only [hp5, List.length_nil, Nat.add_zero, List.append_nil, instructionCycles, Execution.charge, Nat.zero_add]
      exact ⟨h1, h2, by omega, h4, h5⟩
    · have hEq_pc : sEq.pc = BitVec.ofNat 64 (0x1000 + 4 * 470) := by
        have hx11' : sBr.getReg .x11 = BitVec.ofNat 64 bits := (getReg_execInstrBr_of_ne state _ .x11 (by decide)).trans hx11
        have hne0 : (BitVec.ofNat 64 bits == 0#64) = false := by
          simp only [beq_eq_false_iff_ne]
          exact o_bv64_ne (by omega) (by decide) hbz
        simp only [sEq, execInstrBr, hx11', getReg_x0, hBr_pc, hne0, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
      let sFl := openPhase5aFlushBlock.foldl execInstrBr sEq
      have hEq_x10 : sEq.getReg .x10 = BitVec.ofNat 64 buf :=
        (getReg_execInstrBr_of_ne sBr _ .x10 (by decide)).trans ((getReg_execInstrBr_of_ne state _ .x10 (by decide)).trans hx10)
      have hEq_x25 : sEq.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length) :=
        (getReg_execInstrBr_of_ne sBr _ .x25 (by decide)).trans ((getReg_execInstrBr_of_ne state _ .x25 (by decide)).trans hx25)
      have hhp5 : pack3Loop (vals.drop pos) buf bits = [BitVec.ofNat 8 buf] := by rw [hdrop]; simp [pack3Loop, hbz]
      have hFl_val : ∀ (i : Nat) (hi : i < openPhase5aFlushBlock.length),
          memoryArgumentsValid ((openPhase5aFlushBlock.take i).foldl execInstrBr sEq) openPhase5aFlushBlock[i] = true := by
        intro i hi
        simp only [openPhase5aFlushBlock, List.length_cons, List.length_nil] at hi
        interval_cases i
        · rfl
        · simp only [openPhase5aFlushBlock, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
            List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
            MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hEq_x25, o_se12_0, o_bv64_add_zero]
          exact o_accessValid_1 _ (by rw [hhp5, List.length_singleton] at hbd; unfold OPEN_PROOF_BASE; omega)
        · rfl
      have hFl_pc : sFl.pc = BitVec.ofNat 64 (0x1000 + 4 * 473) := by
        rw [pc_foldl_linear openPhase5aFlushBlock sEq (by decide), hEq_pc, ← BitVec.ofNat_add]; rfl
      have hFl_reg : ∀ r, r ∉ [.x6, .x25] → sFl.getReg r = state.getReg r := fun r hr =>
        (foldl_execInstrBr_getReg_preserved openPhase5aFlushBlock sEq r
          (reg_not_in_block openPhase5aFlushBlock [.x6, .x25] (by decide) r hr)).trans
          ((getReg_execInstrBr_of_ne sBr _ r (by simp [instrDestReg])).trans (getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])))
      have hFl_x25 : sFl.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + (preBytes ++ [BitVec.ofNat 8 buf]).length) := by
        simp only [sFl, openPhase5aFlushBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hEq_x25, o_se12_1, o_ofNat_add, List.length_append, List.length_singleton]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hFl_mem : ∀ a, sFl.getMem a = (state.setByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length)) (BitVec.ofNat 8 buf)).getMem a := by
        intro a
        have htrunc : (BitVec.ofNat 64 buf &&& BitVec.ofNat 64 255).truncate 8 = BitVec.ofNat 8 buf := by
          change (BitVec.ofNat 64 buf &&& BitVec.ofNat 64 (2 ^ 8 - 1)).truncate 8 = _
          rw [o_ofNat_and_pow2 buf 8 (by decide), o_truncate8_ofNat]
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
        simp only [sFl, openPhase5aFlushBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hEq_x10, hEq_x25, o_se12_0, o_se12_ff, o_bv64_add_zero, htrunc]
        exact o_setByte_getMem_congr (fun x => by simp only [setPC_getMem, setReg_getMem, hEq_mem]) _ _ a
      rw [show 13 * 0 + 12 + (199 * capSibs.length + 5) = 1 + (1 + (openPhase5aFlushBlock.length + (1 + (6 + (199 * capSibs.length + 5))))) by
        change 12 + (199 * capSibs.length + 5) = 1 + (1 + (3 + (1 + (6 + (199 * capSibs.length + 5))))); omega]
      apply openReachLe_single (.BGEU .x20 .x24 0x0034#13) (by decide) od3_456_bgeu (by simp) state hpc rfl
      apply openReachLe_single (.BEQ .x11 .x0 0x1bc8#13) (by decide) od3_469_beq (by simp) sBr hBr_pc rfl
      apply openReachLe_linear openPhase5aFlushBlock ob3_flush (by decide) (by decide) sEq hEq_pc hFl_val
      refine openReachLe_mono (hgo473 sFl (preBytes ++ [BitVec.ofNat 8 buf]) hFl_pc hFl_x25
        ((hFl_reg .x26 (by decide)).trans hx26) ((hFl_reg .x31 (by decide)).trans hx31)
        (by rw [hhp5, List.length_singleton] at hbd; simp only [List.length_append, List.length_singleton]; exact hbd)
        (fun j hj => by
          rw [o_getByte_of_getMem_eq sFl _ _ (hFl_mem _)]
          simp only [List.length_append, List.length_singleton] at hj
          by_cases hlt : j < preBytes.length
          · rw [List.getElem_append_left hlt, o_setByte_getByte_of_ne _ (OPEN_PROOF_BASE + j) (OPEN_PROOF_BASE + preBytes.length) _
              (by unfold OPEN_PROOF_BASE; omega) (by rw [hhp5, List.length_singleton] at hbd; unfold OPEN_PROOF_BASE; omega) (by omega)]
            exact hpre j hlt
          · have hjeq : j = preBytes.length := by omega
            subst hjeq
            simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero, o_setByte_getByte_eq])
        (fun s hs => by
          rw [read_digest_congr sFl state (OPEN_SCRATCH_CAP + 32 * s) (by unfold OPEN_SCRATCH_CAP; omega)
            (fun j hj => (hFl_mem _).trans (o_setByte_getMem_of_region_disj state (OPEN_SCRATCH_CAP + 32 * s + 8 * j)
              (OPEN_PROOF_BASE + preBytes.length) OPEN_PROOF_BASE (OPEN_PROOF_BASE + 48 * LENGTH) _
              (by unfold OPEN_SCRATCH_CAP; omega) (by rw [hhp5, List.length_singleton] at hbd; unfold OPEN_PROOF_BASE; omega)
              (by unfold OPEN_PROOF_BASE; omega) (by rw [hhp5, List.length_singleton] at hbd; omega)
              (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_CAP; omega))))]
          exact hcap s hs)) le_rfl ?_
      intro e ⟨h1, h2, h3, h4, h5⟩
      have hcy : blockCycles openPhase5aFlushBlock = 3 := rfl
      have hlen_f : openPhase5aFlushBlock.length = 3 := rfl
      simp only [List.length_append, List.length_singleton] at h4
      simp only [hcy, hlen_f, instructionCycles, Execution.charge, Nat.zero_add]
      refine ⟨h1, h2, by omega, ?_, ?_⟩
      · rw [hhp5, List.length_singleton]; exact h4
      · simpa only [hhp5] using h5
  | succ rem' ih =>
    intro pos buf bits preBytes state hsum hbits hbuf hbd hpc hx10 hx11 hx12 hx20 hx24 hx25 hx26 hx31 hpre h5bit hcap
    have hpos_lt : pos < vals.length := by omega
    have hdrop : vals.drop pos = vals[pos] :: vals.drop (pos + 1) := List.drop_eq_getElem_cons hpos_lt
    have hv_lt : vals[pos] < 256 := hvals vals[pos] (List.getElem_mem hpos_lt)
    let buf' := buf ||| (vals[pos] <<< bits)
    let bits' := bits + 3
    have hsh_lt : vals[pos] <<< bits < 2 ^ 16 := by
      rw [Nat.shiftLeft_eq]
      have hp : 2 ^ bits ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
      have := Nat.mul_le_mul (show vals[pos] ≤ 255 by omega) hp
      omega
    have hbuf'_lt : buf' < 2 ^ 16 := Nat.or_lt_two_pow hbuf hsh_lt
    let sBr := execInstrBr state (.BGEU .x20 .x24 0x0034#13)
    let sLd := openPhase5a3LoadBlock.foldl execInstrBr sBr
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 457) := by
      have hult : BitVec.ult (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + pos)) (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + vals.length)) = true :=
        o_ult_of_lt (by unfold OPEN_SCRATCH_5BIT; omega) (by unfold OPEN_SCRATCH_5BIT; omega) (by omega)
      simp only [sBr, execInstrBr, hx20, hx24, hpc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    have hLd_val : ∀ (i : Nat) (hi : i < openPhase5a3LoadBlock.length),
        memoryArgumentsValid ((openPhase5a3LoadBlock.take i).foldl execInstrBr sBr) openPhase5a3LoadBlock[i] = true := by
      intro i hi
      simp only [openPhase5a3LoadBlock, List.length_cons, List.length_nil] at hi
      interval_cases i
      · have hx20_br : sBr.getReg .x20 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + pos) :=
          (getReg_execInstrBr_of_ne state (.BGEU .x20 .x24 0x0034#13) .x20 (by decide)).trans hx20
        simp only [List.take_zero, List.foldl_nil, openPhase5a3LoadBlock, List.getElem_cons_zero,
          memoryArgumentsValid, memAccess, hx20_br, o_se12_0, o_bv64_add_zero]
        exact o_accessValid_1 _ (by unfold OPEN_SCRATCH_5BIT; omega)
      · rfl
      · rfl
      · rfl
    have hLd_pc : sLd.pc = BitVec.ofNat 64 (0x1000 + 4 * 461) := by
      rw [pc_foldl_linear openPhase5a3LoadBlock sBr (by decide), hBr_pc, ← BitVec.ofNat_add]; rfl
    have hLd_mem : ∀ a, sLd.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] openPhase5a3LoadBlock sBr a (by decide) (by simp)).trans (hBr_mem a)
    have hLd_reg : ∀ r, r ∉ [.x6, .x10, .x11] → sLd.getReg r = state.getReg r := fun r hr =>
      (foldl_execInstrBr_getReg_preserved openPhase5a3LoadBlock sBr r
        (reg_not_in_block openPhase5a3LoadBlock [.x6, .x10, .x11] (by decide) r hr)).trans
        (getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg]))
    have hLd_x10 : sLd.getReg .x10 = BitVec.ofNat 64 buf' := by
      have hx10' : sBr.getReg .x10 = BitVec.ofNat 64 buf := (getReg_execInstrBr_of_ne state _ .x10 (by decide)).trans hx10
      have hx11' : sBr.getReg .x11 = BitVec.ofNat 64 bits := (getReg_execInstrBr_of_ne state _ .x11 (by decide)).trans hx11
      have hx20' : sBr.getReg .x20 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + pos) := (getReg_execInstrBr_of_ne state _ .x20 (by decide)).trans hx20
      have hgb : sBr.getByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + pos)) = BitVec.ofNat 8 vals[pos] :=
        (o_getByte_of_getMem_eq sBr state _ (hBr_mem _)).trans (h5bit pos hpos_lt)
      simp only [sLd, openPhase5a3LoadBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx10', hx11', hx20', o_se12_0, o_bv64_add_zero, hgb, o_zeroExtend64_ofNat]
      have hb_nat : (BitVec.ofNat 8 vals[pos]).toNat = vals[pos] := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv_lt]
      have hbits_nat : (BitVec.ofNat 64 bits).toNat % 64 = bits := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bits < 2 ^ 64), Nat.mod_eq_of_lt (by omega : bits < 64)]
      rw [hb_nat, hbits_nat, o_ofNat_shl, ← Nat.shiftLeft_eq, o_ofNat_or buf (vals[pos] <<< bits) (by omega) (by omega)]
    have hLd_x11 : sLd.getReg .x11 = BitVec.ofNat 64 bits' := by
      have hx11' : sBr.getReg .x11 = BitVec.ofNat 64 bits := (getReg_execInstrBr_of_ne state _ .x11 (by decide)).trans hx11
      simp only [sLd, openPhase5a3LoadBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx11', o_se12_3, o_ofNat_add, bits']
    have hLd_x12 : sLd.getReg .x12 = 8#64 := (hLd_reg .x12 (by decide)).trans hx12
    let sB2 := execInstrBr sLd (.BLTU .x11 .x12 0x0018#13)
    by_cases hge : bits' ≥ 8
    · have hB2_pc : sB2.pc = BitVec.ofNat 64 (0x1000 + 4 * 462) := by
        have hult : BitVec.ult (BitVec.ofNat 64 bits') 8#64 = false := o_ult_of_ge (by omega) (by decide) hge
        simp only [sB2, execInstrBr, hLd_x11, hLd_x12, hLd_pc, hult, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
      have hp5_step : pack3Loop (vals.drop pos) buf bits =
          BitVec.ofNat 8 buf' :: pack3Loop (vals.drop (pos + 1)) (buf' >>> 8) (bits' - 8) := by
        rw [hdrop]; dsimp only [pack3Loop, buf', bits']
        split_ifs
        · rfl
        · omega
      let sEm := openPhase5aEmitBlock.foldl execInstrBr sB2
      let sInc := execInstrBr sEm (.ADDI .x20 .x20 1#12)
      let sJ := execInstrBr sInc (.JAL .x0 0x1fffd0#21)
      have hB2_x10 : sB2.getReg .x10 = BitVec.ofNat 64 buf' := (getReg_execInstrBr_of_ne sLd _ .x10 (by decide)).trans hLd_x10
      have hB2_x11 : sB2.getReg .x11 = BitVec.ofNat 64 bits' := (getReg_execInstrBr_of_ne sLd _ .x11 (by decide)).trans hLd_x11
      have hB2_x25 : sB2.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length) :=
        (getReg_execInstrBr_of_ne sLd _ .x25 (by decide)).trans ((hLd_reg .x25 (by decide)).trans hx25)
      have hB2_mem : ∀ a, sB2.getMem a = state.getMem a := fun a =>
        (getMem_execInstrBr_of_no_write sLd _ a rfl).trans (hLd_mem a)
      have hEm_val : ∀ (i : Nat) (hi : i < openPhase5aEmitBlock.length),
          memoryArgumentsValid ((openPhase5aEmitBlock.take i).foldl execInstrBr sB2) openPhase5aEmitBlock[i] = true := by
        intro i hi
        simp only [openPhase5aEmitBlock, List.length_cons, List.length_nil] at hi
        interval_cases i
        · rfl
        · simp only [openPhase5aEmitBlock, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
            List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
            MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hB2_x25, o_se12_0, o_bv64_add_zero]
          exact o_accessValid_1 _ (by rw [hp5_step, List.length_cons] at hbd; unfold OPEN_PROOF_BASE; omega)
        · rfl
        · rfl
        · rfl
      have hEm_pc : sEm.pc = BitVec.ofNat 64 (0x1000 + 4 * 467) := by
        rw [pc_foldl_linear openPhase5aEmitBlock sB2 (by decide), hB2_pc, ← BitVec.ofNat_add]; rfl
      have hInc_pc : sInc.pc = BitVec.ofNat 64 (0x1000 + 4 * 468) := by
        simp only [sInc, execInstrBr, setPC_pc, hEm_pc, pc_add_4]
      have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 456) := by
        simp only [sJ, execInstrBr, setPC_pc, hInc_pc]
        rw [show signExtend21 0x1fffd0#21 = BitVec.ofNat 64 (2 ^ 64 - 48) by decide, o_ofNat_add]
        apply BitVec.eq_of_toNat_eq; decide
      have hEm_reg : ∀ r, r ∉ [.x6, .x10, .x11, .x25] → sEm.getReg r = state.getReg r := fun r hr =>
        (foldl_execInstrBr_getReg_preserved openPhase5aEmitBlock sB2 r
          (reg_not_in_block openPhase5aEmitBlock [.x6, .x10, .x11, .x25] (by decide) r hr)).trans
          ((getReg_execInstrBr_of_ne sLd _ r (by simp [instrDestReg])).trans
            (hLd_reg r (fun hm => hr (o_mem_subset _ _ (by decide) hm))))
      have hEm_mem : ∀ a, sEm.getMem a = (state.setByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length)) (BitVec.ofNat 8 buf')).getMem a := by
        intro a
        have htrunc : (BitVec.ofNat 64 buf' &&& BitVec.ofNat 64 255).truncate 8 = BitVec.ofNat 8 buf' := by
          change (BitVec.ofNat 64 buf' &&& BitVec.ofNat 64 (2 ^ 8 - 1)).truncate 8 = _
          rw [o_ofNat_and_pow2 buf' 8 (by decide), o_truncate8_ofNat]
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
        simp only [sEm, openPhase5aEmitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hB2_x10, hB2_x25, o_se12_0, o_se12_ff, o_bv64_add_zero, htrunc]
        exact o_setByte_getMem_congr (fun x => by simp only [setPC_getMem, setReg_getMem, hB2_mem]) _ _ a
      have hJ_mem : ∀ a, sJ.getMem a = (state.setByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length)) (BitVec.ofNat 8 buf')).getMem a := fun a =>
        (getMem_execInstrBr_of_no_write sInc _ a rfl).trans ((getMem_execInstrBr_of_no_write sEm _ a rfl).trans (hEm_mem a))
      have hEm_x10 : sEm.getReg .x10 = BitVec.ofNat 64 (buf' >>> 8) := by
        simp only [sEm, openPhase5aEmitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hB2_x10, o_sh8, o_ofNat_shr _ 8 (by omega : buf' < 2 ^ 64), Nat.shiftRight_eq_div_pow]
      have hEm_x11 : sEm.getReg .x11 = BitVec.ofNat 64 (bits' - 8) := by
        simp only [sEm, openPhase5aEmitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hB2_x11, o_se12_m8, o_ofNat_add]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]
        rw [show bits' + (2 ^ 64 - 8) = (bits' - 8) + 2 ^ 64 by omega, Nat.add_mod_right]
      have hEm_x25 : sEm.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + (preBytes ++ [BitVec.ofNat 8 buf']).length) := by
        simp only [sEm, openPhase5aEmitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hB2_x25, o_se12_1, o_ofNat_add, List.length_append, List.length_singleton]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hJ_x20 : sJ.getReg .x20 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + (pos + 1)) := by
        rw [getReg_execInstrBr_of_ne sInc _ .x20 (by decide)]
        simp only [sInc, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hEm_reg .x20 (by decide), hx20, o_se12_1, o_ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      rw [show 13 * (rem' + 1) + 12 + (199 * capSibs.length + 5) =
        1 + (openPhase5a3LoadBlock.length + (1 + (openPhase5aEmitBlock.length + (1 + (1 + (13 * rem' + 12 + (199 * capSibs.length + 5))))))) by
        change 13 * (rem' + 1) + 12 + (199 * capSibs.length + 5) = 1 + (4 + (1 + (5 + (1 + (1 + (13 * rem' + 12 + (199 * capSibs.length + 5))))))); omega]
      apply openReachLe_single (.BGEU .x20 .x24 0x0034#13) (by decide) od3_456_bgeu (by simp) state hpc rfl
      apply openReachLe_linear openPhase5a3LoadBlock ob3_load (by decide) (by decide) sBr hBr_pc hLd_val
      apply openReachLe_single (.BLTU .x11 .x12 0x0018#13) (by decide) od3_461_bltu (by simp) sLd hLd_pc rfl
      apply openReachLe_linear openPhase5aEmitBlock ob3_emit (by decide) (by decide) sB2 hB2_pc hEm_val
      apply openReachLe_single (.ADDI .x20 .x20 1#12) (by decide) od3_467_inc (by simp) sEm hEm_pc rfl
      apply openReachLe_single (.JAL .x0 0x1fffd0#21) (by decide) od3_468_jal (by simp) sInc hInc_pc rfl
      refine openReachLe_mono (ih (pos + 1) (buf' >>> 8) (bits' - 8) (preBytes ++ [BitVec.ofNat 8 buf']) sJ
        (by omega) (by omega) (by rw [Nat.shiftRight_eq_div_pow]; omega)
        (by rw [hp5_step, List.length_cons] at hbd; simp only [List.length_append, List.length_singleton]; omega)
        hJ_pc
        ((getReg_execInstrBr_of_ne sInc _ .x10 (by decide)).trans ((getReg_execInstrBr_of_ne sEm _ .x10 (by decide)).trans hEm_x10))
        ((getReg_execInstrBr_of_ne sInc _ .x11 (by decide)).trans ((getReg_execInstrBr_of_ne sEm _ .x11 (by decide)).trans hEm_x11))
        ((getReg_execInstrBr_of_ne sInc _ .x12 (by decide)).trans ((getReg_execInstrBr_of_ne sEm _ .x12 (by decide)).trans ((hEm_reg .x12 (by decide)).trans hx12)))
        hJ_x20
        ((getReg_execInstrBr_of_ne sInc _ .x24 (by decide)).trans ((getReg_execInstrBr_of_ne sEm _ .x24 (by decide)).trans ((hEm_reg .x24 (by decide)).trans hx24)))
        ((getReg_execInstrBr_of_ne sInc _ .x25 (by decide)).trans ((getReg_execInstrBr_of_ne sEm _ .x25 (by decide)).trans hEm_x25))
        ((getReg_execInstrBr_of_ne sInc _ .x26 (by decide)).trans ((getReg_execInstrBr_of_ne sEm _ .x26 (by decide)).trans ((hEm_reg .x26 (by decide)).trans hx26)))
        ((getReg_execInstrBr_of_ne sInc _ .x31 (by decide)).trans ((getReg_execInstrBr_of_ne sEm _ .x31 (by decide)).trans ((hEm_reg .x31 (by decide)).trans hx31)))
        (fun j hj => by
          rw [o_getByte_of_getMem_eq sJ _ _ (hJ_mem _)]
          simp only [List.length_append, List.length_singleton] at hj
          by_cases hlt : j < preBytes.length
          · rw [List.getElem_append_left hlt, o_setByte_getByte_of_ne _ (OPEN_PROOF_BASE + j) (OPEN_PROOF_BASE + preBytes.length) _
              (by unfold OPEN_PROOF_BASE; omega) (by rw [hp5_step, List.length_cons] at hbd; unfold OPEN_PROOF_BASE; omega) (by omega)]
            exact hpre j hlt
          · have hjeq : j = preBytes.length := by omega
            subst hjeq
            simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero, o_setByte_getByte_eq])
        (fun i hi => by
          rw [o_getByte_of_getMem_eq sJ _ _ (hJ_mem _),
              o_setByte_getByte_of_ne _ (OPEN_SCRATCH_5BIT + i) (OPEN_PROOF_BASE + preBytes.length) _
                (by unfold OPEN_SCRATCH_5BIT; omega) (by rw [hp5_step, List.length_cons] at hbd; unfold OPEN_PROOF_BASE; omega)
                (by rw [hp5_step, List.length_cons] at hbd; unfold OPEN_PROOF_BASE OPEN_SCRATCH_5BIT; omega)]
          exact h5bit i hi)
        (fun s hs => by
          rw [read_digest_congr sJ state (OPEN_SCRATCH_CAP + 32 * s) (by unfold OPEN_SCRATCH_CAP; omega)
            (fun j hj => (hJ_mem _).trans (o_setByte_getMem_of_region_disj state (OPEN_SCRATCH_CAP + 32 * s + 8 * j)
              (OPEN_PROOF_BASE + preBytes.length) OPEN_PROOF_BASE (OPEN_PROOF_BASE + 48 * LENGTH) _
              (by unfold OPEN_SCRATCH_CAP; omega) (by rw [hp5_step, List.length_cons] at hbd; unfold OPEN_PROOF_BASE; omega)
              (by unfold OPEN_PROOF_BASE; omega) (by rw [hp5_step, List.length_cons] at hbd; omega)
              (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_CAP; omega))))]
          exact hcap s hs)) le_rfl ?_
      intro e ⟨h1, h2, h3, h4, h5⟩
      have hcy1 : blockCycles openPhase5a3LoadBlock = 4 := rfl
      have hcy2 : blockCycles openPhase5aEmitBlock = 5 := rfl
      have hlen1 : openPhase5a3LoadBlock.length = 4 := rfl
      have hlen2 : openPhase5aEmitBlock.length = 5 := rfl
      have hlist : (preBytes ++ [BitVec.ofNat 8 buf']) ++ pack3Loop (vals.drop (pos + 1)) (buf' >>> 8) (bits' - 8) =
          preBytes ++ pack3Loop (vals.drop pos) buf bits := by
        rw [hp5_step, List.append_assoc, List.singleton_append]
      rw [hlist] at h5
      simp only [List.length_append, List.length_singleton] at h4
      simp only [hcy1, hcy2, hlen1, hlen2, instructionCycles, Execution.charge, Nat.zero_add]
      refine ⟨h1, h2, ?_, ?_, h5⟩
      · rw [hp5_step, List.length_cons]; omega
      · rw [hp5_step, List.length_cons]; omega
    · have hB2_pc : sB2.pc = BitVec.ofNat 64 (0x1000 + 4 * 467) := by
        have hult : BitVec.ult (BitVec.ofNat 64 bits') 8#64 = true := o_ult_of_lt (by omega) (by decide) (by omega)
        simp only [sB2, execInstrBr, hLd_x11, hLd_x12, hLd_pc, hult, ↓reduceIte, setPC_pc]
        rw [show signExtend13 0x0018#13 = BitVec.ofNat 64 24 by decide, o_ofNat_add]
      have hp5_step : pack3Loop (vals.drop pos) buf bits = pack3Loop (vals.drop (pos + 1)) buf' bits' := by
        rw [hdrop]; dsimp only [pack3Loop, buf', bits']
        split_ifs
        · omega
        · rfl
      let sInc := execInstrBr sB2 (.ADDI .x20 .x20 1#12)
      let sJ := execInstrBr sInc (.JAL .x0 0x1fffd0#21)
      have hInc_pc : sInc.pc = BitVec.ofNat 64 (0x1000 + 4 * 468) := by
        simp only [sInc, execInstrBr, setPC_pc, hB2_pc, pc_add_4]
      have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 456) := by
        simp only [sJ, execInstrBr, setPC_pc, hInc_pc]
        rw [show signExtend21 0x1fffd0#21 = BitVec.ofNat 64 (2 ^ 64 - 48) by decide, o_ofNat_add]
        apply BitVec.eq_of_toNat_eq; decide
      have hJ_mem : ∀ a, sJ.getMem a = state.getMem a := fun a =>
        (getMem_execInstrBr_of_no_write sInc _ a rfl).trans
          ((getMem_execInstrBr_of_no_write sB2 _ a rfl).trans
            ((getMem_execInstrBr_of_no_write sLd _ a rfl).trans (hLd_mem a)))
      have hJ_x20 : sJ.getReg .x20 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + (pos + 1)) := by
        have hB2_x20 : sB2.getReg .x20 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + pos) :=
          (getReg_execInstrBr_of_ne sLd (.BLTU .x11 .x12 0x0018#13) .x20 (by decide)).trans ((hLd_reg .x20 (by decide)).trans hx20)
        rw [getReg_execInstrBr_of_ne sInc _ .x20 (by decide)]
        simp only [sInc, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hB2_x20, o_se12_1, o_ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      refine openReachLe_mono (b1 := 1 + (openPhase5a3LoadBlock.length + (1 + (1 + (1 + (13 * rem' + 12 + (199 * capSibs.length + 5)))))))
        ?_ (by change 1 + (4 + (1 + (1 + (1 + _)))) ≤ _; omega) (fun e hp => hp)
      apply openReachLe_single (.BGEU .x20 .x24 0x0034#13) (by decide) od3_456_bgeu (by simp) state hpc rfl
      apply openReachLe_linear openPhase5a3LoadBlock ob3_load (by decide) (by decide) sBr hBr_pc hLd_val
      apply openReachLe_single (.BLTU .x11 .x12 0x0018#13) (by decide) od3_461_bltu (by simp) sLd hLd_pc rfl
      apply openReachLe_single (.ADDI .x20 .x20 1#12) (by decide) od3_467_inc (by simp) sB2 hB2_pc rfl
      apply openReachLe_single (.JAL .x0 0x1fffd0#21) (by decide) od3_468_jal (by simp) sInc hInc_pc rfl
      refine openReachLe_mono (ih (pos + 1) buf' bits' preBytes sJ
        (by omega) (by omega) hbuf'_lt (by rw [← hp5_step]; exact hbd) hJ_pc
        ((getReg_execInstrBr_of_ne sInc _ .x10 (by decide)).trans ((getReg_execInstrBr_of_ne sB2 _ .x10 (by decide)).trans ((getReg_execInstrBr_of_ne sLd _ .x10 (by decide)).trans hLd_x10)))
        ((getReg_execInstrBr_of_ne sInc _ .x11 (by decide)).trans ((getReg_execInstrBr_of_ne sB2 _ .x11 (by decide)).trans ((getReg_execInstrBr_of_ne sLd _ .x11 (by decide)).trans hLd_x11)))
        ((getReg_execInstrBr_of_ne sInc _ .x12 (by decide)).trans ((getReg_execInstrBr_of_ne sB2 _ .x12 (by decide)).trans ((getReg_execInstrBr_of_ne sLd _ .x12 (by decide)).trans hLd_x12)))
        hJ_x20
        ((getReg_execInstrBr_of_ne sInc _ .x24 (by decide)).trans ((getReg_execInstrBr_of_ne sB2 _ .x24 (by decide)).trans ((getReg_execInstrBr_of_ne sLd _ .x24 (by decide)).trans ((hLd_reg .x24 (by decide)).trans hx24))))
        ((getReg_execInstrBr_of_ne sInc _ .x25 (by decide)).trans ((getReg_execInstrBr_of_ne sB2 _ .x25 (by decide)).trans ((getReg_execInstrBr_of_ne sLd _ .x25 (by decide)).trans ((hLd_reg .x25 (by decide)).trans hx25))))
        ((getReg_execInstrBr_of_ne sInc _ .x26 (by decide)).trans ((getReg_execInstrBr_of_ne sB2 _ .x26 (by decide)).trans ((getReg_execInstrBr_of_ne sLd _ .x26 (by decide)).trans ((hLd_reg .x26 (by decide)).trans hx26))))
        ((getReg_execInstrBr_of_ne sInc _ .x31 (by decide)).trans ((getReg_execInstrBr_of_ne sB2 _ .x31 (by decide)).trans ((getReg_execInstrBr_of_ne sLd _ .x31 (by decide)).trans ((hLd_reg .x31 (by decide)).trans hx31))))
        (fun j hj => (o_getByte_of_getMem_eq sJ state _ (hJ_mem _)).trans (hpre j hj))
        (fun i hi => (o_getByte_of_getMem_eq sJ state _ (hJ_mem _)).trans (h5bit i hi))
        (fun s hs => (read_digest_congr sJ state _ (by unfold OPEN_SCRATCH_CAP; omega) (fun _ _ => hJ_mem _)).trans (hcap s hs)))
        le_rfl ?_
      intro e ⟨h1, h2, h3, h4, h5⟩
      have hcy1 : blockCycles openPhase5a3LoadBlock = 4 := rfl
      rw [← hp5_step] at h3 h4 h5
      simp only [hcy1, instructionCycles, Execution.charge, Nat.zero_add]
      exact ⟨h1, h2, by omega, h4, h5⟩


/-! ### D1 Phase 5a, first stream: `pack5` loop over `[x23, x21)` (`292..310`), then the `pack3` loop -/

theorem open_phase5a5_loop (vals : List Nat) (hvals : ∀ v ∈ vals, v < 256)
    (capSibs : List Digest) (preBytes : List Byte)
    (hcap_len : capSibs.length < 128)
    (h5_len : vals.length ≤ 3 * LENGTH)
    (stop : Nat) (hstop : stop ≤ vals.length)
    (pos : Nat) (buf bits : Nat) (hbits : bits < 8) (hbuf : buf < 2 ^ 16)
    (hpos : pos ≤ stop)
    (hbuf_bound : preBytes.length + (pack5Loop ((vals.take stop).drop pos) buf bits).length + (pack3Loop (vals.drop stop) 0 0).length + 32 * capSibs.length ≤ 48 * LENGTH)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 437))
    (hx10 : state.getReg .x10 = BitVec.ofNat 64 buf)
    (hx11 : state.getReg .x11 = BitVec.ofNat 64 bits)
    (hx12 : state.getReg .x12 = 8#64)
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + pos))
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + stop))
    (hx24 : state.getReg .x24 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + vals.length))
    (hx25 : state.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length))
    (hx26 : state.getReg .x26 = BitVec.ofNat 64 OPEN_PROOF_BASE)
    (hx31 : state.getReg .x31 = BitVec.ofNat 64 capSibs.length)
    (hpre : ∀ j (hj : j < preBytes.length),
      state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = preBytes[j])
    (h5bit : ∀ i (hi : i < vals.length),
      state.getByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + i)) = BitVec.ofNat 8 vals[i])
    (hcap : ∀ s (hs : s < capSibs.length),
      readBuffer state (OPEN_SCRATCH_CAP + 32 * s) 32 = capSibs[s]) :
    OpenReachLe (13 * (stop - pos) + 7 + (13 * (vals.length - stop) + 12 + (199 * capSibs.length + 5))) state (fun e =>
      e.exit = .success ∧ e.oracleCalls = 0 ∧
      e.cycles ≤ 8 * (stop - pos) + 5 * (pack5Loop ((vals.take stop).drop pos) buf bits).length + 7 + (8 * (vals.length - stop) + 5 * (pack3Loop (vals.drop stop) 0 0).length + 12 + (199 * capSibs.length + 5)) ∧
      (e.state.getReg .x11).toNat =
        preBytes.length + (pack5Loop ((vals.take stop).drop pos) buf bits).length + (pack3Loop (vals.drop stop) 0 0).length + 32 * capSibs.length ∧
      (∀ j (hj : j < (((preBytes ++ pack5Loop ((vals.take stop).drop pos) buf bits) ++ pack3Loop (vals.drop stop) 0 0) ++ capSibs.flatMap (digestToBytes 32)).length),
        e.state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) =
          (((preBytes ++ pack5Loop ((vals.take stop).drop pos) buf bits) ++ pack3Loop (vals.drop stop) 0 0) ++ capSibs.flatMap (digestToBytes 32))[j])) := by
  have hM := o_mem_eq; have hL := o_len_eq
  -- Induct on `rem = vals.length - pos`
  suffices hgen : ∀ rem pos buf bits preBytes state,
      pos + rem = stop → bits < 8 → buf < 2 ^ 16 →
      preBytes.length + (pack5Loop ((vals.take stop).drop pos) buf bits).length + (pack3Loop (vals.drop stop) 0 0).length + 32 * capSibs.length ≤ 48 * LENGTH →
      state.pc = BitVec.ofNat 64 (0x1000 + 4 * 437) →
      state.getReg .x10 = BitVec.ofNat 64 buf →
      state.getReg .x11 = BitVec.ofNat 64 bits →
      state.getReg .x12 = 8#64 →
      state.getReg .x20 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + pos) →
      state.getReg .x21 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + stop) →
      state.getReg .x24 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + vals.length) →
      state.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length) →
      state.getReg .x26 = BitVec.ofNat 64 OPEN_PROOF_BASE →
      state.getReg .x31 = BitVec.ofNat 64 capSibs.length →
      (∀ j (hj : j < preBytes.length), state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = preBytes[j]) →
      (∀ i (hi : i < vals.length), state.getByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + i)) = BitVec.ofNat 8 vals[i]) →
      (∀ s (hs : s < capSibs.length), readBuffer state (OPEN_SCRATCH_CAP + 32 * s) 32 = capSibs[s]) →
      OpenReachLe (13 * rem + 7 + (13 * (vals.length - stop) + 12 + (199 * capSibs.length + 5))) state (fun e =>
        e.exit = .success ∧ e.oracleCalls = 0 ∧
        e.cycles ≤ 8 * rem + 5 * (pack5Loop ((vals.take stop).drop pos) buf bits).length + 7 + (8 * (vals.length - stop) + 5 * (pack3Loop (vals.drop stop) 0 0).length + 12 + (199 * capSibs.length + 5)) ∧
        (e.state.getReg .x11).toNat =
          preBytes.length + (pack5Loop ((vals.take stop).drop pos) buf bits).length + (pack3Loop (vals.drop stop) 0 0).length + 32 * capSibs.length ∧
        (∀ j (hj : j < (((preBytes ++ pack5Loop ((vals.take stop).drop pos) buf bits) ++ pack3Loop (vals.drop stop) 0 0) ++ capSibs.flatMap (digestToBytes 32)).length),
          e.state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) =
            (((preBytes ++ pack5Loop ((vals.take stop).drop pos) buf bits) ++ pack3Loop (vals.drop stop) 0 0) ++ capSibs.flatMap (digestToBytes 32))[j])) by
    exact hgen (stop - pos) pos buf bits preBytes state (by omega) hbits hbuf hbuf_bound
      hpc hx10 hx11 hx12 hx20 hx21 hx24 hx25 hx26 hx31 hpre h5bit hcap
  intro rem
  induction rem with
  | zero =>
    intro pos buf bits preBytes state hsum hbits hbuf hbd hpc hx10 hx11 hx12 hx20 hx21 hx24 hx25 hx26 hx31 hpre h5bit hcap
    have hps : pos = stop := by omega
    rw [hps] at hx20
    have hdrop : (vals.take stop).drop pos = [] := List.drop_eq_nil_of_le (by rw [List.length_take]; omega)
    let sBr := execInstrBr state (.BGEU .x20 .x21 0x0034#13)
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 450) := by
      have hult : BitVec.ult (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + stop)) (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + stop)) = false :=
        o_ult_of_ge (by unfold OPEN_SCRATCH_5BIT; omega) (by unfold OPEN_SCRATCH_5BIT; omega) (by omega)
      simp only [sBr, execInstrBr, hx20, hx21, hpc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0x0034#13 = BitVec.ofNat 64 52 by decide, o_ofNat_add]
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    let sEq := execInstrBr sBr (.BEQ .x11 .x0 0x0010#13)
    have hEq_mem : ∀ a, sEq.getMem a = state.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write sBr _ a rfl).trans (hBr_mem a)
    -- Re-init (309, 310), then the width-3 loop
    have hgoB : ∀ (s454 : MachineState) (outBytes : List Byte),
        s454.pc = BitVec.ofNat 64 (0x1000 + 4 * 454) →
        s454.getReg .x12 = 8#64 →
        s454.getReg .x20 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + stop) →
        s454.getReg .x24 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + vals.length) →
        s454.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + outBytes.length) →
        s454.getReg .x26 = BitVec.ofNat 64 OPEN_PROOF_BASE →
        s454.getReg .x31 = BitVec.ofNat 64 capSibs.length →
        outBytes.length + (pack3Loop (vals.drop stop) 0 0).length + 32 * capSibs.length ≤ 48 * LENGTH →
        (∀ j (hj : j < outBytes.length), s454.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = outBytes[j]) →
        (∀ i (hi : i < vals.length), s454.getByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + i)) = BitVec.ofNat 8 vals[i]) →
        (∀ s (hs : s < capSibs.length), readBuffer s454 (OPEN_SCRATCH_CAP + 32 * s) 32 = capSibs[s]) →
        OpenReachLe (2 + (13 * (vals.length - stop) + 12 + (199 * capSibs.length + 5))) s454 (fun e =>
          e.exit = .success ∧ e.oracleCalls = 0 ∧
          e.cycles ≤ 2 + (8 * (vals.length - stop) + 5 * (pack3Loop (vals.drop stop) 0 0).length + 12 + (199 * capSibs.length + 5)) ∧
          (e.state.getReg .x11).toNat = outBytes.length + (pack3Loop (vals.drop stop) 0 0).length + 32 * capSibs.length ∧
          (∀ j (hj : j < ((outBytes ++ pack3Loop (vals.drop stop) 0 0) ++ capSibs.flatMap (digestToBytes 32)).length),
            e.state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) =
              ((outBytes ++ pack3Loop (vals.drop stop) 0 0) ++ capSibs.flatMap (digestToBytes 32))[j])) := by
      intro s454 outBytes hpc454 hx12_ hx20_ hx24_ hx25_ hx26_ hx31_ hbd_ hpre_ h5_ hcap_
      let sA := execInstrBr s454 (.ADDI .x10 .x0 0#12)
      let sB := execInstrBr sA (.ADDI .x11 .x0 0#12)
      have hA_pc : sA.pc = BitVec.ofNat 64 (0x1000 + 4 * 455) := by
        simp only [sA, execInstrBr, setPC_pc, hpc454, pc_add_4]
      have hB_pc : sB.pc = BitVec.ofNat 64 (0x1000 + 4 * 456) := by
        simp only [sB, execInstrBr, setPC_pc, hA_pc, pc_add_4]
      have hB_mem : ∀ a, sB.getMem a = s454.getMem a := fun a =>
        (getMem_execInstrBr_of_no_write sA _ a rfl).trans (getMem_execInstrBr_of_no_write s454 _ a rfl)
      have hB_x10 : sB.getReg .x10 = BitVec.ofNat 64 0 := by
        rw [getReg_execInstrBr_of_ne sA _ .x10 (by decide)]
        (simp only [sA, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
          o_se12_0, BitVec.zero_add]) <;> rfl
      have hB_x11 : sB.getReg .x11 = BitVec.ofNat 64 0 := by
        (simp only [sB, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
          o_se12_0, BitVec.zero_add]) <;> rfl
      have hB_reg : ∀ r, r ≠ .x10 → r ≠ .x11 → sB.getReg r = s454.getReg r := fun r h10 h11 =>
        (getReg_execInstrBr_of_ne sA _ r (by simpa [instrDestReg] using (Ne.symm h11))).trans
          (getReg_execInstrBr_of_ne s454 _ r (by simpa [instrDestReg] using (Ne.symm h10)))
      refine openReachLe_mono (b1 := 1 + (1 + (13 * (vals.length - stop) + 12 + (199 * capSibs.length + 5)))) ?_ (by omega) (fun e hp => hp)
      apply openReachLe_single (.ADDI .x10 .x0 0#12) (by decide) od5_454_li (by simp) s454 hpc454 rfl
      apply openReachLe_single (.ADDI .x11 .x0 0#12) (by decide) od5_455_li (by simp) sA hA_pc rfl
      refine openReachLe_mono (open_phase5a3_loop vals hvals capSibs outBytes hcap_len h5_len stop 0 0 (by decide) (by norm_num) hstop
        hbd_ sB hB_pc hB_x10 hB_x11
        ((hB_reg .x12 (by decide) (by decide)).trans hx12_) ((hB_reg .x20 (by decide) (by decide)).trans hx20_)
        ((hB_reg .x24 (by decide) (by decide)).trans hx24_) ((hB_reg .x25 (by decide) (by decide)).trans hx25_)
        ((hB_reg .x26 (by decide) (by decide)).trans hx26_) ((hB_reg .x31 (by decide) (by decide)).trans hx31_)
        (fun j hj => (o_getByte_of_getMem_eq sB s454 _ (hB_mem _)).trans (hpre_ j hj))
        (fun i hi => (o_getByte_of_getMem_eq sB s454 _ (hB_mem _)).trans (h5_ i hi))
        (fun s hs => (read_digest_congr sB s454 _ (by unfold OPEN_SCRATCH_CAP; omega) (fun _ _ => hB_mem _)).trans (hcap_ s hs)))
        le_rfl ?_
      intro e ⟨h1, h2, h3, h4, h5⟩
      simp only [instructionCycles, Execution.charge, Nat.zero_add]
      exact ⟨h1, h2, by omega, h4, h5⟩
    by_cases hbz : bits = 0
    · subst hbz
      have hEq_pc : sEq.pc = BitVec.ofNat 64 (0x1000 + 4 * 454) := by
        have hx11' : sBr.getReg .x11 = BitVec.ofNat 64 0 := (getReg_execInstrBr_of_ne state _ .x11 (by decide)).trans hx11
        simp only [sEq, execInstrBr, hx11', getReg_x0, hBr_pc]
        have heq0 : (BitVec.ofNat 64 0 == 0#64) = true := by decide
        simp only [heq0, ↓reduceIte, setPC_pc]
        rw [show signExtend13 0x0010#13 = BitVec.ofNat 64 16 by decide, o_ofNat_add]
      refine openReachLe_mono (b1 := 1 + (1 + (2 + (13 * (vals.length - stop) + 12 + (199 * capSibs.length + 5))))) ?_ (by omega) (fun e hp => hp)
      apply openReachLe_single (.BGEU .x20 .x21 0x0034#13) (by decide) od5_437_bgeu (by simp) state hpc rfl
      apply openReachLe_single (.BEQ .x11 .x0 0x0010#13) (by decide) od5_450_beq (by simp) sBr hBr_pc rfl
      have hp5 : pack5Loop ((vals.take stop).drop pos) buf 0 = [] := by rw [hdrop]; simp [pack5Loop]
      refine openReachLe_mono (hgoB sEq preBytes hEq_pc
        ((getReg_execInstrBr_of_ne sBr _ .x12 (by decide)).trans ((getReg_execInstrBr_of_ne state _ .x12 (by decide)).trans hx12)) ((getReg_execInstrBr_of_ne sBr _ .x20 (by decide)).trans ((getReg_execInstrBr_of_ne state _ .x20 (by decide)).trans hx20))
        ((getReg_execInstrBr_of_ne sBr _ .x24 (by decide)).trans ((getReg_execInstrBr_of_ne state _ .x24 (by decide)).trans hx24)) ((getReg_execInstrBr_of_ne sBr _ .x25 (by decide)).trans ((getReg_execInstrBr_of_ne state _ .x25 (by decide)).trans hx25))
        ((getReg_execInstrBr_of_ne sBr _ .x26 (by decide)).trans ((getReg_execInstrBr_of_ne state _ .x26 (by decide)).trans hx26)) ((getReg_execInstrBr_of_ne sBr _ .x31 (by decide)).trans ((getReg_execInstrBr_of_ne state _ .x31 (by decide)).trans hx31))
        (by rw [hp5, List.length_nil, Nat.add_zero] at hbd; exact hbd)
        (fun j hj => (o_getByte_of_getMem_eq sEq state _ (hEq_mem _)).trans (hpre j hj))
        (fun i hi => (o_getByte_of_getMem_eq sEq state _ (hEq_mem _)).trans (h5bit i hi))
        (fun s hs => (read_digest_congr sEq state _ (by unfold OPEN_SCRATCH_CAP; omega) (fun _ _ => hEq_mem _)).trans (hcap s hs)))
        le_rfl ?_
      intro e ⟨h1, h2, h3, h4, h5⟩
      simp only [hp5, List.length_nil, Nat.add_zero, List.append_nil, instructionCycles, Execution.charge, Nat.zero_add]
      exact ⟨h1, h2, by omega, h4, h5⟩
    · have hEq_pc : sEq.pc = BitVec.ofNat 64 (0x1000 + 4 * 451) := by
        have hx11' : sBr.getReg .x11 = BitVec.ofNat 64 bits := (getReg_execInstrBr_of_ne state _ .x11 (by decide)).trans hx11
        have hne0 : (BitVec.ofNat 64 bits == 0#64) = false := by
          simp only [beq_eq_false_iff_ne]
          exact o_bv64_ne (by omega) (by decide) hbz
        simp only [sEq, execInstrBr, hx11', getReg_x0, hBr_pc, hne0, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
      let sFl := openPhase5aFlushBlock.foldl execInstrBr sEq
      have hEq_x10 : sEq.getReg .x10 = BitVec.ofNat 64 buf :=
        (getReg_execInstrBr_of_ne sBr _ .x10 (by decide)).trans ((getReg_execInstrBr_of_ne state _ .x10 (by decide)).trans hx10)
      have hEq_x25 : sEq.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length) :=
        (getReg_execInstrBr_of_ne sBr _ .x25 (by decide)).trans ((getReg_execInstrBr_of_ne state _ .x25 (by decide)).trans hx25)
      have hhp5 : pack5Loop ((vals.take stop).drop pos) buf bits = [BitVec.ofNat 8 buf] := by rw [hdrop]; simp [pack5Loop, hbz]
      rw [hhp5, List.length_singleton] at hbd
      have hFl_val : ∀ (i : Nat) (hi : i < openPhase5aFlushBlock.length),
          memoryArgumentsValid ((openPhase5aFlushBlock.take i).foldl execInstrBr sEq) openPhase5aFlushBlock[i] = true := by
        intro i hi
        simp only [openPhase5aFlushBlock, List.length_cons, List.length_nil] at hi
        interval_cases i
        · rfl
        · simp only [openPhase5aFlushBlock, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
            List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
            MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hEq_x25, o_se12_0, o_bv64_add_zero]
          exact o_accessValid_1 _ (by unfold OPEN_PROOF_BASE; omega)
        · rfl
      have hFl_pc : sFl.pc = BitVec.ofNat 64 (0x1000 + 4 * 454) := by
        rw [pc_foldl_linear openPhase5aFlushBlock sEq (by decide), hEq_pc, ← BitVec.ofNat_add]; rfl
      have hFl_reg : ∀ r, r ∉ [.x6, .x25] → sFl.getReg r = state.getReg r := fun r hr =>
        (foldl_execInstrBr_getReg_preserved openPhase5aFlushBlock sEq r
          (reg_not_in_block openPhase5aFlushBlock [.x6, .x25] (by decide) r hr)).trans
          ((getReg_execInstrBr_of_ne sBr _ r (by simp [instrDestReg])).trans (getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])))
      have hFl_x25 : sFl.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + (preBytes ++ [BitVec.ofNat 8 buf]).length) := by
        simp only [sFl, openPhase5aFlushBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hEq_x25, o_se12_1, o_ofNat_add, List.length_append, List.length_singleton]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hFl_mem : ∀ a, sFl.getMem a = (state.setByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length)) (BitVec.ofNat 8 buf)).getMem a := by
        intro a
        have htrunc : (BitVec.ofNat 64 buf &&& BitVec.ofNat 64 255).truncate 8 = BitVec.ofNat 8 buf := by
          change (BitVec.ofNat 64 buf &&& BitVec.ofNat 64 (2 ^ 8 - 1)).truncate 8 = _
          rw [o_ofNat_and_pow2 buf 8 (by decide), o_truncate8_ofNat]
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
        simp only [sFl, openPhase5aFlushBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hEq_x10, hEq_x25, o_se12_0, o_se12_ff, o_bv64_add_zero, htrunc]
        exact o_setByte_getMem_congr (fun x => by simp only [setPC_getMem, setReg_getMem, hEq_mem]) _ _ a
      refine openReachLe_mono (b1 := 1 + (1 + (openPhase5aFlushBlock.length + (2 + (13 * (vals.length - stop) + 12 + (199 * capSibs.length + 5)))))) ?_
        (by change 1 + (1 + (3 + (2 + _))) ≤ _; omega) (fun e hp => hp)
      apply openReachLe_single (.BGEU .x20 .x21 0x0034#13) (by decide) od5_437_bgeu (by simp) state hpc rfl
      apply openReachLe_single (.BEQ .x11 .x0 0x0010#13) (by decide) od5_450_beq (by simp) sBr hBr_pc rfl
      apply openReachLe_linear openPhase5aFlushBlock ob5_flush (by decide) (by decide) sEq hEq_pc hFl_val
      refine openReachLe_mono (hgoB sFl (preBytes ++ [BitVec.ofNat 8 buf]) hFl_pc
        ((hFl_reg .x12 (by decide)).trans hx12) ((hFl_reg .x20 (by decide)).trans hx20)
        ((hFl_reg .x24 (by decide)).trans hx24) hFl_x25
        ((hFl_reg .x26 (by decide)).trans hx26) ((hFl_reg .x31 (by decide)).trans hx31)
        (by simp only [List.length_append, List.length_singleton]; exact hbd)
        (fun j hj => by
          rw [o_getByte_of_getMem_eq sFl _ _ (hFl_mem _)]
          simp only [List.length_append, List.length_singleton] at hj
          by_cases hlt : j < preBytes.length
          · rw [List.getElem_append_left hlt, o_setByte_getByte_of_ne _ (OPEN_PROOF_BASE + j) (OPEN_PROOF_BASE + preBytes.length) _
              (by unfold OPEN_PROOF_BASE; omega) (by unfold OPEN_PROOF_BASE; omega) (by omega)]
            exact hpre j hlt
          · have hjeq : j = preBytes.length := by omega
            subst hjeq
            simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero, o_setByte_getByte_eq])
        (fun i hi => by
          rw [o_getByte_of_getMem_eq sFl _ _ (hFl_mem _),
              o_setByte_getByte_of_ne _ (OPEN_SCRATCH_5BIT + i) (OPEN_PROOF_BASE + preBytes.length) _
                (by unfold OPEN_SCRATCH_5BIT; omega) (by unfold OPEN_PROOF_BASE; omega)
                (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_5BIT; omega)]
          exact h5bit i hi)
        (fun s hs => by
          rw [read_digest_congr sFl state (OPEN_SCRATCH_CAP + 32 * s) (by unfold OPEN_SCRATCH_CAP; omega)
            (fun j hj => (hFl_mem _).trans (o_setByte_getMem_of_region_disj state (OPEN_SCRATCH_CAP + 32 * s + 8 * j)
              (OPEN_PROOF_BASE + preBytes.length) OPEN_PROOF_BASE (OPEN_PROOF_BASE + 48 * LENGTH) _
              (by unfold OPEN_SCRATCH_CAP; omega) (by unfold OPEN_PROOF_BASE; omega)
              (by unfold OPEN_PROOF_BASE; omega) (by omega)
              (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_CAP; omega))))]
          exact hcap s hs)) le_rfl ?_
      intro e ⟨h1, h2, h3, h4, h5⟩
      have hcy : blockCycles openPhase5aFlushBlock = 3 := rfl
      have hlen_f : openPhase5aFlushBlock.length = 3 := rfl
      simp only [List.length_append, List.length_singleton] at h4
      simp only [hcy, hlen_f, instructionCycles, Execution.charge, Nat.zero_add]
      refine ⟨h1, h2, by rw [hhp5, List.length_singleton]; omega, ?_, ?_⟩
      · rw [hhp5, List.length_singleton]; exact h4
      · simpa only [hhp5] using h5
  | succ rem' ih =>
    intro pos buf bits preBytes state hsum hbits hbuf hbd hpc hx10 hx11 hx12 hx20 hx21 hx24 hx25 hx26 hx31 hpre h5bit hcap
    have hpos_lt : pos < vals.length := by omega
    have hdrop : (vals.take stop).drop pos = vals[pos] :: (vals.take stop).drop (pos + 1) := by
      have hl : pos < (vals.take stop).length := by rw [List.length_take]; omega
      rw [List.drop_eq_getElem_cons hl, List.getElem_take]
    have hv_lt : vals[pos] < 256 := hvals vals[pos] (List.getElem_mem hpos_lt)
    let buf' := buf ||| (vals[pos] <<< bits)
    let bits' := bits + 5
    have hsh_lt : vals[pos] <<< bits < 2 ^ 16 := by
      rw [Nat.shiftLeft_eq]
      have hp : 2 ^ bits ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
      have := Nat.mul_le_mul (show vals[pos] ≤ 255 by omega) hp
      omega
    have hbuf'_lt : buf' < 2 ^ 16 := Nat.or_lt_two_pow hbuf hsh_lt
    let sBr := execInstrBr state (.BGEU .x20 .x21 0x0034#13)
    let sLd := openPhase5aLoadBlock.foldl execInstrBr sBr
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 438) := by
      have hult : BitVec.ult (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + pos)) (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + stop)) = true :=
        o_ult_of_lt (by unfold OPEN_SCRATCH_5BIT; omega) (by unfold OPEN_SCRATCH_5BIT; omega) (by omega)
      simp only [sBr, execInstrBr, hx20, hx21, hpc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    have hLd_val : ∀ (i : Nat) (hi : i < openPhase5aLoadBlock.length),
        memoryArgumentsValid ((openPhase5aLoadBlock.take i).foldl execInstrBr sBr) openPhase5aLoadBlock[i] = true := by
      intro i hi
      simp only [openPhase5aLoadBlock, List.length_cons, List.length_nil] at hi
      interval_cases i
      · have hx20_br : sBr.getReg .x20 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + pos) :=
          (getReg_execInstrBr_of_ne state (.BGEU .x20 .x21 0x0034#13) .x20 (by decide)).trans hx20
        simp only [List.take_zero, List.foldl_nil, openPhase5aLoadBlock, List.getElem_cons_zero,
          memoryArgumentsValid, memAccess, hx20_br, o_se12_0, o_bv64_add_zero]
        exact o_accessValid_1 _ (by unfold OPEN_SCRATCH_5BIT; omega)
      · rfl
      · rfl
      · rfl
    have hLd_pc : sLd.pc = BitVec.ofNat 64 (0x1000 + 4 * 442) := by
      rw [pc_foldl_linear openPhase5aLoadBlock sBr (by decide), hBr_pc, ← BitVec.ofNat_add]; rfl
    have hLd_mem : ∀ a, sLd.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] openPhase5aLoadBlock sBr a (by decide) (by simp)).trans (hBr_mem a)
    have hLd_reg : ∀ r, r ∉ [.x6, .x10, .x11] → sLd.getReg r = state.getReg r := fun r hr =>
      (foldl_execInstrBr_getReg_preserved openPhase5aLoadBlock sBr r
        (reg_not_in_block openPhase5aLoadBlock [.x6, .x10, .x11] (by decide) r hr)).trans
        (getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg]))
    have hLd_x10 : sLd.getReg .x10 = BitVec.ofNat 64 buf' := by
      have hx10' : sBr.getReg .x10 = BitVec.ofNat 64 buf := (getReg_execInstrBr_of_ne state _ .x10 (by decide)).trans hx10
      have hx11' : sBr.getReg .x11 = BitVec.ofNat 64 bits := (getReg_execInstrBr_of_ne state _ .x11 (by decide)).trans hx11
      have hx20' : sBr.getReg .x20 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + pos) := (getReg_execInstrBr_of_ne state _ .x20 (by decide)).trans hx20
      have hgb : sBr.getByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + pos)) = BitVec.ofNat 8 vals[pos] :=
        (o_getByte_of_getMem_eq sBr state _ (hBr_mem _)).trans (h5bit pos hpos_lt)
      simp only [sLd, openPhase5aLoadBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx10', hx11', hx20', o_se12_0, o_bv64_add_zero, hgb, o_zeroExtend64_ofNat]
      have hb_nat : (BitVec.ofNat 8 vals[pos]).toNat = vals[pos] := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv_lt]
      have hbits_nat : (BitVec.ofNat 64 bits).toNat % 64 = bits := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bits < 2 ^ 64), Nat.mod_eq_of_lt (by omega : bits < 64)]
      rw [hb_nat, hbits_nat, o_ofNat_shl, ← Nat.shiftLeft_eq, o_ofNat_or buf (vals[pos] <<< bits) (by omega) (by omega)]
    have hLd_x11 : sLd.getReg .x11 = BitVec.ofNat 64 bits' := by
      have hx11' : sBr.getReg .x11 = BitVec.ofNat 64 bits := (getReg_execInstrBr_of_ne state _ .x11 (by decide)).trans hx11
      simp only [sLd, openPhase5aLoadBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx11', o_se12_5, o_ofNat_add, bits']
    have hLd_x12 : sLd.getReg .x12 = 8#64 := (hLd_reg .x12 (by decide)).trans hx12
    let sB2 := execInstrBr sLd (.BLTU .x11 .x12 0x0018#13)
    by_cases hge : bits' ≥ 8
    · have hB2_pc : sB2.pc = BitVec.ofNat 64 (0x1000 + 4 * 443) := by
        have hult : BitVec.ult (BitVec.ofNat 64 bits') 8#64 = false := o_ult_of_ge (by omega) (by decide) hge
        simp only [sB2, execInstrBr, hLd_x11, hLd_x12, hLd_pc, hult, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
      have hp5_step : pack5Loop ((vals.take stop).drop pos) buf bits =
          BitVec.ofNat 8 buf' :: pack5Loop ((vals.take stop).drop (pos + 1)) (buf' >>> 8) (bits' - 8) := by
        rw [hdrop]; dsimp only [pack5Loop, buf', bits']
        split_ifs
        · rfl
        · omega
      let sEm := openPhase5aEmitBlock.foldl execInstrBr sB2
      let sInc := execInstrBr sEm (.ADDI .x20 .x20 1#12)
      let sJ := execInstrBr sInc (.JAL .x0 0x1fffd0#21)
      have hB2_x10 : sB2.getReg .x10 = BitVec.ofNat 64 buf' := (getReg_execInstrBr_of_ne sLd _ .x10 (by decide)).trans hLd_x10
      have hB2_x11 : sB2.getReg .x11 = BitVec.ofNat 64 bits' := (getReg_execInstrBr_of_ne sLd _ .x11 (by decide)).trans hLd_x11
      have hB2_x25 : sB2.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length) :=
        (getReg_execInstrBr_of_ne sLd _ .x25 (by decide)).trans ((hLd_reg .x25 (by decide)).trans hx25)
      have hB2_mem : ∀ a, sB2.getMem a = state.getMem a := fun a =>
        (getMem_execInstrBr_of_no_write sLd _ a rfl).trans (hLd_mem a)
      have hEm_val : ∀ (i : Nat) (hi : i < openPhase5aEmitBlock.length),
          memoryArgumentsValid ((openPhase5aEmitBlock.take i).foldl execInstrBr sB2) openPhase5aEmitBlock[i] = true := by
        intro i hi
        simp only [openPhase5aEmitBlock, List.length_cons, List.length_nil] at hi
        interval_cases i
        · rfl
        · simp only [openPhase5aEmitBlock, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
            List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
            MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hB2_x25, o_se12_0, o_bv64_add_zero]
          exact o_accessValid_1 _ (by rw [hp5_step, List.length_cons] at hbd; unfold OPEN_PROOF_BASE; omega)
        · rfl
        · rfl
        · rfl
      have hEm_pc : sEm.pc = BitVec.ofNat 64 (0x1000 + 4 * 448) := by
        rw [pc_foldl_linear openPhase5aEmitBlock sB2 (by decide), hB2_pc, ← BitVec.ofNat_add]; rfl
      have hInc_pc : sInc.pc = BitVec.ofNat 64 (0x1000 + 4 * 449) := by
        simp only [sInc, execInstrBr, setPC_pc, hEm_pc, pc_add_4]
      have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 437) := by
        simp only [sJ, execInstrBr, setPC_pc, hInc_pc]
        rw [show signExtend21 0x1fffd0#21 = BitVec.ofNat 64 (2 ^ 64 - 48) by decide, o_ofNat_add]
        apply BitVec.eq_of_toNat_eq; decide
      have hEm_reg : ∀ r, r ∉ [.x6, .x10, .x11, .x25] → sEm.getReg r = state.getReg r := fun r hr =>
        (foldl_execInstrBr_getReg_preserved openPhase5aEmitBlock sB2 r
          (reg_not_in_block openPhase5aEmitBlock [.x6, .x10, .x11, .x25] (by decide) r hr)).trans
          ((getReg_execInstrBr_of_ne sLd _ r (by simp [instrDestReg])).trans
            (hLd_reg r (fun hm => hr (o_mem_subset _ _ (by decide) hm))))
      have hEm_mem : ∀ a, sEm.getMem a = (state.setByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length)) (BitVec.ofNat 8 buf')).getMem a := by
        intro a
        have htrunc : (BitVec.ofNat 64 buf' &&& BitVec.ofNat 64 255).truncate 8 = BitVec.ofNat 8 buf' := by
          change (BitVec.ofNat 64 buf' &&& BitVec.ofNat 64 (2 ^ 8 - 1)).truncate 8 = _
          rw [o_ofNat_and_pow2 buf' 8 (by decide), o_truncate8_ofNat]
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
        simp only [sEm, openPhase5aEmitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hB2_x10, hB2_x25, o_se12_0, o_se12_ff, o_bv64_add_zero, htrunc]
        exact o_setByte_getMem_congr (fun x => by simp only [setPC_getMem, setReg_getMem, hB2_mem]) _ _ a
      have hJ_mem : ∀ a, sJ.getMem a = (state.setByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length)) (BitVec.ofNat 8 buf')).getMem a := fun a =>
        (getMem_execInstrBr_of_no_write sInc _ a rfl).trans ((getMem_execInstrBr_of_no_write sEm _ a rfl).trans (hEm_mem a))
      have hEm_x10 : sEm.getReg .x10 = BitVec.ofNat 64 (buf' >>> 8) := by
        simp only [sEm, openPhase5aEmitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hB2_x10, o_sh8, o_ofNat_shr _ 8 (by omega : buf' < 2 ^ 64), Nat.shiftRight_eq_div_pow]
      have hEm_x11 : sEm.getReg .x11 = BitVec.ofNat 64 (bits' - 8) := by
        simp only [sEm, openPhase5aEmitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hB2_x11, o_se12_m8, o_ofNat_add]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]
        rw [show bits' + (2 ^ 64 - 8) = (bits' - 8) + 2 ^ 64 by omega, Nat.add_mod_right]
      have hEm_x25 : sEm.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + (preBytes ++ [BitVec.ofNat 8 buf']).length) := by
        simp only [sEm, openPhase5aEmitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hB2_x25, o_se12_1, o_ofNat_add, List.length_append, List.length_singleton]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hJ_x20 : sJ.getReg .x20 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + (pos + 1)) := by
        rw [getReg_execInstrBr_of_ne sInc _ .x20 (by decide)]
        simp only [sInc, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hEm_reg .x20 (by decide), hx20, o_se12_1, o_ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      rw [show 13 * (rem' + 1) + 7 + (13 * (vals.length - stop) + 12 + (199 * capSibs.length + 5)) =
        1 + (openPhase5aLoadBlock.length + (1 + (openPhase5aEmitBlock.length + (1 + (1 + (13 * rem' + 7 + (13 * (vals.length - stop) + 12 + (199 * capSibs.length + 5)))))))) by
        change 13 * (rem' + 1) + 7 + (13 * (vals.length - stop) + 12 + (199 * capSibs.length + 5)) = 1 + (4 + (1 + (5 + (1 + (1 + (13 * rem' + 7 + (13 * (vals.length - stop) + 12 + (199 * capSibs.length + 5)))))))); omega]
      apply openReachLe_single (.BGEU .x20 .x21 0x0034#13) (by decide) od5_437_bgeu (by simp) state hpc rfl
      apply openReachLe_linear openPhase5aLoadBlock ob5_load (by decide) (by decide) sBr hBr_pc hLd_val
      apply openReachLe_single (.BLTU .x11 .x12 0x0018#13) (by decide) od5_442_bltu (by simp) sLd hLd_pc rfl
      apply openReachLe_linear openPhase5aEmitBlock ob5_emit (by decide) (by decide) sB2 hB2_pc hEm_val
      apply openReachLe_single (.ADDI .x20 .x20 1#12) (by decide) od5_448_inc (by simp) sEm hEm_pc rfl
      apply openReachLe_single (.JAL .x0 0x1fffd0#21) (by decide) od5_449_jal (by simp) sInc hInc_pc rfl
      refine openReachLe_mono (ih (pos + 1) (buf' >>> 8) (bits' - 8) (preBytes ++ [BitVec.ofNat 8 buf']) sJ
        (by omega) (by omega) (by rw [Nat.shiftRight_eq_div_pow]; omega)
        (by rw [hp5_step, List.length_cons] at hbd; simp only [List.length_append, List.length_singleton]; omega)
        hJ_pc
        ((getReg_execInstrBr_of_ne sInc _ .x10 (by decide)).trans ((getReg_execInstrBr_of_ne sEm _ .x10 (by decide)).trans hEm_x10))
        ((getReg_execInstrBr_of_ne sInc _ .x11 (by decide)).trans ((getReg_execInstrBr_of_ne sEm _ .x11 (by decide)).trans hEm_x11))
        ((getReg_execInstrBr_of_ne sInc _ .x12 (by decide)).trans ((getReg_execInstrBr_of_ne sEm _ .x12 (by decide)).trans ((hEm_reg .x12 (by decide)).trans hx12)))
        hJ_x20
        ((getReg_execInstrBr_of_ne sInc _ .x21 (by decide)).trans ((getReg_execInstrBr_of_ne sEm _ .x21 (by decide)).trans ((hEm_reg .x21 (by decide)).trans hx21)))
        ((getReg_execInstrBr_of_ne sInc _ .x24 (by decide)).trans ((getReg_execInstrBr_of_ne sEm _ .x24 (by decide)).trans ((hEm_reg .x24 (by decide)).trans hx24)))
        ((getReg_execInstrBr_of_ne sInc _ .x25 (by decide)).trans ((getReg_execInstrBr_of_ne sEm _ .x25 (by decide)).trans hEm_x25))
        ((getReg_execInstrBr_of_ne sInc _ .x26 (by decide)).trans ((getReg_execInstrBr_of_ne sEm _ .x26 (by decide)).trans ((hEm_reg .x26 (by decide)).trans hx26)))
        ((getReg_execInstrBr_of_ne sInc _ .x31 (by decide)).trans ((getReg_execInstrBr_of_ne sEm _ .x31 (by decide)).trans ((hEm_reg .x31 (by decide)).trans hx31)))
        (fun j hj => by
          rw [o_getByte_of_getMem_eq sJ _ _ (hJ_mem _)]
          simp only [List.length_append, List.length_singleton] at hj
          by_cases hlt : j < preBytes.length
          · rw [List.getElem_append_left hlt, o_setByte_getByte_of_ne _ (OPEN_PROOF_BASE + j) (OPEN_PROOF_BASE + preBytes.length) _
              (by unfold OPEN_PROOF_BASE; omega) (by rw [hp5_step, List.length_cons] at hbd; unfold OPEN_PROOF_BASE; omega) (by omega)]
            exact hpre j hlt
          · have hjeq : j = preBytes.length := by omega
            subst hjeq
            simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero, o_setByte_getByte_eq])
        (fun i hi => by
          rw [o_getByte_of_getMem_eq sJ _ _ (hJ_mem _),
              o_setByte_getByte_of_ne _ (OPEN_SCRATCH_5BIT + i) (OPEN_PROOF_BASE + preBytes.length) _
                (by unfold OPEN_SCRATCH_5BIT; omega) (by rw [hp5_step, List.length_cons] at hbd; unfold OPEN_PROOF_BASE; omega)
                (by rw [hp5_step, List.length_cons] at hbd; unfold OPEN_PROOF_BASE OPEN_SCRATCH_5BIT; omega)]
          exact h5bit i hi)
        (fun s hs => by
          rw [read_digest_congr sJ state (OPEN_SCRATCH_CAP + 32 * s) (by unfold OPEN_SCRATCH_CAP; omega)
            (fun j hj => (hJ_mem _).trans (o_setByte_getMem_of_region_disj state (OPEN_SCRATCH_CAP + 32 * s + 8 * j)
              (OPEN_PROOF_BASE + preBytes.length) OPEN_PROOF_BASE (OPEN_PROOF_BASE + 48 * LENGTH) _
              (by unfold OPEN_SCRATCH_CAP; omega) (by rw [hp5_step, List.length_cons] at hbd; unfold OPEN_PROOF_BASE; omega)
              (by unfold OPEN_PROOF_BASE; omega) (by rw [hp5_step, List.length_cons] at hbd; omega)
              (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_CAP; omega))))]
          exact hcap s hs)) le_rfl ?_
      intro e ⟨h1, h2, h3, h4, h5⟩
      have hcy1 : blockCycles openPhase5aLoadBlock = 4 := rfl
      have hcy2 : blockCycles openPhase5aEmitBlock = 5 := rfl
      have hlen1 : openPhase5aLoadBlock.length = 4 := rfl
      have hlen2 : openPhase5aEmitBlock.length = 5 := rfl
      have hlist : (preBytes ++ [BitVec.ofNat 8 buf']) ++ pack5Loop ((vals.take stop).drop (pos + 1)) (buf' >>> 8) (bits' - 8) =
          preBytes ++ pack5Loop ((vals.take stop).drop pos) buf bits := by
        rw [hp5_step, List.append_assoc, List.singleton_append]
      rw [hlist] at h5
      simp only [List.length_append, List.length_singleton] at h4
      simp only [hcy1, hcy2, hlen1, hlen2, instructionCycles, Execution.charge, Nat.zero_add]
      refine ⟨h1, h2, ?_, ?_, h5⟩
      · rw [hp5_step, List.length_cons]; omega
      · rw [hp5_step, List.length_cons]; omega
    · have hB2_pc : sB2.pc = BitVec.ofNat 64 (0x1000 + 4 * 448) := by
        have hult : BitVec.ult (BitVec.ofNat 64 bits') 8#64 = true := o_ult_of_lt (by omega) (by decide) (by omega)
        simp only [sB2, execInstrBr, hLd_x11, hLd_x12, hLd_pc, hult, ↓reduceIte, setPC_pc]
        rw [show signExtend13 0x0018#13 = BitVec.ofNat 64 24 by decide, o_ofNat_add]
      have hp5_step : pack5Loop ((vals.take stop).drop pos) buf bits = pack5Loop ((vals.take stop).drop (pos + 1)) buf' bits' := by
        rw [hdrop]; dsimp only [pack5Loop, buf', bits']
        split_ifs
        · omega
        · rfl
      let sInc := execInstrBr sB2 (.ADDI .x20 .x20 1#12)
      let sJ := execInstrBr sInc (.JAL .x0 0x1fffd0#21)
      have hInc_pc : sInc.pc = BitVec.ofNat 64 (0x1000 + 4 * 449) := by
        simp only [sInc, execInstrBr, setPC_pc, hB2_pc, pc_add_4]
      have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 437) := by
        simp only [sJ, execInstrBr, setPC_pc, hInc_pc]
        rw [show signExtend21 0x1fffd0#21 = BitVec.ofNat 64 (2 ^ 64 - 48) by decide, o_ofNat_add]
        apply BitVec.eq_of_toNat_eq; decide
      have hJ_mem : ∀ a, sJ.getMem a = state.getMem a := fun a =>
        (getMem_execInstrBr_of_no_write sInc _ a rfl).trans
          ((getMem_execInstrBr_of_no_write sB2 _ a rfl).trans
            ((getMem_execInstrBr_of_no_write sLd _ a rfl).trans (hLd_mem a)))
      have hJ_x20 : sJ.getReg .x20 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + (pos + 1)) := by
        have hB2_x20 : sB2.getReg .x20 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + pos) :=
          (getReg_execInstrBr_of_ne sLd (.BLTU .x11 .x12 0x0018#13) .x20 (by decide)).trans ((hLd_reg .x20 (by decide)).trans hx20)
        rw [getReg_execInstrBr_of_ne sInc _ .x20 (by decide)]
        simp only [sInc, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hB2_x20, o_se12_1, o_ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      refine openReachLe_mono (b1 := 1 + (openPhase5aLoadBlock.length + (1 + (1 + (1 + (13 * rem' + 7 + (13 * (vals.length - stop) + 12 + (199 * capSibs.length + 5))))))))
        ?_ (by change 1 + (4 + (1 + (1 + (1 + _)))) ≤ _; omega) (fun e hp => hp)
      apply openReachLe_single (.BGEU .x20 .x21 0x0034#13) (by decide) od5_437_bgeu (by simp) state hpc rfl
      apply openReachLe_linear openPhase5aLoadBlock ob5_load (by decide) (by decide) sBr hBr_pc hLd_val
      apply openReachLe_single (.BLTU .x11 .x12 0x0018#13) (by decide) od5_442_bltu (by simp) sLd hLd_pc rfl
      apply openReachLe_single (.ADDI .x20 .x20 1#12) (by decide) od5_448_inc (by simp) sB2 hB2_pc rfl
      apply openReachLe_single (.JAL .x0 0x1fffd0#21) (by decide) od5_449_jal (by simp) sInc hInc_pc rfl
      refine openReachLe_mono (ih (pos + 1) buf' bits' preBytes sJ
        (by omega) (by omega) hbuf'_lt (by rw [← hp5_step]; exact hbd) hJ_pc
        ((getReg_execInstrBr_of_ne sInc _ .x10 (by decide)).trans ((getReg_execInstrBr_of_ne sB2 _ .x10 (by decide)).trans ((getReg_execInstrBr_of_ne sLd _ .x10 (by decide)).trans hLd_x10)))
        ((getReg_execInstrBr_of_ne sInc _ .x11 (by decide)).trans ((getReg_execInstrBr_of_ne sB2 _ .x11 (by decide)).trans ((getReg_execInstrBr_of_ne sLd _ .x11 (by decide)).trans hLd_x11)))
        ((getReg_execInstrBr_of_ne sInc _ .x12 (by decide)).trans ((getReg_execInstrBr_of_ne sB2 _ .x12 (by decide)).trans ((getReg_execInstrBr_of_ne sLd _ .x12 (by decide)).trans hLd_x12)))
        hJ_x20
        ((getReg_execInstrBr_of_ne sInc _ .x21 (by decide)).trans ((getReg_execInstrBr_of_ne sB2 _ .x21 (by decide)).trans ((getReg_execInstrBr_of_ne sLd _ .x21 (by decide)).trans ((hLd_reg .x21 (by decide)).trans hx21))))
        ((getReg_execInstrBr_of_ne sInc _ .x24 (by decide)).trans ((getReg_execInstrBr_of_ne sB2 _ .x24 (by decide)).trans ((getReg_execInstrBr_of_ne sLd _ .x24 (by decide)).trans ((hLd_reg .x24 (by decide)).trans hx24))))
        ((getReg_execInstrBr_of_ne sInc _ .x25 (by decide)).trans ((getReg_execInstrBr_of_ne sB2 _ .x25 (by decide)).trans ((getReg_execInstrBr_of_ne sLd _ .x25 (by decide)).trans ((hLd_reg .x25 (by decide)).trans hx25))))
        ((getReg_execInstrBr_of_ne sInc _ .x26 (by decide)).trans ((getReg_execInstrBr_of_ne sB2 _ .x26 (by decide)).trans ((getReg_execInstrBr_of_ne sLd _ .x26 (by decide)).trans ((hLd_reg .x26 (by decide)).trans hx26))))
        ((getReg_execInstrBr_of_ne sInc _ .x31 (by decide)).trans ((getReg_execInstrBr_of_ne sB2 _ .x31 (by decide)).trans ((getReg_execInstrBr_of_ne sLd _ .x31 (by decide)).trans ((hLd_reg .x31 (by decide)).trans hx31))))
        (fun j hj => (o_getByte_of_getMem_eq sJ state _ (hJ_mem _)).trans (hpre j hj))
        (fun i hi => (o_getByte_of_getMem_eq sJ state _ (hJ_mem _)).trans (h5bit i hi))
        (fun s hs => (read_digest_congr sJ state _ (by unfold OPEN_SCRATCH_CAP; omega) (fun _ _ => hJ_mem _)).trans (hcap s hs)))
        le_rfl ?_
      intro e ⟨h1, h2, h3, h4, h5⟩
      have hcy1 : blockCycles openPhase5aLoadBlock = 4 := rfl
      rw [← hp5_step] at h3 h4 h5
      simp only [hcy1, instructionCycles, Execution.charge, Nat.zero_add]
      exact ⟨h1, h2, by omega, h4, h5⟩


end CommitGolfCandidate
