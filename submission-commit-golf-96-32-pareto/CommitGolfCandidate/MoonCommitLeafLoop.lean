import CommitGolfCandidate.MoonCommitLeaf

/-! Exact RV64IM execution proof for Phase 1 of the unrolled commit image:
word 26 jumps to an appended loop (words `1523..23065`): a 4-word preamble, then per pass 16
segments of 64 leaf lanes (21 words each) plus two pointer bumps, then `BEQ x10, x19, +8;
JAL 1527; JAL 701`. Exact `352,878,597` steps, `822,640,645` cycles, `67,108,864` calls. -/
namespace CommitGolfCandidate
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec

private theorem pc_idx_congr {a b : Nat} (h : a = b) :
    BitVec.ofNat 64 (0x1000 + 4 * a) = BitVec.ofNat 64 (0x1000 + 4 * b) := by rw [h]

private theorem bv_congr {a b : Nat} (h : a = b) : BitVec.ofNat 64 a = BitVec.ofNat 64 b := by rw [h]

private theorem jal_pc (s : MachineState) (off : BitVec 21) :
    (execInstrBr s (.JAL .x0 off)).pc = s.pc + signExtend21 off := rfl

private theorem jal_getReg (s : MachineState) (off : BitVec 21) (r : Reg) :
    (execInstrBr s (.JAL .x0 off)).getReg r = s.getReg r := by
  simp only [execInstrBr, MachineState.getReg_setPC, getReg_setReg_x0]

private theorem jal_mem (s : MachineState) (off : BitVec 21) :
    (execInstrBr s (.JAL .x0 off)).mem = s.mem := by
  simp only [execInstrBr, c_mem_setPC, c_mem_setReg]

private theorem beq_pc_taken (s : MachineState) (r1 r2 : Reg) (off : BitVec 13)
    (h : s.getReg r1 = s.getReg r2) :
    (execInstrBr s (.BEQ r1 r2 off)).pc = s.pc + signExtend13 off := by
  simp only [execInstrBr, h, beq_self_eq_true, ite_true, pc_setPC]

private theorem beq_pc_not (s : MachineState) (r1 r2 : Reg) (off : BitVec 13)
    (h : s.getReg r1 ≠ s.getReg r2) :
    (execInstrBr s (.BEQ r1 r2 off)).pc = s.pc + 4 := by
  have hb : (s.getReg r1 == s.getReg r2) = false := by simp only [beq_eq_false_iff_ne]; exact h
  simp only [execInstrBr, hb, Bool.false_eq_true, ite_false, pc_setPC]

/-! ### 3. One 64-Leaf Segment (`1346` steps, `3138` cycles, `256` calls)

Segment `seg < 16` of a pass starts at word `1527 + 1346 * seg`; it runs 64 lanes and then
`ADD x23, x23, x29; ADDI x18, x18, 1024` with `x29 = 3072`. -/

private theorem bv64_add_ofNat (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := (BitVec.ofNat_add a b).symm

private theorem commit_leaf_segment (h768 : COMPRESSION_INPUT_LENGTH = 768)
    (oracle : Oracle) (msg : Message) (rawSalts : Index → BitVec 128)
    (seg c : Nat) (hseg : seg < 16) (hc : c < 262144) (sc : MachineState)
    (hpc : sc.pc = BitVec.ofNat 64 (0x1000 + 4 * (1527 + 1346 * seg)))
    (hx5 : sc.getReg .x5 = 0#64) (hx11 : sc.getReg .x11 = 96#64) (hx13 : sc.getReg .x13 = 0#64)
    (hx10 : sc.getReg .x10 = BitVec.ofNat 64 (C_MSG + 256 * (64 * c) - 96))
    (hx18 : sc.getReg .x18 = BitVec.ofNat 64 (C_SALTS + 1024 * c + 512))
    (hx23 : sc.getReg .x23 = BitVec.ofNat 64 (C_TD + 3072 * c + 1536))
    (hx29 : sc.getReg .x29 = BitVec.ofNat 64 3072)
    (hx27 : sc.getReg .x27 = mask238Word) (hx28 : sc.getReg .x28 = maskSalt121Word)
    (hmsg : ∀ k (hk : k < 64), ∀ j < 256,
      sc.getByte (BitVec.ofNat 64 (C_MSG + 256 * (64 * c + k) + j)) =
        (msg ⟨64 * c + k, by unfold LENGTH LOG_LENGTH; omega⟩).extractLsb' (8 * j) 8)
    (hsalt : ∀ k (hk : k < 64),
      readBuffer sc (C_SALTS + 16 * (64 * c + k)) 16 =
        rawSalts ⟨64 * c + k, by unfold LENGTH LOG_LENGTH; omega⟩) :
    let c96 : Comp96 := fun x => oracle.compression (x.cast h768.symm)
    let salts : Index → Salt121 := fun i => (rawSalts i).extractLsb' 0 121
    ∃ s',
      DetRun oracle (submission.image .commit) sc 1346 s' 3138 256 ∧
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (1527 + 1346 * (seg + 1))) ∧
      (∀ r : Reg, r ≠ .x6 → r ≠ .x10 → r ≠ .x12 → r ≠ .x18 → r ≠ .x23 → s'.getReg r = sc.getReg r) ∧
      s'.getReg .x10 = BitVec.ofNat 64 (C_MSG + 256 * (64 * (c + 1)) - 96) ∧
      s'.getReg .x18 = BitVec.ofNat 64 (C_SALTS + 1024 * (c + 1) + 512) ∧
      s'.getReg .x23 = BitVec.ofNat 64 (C_TD + 3072 * (c + 1) + 1536) ∧
      (∀ k < 64, readBuffer s' (C_TD + gapOffset (64 * c + k)) 32 = nodeVal c96 msg salts 0 (64 * c + k)) ∧
      (∀ q : Nat, q < 2 ^ 64 →
        (q < C_MSG + 256 * (64 * c) - 24 ∨ C_MSG + 256 * (64 * (c + 1)) ≤ q) →
        (∀ k < 64, q < C_TD + gapOffset (64 * c + k) ∨ C_TD + gapOffset (64 * c + k) + 32 ≤ q) →
        s'.getByte (BitVec.ofNat 64 q) = sc.getByte (BitVec.ofNat 64 q)) := by
  let c96 : Comp96 := fun x => oracle.compression (x.cast h768.symm)
  let salts : Index → Salt121 := fun i => (rawSalts i).extractLsb' 0 121
  have hC_MSG : C_MSG = 4096 := rfl
  have hC_TD : C_TD = 4294971424 := rfl
  have hC_SALTS : C_SALTS = 5905584096 := rfl
  have hind : ∀ m ≤ 64,
      ∃ sm,
        DetRun oracle (submission.image .commit) sc (21 * m) sm (49 * m) (4 * m) ∧
        sm.pc = BitVec.ofNat 64 (0x1000 + 4 * (1527 + 1346 * seg + 21 * m)) ∧
        (∀ r : Reg, r ≠ .x6 → r ≠ .x10 → r ≠ .x12 → sm.getReg r = sc.getReg r) ∧
        sm.getReg .x10 = BitVec.ofNat 64 (C_MSG + 256 * (64 * c + m) - 96) ∧
        (∀ k < m, readBuffer sm (C_TD + gapOffset (64 * c + k)) 32 = nodeVal c96 msg salts 0 (64 * c + k)) ∧
        (∀ q : Nat, q < 2 ^ 64 →
          (q < C_MSG + 256 * (64 * c) - 24 ∨ C_MSG + 256 * (64 * c + m) ≤ q) →
          (∀ k < m, q < C_TD + gapOffset (64 * c + k) ∨ C_TD + gapOffset (64 * c + k) + 32 ≤ q) →
          sm.getByte (BitVec.ofNat 64 q) = sc.getByte (BitVec.ofNat 64 q)) := by
    intro m hm; induction m with
    | zero =>
      exact ⟨sc, DetRun.refl _ _ _, by simpa using hpc, fun _ _ _ _ => rfl, by simpa using hx10,
        fun _ hk => (Nat.not_lt_zero _ hk).elim, fun _ _ _ _ => rfl⟩
    | succ m ih =>
      obtain ⟨sm, hrunm, hpcm, hregm, hx10m, hnodem, hpresm⟩ := ih (by omega)
      have hmsg_m : ∀ j < 256, sm.getByte (BitVec.ofNat 64 (C_MSG + 256 * (64 * c + m) + j)) =
          (msg ⟨64 * c + m, by unfold LENGTH LOG_LENGTH; omega⟩).extractLsb' (8 * j) 8 := by
        intro j hj
        have h1 : sm.getByte (BitVec.ofNat 64 (C_MSG + 256 * (64 * c + m) + j)) =
            sc.getByte (BitVec.ofNat 64 (C_MSG + 256 * (64 * c + m) + j)) :=
          hpresm _ (by omega) (Or.inr (by omega)) (fun k hk => Or.inl (by omega))
        exact h1.trans (hmsg m (by omega) j hj)
      have hsalt_m : readBuffer sm (C_SALTS + 16 * (64 * c + m)) 16 =
          rawSalts ⟨64 * c + m, by unfold LENGTH LOG_LENGTH; omega⟩ := by
        have h1 : readBuffer sm (C_SALTS + 16 * (64 * c + m)) 16 =
            readBuffer sc (C_SALTS + 16 * (64 * c + m)) 16 := by
          apply readBuffer_congr; intro j hj
          have hgo : ∀ k < m, C_TD + gapOffset (64 * c + k) + 32 ≤ C_SALTS := fun k hk => by
            have hlb := levelBase_bound 0 (by omega)
            have hgb := gapOffset_lt_levelBytes 0 (64 * c + k) (by omega) (by rw [levelSize_0]; omega)
            have htb := treeBytes_eq; have hlb0 : levelBase 0 = 0 := rfl; omega
          exact hpresm _ (by omega) (Or.inr (by omega)) (fun k hk => Or.inr (by have := hgo k hk; omega))
        exact h1.trans (hsalt m (by omega))
      obtain ⟨sm', hstep, hpc', hreg', hx10', hnode', hpres'⟩ :=
        commit_leaf_step h768 oracle msg rawSalts (1527 + 1346 * seg) c m hc (by omega) sm
          (fun j hj st hst => commit_fetch_leaf st seg m j hseg (by omega) hj hst) (by omega) hpcm
          ((hregm .x5 (by decide) (by decide) (by decide)).trans hx5)
          ((hregm .x11 (by decide) (by decide) (by decide)).trans hx11)
          ((hregm .x13 (by decide) (by decide) (by decide)).trans hx13)
          hx10m
          ((hregm .x18 (by decide) (by decide) (by decide)).trans hx18)
          ((hregm .x23 (by decide) (by decide) (by decide)).trans hx23)
          ((hregm .x27 (by decide) (by decide) (by decide)).trans hx27)
          ((hregm .x28 (by decide) (by decide) (by decide)).trans hx28)
          hmsg_m hsalt_m
      refine ⟨sm', by simpa [Nat.mul_succ, Nat.add_assoc] using hrunm.trans hstep, hpc',
        fun r h6 h10 h12 => (hreg' r h6 h10 h12).trans (hregm r h6 h10 h12),
        by simpa only [show 64 * c + m + 1 = 64 * c + (m + 1) by omega] using hx10', ?_, ?_⟩
      · intro k hk
        by_cases hkm : k = m
        · subst hkm; exact hnode'
        · have hdisj : gapOffset (64 * c + k) + 32 ≤ gapOffset (64 * c + m) := by
            unfold gapOffset; omega
          have hgo_k : gapOffset (64 * c + k) < 1610612672 := by unfold gapOffset; omega
          have h1 : readBuffer sm' (C_TD + gapOffset (64 * c + k)) 32 =
              readBuffer sm (C_TD + gapOffset (64 * c + k)) 32 := by
            apply readBuffer_congr; intro j hj
            exact hpres' _ (by omega) (Or.inr (by omega)) (Or.inl (by omega))
          exact h1.trans (hnodem k (by omega))
      · intro q hq houtM houtH
        have h1 : sm'.getByte (BitVec.ofNat 64 q) = sm.getByte (BitVec.ofNat 64 q) :=
          hpres' q hq (by omega) (houtH m (by omega))
        have h2 : sm.getByte (BitVec.ofNat 64 q) = sc.getByte (BitVec.ofNat 64 q) :=
          hpresm q hq (by omega) (fun k hk => houtH k (by omega))
        exact h1.trans h2
  obtain ⟨s64, hrun64, hpc64, hreg64, hx10_64, hnode64, hpres64⟩ := hind 64 (le_refl _)
  have hpc64' : s64.pc = BitVec.ofNat 64 (0x1000 + 4 * (1527 + 1346 * seg + 1344)) :=
    hpc64.trans (pc_idx_congr (by omega))
  -- Latch: `ADD x23, x23, x29; ADDI x18, x18, 1024`
  let sA := execInstrBr s64 (.ADD .x23 .x23 .x29)
  let sB := execInstrBr sA (.ADDI .x18 .x18 (1024#12))
  have hsA_pc : sA.pc = BitVec.ofNat 64 (0x1000 + 4 * (1527 + 1346 * seg + 1345)) := pc_step_idx s64 _ hpc64'
  have hsB_pc : sB.pc = BitVec.ofNat 64 (0x1000 + 4 * (1527 + 1346 * (seg + 1))) :=
    (pc_step_idx sA _ hsA_pc).trans (pc_idx_congr (by omega))
  have hrA : DetRun oracle (submission.image .commit) s64 1 sA 1 0 :=
    DetRun.step1 (commit_fetch_bump23 s64 seg hseg hpc64') rfl
  have hrB : DetRun oracle (submission.image .commit) sA 1 sB 1 0 :=
    DetRun.step1 (commit_fetch_bump18 sA seg hseg hsA_pc) rfl
  have hmB : sB.mem = s64.mem := (mem_exec_ADDI sA _ _ _).trans (mem_exec_ADD s64 _ _ _)
  have hregB : ∀ r : Reg, r ≠ .x18 → r ≠ .x23 → sB.getReg r = s64.getReg r := fun r h18 h23 => by
    simp only [sB, sA, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_ne' .x18 r (Ne.symm h18), getReg_setReg_ne' .x23 r (Ne.symm h23)]
  refine ⟨sB, by simpa using (hrun64.trans hrA).trans hrB, hsB_pc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r h6 h10 h12 h18 h23
    exact (hregB r h18 h23).trans (hreg64 r h6 h10 h12)
  · rw [hregB .x10 (by decide) (by decide), hx10_64]
    exact bv_congr (by omega)
  · simp only [sB, sA, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq (by decide : Reg.x18 ≠ .x0),
      getReg_setReg_ne' .x23 .x18 (by decide),
      hreg64 .x18 (by decide) (by decide) (by decide), hx18,
      add_signExtend12_ofNat_small _ 1024 (by omega)]
    exact bv_congr (by omega)
  · simp only [sB, sA, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_ne' .x18 .x23 (by decide),
      MachineState.getReg_setReg_eq (by decide : Reg.x23 ≠ .x0),
      hreg64 .x23 (by decide) (by decide) (by decide), hx23,
      hreg64 .x29 (by decide) (by decide) (by decide), hx29, bv64_add_ofNat]
    exact bv_congr (by omega)
  · intro k hk
    rw [readBuffer_of_mem_eq hmB]; exact hnode64 k hk
  · intro q hq houtM houtH
    rw [getByte_of_mem_eq hmB]
    exact hpres64 q hq (by omega) houtH

/-! ### 4. One Pass (`16` segments + latch: `21538` steps, `50210` cycles, `4096` calls)

Pass `t < 16384` covers chunks `16 t .. 16 t + 15`. It ends with `BEQ x10, x19, +8` and
`JAL x0, 1527` (more passes), or the exit `JAL x0, 701` after the last pass. -/

private theorem pc_jal_loop :
    BitVec.ofNat 64 (0x1000 + 4 * 23064) + signExtend21 ((2011004#21)) =
      BitVec.ofNat 64 (0x1000 + 4 * 1527) := by decide

private theorem pc_jal_exit :
    BitVec.ofNat 64 (0x1000 + 4 * 23065) + signExtend21 ((2007696#21)) =
      BitVec.ofNat 64 (0x1000 + 4 * 701) := by decide

private theorem pc_beq_exit :
    BitVec.ofNat 64 (0x1000 + 4 * 23063) + signExtend13 (8#13) =
      BitVec.ofNat 64 (0x1000 + 4 * 23065) := by decide

private theorem commit_leaf_pass (h768 : COMPRESSION_INPUT_LENGTH = 768)
    (oracle : Oracle) (msg : Message) (rawSalts : Index → BitVec 128)
    (t : Nat) (ht : t < 16384) (sc : MachineState)
    (hpc : sc.pc = BitVec.ofNat 64 (0x1000 + 4 * 1527))
    (hx5 : sc.getReg .x5 = 0#64) (hx11 : sc.getReg .x11 = 96#64) (hx13 : sc.getReg .x13 = 0#64)
    (hx10 : sc.getReg .x10 = BitVec.ofNat 64 (C_MSG + 256 * (1024 * t) - 96))
    (hx18 : sc.getReg .x18 = BitVec.ofNat 64 (C_SALTS + 1024 * (16 * t) + 512))
    (hx19 : sc.getReg .x19 = BitVec.ofNat 64 (C_MSG - 96 + 2 ^ 32))
    (hx23 : sc.getReg .x23 = BitVec.ofNat 64 (C_TD + 3072 * (16 * t) + 1536))
    (hx29 : sc.getReg .x29 = BitVec.ofNat 64 3072)
    (hx27 : sc.getReg .x27 = mask238Word) (hx28 : sc.getReg .x28 = maskSalt121Word)
    (hmsg : ∀ k (hk : k < 1024), ∀ j < 256,
      sc.getByte (BitVec.ofNat 64 (C_MSG + 256 * (1024 * t + k) + j)) =
        (msg ⟨1024 * t + k, by unfold LENGTH LOG_LENGTH; omega⟩).extractLsb' (8 * j) 8)
    (hsalt : ∀ k (hk : k < 1024),
      readBuffer sc (C_SALTS + 16 * (1024 * t + k)) 16 =
        rawSalts ⟨1024 * t + k, by unfold LENGTH LOG_LENGTH; omega⟩) :
    let c96 : Comp96 := fun x => oracle.compression (x.cast h768.symm)
    let salts : Index → Salt121 := fun i => (rawSalts i).extractLsb' 0 121
    ∃ s',
      DetRun oracle (submission.image .commit) sc 21538 s' 50210 4096 ∧
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (if t + 1 < 16384 then 1527 else 701)) ∧
      (∀ r : Reg, r ≠ .x6 → r ≠ .x10 → r ≠ .x12 → r ≠ .x18 → r ≠ .x23 → s'.getReg r = sc.getReg r) ∧
      s'.getReg .x10 = BitVec.ofNat 64 (C_MSG + 256 * (1024 * (t + 1)) - 96) ∧
      s'.getReg .x18 = BitVec.ofNat 64 (C_SALTS + 1024 * (16 * (t + 1)) + 512) ∧
      s'.getReg .x23 = BitVec.ofNat 64 (C_TD + 3072 * (16 * (t + 1)) + 1536) ∧
      (∀ k < 1024, readBuffer s' (C_TD + gapOffset (1024 * t + k)) 32 = nodeVal c96 msg salts 0 (1024 * t + k)) ∧
      (∀ q : Nat, q < 2 ^ 64 →
        (q < C_MSG + 256 * (1024 * t) - 24 ∨ C_MSG + 256 * (1024 * (t + 1)) ≤ q) →
        (∀ k < 1024, q < C_TD + gapOffset (1024 * t + k) ∨ C_TD + gapOffset (1024 * t + k) + 32 ≤ q) →
        s'.getByte (BitVec.ofNat 64 q) = sc.getByte (BitVec.ofNat 64 q)) := by
  let c96 : Comp96 := fun x => oracle.compression (x.cast h768.symm)
  let salts : Index → Salt121 := fun i => (rawSalts i).extractLsb' 0 121
  have hC_MSG : C_MSG = 4096 := rfl
  have hC_TD : C_TD = 4294971424 := rfl
  have hC_SALTS : C_SALTS = 5905584096 := rfl
  have hind : ∀ n ≤ 16,
      ∃ sn,
        DetRun oracle (submission.image .commit) sc (1346 * n) sn (3138 * n) (256 * n) ∧
        sn.pc = BitVec.ofNat 64 (0x1000 + 4 * (1527 + 1346 * n)) ∧
        (∀ r : Reg, r ≠ .x6 → r ≠ .x10 → r ≠ .x12 → r ≠ .x18 → r ≠ .x23 → sn.getReg r = sc.getReg r) ∧
        sn.getReg .x10 = BitVec.ofNat 64 (C_MSG + 256 * (64 * (16 * t + n)) - 96) ∧
        sn.getReg .x18 = BitVec.ofNat 64 (C_SALTS + 1024 * (16 * t + n) + 512) ∧
        sn.getReg .x23 = BitVec.ofNat 64 (C_TD + 3072 * (16 * t + n) + 1536) ∧
        (∀ k < 64 * n, readBuffer sn (C_TD + gapOffset (1024 * t + k)) 32 = nodeVal c96 msg salts 0 (1024 * t + k)) ∧
        (∀ q : Nat, q < 2 ^ 64 →
          (q < C_MSG + 256 * (1024 * t) - 24 ∨ C_MSG + 256 * (64 * (16 * t + n)) ≤ q) →
          (∀ k < 64 * n, q < C_TD + gapOffset (1024 * t + k) ∨ C_TD + gapOffset (1024 * t + k) + 32 ≤ q) →
          sn.getByte (BitVec.ofNat 64 q) = sc.getByte (BitVec.ofNat 64 q)) := by
    intro n hn; induction n with
    | zero =>
      exact ⟨sc, DetRun.refl _ _ _, hpc.trans (pc_idx_congr (by omega)), fun _ _ _ _ _ _ => rfl,
        hx10.trans (bv_congr (by omega)), hx18.trans (bv_congr (by omega)), hx23.trans (bv_congr (by omega)),
        fun _ h => absurd h (by omega), fun _ _ _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨sn, hrunn, hpcn, hregn, hx10n, hx18n, hx23n, hnoden, hpresn⟩ := ih (by omega)
      have hmsg_n : ∀ k (hk : k < 64), ∀ j < 256,
          sn.getByte (BitVec.ofNat 64 (C_MSG + 256 * (64 * (16 * t + n) + k) + j)) =
            (msg ⟨64 * (16 * t + n) + k, by unfold LENGTH LOG_LENGTH; omega⟩).extractLsb' (8 * j) 8 := by
        intro k hk j hj
        have h1 := hpresn (C_MSG + 256 * (64 * (16 * t + n) + k) + j) (by omega) (Or.inr (by omega))
          (fun k' _ => Or.inl (by omega))
        have h2 := hmsg (64 * n + k) (by omega) j hj
        rw [h1]
        simpa only [show 1024 * t + (64 * n + k) = 64 * (16 * t + n) + k by omega] using h2
      have hsalt_n : ∀ k (hk : k < 64), readBuffer sn (C_SALTS + 16 * (64 * (16 * t + n) + k)) 16 =
          rawSalts ⟨64 * (16 * t + n) + k, by unfold LENGTH LOG_LENGTH; omega⟩ := by
        intro k hk
        have h1 : readBuffer sn (C_SALTS + 16 * (64 * (16 * t + n) + k)) 16 =
            readBuffer sc (C_SALTS + 16 * (64 * (16 * t + n) + k)) 16 := by
          apply readBuffer_congr; intro j hj
          have hgo : ∀ k' < 64 * n, C_TD + gapOffset (1024 * t + k') + 32 ≤ C_SALTS := fun k' hk' => by
            have hgb := gapOffset_lt_levelBytes 0 (1024 * t + k') (by omega) (by rw [levelSize_0]; omega)
            have htb := treeBytes_eq; have hlb := levelBase_bound 0 (by omega); have hlb0 : levelBase 0 = 0 := rfl; omega
          exact hpresn _ (by omega) (Or.inr (by omega)) (fun k' hk' => Or.inr (by have := hgo k' hk'; omega))
        have h2 := hsalt (64 * n + k) (by omega)
        rw [h1]
        simpa only [show 1024 * t + (64 * n + k) = 64 * (16 * t + n) + k by omega] using h2
      obtain ⟨sn', hseg, hpc', hreg', hx10', hx18', hx23', hnode', hpres'⟩ :=
        commit_leaf_segment h768 oracle msg rawSalts n (16 * t + n) (by omega) (by omega) sn hpcn
          ((hregn .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx5)
          ((hregn .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11)
          ((hregn .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13)
          hx10n hx18n hx23n
          ((hregn .x29 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx29)
          ((hregn .x27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx27)
          ((hregn .x28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx28)
          hmsg_n hsalt_n
      refine ⟨sn', by simpa [Nat.mul_succ, Nat.add_assoc] using hrunn.trans hseg, hpc',
        fun r h6 h10 h12 h18 h23 => (hreg' r h6 h10 h12 h18 h23).trans (hregn r h6 h10 h12 h18 h23),
        by simpa only [show 16 * t + n + 1 = 16 * t + (n + 1) by omega] using hx10',
        by simpa only [show 16 * t + n + 1 = 16 * t + (n + 1) by omega] using hx18',
        by simpa only [show 16 * t + n + 1 = 16 * t + (n + 1) by omega] using hx23', ?_, ?_⟩
      · intro idx hidx
        by_cases hlt : idx < 64 * n
        · have hdisj : ∀ k < 64, gapOffset (1024 * t + idx) + 32 ≤ gapOffset (64 * (16 * t + n) + k) := fun k _ => by
            unfold gapOffset; omega
          have hgo_idx : gapOffset (1024 * t + idx) < 1610612672 := by unfold gapOffset; omega
          have h1 : readBuffer sn' (C_TD + gapOffset (1024 * t + idx)) 32 =
              readBuffer sn (C_TD + gapOffset (1024 * t + idx)) 32 := by
            apply readBuffer_congr; intro j hj
            exact hpres' _ (by omega) (Or.inr (by omega)) (fun k hk => Or.inl (by have := hdisj k hk; omega))
          exact h1.trans (hnoden idx hlt)
        · have hk : idx - 64 * n < 64 := by omega
          have := hnode' (idx - 64 * n) hk
          simpa only [show 64 * (16 * t + n) + (idx - 64 * n) = 1024 * t + idx by omega] using this
      · intro q hq houtM houtH
        have h1 : sn'.getByte (BitVec.ofNat 64 q) = sn.getByte (BitVec.ofNat 64 q) :=
          hpres' q hq (by omega) (fun k hk => by
            have := houtH (64 * n + k) (by omega)
            simpa only [show 1024 * t + (64 * n + k) = 64 * (16 * t + n) + k by omega] using this)
        have h2 : sn.getByte (BitVec.ofNat 64 q) = sc.getByte (BitVec.ofNat 64 q) :=
          hpresn q hq (by omega) (fun k hk => houtH k (by omega))
        exact h1.trans h2
  obtain ⟨s16, hrun16, hpc16, hreg16, hx10_16, hx18_16, hx23_16, hnode16, hpres16⟩ := hind 16 (le_refl _)
  have hpc16' : s16.pc = BitVec.ofNat 64 (0x1000 + 4 * 23063) := hpc16
  have hx10e : s16.getReg .x10 = BitVec.ofNat 64 (C_MSG + 256 * (1024 * (t + 1)) - 96) := by
    rw [hx10_16]; exact bv_congr (by omega)
  have hx19e : s16.getReg .x19 = BitVec.ofNat 64 (C_MSG - 96 + 2 ^ 32) :=
    (hreg16 .x19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx19
  let sA := execInstrBr s16 (.BEQ .x10 .x19 (8#13))
  have hrA : DetRun oracle (submission.image .commit) s16 1 sA 1 0 :=
    DetRun.step1 (commit_fetch_glue s16 23063 (by simp) hpc16') rfl
  have hmA : sA.mem = s16.mem := mem_exec_BEQ s16 _ _ _
  have hregA : ∀ r, sA.getReg r = s16.getReg r := reg_exec_BEQ s16 _ _ _
  -- Second latch word: `JAL x0, 1527` (more passes) or `JAL x0, 701` (exit)
  have hlatch : ∃ sB, DetRun oracle (submission.image .commit) sA 1 sB 1 0 ∧
      sB.pc = BitVec.ofNat 64 (0x1000 + 4 * (if t + 1 < 16384 then 1527 else 701)) ∧
      sB.mem = sA.mem ∧ (∀ r, sB.getReg r = sA.getReg r) := by
    by_cases hlt : t + 1 < 16384
    · have hne : s16.getReg .x10 ≠ s16.getReg .x19 := by
        rw [hx10e, hx19e]; exact bv64_ne_of_nat_ne (by omega) (by omega) (by omega)
      have hsA_pc : sA.pc = BitVec.ofNat 64 (0x1000 + 4 * 23064) :=
        (beq_pc_not s16 .x10 .x19 _ hne).trans (pc_step_idx s16 23063 hpc16')
      refine ⟨execInstrBr sA (.JAL .x0 (2011004#21)),
        DetRun.step1 (commit_fetch_glue sA 23064 (by simp) hsA_pc) rfl, ?_, jal_mem _ _, jal_getReg _ _⟩
      rw [jal_pc, hsA_pc, if_pos hlt]; exact pc_jal_loop
    · have heq : s16.getReg .x10 = s16.getReg .x19 := by
        rw [hx10e, hx19e]; exact bv_congr (by omega)
      have hsA_pc : sA.pc = BitVec.ofNat 64 (0x1000 + 4 * 23065) := by
        rw [beq_pc_taken s16 .x10 .x19 _ heq, hpc16']; exact pc_beq_exit
      refine ⟨execInstrBr sA (.JAL .x0 (2007696#21)),
        DetRun.step1 (commit_fetch_glue sA 23065 (by simp) hsA_pc) rfl, ?_, jal_mem _ _, jal_getReg _ _⟩
      rw [jal_pc, hsA_pc, if_neg hlt]; exact pc_jal_exit
  obtain ⟨sB, hrB, hpcB, hmB, hregB⟩ := hlatch
  have hmem : sB.mem = s16.mem := hmB.trans hmA
  have hregs : ∀ r, sB.getReg r = s16.getReg r := fun r => (hregB r).trans (hregA r)
  refine ⟨sB, by simpa using (hrun16.trans hrA).trans hrB, hpcB, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r h6 h10 h12 h18 h23; rw [hregs]; exact hreg16 r h6 h10 h12 h18 h23
  · rw [hregs]; exact hx10e
  · rw [hregs, hx18_16, show 16 * t + 16 = 16 * (t + 1) by ring]
  · rw [hregs, hx23_16, show 16 * t + 16 = 16 * (t + 1) by ring]
  · intro k hk; rw [readBuffer_of_mem_eq hmem]; exact hnode16 k (by omega)
  · intro q hq houtM houtH
    rw [getByte_of_mem_eq hmem]
    have hM : q < C_MSG + 256 * (1024 * t) - 24 ∨ C_MSG + 256 * (64 * (16 * t + 16)) ≤ q := by
      rcases houtM with h | h
      · exact Or.inl h
      · right; rw [show 64 * (16 * t + 16) = 1024 * (t + 1) by ring]; exact h
    exact hpres16 q hq hM (fun k hk => houtH k (by omega))

/-! ### 5. Phase 1: entry jump, preamble, and `16384` passes

`JAL x0, 1523` at word 26; preamble `x29 := 3072; x18 += 256; x23 += 768`; then `16384` passes
ending with `JAL x0, 701`: `5 + 16384 * 21538 = 352878597` steps,
`5 + 16384 * 50210 = 822640645` cycles, `67108864` compression calls. -/

private theorem pc_jal_entry :
    BitVec.ofNat 64 (0x1000 + 4 * 26) + signExtend21 ((5988#21)) =
      BitVec.ofNat 64 (0x1000 + 4 * 1523) := by decide

theorem commit_phase1 (h768 : COMPRESSION_INPUT_LENGTH = 768)
    (oracle : Oracle) (msg : Message) (rawSalts : Index → BitVec 128) (s0 : MachineState)
    (hpc : s0.pc = BitVec.ofNat 64 (0x1000 + 4 * 26))
    (hx2 : s0.getReg .x2 = BitVec.ofNat 64 C_DB)
    (hx5 : s0.getReg .x5 = 0#64) (hx9 : s0.getReg .x9 = BitVec.ofNat 64 C_TD)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 (C_MSG - 96))
    (hx11 : s0.getReg .x11 = 96#64) (hx13 : s0.getReg .x13 = 0#64)
    (hx18 : s0.getReg .x18 = BitVec.ofNat 64 (C_SALTS + 256))
    (hx19 : s0.getReg .x19 = BitVec.ofNat 64 (C_MSG - 96 + 2 ^ 32))
    (hx23 : s0.getReg .x23 = BitVec.ofNat 64 (C_TD + 768))
    (hx26 : s0.getReg .x26 = BitVec.ofNat 64 C_CMT)
    (hx27 : s0.getReg .x27 = mask238Word) (hx28 : s0.getReg .x28 = maskSalt121Word)
    (hmsg : ∀ (i : Index), ∀ j < 256,
      s0.getByte (BitVec.ofNat 64 (C_MSG + 256 * i.val + j)) = (msg i).extractLsb' (8 * j) 8)
    (hsalt : ∀ i : Index, readBuffer s0 (C_TD + saltOff i) 16 = rawSalts i) :
    let c96 : Comp96 := fun x => oracle.compression (x.cast h768.symm)
    let salts : Index → Salt121 := fun i => (rawSalts i).extractLsb' 0 121
    ∃ s1,
      DetRun oracle (submission.image .commit) s0 352878597 s1 822640645 67108864 ∧
      s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 701) ∧
      s1.getReg .x2 = BitVec.ofNat 64 C_DB ∧
      s1.getReg .x5 = 0#64 ∧
      s1.getReg .x9 = BitVec.ofNat 64 C_TD ∧
      s1.getReg .x11 = 96#64 ∧
      s1.getReg .x13 = 0#64 ∧
      s1.getReg .x26 = BitVec.ofNat 64 C_CMT ∧
      s1.getReg .x27 = mask238Word ∧
      (∀ idx < levelSize 0, readBuffer s1 (C_TD + levelBase 0 + gapOffset idx) 32 = nodeVal c96 msg salts 0 idx) ∧
      (∀ q < levelSize 0 / 2, ∀ j < 32,
        s1.getByte (BitVec.ofNat 64 (C_TD + levelBase 0 + 96 * q + 64 + j)) =
          s0.getByte (BitVec.ofNat 64 (C_TD + levelBase 0 + 96 * q + 64 + j))) ∧
      MemPreservedOutside s0 s1 (C_MSG - 24) (C_TD + levelBytes 0) := by
  let c96 : Comp96 := fun x => oracle.compression (x.cast h768.symm)
  let salts : Index → Salt121 := fun i => (rawSalts i).extractLsb' 0 121
  have hC_MSG : C_MSG = 4096 := rfl
  have hC_TD : C_TD = 4294971424 := rfl
  have hC_SALTS : C_SALTS = 5905584096 := rfl
  -- Entry jump and preamble (5 steps)
  let e1 := execInstrBr s0 (.JAL .x0 ((5988#21)))
  have he1_pc : e1.pc = BitVec.ofNat 64 (0x1000 + 4 * 1523) := by
    rw [jal_pc, hpc]; exact pc_jal_entry
  have he1_reg : ∀ r, e1.getReg r = s0.getReg r := jal_getReg s0 _
  have he1_mem : e1.mem = s0.mem := jal_mem s0 _
  let e2 := execInstrBr e1 (.ADDI .x29 .x0 (1536#12))
  let e3 := execInstrBr e2 (.ADD .x29 .x29 .x29)
  let e4 := execInstrBr e3 (.ADDI .x18 .x18 (256#12))
  let e5 := execInstrBr e4 (.ADDI .x23 .x23 (768#12))
  have he2_pc : e2.pc = BitVec.ofNat 64 (0x1000 + 4 * 1524) := pc_step_idx e1 _ he1_pc
  have he3_pc : e3.pc = BitVec.ofNat 64 (0x1000 + 4 * 1525) := pc_step_idx e2 _ he2_pc
  have he4_pc : e4.pc = BitVec.ofNat 64 (0x1000 + 4 * 1526) := pc_step_idx e3 _ he3_pc
  have he5_pc : e5.pc = BitVec.ofNat 64 (0x1000 + 4 * 1527) := pc_step_idx e4 _ he4_pc
  have hr1 : DetRun oracle (submission.image .commit) s0 1 e1 1 0 :=
    DetRun.step1 (commit_fetch_glue s0 26 (by simp) hpc) rfl
  have hr2 : DetRun oracle (submission.image .commit) e1 1 e2 1 0 :=
    DetRun.step1 (commit_fetch_glue e1 1523 (by simp) he1_pc) rfl
  have hr3 : DetRun oracle (submission.image .commit) e2 1 e3 1 0 :=
    DetRun.step1 (commit_fetch_glue e2 1524 (by simp) he2_pc) rfl
  have hr4 : DetRun oracle (submission.image .commit) e3 1 e4 1 0 :=
    DetRun.step1 (commit_fetch_glue e3 1525 (by simp) he3_pc) rfl
  have hr5 : DetRun oracle (submission.image .commit) e4 1 e5 1 0 :=
    DetRun.step1 (commit_fetch_glue e4 1526 (by simp) he4_pc) rfl
  have he5_mem : e5.mem = s0.mem :=
    (mem_exec_ADDI e4 _ _ _).trans ((mem_exec_ADDI e3 _ _ _).trans ((mem_exec_ADD e2 _ _ _).trans
      ((mem_exec_ADDI e1 _ _ _).trans he1_mem)))
  have he5_reg : ∀ r : Reg, r ≠ .x18 → r ≠ .x23 → r ≠ .x29 → e5.getReg r = s0.getReg r := fun r h18 h23 h29 => by
    simp only [e5, e4, e3, e2, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_ne' .x23 r (Ne.symm h23), getReg_setReg_ne' .x18 r (Ne.symm h18),
      getReg_setReg_ne' .x29 r (Ne.symm h29)]
    exact he1_reg r
  have he5_x29 : e5.getReg .x29 = BitVec.ofNat 64 3072 := by
    simp only [e5, e4, e3, e2, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_ne' .x23 .x29 (by decide), getReg_setReg_ne' .x18 .x29 (by decide),
      MachineState.getReg_setReg_eq (by decide : Reg.x29 ≠ .x0), he1_reg, c_getReg_x0]
    decide
  have he5_x18 : e5.getReg .x18 = BitVec.ofNat 64 (C_SALTS + 1024 * (16 * 0) + 512) := by
    simp only [e5, e4, e3, e2, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_ne' .x23 .x18 (by decide),
      MachineState.getReg_setReg_eq (by decide : Reg.x18 ≠ .x0),
      getReg_setReg_ne' .x29 .x18 (by decide), he1_reg, hx18,
      add_signExtend12_ofNat_small _ 256 (by omega)]
  have he5_x23 : e5.getReg .x23 = BitVec.ofNat 64 (C_TD + 3072 * (16 * 0) + 1536) := by
    simp only [e5, e4, e3, e2, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq (by decide : Reg.x23 ≠ .x0),
      getReg_setReg_ne' .x18 .x23 (by decide),
      getReg_setReg_ne' .x29 .x23 (by decide), he1_reg, hx23,
      add_signExtend12_ofNat_small _ 768 (by omega)]
  have hrpre : DetRun oracle (submission.image .commit) s0 5 e5 5 0 :=
    (((hr1.trans hr2).trans hr3).trans hr4).trans hr5
  have hind : ∀ n ≤ 16384,
      ∃ sn,
        DetRun oracle (submission.image .commit) s0 (5 + 21538 * n) sn (5 + 50210 * n) (4096 * n) ∧
        sn.pc = BitVec.ofNat 64 (0x1000 + 4 * (if n < 16384 then 1527 else 701)) ∧
        (∀ r : Reg, r ≠ .x6 → r ≠ .x10 → r ≠ .x12 → r ≠ .x18 → r ≠ .x23 → r ≠ .x29 → sn.getReg r = s0.getReg r) ∧
        sn.getReg .x29 = BitVec.ofNat 64 3072 ∧
        sn.getReg .x10 = BitVec.ofNat 64 (C_MSG + 256 * (1024 * n) - 96) ∧
        sn.getReg .x18 = BitVec.ofNat 64 (C_SALTS + 1024 * (16 * n) + 512) ∧
        sn.getReg .x23 = BitVec.ofNat 64 (C_TD + 3072 * (16 * n) + 1536) ∧
        (∀ idx < 1024 * n, readBuffer sn (C_TD + gapOffset idx) 32 = nodeVal c96 msg salts 0 idx) ∧
        (∀ q : Nat, q < 2 ^ 64 →
          (q < C_MSG - 24 ∨ C_MSG + 256 * (1024 * n) ≤ q) →
          (∀ idx < 1024 * n, q < C_TD + gapOffset idx ∨ C_TD + gapOffset idx + 32 ≤ q) →
          sn.getByte (BitVec.ofNat 64 q) = s0.getByte (BitVec.ofNat 64 q)) := by
    intro n hn; induction n with
    | zero =>
      refine ⟨e5, by simpa using hrpre, by simpa using he5_pc,
        fun r _ _ _ h18 h23 h29 => he5_reg r h18 h23 h29, he5_x29, ?_, he5_x18, he5_x23,
        fun _ h => absurd h (by omega), ?_⟩
      · rw [he5_reg .x10 (by decide) (by decide) (by decide), hx10]
      · intro q _ _ _; exact getByte_of_mem_eq he5_mem _
    | succ n ih =>
      obtain ⟨sn, hrunn, hpcn, hregn, hx29n, hx10n, hx18n, hx23n, hnoden, hpresn⟩ := ih (by omega)
      have hpcn' : sn.pc = BitVec.ofNat 64 (0x1000 + 4 * 1527) := by
        simpa only [show n < 16384 by omega, ite_true] using hpcn
      have hmsg_n : ∀ k (hk : k < 1024), ∀ j < 256,
          sn.getByte (BitVec.ofNat 64 (C_MSG + 256 * (1024 * n + k) + j)) =
            (msg ⟨1024 * n + k, by unfold LENGTH LOG_LENGTH; omega⟩).extractLsb' (8 * j) 8 := by
        intro k hk j hj
        have hgo : ∀ idx < 1024 * n, C_TD ≤ C_TD + gapOffset idx := fun _ _ => by omega
        have h1 := hpresn (C_MSG + 256 * (1024 * n + k) + j) (by omega) (Or.inr (by omega))
          (fun idx hidx => Or.inl (by have := hgo idx hidx; omega))
        exact h1.trans (hmsg ⟨1024 * n + k, by unfold LENGTH LOG_LENGTH; omega⟩ j hj)
      have hsalt_n : ∀ k (hk : k < 1024), readBuffer sn (C_SALTS + 16 * (1024 * n + k)) 16 =
          rawSalts ⟨1024 * n + k, by unfold LENGTH LOG_LENGTH; omega⟩ := by
        intro k hk
        have h1 : readBuffer sn (C_SALTS + 16 * (1024 * n + k)) 16 =
            readBuffer s0 (C_SALTS + 16 * (1024 * n + k)) 16 := by
          apply readBuffer_congr; intro j hj
          have hgo : ∀ idx < 1024 * n, C_TD + gapOffset idx + 32 ≤ C_SALTS := fun idx hidx => by
            have hgb := gapOffset_lt_levelBytes 0 idx (by omega) (by rw [levelSize_0]; omega)
            have htb := treeBytes_eq; have hlb := levelBase_bound 0 (by omega); have hlb0 : levelBase 0 = 0 := rfl; omega
          exact hpresn _ (by omega) (Or.inr (by omega)) (fun idx hidx => Or.inr (by have := hgo idx hidx; omega))
        have haddr : C_SALTS + 16 * (1024 * n + k) = C_TD + saltOff ⟨1024 * n + k, by unfold LENGTH LOG_LENGTH; omega⟩ := by
          unfold saltOff; dsimp only; rw [C_SALTS_eq]; omega
        rw [h1, haddr]
        exact hsalt ⟨1024 * n + k, by unfold LENGTH LOG_LENGTH; omega⟩
      obtain ⟨sn', hpass, hpc', hreg', hx10', hx18', hx23', hnode', hpres'⟩ :=
        commit_leaf_pass h768 oracle msg rawSalts n (by omega) sn hpcn'
          ((hregn .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx5)
          ((hregn .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11)
          ((hregn .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13)
          hx10n hx18n
          ((hregn .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx19)
          hx23n hx29n
          ((hregn .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx27)
          ((hregn .x28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx28)
          hmsg_n hsalt_n
      refine ⟨sn', by simpa [Nat.mul_succ, Nat.add_assoc] using hrunn.trans hpass,
        by simpa only [show n + 1 < 16384 ↔ n + 1 < 16384 from Iff.rfl] using hpc',
        fun r h6 h10 h12 h18 h23 h29 => (hreg' r h6 h10 h12 h18 h23).trans (hregn r h6 h10 h12 h18 h23 h29),
        (hreg' .x29 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx29n,
        hx10', hx18', hx23', ?_, ?_⟩
      · intro idx hidx
        by_cases hlt : idx < 1024 * n
        · have hdisj : ∀ k < 1024, gapOffset idx + 32 ≤ gapOffset (1024 * n + k) := fun k _ => by
            unfold gapOffset; omega
          have hgo_idx : gapOffset idx < 1610612672 := by unfold gapOffset; omega
          have h1 : readBuffer sn' (C_TD + gapOffset idx) 32 = readBuffer sn (C_TD + gapOffset idx) 32 := by
            apply readBuffer_congr; intro j hj
            exact hpres' _ (by omega) (Or.inr (by omega)) (fun k hk => Or.inl (by have := hdisj k hk; omega))
          exact h1.trans (hnoden idx hlt)
        · have hk : idx - 1024 * n < 1024 := by omega
          simpa only [show 1024 * n + (idx - 1024 * n) = idx by omega] using hnode' (idx - 1024 * n) hk
      · intro q hq houtM houtH
        have h1 : sn'.getByte (BitVec.ofNat 64 q) = sn.getByte (BitVec.ofNat 64 q) :=
          hpres' q hq (by omega) (fun k hk => houtH (1024 * n + k) (by omega))
        have h2 : sn.getByte (BitVec.ofNat 64 q) = s0.getByte (BitVec.ofNat 64 q) :=
          hpresn q hq (by omega) (fun idx hidx => houtH idx (by omega))
        exact h1.trans h2
  obtain ⟨s1, hrun1, hpc1, hreg1, _, _, _, _, hnode1, hpres1⟩ := hind 16384 (le_refl _)
  have hlb0 : levelBase 0 = 0 := rfl
  have hbytes0 : levelBytes 0 = 1536 * 524288 := by decide
  refine ⟨s1, by simpa using hrun1, by simpa only [Nat.lt_irrefl, ite_false] using hpc1,
    (hreg1 .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx2,
    (hreg1 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx5,
    (hreg1 .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx9,
    (hreg1 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11,
    (hreg1 .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13,
    (hreg1 .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx26,
    (hreg1 .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx27, ?_, ?_, ?_⟩
  · intro idx hidx
    rw [hlb0, Nat.add_zero]
    rw [levelSize_0] at hidx
    exact hnode1 idx (by omega)
  · intro q hq j hj
    rw [hlb0, Nat.add_zero]
    rw [levelSize_0] at hq
    exact hpres1 _ (by omega) (Or.inr (by omega)) (fun idx hidx => by
      unfold gapOffset
      rcases Nat.even_or_odd idx with ⟨p, hp⟩ | ⟨p, hp⟩ <;> omega)
  · intro addr hbd hout
    rw [hbytes0] at hout
    exact hpres1 addr hbd (by omega) (fun idx hidx => by
      have : gapOffset idx + 32 ≤ 1536 * 524288 := by unfold gapOffset; omega
      omega)

end CommitGolfCandidate
