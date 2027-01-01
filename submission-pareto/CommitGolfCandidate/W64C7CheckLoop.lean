import CommitGolfCandidate.W64C7CheckRecord

namespace CommitGolfCandidate.W64C7.CheckLoop
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec GradedParent
open TwoPermutationPrototype.Sampling (pinnedFirstRow pinnedSecondRow outputDigest)
open TwoPermutationPrototype.Grouped (wordPC)
open GradedTwoPermutation.Sampling GradedTwoPermutation.RV64
open CommitGolfCandidate.W64C7.Format CommitGolfCandidate.W64C7.FormatReal
open CommitGolfCandidate.W64C7.CheckCode CommitGolfCandidate.W64C7.CheckBits
open CommitGolfCandidate.W64C7.CheckHard CommitGolfCandidate.W64C7.CheckUnpack
open CommitGolfCandidate.W64C7.CheckCap (capNodeBits)

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
attribute [local irreducible] execute

/-! ### `unpack_rec_run_framed` (`wordPC 1306` -> `wordPC 494` with full `getMem` frame) -/

private theorem unpack_fetch_prePairs (j : Nat) (hj : j < 2 * prePairs.length) (u : MachineState)
    (upc : u.pc = wordPC (1306 + 6 + j)) :
    fetch cimg u = some (.base ((copyPairsInstrs prePairs).getD j .EBREAK)) := by
  have hj18 : j < 18 := by simpa [prePairs] using hj
  have hf := fetch_unpackRecInstrs (6 + j) (by omega) u (by rw [upc]; congr 1; omega)
  interval_cases j <;> exact hf

private theorem unpack_fetch_bandAPairs (j : Nat) (hj : j < 2 * bandAPairs.length) (u : MachineState)
    (upc : u.pc = wordPC (1306 + 166 + j)) :
    fetch cimg u = some (.base ((copyPairsInstrs bandAPairs).getD j .EBREAK)) := by
  have hj18 : j < 18 := by simpa [bandAPairs] using hj
  have hf := fetch_unpackRecInstrs (166 + j) (by omega) u (by rw [upc]; congr 1; omega)
  interval_cases j <;> exact hf

private theorem unpack_fetch_bandBPairs (j : Nat) (hj : j < 2 * bandBPairs.length) (u : MachineState)
    (upc : u.pc = wordPC (1306 + 204 + j)) :
    fetch cimg u = some (.base ((copyPairsInstrs bandBPairs).getD j .EBREAK)) := by
  have hj48 : j < 48 := by simpa [bandBPairs] using hj
  have hf := fetch_unpackRecInstrs (204 + j) (by omega) u (by rw [upc]; congr 1; omega)
  interval_cases j <;> exact hf

private theorem unpack_entry_to_e6 (s : MachineState) (recPtr : Nat) (origX1 : Word)
    (hpc : s.pc = wordPC 1306)
    (hx1 : s.getReg .x1 = origX1)
    (hrec : s.getMem (BitVec.ofNat 64 (STATE_BUF + 0)) = BitVec.ofNat 64 recPtr)
    (hrec_hi : recPtr + 488 ≤ MEM_CAP) :
    ∃ e6 : MachineState,
      e6.pc = wordPC 1312 ∧
      e6.getReg .x21 = BitVec.ofNat 64 CheckUnpack.REC_BUF ∧
      e6.getReg .x28 = BitVec.ofNat 64 recPtr ∧
      e6.getMem (BitVec.ofNat 64 (STATE_BUF + 0)) = BitVec.ofNat 64 (recPtr + 488) ∧
      e6.getMem (BitVec.ofNat 64 (STATE_BUF + 24)) = origX1 ∧
      (∀ a, a ≠ BitVec.ofNat 64 (STATE_BUF + 0) → a ≠ BitVec.ofNat 64 (STATE_BUF + 24) →
        e6.getMem a = s.getMem a) ∧
      (∀ reg, reg ≠ .x21 → reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → e6.getReg reg = s.getReg reg) ∧
      (∀ f', execute cimg (6 + f') s false =
        (do let z ← execute cimg f' e6 false; pure (z.charge 6 0))) := by
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  have hb0 := state_buf_off_valid 0 (Or.inl rfl)
  have hb24 := state_buf_off_valid 24 (Or.inr (Or.inr (Or.inr rfl)))
  let e1 := execInstrBr s (.LUI .x30 (BitVec.ofNat 20 86))
  let e2 := execInstrBr e1 (.SD .x30 .x1 (BitVec.ofNat 12 24))
  let e3 := execInstrBr e2 (.LD .x28 .x30 (BitVec.ofNat 12 0))
  let e4 := execInstrBr e3 (.ADDI .x29 .x28 (BitVec.ofNat 12 488))
  let e5 := execInstrBr e4 (.SD .x30 .x29 (BitVec.ofNat 12 0))
  let e6 := execInstrBr e5 (.LUI .x21 (BitVec.ofNat 20 80))
  have he1_30 : e1.getReg .x30 = BitVec.ofNat 64 STATE_BUF := by
    dsimp only [e1, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x30 ≠ .x0)]; exact lui_86_val_rec
  have he6_21 : e6.getReg .x21 = BitVec.ofNat 64 CheckUnpack.REC_BUF := by
    dsimp only [e6, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x21 ≠ .x0)]; exact lui_80_val
  have he6_pc : e6.pc = wordPC 1312 := by
    dsimp only [e6, e5, e4, e3, e2, e1, execInstrBr]; simp only [pc_setPC, hpc, wordPC_add4]
  have hne_sb0_24 : BitVec.ofNat 64 (STATE_BUF + 0) ≠ BitVec.ofNat 64 (STATE_BUF + 24) := by
    intro heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; unfold STATE_BUF at this; norm_num at this
  have he1_m : e1.mem = s.mem := by dsimp only [e1, execInstrBr]; rw [mem_setPC, mem_setReg]
  have he2_30 : e2.getReg .x30 = BitVec.ofNat 64 STATE_BUF := by dsimp only [e2, execInstrBr]; rw [getReg_setPC, getReg_setMem, he1_30]
  have he2_m : ∀ a, a ≠ BitVec.ofNat 64 (STATE_BUF + 24) → e2.getMem a = s.getMem a := fun a ha => by
    dsimp only [e2, execInstrBr]; rw [getMem_setPC_eq, he1_30, hb24.1, MachineState.getMem_setMem_ne ha]; simp [MachineState.getMem, he1_m]
  have he2_24 : e2.getMem (BitVec.ofNat 64 (STATE_BUF + 24)) = origX1 := by
    dsimp only [e2, execInstrBr]; rw [getMem_setPC_eq, he1_30, hb24.1, getMem_setMem_self]
    dsimp only [e1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ .x30), hx1]
  have he3_28 : e3.getReg .x28 = BitVec.ofNat 64 recPtr := by
    dsimp only [e3, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x28 ≠ .x0), he2_30, hb0.1, he2_m _ hne_sb0_24, hrec]
  have he3_30 : e3.getReg .x30 = BitVec.ofNat 64 STATE_BUF := by dsimp only [e3, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x30 ≠ .x28), he2_30]
  have he3_m : e3.mem = e2.mem := by dsimp only [e3, execInstrBr]; rw [mem_setPC, mem_setReg]
  have he4_29 : e4.getReg .x29 = BitVec.ofNat 64 (recPtr + 488) := by
    dsimp only [e4, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x29 ≠ .x0), he3_28, se12_ofNat_lt 488 (by omega), ← BitVec.ofNat_add]
  have he4_28 : e4.getReg .x28 = BitVec.ofNat 64 recPtr := by dsimp only [e4, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x29), he3_28]
  have he4_30 : e4.getReg .x30 = BitVec.ofNat 64 STATE_BUF := by dsimp only [e4, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x30 ≠ .x29), he3_30]
  have he4_m : e4.mem = e3.mem := by dsimp only [e4, execInstrBr]; rw [mem_setPC, mem_setReg]
  have he5_m : ∀ a, a ≠ BitVec.ofNat 64 (STATE_BUF + 0) → e5.getMem a = e2.getMem a := fun a ha => by
    dsimp only [e5, execInstrBr]; rw [getMem_setPC_eq, he4_30, hb0.1, MachineState.getMem_setMem_ne ha]; simp [MachineState.getMem, he4_m, he3_m]
  have he5_0 : e5.getMem (BitVec.ofNat 64 (STATE_BUF + 0)) = BitVec.ofNat 64 (recPtr + 488) := by
    dsimp only [e5, execInstrBr]; rw [getMem_setPC_eq, he4_30, hb0.1, getMem_setMem_self, he4_29]
  have he6_m : e6.mem = e5.mem := by dsimp only [e6, execInstrBr]; rw [mem_setPC, mem_setReg]
  have he6_28 : e6.getReg .x28 = BitVec.ofNat 64 recPtr := by
    dsimp only [e6, e5, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x21), getReg_setPC, getReg_setMem, he4_28]
  have he6_mem : ∀ a, a ≠ BitVec.ofNat 64 (STATE_BUF + 0) → a ≠ BitVec.ofNat 64 (STATE_BUF + 24) →
      e6.getMem a = s.getMem a := fun a h0 h24 => by
    have h65 : e6.getMem a = e5.getMem a := by simp [MachineState.getMem, he6_m]
    rw [h65, he5_m a h0, he2_m a h24]
  have he6_sb0 : e6.getMem (BitVec.ofNat 64 (STATE_BUF + 0)) = BitVec.ofNat 64 (recPtr + 488) := by
    have h65 : e6.getMem (BitVec.ofNat 64 (STATE_BUF + 0)) = e5.getMem (BitVec.ofNat 64 (STATE_BUF + 0)) := by simp [MachineState.getMem, he6_m]
    rw [h65, he5_0]
  have he6_sb24 : e6.getMem (BitVec.ofNat 64 (STATE_BUF + 24)) = origX1 := by
    have h65 : e6.getMem (BitVec.ofNat 64 (STATE_BUF + 24)) = e5.getMem (BitVec.ofNat 64 (STATE_BUF + 24)) := by simp [MachineState.getMem, he6_m]
    rw [h65, he5_m _ hne_sb0_24.symm, he2_24]
  have he6_reg : ∀ reg, reg ≠ .x21 → reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → e6.getReg reg = s.getReg reg := by
    intro reg h21 h28 h29 h30
    dsimp only [e6, e5, e4, e3, e2, e1, execInstrBr]
    simp only [getReg_setPC, getReg_setMem, getReg_setReg_ne _ _ _ _ h21, getReg_setReg_ne _ _ _ _ h28,
      getReg_setReg_ne _ _ _ _ h29, getReg_setReg_ne _ _ _ _ h30]
  refine ⟨e6, he6_pc, he6_21, he6_28, he6_sb0, he6_sb24, he6_mem, he6_reg, ?_⟩
  intro f'
  have hp1' : e1.pc = wordPC 1307 := by dsimp only [e1, execInstrBr]; rw [pc_setPC, hpc, wordPC_add4]
  have hp2' : e2.pc = wordPC 1308 := by dsimp only [e2, execInstrBr]; rw [pc_setPC, hp1', wordPC_add4]
  have hp3' : e3.pc = wordPC 1309 := by dsimp only [e3, execInstrBr]; rw [pc_setPC, hp2', wordPC_add4]
  have hp4' : e4.pc = wordPC 1310 := by dsimp only [e4, execInstrBr]; rw [pc_setPC, hp3', wordPC_add4]
  have hp5' : e5.pc = wordPC 1311 := by dsimp only [e5, execInstrBr]; rw [pc_setPC, hp4', wordPC_add4]
  have h30_2 : e2.getReg .x30 = BitVec.ofNat 64 STATE_BUF := by dsimp only [e2, execInstrBr]; rw [getReg_setPC, getReg_setMem, he1_30]
  have h30_4 : e4.getReg .x30 = BitVec.ofNat 64 STATE_BUF := by
    dsimp only [e4, e3, execInstrBr]; simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x30 ≠ .x29), getReg_setReg_ne _ _ _ _ (by decide : Reg.x30 ≠ .x28), h30_2]
  rw [show 6 + f' = 1 + (1 + (1 + (1 + (1 + (1 + f'))))) by omega,
      exec_step_one s e1 _ _ (fetch_unpackRecInstrs 0 (by decide) s hpc) (ord_lui s _ _),
      exec_step_one e1 e2 _ _ (fetch_unpackRecInstrs 1 (by decide) e1 hp1') (ord_sd e1 _ _ _ (by rw [he1_30]; exact hb24.2.1) (by rw [he1_30]; exact hb24.2.2)),
      exec_step_one e2 e3 _ _ (fetch_unpackRecInstrs 2 (by decide) e2 hp2') (ord_ld e2 _ _ _ (by rw [h30_2]; exact hb0.2.1) (by rw [h30_2]; exact hb0.2.2)),
      exec_step_one e3 e4 _ _ (fetch_unpackRecInstrs 3 (by decide) e3 hp3') (ord_addi e3 _ _ _),
      exec_step_one e4 e5 _ _ (fetch_unpackRecInstrs 4 (by decide) e4 hp4') (ord_sd e4 _ _ _ (by rw [h30_4]; exact hb0.2.1) (by rw [h30_4]; exact hb0.2.2)),
      exec_step_one e5 e6 _ _ (fetch_unpackRecInstrs 5 (by decide) e5 hp5') (ord_lui e5 _ _)]
  simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero,
    hcyc_rec 0 (by decide), hcyc_rec 1 (by decide), hcyc_rec 2 (by decide),
    hcyc_rec 3 (by decide), hcyc_rec 4 (by decide), hcyc_rec 5 (by decide)]

private theorem unpack_epi_from_b4 (b4 : MachineState) (hb4_pc : b4.pc = wordPC 1582) :
    ∃ t : MachineState,
      t.pc = wordPC 494 ∧
      t.mem = b4.mem ∧
      t.getReg .x1 = b4.getMem (BitVec.ofNat 64 (STATE_BUF + 24)) ∧
      (∀ reg, reg ≠ .x1 → reg ≠ .x30 → t.getReg reg = b4.getReg reg) ∧
      (∀ f', execute cimg (3 + f') b4 false =
        (do let z ← execute cimg f' t false; pure (z.charge 3 0))) := by
  have hb24 := state_buf_off_valid 24 (Or.inr (Or.inr (Or.inr rfl)))
  let x1 := execInstrBr b4 (.LUI .x30 (BitVec.ofNat 20 86))
  let x2 := execInstrBr x1 (.LD .x1 .x30 (BitVec.ofNat 12 24))
  let t := execInstrBr x2 (.JAL .x0 (BitVec.ofNat 21 2092792))
  have hx1_30 : x1.getReg .x30 = BitVec.ofNat 64 STATE_BUF := by
    dsimp only [x1, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x30 ≠ .x0)]; exact lui_86_val_rec
  have hx1_pc : x1.pc = wordPC 1583 := by dsimp only [x1, execInstrBr]; rw [pc_setPC, hb4_pc, wordPC_add4]
  have hx2_pc : x2.pc = wordPC 1584 := by dsimp only [x2, execInstrBr]; rw [pc_setPC, hx1_pc, wordPC_add4]
  have ht_pc : t.pc = wordPC 494 := by dsimp only [t, execInstrBr]; rw [pc_setPC, hx2_pc]; exact se21_rec_to_494
  have ht_mem : t.mem = b4.mem := rfl
  have ht_1 : t.getReg .x1 = b4.getMem (BitVec.ofNat 64 (STATE_BUF + 24)) := by
    have h1 : t.getReg .x1 = x2.getReg .x1 := by
      dsimp only [t, execInstrBr]; rw [getReg_setPC]; simp [MachineState.setReg, MachineState.getReg]
    rw [h1]; dsimp only [x2, execInstrBr]
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x1 ≠ .x0), hx1_30, hb24.1]; rfl
  have ht_reg : ∀ reg, reg ≠ .x1 → reg ≠ .x30 → t.getReg reg = b4.getReg reg := fun reg h1 h30 => by
    dsimp only [t, x2, x1, execInstrBr]
    rw [getReg_setPC, show ∀ (st : MachineState) v, (st.setReg .x0 v).getReg reg = st.getReg reg from fun st v => by simp [MachineState.setReg, MachineState.getReg],
        getReg_setPC, getReg_setReg_ne _ _ _ _ h1, getReg_setPC, getReg_setReg_ne _ _ _ _ h30]
  refine ⟨t, ht_pc, ht_mem, ht_1, ht_reg, ?_⟩
  intro f'
  rw [show 3 + f' = 1 + (1 + (1 + f')) by omega,
      exec_step_one b4 x1 _ _ (fetch_unpackRecInstrs 276 (by decide) b4 (by rw [hb4_pc])) (ord_lui b4 _ _),
      exec_step_one x1 x2 _ _ (fetch_unpackRecInstrs 277 (by decide) x1 (by rw [hx1_pc]))
        (ord_ld x1 _ _ _ (by rw [hx1_30]; exact hb24.2.1) (by rw [hx1_30]; exact hb24.2.2)),
      exec_step_one x2 t _ _ (fetch_unpackRecInstrs 278 (by decide) x2 (by rw [hx2_pc])) (ord_jal x2 _ _)]
  simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero,
    hcyc_rec 276 (by decide), hcyc_rec 277 (by decide), hcyc_rec 278 (by decide)]

/-- Complete `unpack_rec` execution (`ch[1306..1585)` → `wordPC 494` or `.failure`). -/
theorem unpack_rec_run_framed (s : MachineState) (posPtr pos recPtr streamBase startBit proofBase proofLen : Nat) (origX1 : Word)
    (streamBytes : List Byte) (fuel : Nat)
    (hpc : s.pc = wordPC 1306)
    (hx1 : s.getReg .x1 = origX1)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 posPtr)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 proofBase)
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 proofLen)
    (hpos : s.getMem (BitVec.ofNat 64 posPtr) = BitVec.ofNat 64 pos)
    (hrec : s.getMem (BitVec.ofNat 64 (STATE_BUF + 0)) = BitVec.ofNat 64 recPtr)
    (hxs : s.getMem (BitVec.ofNat 64 (STATE_BUF + 8)) = BitVec.ofNat 64 streamBase)
    (hxb : s.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = BitVec.ofNat 64 startBit)
    (hstream_end : proofBase + proofLen = streamBase + streamBytes.length)
    (hbytes : ∀ k < streamBytes.length, s.getByte (BitVec.ofNat 64 (streamBase + k)) = streamBytes.getD k 0)
    (hpos_al : posPtr % 8 = 0) (hpos_fit : posPtr + 8 ≤ MEM_CAP)
    (hpos_disj_rec : posPtr + 8 ≤ CheckUnpack.REC_BUF ∨ CheckUnpack.REC_BUF + 560 ≤ posPtr)
    (hpos_disj_sb : posPtr + 8 ≤ STATE_BUF ∨ STATE_BUF + 32 ≤ posPtr)
    (hrec_al : recPtr % 8 = 0) (hrec_hi : recPtr + 488 ≤ MEM_CAP)
    (hrec_disj_rec : recPtr + 488 ≤ CheckUnpack.REC_BUF ∨ CheckUnpack.REC_BUF + 560 ≤ recPtr)
    (hrec_disj_sb : recPtr + 488 ≤ STATE_BUF ∨ STATE_BUF + 32 ≤ recPtr)
    (hs_ge : STATE_BUF + 32 ≤ streamBase)
    (hend_fit : proofBase + proofLen + 8 ≤ MEM_CAP)
    (hbw_fit : startBit + 334 + 7 < 2 ^ 64)
    (hbp_le : startBit ≤ 8 * streamBytes.length) :
    let totalBound := 740
    let r := pos % 4
    let d0 := s.getMem (BitVec.ofNat 64 (recPtr + 272))
    let d1 := s.getMem (BitVec.ofNat 64 (recPtr + 280))
    let d2 := s.getMem (BitVec.ofNat 64 (recPtr + 288))
    (¬ (startBit + 334 ≤ 8 * streamBytes.length) →
      ∃ z : Execution, execute cimg (totalBound + fuel) s false = pure z ∧
        z.exit = .failure ∧ z.cycles ≤ totalBound ∧ z.oracleCalls = 0) ∧
    (startBit + 334 ≤ 8 * streamBytes.length →
      ∃ t : MachineState, ∃ cyc : Nat, cyc ≤ totalBound ∧
        t.pc = wordPC 494 ∧
        t.getReg .x1 = origX1 ∧
        t.getReg .x21 = BitVec.ofNat 64 CheckUnpack.REC_BUF ∧
        t.getMem (BitVec.ofNat 64 (STATE_BUF + 0)) = BitVec.ofNat 64 (recPtr + 488) ∧
        t.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = BitVec.ofNat 64 (startBit + 334) ∧
        (∀ p ∈ prePairs, t.getMem (BitVec.ofNat 64 (CheckUnpack.REC_BUF + p.2)) = s.getMem (BitVec.ofNat 64 (recPtr + p.1))) ∧
        (∀ p ∈ qmapPairs r, t.getMem (BitVec.ofNat 64 (CheckUnpack.REC_BUF + p.2)) = s.getMem (BitVec.ofNat 64 (recPtr + p.1))) ∧
        (∀ p ∈ bandAPairs, t.getMem (BitVec.ofNat 64 (CheckUnpack.REC_BUF + p.2)) = s.getMem (BitVec.ofNat 64 (recPtr + p.1))) ∧
        (∀ p ∈ bandBPairs, t.getMem (BitVec.ofNat 64 (CheckUnpack.REC_BUF + p.2)) = s.getMem (BitVec.ofNat 64 (recPtr + p.1))) ∧
        t.getMem (BitVec.ofNat 64 (CheckUnpack.REC_BUF + 200)) = (d0 <<< 16) >>> 16 ∧
        t.getMem (BitVec.ofNat 64 (CheckUnpack.REC_BUF + 232)) = ((d0 >>> 48) ||| (d1 <<< 16)) <<< 16 >>> 16 ∧
        t.getMem (BitVec.ofNat 64 (CheckUnpack.REC_BUF + 264)) = ((d1 >>> 32) ||| (d2 <<< 32)) <<< 16 >>> 16 ∧
        t.getMem (BitVec.ofNat 64 (CheckUnpack.REC_BUF + 296)) = d2 >>> 16 ∧
        (∀ idx, idx < 8 →
          t.getMem (BitVec.ofNat 64 (CheckUnpack.REC_BUF + 304 + 32 * idx + 24)) =
            BitVec.ofNat 64 (natOfBits (capNodeBits streamBytes (startBit + tailOffset idx) (tailW.getD idx 0)))) ∧
        (∀ reg, reg ≠ .x1 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 → reg ≠ .x12 → reg ≠ .x14 →
                reg ≠ .x21 → reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 → t.getReg reg = s.getReg reg) ∧
        (∀ a : BitVec 64, (a.toNat < CheckUnpack.REC_BUF ∨ CheckUnpack.REC_BUF + 560 ≤ a.toNat) →
                ((a.toNat < STATE_BUF ∨ STATE_BUF + 32 ≤ a.toNat) ∨ a = BitVec.ofNat 64 (STATE_BUF + 8)) → t.getMem a = s.getMem a) ∧
        execute cimg (totalBound + fuel) s false =
          (do let z ← execute cimg (fuel + (totalBound - cyc)) t false; pure (z.charge cyc 0))) := by
  intro totalBound r d0 d1 d2
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  have hb0 := state_buf_off_valid 0 (Or.inl rfl)
  have hb8 := state_buf_off_valid 8 (Or.inr (Or.inl rfl))
  have hb16 := state_buf_off_valid 16 (Or.inr (Or.inr (Or.inl rfl)))
  have hb24 := state_buf_off_valid 24 (Or.inr (Or.inr (Or.inr rfl)))
  -- Entry 0..5: factored helper (breaks let-chain)
  obtain ⟨e6, he6_pc, he6_21, he6_28, he6_sb0, he6_sb24, he6_mem, he6_reg, hpre6⟩ :=
    unpack_entry_to_e6 s recPtr origX1 hpc hx1 hrec hrec_hi
  -- Helper: CheckUnpack.REC_BUF+off ≠ STATE_BUF+sb and CheckUnpack.REC_BUF+off ≠ recPtr+so
  have hne_rec_sb : ∀ off sb, off < 560 → (sb = 0 ∨ sb = 8 ∨ sb = 16 ∨ sb = 24) →
      BitVec.ofNat 64 (CheckUnpack.REC_BUF + off) ≠ BitVec.ofNat 64 (STATE_BUF + sb) := by
    intro off sb h1 h2 heq; have := congrArg BitVec.toNat heq
    rcases h2 with rfl|rfl|rfl|rfl <;> (rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold CheckUnpack.REC_BUF; omega), Nat.mod_eq_of_lt (by unfold STATE_BUF; norm_num)] at this; unfold CheckUnpack.REC_BUF STATE_BUF at this; omega)
  have hne_rec_src : ∀ off so, off < 560 → so < 488 →
      BitVec.ofNat 64 (CheckUnpack.REC_BUF + off) ≠ BitVec.ofNat 64 (recPtr + so) := by
    intro off so h1 h2 heq; have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold CheckUnpack.REC_BUF; omega), Nat.mod_eq_of_lt (by omega)] at this
    rcases hrec_disj_rec with hd | hd <;> omega
  have hne_src_sb : ∀ so sb, so < 488 → (sb = 0 ∨ sb = 8 ∨ sb = 16 ∨ sb = 24) →
      BitVec.ofNat 64 (recPtr + so) ≠ BitVec.ofNat 64 (STATE_BUF + sb) := by
    intro so sb h1 h2 heq; have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by unfold STATE_BUF; rcases h2 with rfl|rfl|rfl|rfl <;> omega)] at this
    rcases hrec_disj_sb with hd | hd <;> rcases h2 with rfl|rfl|rfl|rfl <;> omega
  -- 6..23: prePairs (18 cycles)
  obtain ⟨p1, hp1_pc, hp1_eq, hp1_fr, hp1_reg, hp1_run⟩ :=
    copy_pairs_run_nd e6 6 recPtr prePairs (716 + fuel) (by decide) unpack_fetch_prePairs
      (by rw [he6_pc]) he6_28 he6_21 hrec_al hrec_hi hrec_disj_rec (by decide) (by decide)
  -- 24..165: qmap_dispatch_run (≤ 43 cycles)
  have hne_pos_sb : ∀ sb, (sb = 0 ∨ sb = 24) → BitVec.ofNat 64 posPtr ≠ BitVec.ofNat 64 (STATE_BUF + sb) := by
    intro sb hsb heq; have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by unfold STATE_BUF; rcases hsb with rfl|rfl <;> omega)] at this
    rcases hpos_disj_sb with hd | hd <;> rcases hsb with rfl|rfl <;> omega
  have hne_pos_rec : ∀ off, off < 560 → BitVec.ofNat 64 posPtr ≠ BitVec.ofNat 64 (CheckUnpack.REC_BUF + off) := by
    intro off hoff heq; have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by unfold CheckUnpack.REC_BUF; omega)] at this
    rcases hpos_disj_rec with hd | hd <;> omega
  have hp1_x8 : p1.getReg .x8 = BitVec.ofNat 64 posPtr :=
    (hp1_reg .x8 (by decide)).trans ((he6_reg .x8 (by decide) (by decide) (by decide) (by decide)).trans hx8)
  have hp1_pos : p1.getMem (BitVec.ofNat 64 posPtr) = BitVec.ofNat 64 pos := by
    rw [hp1_fr _ (fun p hp => hne_pos_rec p.2 (by exact (by decide : ∀ q ∈ prePairs, q.2 < 560) p hp)),
        he6_mem _ (hne_pos_sb 0 (Or.inl rfl)) (hne_pos_sb 24 (Or.inr rfl))]
    exact hpos
  have hp1_x28 : p1.getReg .x28 = BitVec.ofNat 64 recPtr := (hp1_reg .x28 (by decide)).trans he6_28
  have hp1_x21 : p1.getReg .x21 = BitVec.ofNat 64 CheckUnpack.REC_BUF := (hp1_reg .x21 (by decide)).trans he6_21
  have hp1_pc' : p1.pc = wordPC 1330 := by rw [hp1_pc]; congr 1
  obtain ⟨q, cq, hcq, hq_pc, hq_eq, hq_fr, hq_reg, hq_run⟩ :=
    qmap_dispatch_run p1 posPtr pos recPtr (673 + fuel) hp1_pc' hp1_x8 hp1_pos hp1_x28 hp1_x21
      hpos_al hpos_fit hrec_al hrec_hi hrec_disj_rec
  -- 166..183: bandAPairs (18 cycles)
  have hq_x28 : q.getReg .x28 = BitVec.ofNat 64 recPtr := (hq_reg .x28 (by decide) (by decide) (by decide)).trans hp1_x28
  have hq_x21 : q.getReg .x21 = BitVec.ofNat 64 CheckUnpack.REC_BUF := (hq_reg .x21 (by decide) (by decide) (by decide)).trans hp1_x21
  obtain ⟨b1, hb1_pc, hb1_eq, hb1_fr, hb1_reg, hb1_run⟩ :=
    copy_pairs_run_nd q 166 recPtr bandAPairs (655 + fuel + (43 - cq)) (by decide) unpack_fetch_bandAPairs
      (by rw [hq_pc]) hq_x28 hq_x21 hrec_al hrec_hi hrec_disj_rec (by decide) (by decide)
  -- 184..203: bandA_tails_run (20 cycles)
  have hb1_x28 : b1.getReg .x28 = BitVec.ofNat 64 recPtr := (hb1_reg .x28 (by decide)).trans hq_x28
  have hb1_x21 : b1.getReg .x21 = BitVec.ofNat 64 CheckUnpack.REC_BUF := (hb1_reg .x21 (by decide)).trans hq_x21
  have hb1_pc' : b1.pc = wordPC 1490 := by rw [hb1_pc]; congr 1
  obtain ⟨b2, hb2_pc, hb2_t0, hb2_t1, hb2_t2, hb2_t3, hb2_fr, hb2_reg, hb2_run⟩ :=
    bandA_tails_run b1 recPtr (635 + fuel + (43 - cq)) hb1_pc' hb1_x28 hb1_x21 hrec_al hrec_hi hrec_disj_rec
  -- 204..251: bandBPairs (48 cycles)
  have hb2_x28 : b2.getReg .x28 = BitVec.ofNat 64 recPtr := (hb2_reg .x28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hb1_x28
  have hb2_x21 : b2.getReg .x21 = BitVec.ofNat 64 CheckUnpack.REC_BUF := (hb2_reg .x21 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hb1_x21
  obtain ⟨b3, hb3_pc, hb3_eq, hb3_fr, hb3_reg, hb3_run⟩ :=
    copy_pairs_run_nd b2 204 recPtr bandBPairs (587 + fuel + (43 - cq)) (by decide) unpack_fetch_bandBPairs
      (by rw [hb2_pc]) hb2_x28 hb2_x21 hrec_al hrec_hi hrec_disj_rec (by decide) (by decide)
  -- Helper: frame back to e6 / s for all non-clobbered addresses
  have hne_rec_rec : ∀ a b, a < 560 → b < 560 → a ≠ b →
      BitVec.ofNat 64 (CheckUnpack.REC_BUF + a) ≠ BitVec.ofNat 64 (CheckUnpack.REC_BUF + b) := by
    intro a b ha hb hne heq; have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold CheckUnpack.REC_BUF; omega), Nat.mod_eq_of_lt (by unfold CheckUnpack.REC_BUF; omega)] at this; omega
  have hdisj_bandA_tail : ∀ off, (off = 200 ∨ off = 232 ∨ off = 264 ∨ off = 296) →
      ∀ p ∈ bandBPairs, BitVec.ofNat 64 (CheckUnpack.REC_BUF + off) ≠ BitVec.ofNat 64 (CheckUnpack.REC_BUF + p.2) := by
    intro off hoff p hp; apply hne_rec_rec <;> rcases hoff with rfl|rfl|rfl|rfl <;> (try omega) <;> revert p hp <;> decide
  have hdisj_pre_q : ∀ p ∈ prePairs, ∀ q' ∈ qmapPairs r,
      BitVec.ofNat 64 (CheckUnpack.REC_BUF + p.2) ≠ BitVec.ofNat 64 (CheckUnpack.REC_BUF + q'.2) := by
    have hr4 : r < 4 := Nat.mod_lt _ (by decide)
    intro p hp q' hq'; have h1 : ∀ x ∈ prePairs, x.2 < 560 := by decide
    have h2 : ∀ x ∈ qmapPairs r, x.2 < 560 := by interval_cases r <;> decide
    have h3 : p.2 ≠ q'.2 := by
      have hall : ∀ x ∈ prePairs, ∀ y ∈ qmapPairs r, x.2 ≠ y.2 := by interval_cases r <;> decide
      exact hall p hp q' hq'
    exact hne_rec_rec _ _ (h1 p hp) (h2 q' hq') h3
  have hdisj_pre_bA : ∀ p ∈ prePairs, ∀ q' ∈ bandAPairs,
      BitVec.ofNat 64 (CheckUnpack.REC_BUF + p.2) ≠ BitVec.ofNat 64 (CheckUnpack.REC_BUF + q'.2) := by
    intro p hp q' hq'
    have h1 : ∀ x ∈ prePairs, x.2 < 560 := by decide
    have h2 : ∀ x ∈ bandAPairs, x.2 < 560 := by decide
    have h3 : ∀ x ∈ prePairs, ∀ y ∈ bandAPairs, x.2 ≠ y.2 := by decide
    exact hne_rec_rec _ _ (h1 p hp) (h2 q' hq') (h3 p hp q' hq')
  have hdisj_pre_t : ∀ p ∈ prePairs, ∀ off, (off = 200 ∨ off = 232 ∨ off = 264 ∨ off = 296) →
      BitVec.ofNat 64 (CheckUnpack.REC_BUF + p.2) ≠ BitVec.ofNat 64 (CheckUnpack.REC_BUF + off) := by
    intro p hp off hoff; apply hne_rec_rec <;> rcases hoff with rfl|rfl|rfl|rfl <;> (try omega) <;> revert p hp <;> decide
  have hdisj_pre_bB : ∀ p ∈ prePairs, ∀ q' ∈ bandBPairs,
      BitVec.ofNat 64 (CheckUnpack.REC_BUF + p.2) ≠ BitVec.ofNat 64 (CheckUnpack.REC_BUF + q'.2) := by
    intro p hp q' hq'
    have h1 : ∀ x ∈ prePairs, x.2 < 560 := by decide
    have h2 : ∀ x ∈ bandBPairs, x.2 < 560 := by decide
    have h3 : ∀ x ∈ prePairs, ∀ y ∈ bandBPairs, x.2 ≠ y.2 := by decide
    exact hne_rec_rec _ _ (h1 p hp) (h2 q' hq') (h3 p hp q' hq')
  have hdisj_q_bA : ∀ p ∈ qmapPairs r, ∀ q' ∈ bandAPairs,
      BitVec.ofNat 64 (CheckUnpack.REC_BUF + p.2) ≠ BitVec.ofNat 64 (CheckUnpack.REC_BUF + q'.2) := by
    have hr4 : r < 4 := Nat.mod_lt _ (by decide)
    intro p hp q' hq'; have h1 : ∀ x ∈ qmapPairs r, x.2 < 560 := by interval_cases r <;> decide
    have h2 : ∀ x ∈ bandAPairs, x.2 < 560 := by decide
    have h3 : p.2 ≠ q'.2 := by
      have hall : ∀ x ∈ qmapPairs r, ∀ y ∈ bandAPairs, x.2 ≠ y.2 := by interval_cases r <;> decide
      exact hall p hp q' hq'
    exact hne_rec_rec _ _ (h1 p hp) (h2 q' hq') h3
  have hdisj_q_t : ∀ p ∈ qmapPairs r, ∀ off, (off = 200 ∨ off = 232 ∨ off = 264 ∨ off = 296) →
      BitVec.ofNat 64 (CheckUnpack.REC_BUF + p.2) ≠ BitVec.ofNat 64 (CheckUnpack.REC_BUF + off) := by
    have hr4 : r < 4 := Nat.mod_lt _ (by decide)
    intro p hp off hoff; apply hne_rec_rec <;> rcases hoff with rfl|rfl|rfl|rfl <;> (try omega) <;> interval_cases r <;> revert p hp <;> decide
  have hdisj_q_bB : ∀ p ∈ qmapPairs r, ∀ q' ∈ bandBPairs,
      BitVec.ofNat 64 (CheckUnpack.REC_BUF + p.2) ≠ BitVec.ofNat 64 (CheckUnpack.REC_BUF + q'.2) := by
    have hr4 : r < 4 := Nat.mod_lt _ (by decide)
    intro p hp q' hq'; have h1 : ∀ x ∈ qmapPairs r, x.2 < 560 := by interval_cases r <;> decide
    have h2 : ∀ x ∈ bandBPairs, x.2 < 560 := by decide
    have h3 : p.2 ≠ q'.2 := by
      have hall : ∀ x ∈ qmapPairs r, ∀ y ∈ bandBPairs, x.2 ≠ y.2 := by interval_cases r <;> decide
      exact hall p hp q' hq'
    exact hne_rec_rec _ _ (h1 p hp) (h2 q' hq') h3
  have hdisj_bA_t : ∀ p ∈ bandAPairs, ∀ off, (off = 200 ∨ off = 232 ∨ off = 264 ∨ off = 296) →
      BitVec.ofNat 64 (CheckUnpack.REC_BUF + p.2) ≠ BitVec.ofNat 64 (CheckUnpack.REC_BUF + off) := by
    intro p hp off hoff; apply hne_rec_rec <;> rcases hoff with rfl|rfl|rfl|rfl <;> (try omega) <;> revert p hp <;> decide
  have hdisj_bA_bB : ∀ p ∈ bandAPairs, ∀ q' ∈ bandBPairs,
      BitVec.ofNat 64 (CheckUnpack.REC_BUF + p.2) ≠ BitVec.ofNat 64 (CheckUnpack.REC_BUF + q'.2) := by
    intro p hp q' hq'
    have h1 : ∀ x ∈ bandAPairs, x.2 < 560 := by decide
    have h2 : ∀ x ∈ bandBPairs, x.2 < 560 := by decide
    have h3 : ∀ x ∈ bandAPairs, ∀ y ∈ bandBPairs, x.2 ≠ y.2 := by decide
    exact hne_rec_rec _ _ (h1 p hp) (h2 q' hq') (h3 p hp q' hq')
  have hpre_snd : ∀ x ∈ prePairs, x.2 < 560 := by decide
  have hbandA_snd : ∀ x ∈ bandAPairs, x.2 < 560 := by decide
  have hbandB_snd : ∀ x ∈ bandBPairs, x.2 < 560 := by decide
  have hqmap_snd : ∀ x ∈ qmapPairs r, x.2 < 560 := by
    have hr4 : r < 4 := Nat.mod_lt _ (by decide)
    interval_cases r <;> decide
  have hqmap_fst : ∀ x ∈ qmapPairs r, x.1 < 488 := by
    have hr4 : r < 4 := Nat.mod_lt _ (by decide)
    interval_cases r <;> decide
  have hb3_frame_out : ∀ a, (∀ off, off < 560 → a ≠ BitVec.ofNat 64 (CheckUnpack.REC_BUF + off)) →
      b3.getMem a = e6.getMem a := by
    intro a ha
    rw [hb3_fr a (fun p hp => ha p.2 (hbandB_snd p hp)),
        hb2_fr a (ha 200 (by decide)) (ha 232 (by decide)) (ha 264 (by decide)) (ha 296 (by decide)),
        hb1_fr a (fun p hp => ha p.2 (hbandA_snd p hp)),
        hq_fr a (fun p hp => ha p.2 (hqmap_snd p hp)),
        hp1_fr a (fun p hp => ha p.2 (hpre_snd p hp))]
  have hb3_src : ∀ so, so < 488 → b3.getMem (BitVec.ofNat 64 (recPtr + so)) = s.getMem (BitVec.ofNat 64 (recPtr + so)) := by
    intro so hso
    rw [hb3_frame_out _ (fun off hoff => (hne_rec_src off so hoff hso).symm),
        he6_mem _ (hne_src_sb so 0 hso (Or.inl rfl)) (hne_src_sb so 24 hso (Or.inr (Or.inr (Or.inr rfl))))]
  have hrec_ge : CheckUnpack.REC_BUF + 560 ≤ streamBase := by
    have : CheckUnpack.REC_BUF + 560 ≤ STATE_BUF + 32 := by decide
    omega
  have hb3_bytes : ∀ k < streamBytes.length, b3.getByte (BitVec.ofNat 64 (streamBase + k)) = streamBytes.getD k 0 := by
    intro k hk; unfold MachineState.getByte
    have hsb_fit : streamBase + k < 2 ^ 64 := by rw [hmc] at hend_fit; omega
    have hgap : CheckUnpack.REC_BUF + 568 ≤ STATE_BUF + 32 := by decide
    have hge_rec : ∀ off, off < 560 → alignToDword (BitVec.ofNat 64 (streamBase + k)) ≠ BitVec.ofNat 64 (CheckUnpack.REC_BUF + off) := by
      intro off hoff heq
      have h1 := congrArg BitVec.toNat heq
      rw [alignToDword_ofNat_lt _ hsb_fit, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1
      rw [Nat.mod_eq_of_lt (show (streamBase + k) - (streamBase + k) % 8 < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show CheckUnpack.REC_BUF + off < 2 ^ 64 by unfold CheckUnpack.REC_BUF; omega)] at h1
      unfold CheckUnpack.REC_BUF STATE_BUF at *; omega
    have hge_sb : ∀ sb, (sb = 0 ∨ sb = 24) → alignToDword (BitVec.ofNat 64 (streamBase + k)) ≠ BitVec.ofNat 64 (STATE_BUF + sb) :=
      fun sb hsb => alignToDword_ne_of_ge (streamBase + k) (STATE_BUF + sb) hsb_fit
        (by rcases hsb with rfl|rfl <;> omega)
        (by unfold STATE_BUF; rcases hsb with rfl|rfl <;> omega)
    rw [hb3_frame_out _ hge_rec, he6_mem _ (hge_sb 0 (Or.inl rfl)) (hge_sb 24 (Or.inr rfl))]
    exact hbytes k hk
  have hb3_reg_all : ∀ reg, reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 → reg ≠ .x12 →
      reg ≠ .x21 → reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 → b3.getReg reg = s.getReg reg := by
    intro reg h6 h7 h10 h12 h21 h28 h29 h30 h31
    exact (hb3_reg reg h31).trans ((hb2_reg reg h7 h10 h12 h29 h31).trans
      ((hb1_reg reg h31).trans ((hq_reg reg h6 h7 h31).trans
        ((hp1_reg reg h31).trans (he6_reg reg h21 h28 h29 h30)))))
  have hb3_pc' : b3.pc = wordPC (1558 + 3 * 0) := by rw [hb3_pc]; congr 1
  have hpre_b3 : execute cimg (153 + (587 + fuel)) s false =
      (do let z ← execute cimg (587 + fuel + (43 - cq)) b3 false; pure (z.charge (6 + 18 + cq + 18 + 20 + 48) 0)) := by
    have hplen : prePairs.length = 9 := by decide
    have halen : bandAPairs.length = 9 := by decide
    have hblen : bandBPairs.length = 24 := by decide
    rw [show 153 + (587 + fuel) = 6 + (2 * prePairs.length + (716 + fuel)) by omega,
        hpre6 _, hp1_run,
        show 716 + fuel = 43 + (673 + fuel) by omega, hq_run,
        show 673 + fuel + (43 - cq) = 2 * bandAPairs.length + (655 + fuel + (43 - cq)) by omega, hb1_run,
        show 655 + fuel + (43 - cq) = 20 + (635 + fuel + (43 - cq)) by omega, hb2_run,
        show 635 + fuel + (43 - cq) = 2 * bandBPairs.length + (587 + fuel + (43 - cq)) by omega, hb3_run]
    simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero]
    congr 1; funext z; cases z; simp [Execution.charge]; omega
  -- 252..275: bandB_tails_loop (8 * 73 = 584 cycles max)
  have hne_sb_8_0 : BitVec.ofNat 64 (STATE_BUF + 8) ≠ BitVec.ofNat 64 (STATE_BUF + 0) := by
    intro heq; have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; unfold STATE_BUF at this; norm_num at this
  have hne_sb_8_24 : BitVec.ofNat 64 (STATE_BUF + 8) ≠ BitVec.ofNat 64 (STATE_BUF + 24) := by
    intro heq; have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; unfold STATE_BUF at this; norm_num at this
  have hne_sb_16_0 : BitVec.ofNat 64 (STATE_BUF + 16) ≠ BitVec.ofNat 64 (STATE_BUF + 0) := by
    intro heq; have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; unfold STATE_BUF at this; norm_num at this
  have hne_sb_16_24 : BitVec.ofNat 64 (STATE_BUF + 16) ≠ BitVec.ofNat 64 (STATE_BUF + 24) := by
    intro heq; have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; unfold STATE_BUF at this; norm_num at this
  have hne_sb_24_16 : BitVec.ofNat 64 (STATE_BUF + 24) ≠ BitVec.ofNat 64 (STATE_BUF + 16) := hne_sb_16_24.symm
  have hne_sb_0_16 : BitVec.ofNat 64 (STATE_BUF + 0) ≠ BitVec.ofNat 64 (STATE_BUF + 16) := hne_sb_16_0.symm
  have hb3_xs : b3.getMem (BitVec.ofNat 64 (STATE_BUF + 8)) = BitVec.ofNat 64 streamBase := by
    rw [hb3_frame_out _ (fun off hoff => (hne_rec_sb off 8 hoff (Or.inr (Or.inl rfl))).symm),
        he6_mem _ hne_sb_8_0 hne_sb_8_24]
    exact hxs
  have hb3_xb : b3.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = BitVec.ofNat 64 (startBit + tailOffset 0) := by
    rw [hb3_frame_out _ (fun off hoff => (hne_rec_sb off 16 hoff (Or.inr (Or.inr (Or.inl rfl)))).symm),
        he6_mem _ hne_sb_16_0 hne_sb_16_24]
    simpa [tailOffset] using hxb
  have hb3_x21 : b3.getReg .x21 = BitVec.ofNat 64 CheckUnpack.REC_BUF := (hb3_reg .x21 (by decide)).trans hb2_x21
  have hbb := bandB_tails_loop b3 0 streamBase startBit proofBase proofLen streamBytes (3 + fuel + (43 - cq))
    (by decide) hb3_pc' hb3_x21
    ((hb3_reg_all .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx15)
    ((hb3_reg_all .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx17)
    hb3_xs hb3_xb hstream_end hb3_bytes hs_ge hend_fit hbw_fit (by simpa [tailOffset] using hbp_le)
  -- Split failure vs success
  constructor
  · intro hbad
    obtain ⟨zf, hzf, hze, hzc, hzo⟩ := hbb.1 hbad
    refine ⟨zf.charge (6 + 18 + cq + 18 + 20 + 48) 0, ?_, hze, by dsimp only [Execution.charge]; omega, by dsimp only [Execution.charge]; omega⟩
    rw [show totalBound + fuel = 153 + (587 + fuel) by omega, hpre_b3,
        show 587 + fuel + (43 - cq) = 73 * (8 - 0) + (3 + fuel + (43 - cq)) by omega, hzf]
    simp only [pure_bind]
  · intro hok
    obtain ⟨b4, c4, hc4, hb4_pc, hb4_xb, hb4_tails, hb4_fr, hb4_reg, hb4_run⟩ := hbb.2 hok
    -- Exit 276..278: factored helper (breaks let-chain)
    obtain ⟨t, ht_pc, ht_mem, ht_1_raw, ht_reg_raw, hrun_epi⟩ := unpack_epi_from_b4 b4 hb4_pc
    have hdisj_tail_mem : ∀ off, off < 560 →
        (∀ idx, idx < 8 → off ≠ 304 + 32 * idx + 24) →
        t.getMem (BitVec.ofNat 64 (CheckUnpack.REC_BUF + off)) = b3.getMem (BitVec.ofNat 64 (CheckUnpack.REC_BUF + off)) := by
      intro off hoff hne
      have : t.getMem (BitVec.ofNat 64 (CheckUnpack.REC_BUF + off)) = b4.getMem (BitVec.ofNat 64 (CheckUnpack.REC_BUF + off)) := by simp [MachineState.getMem, ht_mem]
      rw [this, hb4_fr _ (hne_rec_sb off 16 hoff (Or.inr (Or.inr (Or.inl rfl))))
        (fun idx _ hlt heq => hne idx hlt (by
          have := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold CheckUnpack.REC_BUF; omega), Nat.mod_eq_of_lt (by unfold CheckUnpack.REC_BUF; omega)] at this
          omega))]
    have hnot_b4_tail : ∀ idx, idx < 8 →
        BitVec.ofNat 64 (STATE_BUF + 24) ≠ BitVec.ofNat 64 (CheckUnpack.REC_BUF + (304 + 32 * idx + 24)) :=
      fun idx hlt => (hne_rec_sb (304 + 32 * idx + 24) 24 (by omega) (Or.inr (Or.inr (Or.inr rfl)))).symm
    have htail_val_all : ∀ off, (off = 200 ∨ off = 232 ∨ off = 264 ∨ off = 296) →
        t.getMem (BitVec.ofNat 64 (CheckUnpack.REC_BUF + off)) = b2.getMem (BitVec.ofNat 64 (CheckUnpack.REC_BUF + off)) := by
      intro off hoff
      rw [hdisj_tail_mem off (by rcases hoff with rfl|rfl|rfl|rfl <;> omega) (fun idx hlt => by rcases hoff with rfl|rfl|rfl|rfl <;> omega),
          hb3_fr _ (hdisj_bandA_tail off hoff)]
    refine ⟨t, 110 + cq + c4 + 3, by omega, ht_pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ht_1_raw,
          hb4_fr _ hne_sb_24_16 (fun idx _ hlt => by
            intro heq; have := congrArg BitVec.toNat heq
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold STATE_BUF; norm_num),
                Nat.mod_eq_of_lt (by unfold CheckUnpack.REC_BUF; omega)] at this
            unfold STATE_BUF CheckUnpack.REC_BUF at this; omega),
          hb3_frame_out _ (fun off hoff => (hne_rec_sb off 24 hoff (Or.inr (Or.inr (Or.inr rfl)))).symm),
          he6_sb24]
    · rw [ht_reg_raw .x21 (by decide) (by decide),
          hb4_reg .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb3_x21]
    · have : t.getMem (BitVec.ofNat 64 (STATE_BUF + 0)) = b4.getMem (BitVec.ofNat 64 (STATE_BUF + 0)) := by simp [MachineState.getMem, ht_mem]
      rw [this, hb4_fr _ hne_sb_0_16
            (fun idx _ hlt => by
              intro heq; have := congrArg BitVec.toNat heq
              rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold STATE_BUF; norm_num),
                  Nat.mod_eq_of_lt (by unfold CheckUnpack.REC_BUF; omega)] at this
              unfold STATE_BUF CheckUnpack.REC_BUF at this; omega),
          hb3_frame_out _ (fun off hoff => (hne_rec_sb off 0 hoff (Or.inl rfl)).symm), he6_sb0]
    · have : t.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = b4.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) := by simp [MachineState.getMem, ht_mem]
      rw [this, hb4_xb]
    · intro p hp
      have hp_ok : ∀ q ∈ prePairs, q.2 < 560 ∧ ∀ idx < 8, q.2 ≠ 304 + 32 * idx + 24 := by decide
      have hp_src : ∀ q ∈ prePairs, q.1 < 488 := by decide
      rw [hdisj_tail_mem p.2 (hp_ok p hp).1 (hp_ok p hp).2,
          hb3_fr _ (hdisj_pre_bB p hp), hb2_fr _ (hdisj_pre_t p hp 200 (by simp)) (hdisj_pre_t p hp 232 (by simp)) (hdisj_pre_t p hp 264 (by simp)) (hdisj_pre_t p hp 296 (by simp)),
          hb1_fr _ (hdisj_pre_bA p hp), hq_fr _ (hdisj_pre_q p hp), hp1_eq p hp,
          he6_mem _ (hne_src_sb p.1 0 (hp_src p hp) (Or.inl rfl))
                    (hne_src_sb p.1 24 (hp_src p hp) (Or.inr (Or.inr (Or.inr rfl))))]
    · intro p hp
      have hr4 : r < 4 := Nat.mod_lt _ (by decide)
      have hp_ok : p.2 < 560 ∧ ∀ idx < 8, p.2 ≠ 304 + 32 * idx + 24 := by
        have hall : ∀ q ∈ qmapPairs r, q.2 < 560 ∧ ∀ idx < 8, q.2 ≠ 304 + 32 * idx + 24 := by
          interval_cases r <;> decide
        exact hall p hp
      have hp_src : p.1 < 488 := hqmap_fst p hp
      rw [hdisj_tail_mem p.2 hp_ok.1 hp_ok.2,
          hb3_fr _ (hdisj_q_bB p hp), hb2_fr _ (hdisj_q_t p hp 200 (by simp)) (hdisj_q_t p hp 232 (by simp)) (hdisj_q_t p hp 264 (by simp)) (hdisj_q_t p hp 296 (by simp)),
          hb1_fr _ (hdisj_q_bA p hp), hq_eq p hp,
          hp1_fr _ (fun q' hq' => (hne_rec_src q'.2 p.1 (hpre_snd q' hq') hp_src).symm),
          he6_mem _ (hne_src_sb p.1 0 hp_src (Or.inl rfl)) (hne_src_sb p.1 24 hp_src (Or.inr (Or.inr (Or.inr rfl))))]
    · intro p hp
      have hp_ok : ∀ q ∈ bandAPairs, q.2 < 560 ∧ ∀ idx < 8, q.2 ≠ 304 + 32 * idx + 24 := by decide
      have hp_src : ∀ q ∈ bandAPairs, q.1 < 488 := by decide
      rw [hdisj_tail_mem p.2 (hp_ok p hp).1 (hp_ok p hp).2,
          hb3_fr _ (hdisj_bA_bB p hp), hb2_fr _ (hdisj_bA_t p hp 200 (by simp)) (hdisj_bA_t p hp 232 (by simp)) (hdisj_bA_t p hp 264 (by simp)) (hdisj_bA_t p hp 296 (by simp)),
          hb1_eq p hp, hq_fr _ (fun q' hq' => (hne_rec_src q'.2 p.1 (hqmap_snd q' hq') (hp_src p hp)).symm),
          hp1_fr _ (fun q' hq' => (hne_rec_src q'.2 p.1 (hpre_snd q' hq') (hp_src p hp)).symm),
          he6_mem _ (hne_src_sb p.1 0 (hp_src p hp) (Or.inl rfl)) (hne_src_sb p.1 24 (hp_src p hp) (Or.inr (Or.inr (Or.inr rfl))))]
    · intro p hp
      have hp_ok : ∀ q ∈ bandBPairs, q.2 < 560 ∧ ∀ idx < 8, q.2 ≠ 304 + 32 * idx + 24 := by decide
      have hp_src : ∀ q ∈ bandBPairs, q.1 < 488 := by decide
      rw [hdisj_tail_mem p.2 (hp_ok p hp).1 (hp_ok p hp).2, hb3_eq p hp,
          hb2_fr _ (hne_rec_src 200 p.1 (by decide) (hp_src p hp)).symm (hne_rec_src 232 p.1 (by decide) (hp_src p hp)).symm
                   (hne_rec_src 264 p.1 (by decide) (hp_src p hp)).symm (hne_rec_src 296 p.1 (by decide) (hp_src p hp)).symm,
          hb1_fr _ (fun q' hq' => (hne_rec_src q'.2 p.1 (hbandA_snd q' hq') (hp_src p hp)).symm),
          hq_fr _ (fun q' hq' => (hne_rec_src q'.2 p.1 (hqmap_snd q' hq') (hp_src p hp)).symm),
          hp1_fr _ (fun q' hq' => (hne_rec_src q'.2 p.1 (hpre_snd q' hq') (hp_src p hp)).symm),
          he6_mem _ (hne_src_sb p.1 0 (hp_src p hp) (Or.inl rfl)) (hne_src_sb p.1 24 (hp_src p hp) (Or.inr (Or.inr (Or.inr rfl))))]
    · rw [htail_val_all 200 (by simp), hb2_t0,
          hb1_fr _ (fun q' hq' => (hne_rec_src q'.2 272 (hbandA_snd q' hq') (by decide)).symm),
          hq_fr _ (fun q' hq' => (hne_rec_src q'.2 272 (hqmap_snd q' hq') (by decide)).symm),
          hp1_fr _ (fun q' hq' => (hne_rec_src q'.2 272 (hpre_snd q' hq') (by decide)).symm),
          he6_mem _ (hne_src_sb 272 0 (by decide) (Or.inl rfl)) (hne_src_sb 272 24 (by decide) (Or.inr (Or.inr (Or.inr rfl))))]
    · rw [htail_val_all 232 (by simp), hb2_t1]
      have hsrc : ∀ so, so < 488 → b1.getMem (BitVec.ofNat 64 (recPtr + so)) = s.getMem (BitVec.ofNat 64 (recPtr + so)) := fun so hso => by
        rw [hb1_fr _ (fun q' hq' => (hne_rec_src q'.2 so (hbandA_snd q' hq') hso).symm),
            hq_fr _ (fun q' hq' => (hne_rec_src q'.2 so (hqmap_snd q' hq') hso).symm),
            hp1_fr _ (fun q' hq' => (hne_rec_src q'.2 so (hpre_snd q' hq') hso).symm),
            he6_mem _ (hne_src_sb so 0 hso (Or.inl rfl)) (hne_src_sb so 24 hso (Or.inr (Or.inr (Or.inr rfl))))]
      rw [hsrc 272 (by decide), hsrc 280 (by decide)]
    · rw [htail_val_all 264 (by simp), hb2_t2]
      have hsrc : ∀ so, so < 488 → b1.getMem (BitVec.ofNat 64 (recPtr + so)) = s.getMem (BitVec.ofNat 64 (recPtr + so)) := fun so hso => by
        rw [hb1_fr _ (fun q' hq' => (hne_rec_src q'.2 so (hbandA_snd q' hq') hso).symm),
            hq_fr _ (fun q' hq' => (hne_rec_src q'.2 so (hqmap_snd q' hq') hso).symm),
            hp1_fr _ (fun q' hq' => (hne_rec_src q'.2 so (hpre_snd q' hq') hso).symm),
            he6_mem _ (hne_src_sb so 0 hso (Or.inl rfl)) (hne_src_sb so 24 hso (Or.inr (Or.inr (Or.inr rfl))))]
      rw [hsrc 280 (by decide), hsrc 288 (by decide)]
    · rw [htail_val_all 296 (by simp), hb2_t3,
          hb1_fr _ (fun q' hq' => (hne_rec_src q'.2 288 (hbandA_snd q' hq') (by decide)).symm),
          hq_fr _ (fun q' hq' => (hne_rec_src q'.2 288 (hqmap_snd q' hq') (by decide)).symm),
          hp1_fr _ (fun q' hq' => (hne_rec_src q'.2 288 (hpre_snd q' hq') (by decide)).symm),
          he6_mem _ (hne_src_sb 288 0 (by decide) (Or.inl rfl)) (hne_src_sb 288 24 (by decide) (Or.inr (Or.inr (Or.inr rfl))))]
    · intro idx hidx
      have : t.getMem (BitVec.ofNat 64 (CheckUnpack.REC_BUF + 304 + 32 * idx + 24)) = b4.getMem (BitVec.ofNat 64 (CheckUnpack.REC_BUF + 304 + 32 * idx + 24)) := by simp [MachineState.getMem, ht_mem]
      rw [this]; exact hb4_tails idx (Nat.zero_le _) hidx
    · intro reg h1 h6 h7 h10 h12 h14 h21 h28 h29 h30 h31
      rw [ht_reg_raw reg h1 h30, hb4_reg reg h1 h7 h10 h12 h14 h28 h29 h30 h31, hb3_reg_all reg h6 h7 h10 h12 h21 h28 h29 h30 h31]
    · constructor
      · intro a ha_rec ha_sb
        have hne_r : ∀ off, off < 560 → a ≠ BitVec.ofNat 64 (CheckUnpack.REC_BUF + off) := fun off hoff heq => by
          have := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold CheckUnpack.REC_BUF; omega)] at this
          rcases ha_rec with h | h <;> omega
        have hne_s : ∀ off, (off = 0 ∨ off = 16 ∨ off = 24) → a ≠ BitVec.ofNat 64 (STATE_BUF + off) := fun off hoff heq => by
          have := congrArg BitVec.toNat heq
          rcases hoff with rfl | rfl | rfl <;>
          (rcases ha_sb with (h | h) | rfl
           · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold STATE_BUF; omega)] at this; unfold STATE_BUF at *; omega
           · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold STATE_BUF; omega)] at this; unfold STATE_BUF at *; omega
           · rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold STATE_BUF; omega), Nat.mod_eq_of_lt (by unfold STATE_BUF; omega)] at this; unfold STATE_BUF at *; omega)
        have htm : t.getMem a = b4.getMem a := by simp [MachineState.getMem, ht_mem]
        rw [htm,
            hb4_fr a (hne_s 16 (Or.inr (Or.inl rfl))) (fun idx _ hlt => by simpa only [Nat.add_assoc] using hne_r (304 + 32 * idx + 24) (by omega)),
            hb3_frame_out a hne_r,
            he6_mem a (hne_s 0 (Or.inl rfl)) (hne_s 24 (Or.inr (Or.inr rfl)))]
      · rw [show totalBound + fuel = 153 + (587 + fuel) by omega, hpre_b3,
            show 587 + fuel + (43 - cq) = 73 * (8 - 0) + (3 + fuel + (43 - cq)) by omega, hb4_run,
            show 3 + fuel + (43 - cq) + (73 * (8 - 0) - c4) = 3 + (fuel + (totalBound - (110 + cq + c4 + 3))) by omega,
            hrun_epi _]
        simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero]
        congr 1; funext z; cases z; simp [Execution.charge]; omega

end CommitGolfCandidate.W64C7.CheckLoop
