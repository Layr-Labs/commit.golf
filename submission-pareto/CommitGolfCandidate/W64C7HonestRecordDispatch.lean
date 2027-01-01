import CommitGolfCandidate.W64C7HonestRecordHelpers

namespace CommitGolfCandidate.W64C7.HonestSteps
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype.Grouped (wordPC)
open GradedParent.C2.T
open GradedTwoPermutation.Sampling GradedTwoPermutation.RV64
open CommitGolfCandidate.W64C7.Format
open CommitGolfCandidate.W64C7.CheckCode CommitGolfCandidate.W64C7.CheckBits
open CommitGolfCandidate.W64C7.CheckHard CommitGolfCandidate.W64C7.CheckUnpack
open CommitGolfCandidate.W64C7.CheckCap CommitGolfCandidate.W64C7.CheckFrontier
open CommitGolfCandidate.W64C7.CheckRec

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 900000
attribute [local irreducible] ArtifactEncoding.decode execute readBuffer writeBits

open CommitGolfCandidate.W64C7.CheckRec2 (pair_copy_low_run pair_copy_high_run)
/-- `ch[232] -> 577..579 -> 233..235 -> 573..576 -> 236` for `10 ≤ x29 ≤ 14`:
runs 1 compression `ECALL` (`COMPRESSION_CYCLES = 8`), leaves `reply` (`x29 = 14`) or `wideStore reply` (`x29 ≤ 13`)
in `OUT_BUF`, in `10`/`11` steps and `17`/`18` cycles. -/
theorem high_compress_run (oracle : Oracle) (s : MachineState) (x29 : Nat)
    (hlo : 10 ≤ x29) (hhi : x29 ≤ 14)
    (hpc : s.pc = wordPC 232)
    (hx5 : s.getReg .x5 = 0)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 64)
    (hx13 : s.getReg .x13 = 0)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 OUT_BUF)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 PAIR_BUF)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 x29) :
    let key := readBuf64 s PAIR_BUF
    let ans := oracle.compression key
    ∃ (t : MachineState) (steps cyc : Nat),
      t.pc = wordPC 236 ∧
      readBuf32 t OUT_BUF = (if x29 = 14 then ans else wideStore ans) ∧
      steps ≤ 11 ∧ cyc ≤ 18 ∧
      (∀ r, r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → t.getReg r = s.getReg r) ∧
      (∀ b < 2 ^ 64, (b < OUT_BUF ∨ OUT_BUF + 32 ≤ b) →
        t.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b)) ∧
      (∀ f : Nat,
        let rest := checkEvaluation oracle (recordRows (execute cimg f t false))
        checkEvaluation oracle (recordRows (execute cimg (steps + f) s false)) =
          ((rest.1.1.charge cyc 1, PublicRow.compression key ans :: rest.1.2), 1 + rest.2)) := by
  intro key ans
  let j1 := execInstrBr s (.JAL .x0 (BitVec.ofNat 21 1380))
  let d1 := execInstrBr j1 (.ADDI .x10 .x24 (BitVec.ofNat 12 0))
  let d2 := execInstrBr d1 (.ADDI .x7 .x0 (BitVec.ofNat 12 10))
  let d3 := execInstrBr d2 (.BGEU .x29 .x7 (BitVec.ofNat 13 6808))
  let c1 := execInstrBr d3 (.ADDI .x12 .x23 (BitVec.ofNat 12 0))
  have pj1 : j1.pc = wordPC 577 := by
    rw [pc_jal_x0 s, hpc]; exact se21_pos_at 232 1380 577 (by decide) (by decide) (by decide) (by decide)
  have pd1 : d1.pc = wordPC 578 := pc_addi j1 _ _ _ 577 pj1
  have pd2 : d2.pc = wordPC 579 := pc_addi d1 _ _ _ 578 pd1
  have hge : BitVec.ult (d2.getReg .x29) (d2.getReg .x7) ≠ true := by
    rw [reg_addi_ne d1 .x7 .x0 _ .x29 (by decide), reg_addi_ne j1 .x10 .x24 _ .x29 (by decide),
        getReg_jal_x0 s _ .x29, hx29, reg_addi_eq d1 .x7 .x0 _ (by decide), getReg_x0,
        se12_ofNat_lt 10 (by omega), show (0 : Word) + 10#64 = BitVec.ofNat 64 10 from rfl,
        Ne, bv_ult_iff_nat x29 10 (by omega) (by decide)]
    omega
  have hd3_eq : d3 = d2.setPC (d2.pc + signExtend13 (BitVec.ofNat 13 6808)) := bgeu_taken_eq d2 .x29 .x7 _ hge
  have pd3 : d3.pc = wordPC 233 := by
    rw [hd3_eq, pc_setPC, pd2]
    exact se13_neg_at 579 1384 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have pc1 : c1.pc = wordPC 234 := pc_addi d3 _ _ _ 233 pd3
  have hc1_reg_ne : ∀ r, r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → c1.getReg r = s.getReg r := fun r h7 h10 h12 =>
    (reg_addi_ne d3 .x12 .x23 _ r h12).trans (by
      rw [hd3_eq, getReg_pc4]
      exact (reg_addi_ne d1 .x7 .x0 _ r h7).trans ((reg_addi_ne j1 .x10 .x24 _ r h10).trans (getReg_jal_x0 s _ r)))
  have hc1_10 : c1.getReg .x10 = BitVec.ofNat 64 PAIR_BUF := by
    rw [reg_addi_ne d3 .x12 .x23 _ .x10 (by decide), hd3_eq, getReg_pc4,
        reg_addi_ne d1 .x7 .x0 _ .x10 (by decide), reg_addi_eq j1 .x10 .x24 _ (by decide),
        getReg_jal_x0 s _ .x24, hx24, se12_ofNat_lt 0 (by omega), BitVec.add_zero]
  have hc1_12 : c1.getReg .x12 = BitVec.ofNat 64 OUT_BUF := by
    rw [reg_addi_eq d3 .x12 .x23 _ (by decide), hd3_eq, getReg_pc4,
        reg_addi_ne d1 .x7 .x0 _ .x23 (by decide), reg_addi_ne j1 .x10 .x24 _ .x23 (by decide),
        getReg_jal_x0 s _ .x23, hx23, se12_ofNat_lt 0 (by omega), BitVec.add_zero]
  have hc1_mem : c1.mem = s.mem :=
    (mem_addi d3 _ _ _).trans (by
      rw [hd3_eq, mem_setPC]
      exact (mem_addi d1 _ _ _).trans ((mem_addi j1 _ _ _).trans (mem_jal_x0 s _)))
  have hc1_key : readBuf64 c1 PAIR_BUF = key :=
    readBuffer_congr c1 s PAIR_BUF 64 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hc1_mem])
  let w := writeBits c1 (BitVec.ofNat 64 OUT_BUF) ans
  let j2 := execInstrBr w (.JAL .x0 (BitVec.ofNat 21 1352))
  let e1 := execInstrBr j2 (.ADDI .x7 .x0 (BitVec.ofNat 12 14))
  let e2 := execInstrBr e1 (.BEQ .x29 .x7 (BitVec.ofNat 13 8))
  have pw : w.pc = wordPC 235 := by dsimp only [w]; rw [writeBits_pc, pc1]; rfl
  have pj2 : j2.pc = wordPC 573 := by
    rw [pc_jal_x0 w, pw]; exact se21_pos_at 235 1352 573 (by decide) (by decide) (by decide) (by decide)
  have pe1 : e1.pc = wordPC 574 := pc_addi j2 _ _ _ 573 pj2
  have he1_29 : e1.getReg .x29 = BitVec.ofNat 64 x29 :=
    (reg_addi_ne j2 .x7 .x0 _ .x29 (by decide)).trans
      ((getReg_jal_x0 w _ .x29).trans ((CheckRec.writeBits_getReg c1 _ ans .x29).trans
        ((hc1_reg_ne .x29 (by decide) (by decide) (by decide)).trans hx29)))
  have he1_7 : e1.getReg .x7 = BitVec.ofNat 64 14 := by
    rw [reg_addi_eq j2 .x7 .x0 _ (by decide), getReg_x0, se12_ofNat_lt 14 (by omega)]; rfl
  have he1_reg : ∀ r, r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → e1.getReg r = s.getReg r := fun r h7 h10 h12 =>
    (reg_addi_ne j2 .x7 .x0 _ r h7).trans
      ((getReg_jal_x0 w _ r).trans ((CheckRec.writeBits_getReg c1 _ ans r).trans (hc1_reg_ne r h7 h10 h12)))
  have he1_mem : e1.mem = w.mem := (mem_addi j2 _ _ _).trans (mem_jal_x0 w _)
  have hpre8 : ∀ f : Nat,
      let rest := checkEvaluation oracle (recordRows (execute cimg f e1 false))
      checkEvaluation oracle (recordRows (execute cimg (8 + f) s false)) =
        ((rest.1.1.charge (7 + COMPRESSION_CYCLES) 1, PublicRow.compression key ans :: rest.1.2), 1 + rest.2) := fun f => by
    rw [show 8 + f = 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + f))))))) by omega,
        eval_record_step_one oracle s j1 _ _ (fetch_levelHighInstrs 84 (by decide) s (by rw [hpc])) (ord_jal s _ _),
        eval_record_step_one oracle j1 d1 _ _ (fetch_levelDispatchInstrs 4 (by decide) j1 (by rw [pj1])) (ord_addi j1 _ _ _),
        eval_record_step_one oracle d1 d2 _ _ (fetch_levelDispatchInstrs 5 (by decide) d1 (by rw [pd1])) (ord_addi d1 _ _ _),
        eval_record_step_one oracle d2 d3 _ _ (fetch_levelDispatchInstrs 6 (by decide) d2 (by rw [pd2])) (ord_bgeu d2 _ _ _),
        eval_record_step_one oracle d3 c1 _ _ (fetch_levelHighInstrs 85 (by decide) d3 (by rw [pd3])) (ord_addi d3 _ _ _),
        eval_record_compress_ecall oracle c1 _ (fetch_levelHighInstrs 86 (by decide) c1 (by rw [pc1]))
          ((hc1_reg_ne .x5 (by decide) (by decide) (by decide)).trans hx5) hc1_10
          ((hc1_reg_ne .x11 (by decide) (by decide) (by decide)).trans hx11) hc1_12
          ((hc1_reg_ne .x13 (by decide) (by decide) (by decide)).trans hx13),
        hc1_key,
        eval_record_step_one oracle w j2 _ _ (fetch_levelHighInstrs 87 (by decide) w (by rw [pw])) (ord_jal w _ _),
        eval_record_step_one oracle j2 e1 _ _ (fetch_levelDispatchInstrs 0 (by decide) j2 (by rw [pj2])) (ord_addi j2 _ _ _)]
    cases hres : checkEvaluation oracle (recordRows (execute cimg f e1 false)) with
    | mk pq m =>
      rcases pq with ⟨ex, rs⟩; cases ex
      simp only [Execution.charge, List.cons_append,
        show instructionCycles (.base (levelHighInstrs.getD 84 .EBREAK)) = 1 by decide +kernel,
        show instructionCycles (.base (levelDispatchInstrs.getD 4 .EBREAK)) = 1 by decide +kernel,
        show instructionCycles (.base (levelDispatchInstrs.getD 5 .EBREAK)) = 1 by decide +kernel,
        show instructionCycles (.base (levelDispatchInstrs.getD 6 .EBREAK)) = 1 by decide +kernel,
        show instructionCycles (.base (levelHighInstrs.getD 85 .EBREAK)) = 1 by decide +kernel,
        show instructionCycles (.base (levelHighInstrs.getD 87 .EBREAK)) = 1 by decide +kernel,
        show instructionCycles (.base (levelDispatchInstrs.getD 0 .EBREAK)) = 1 by decide +kernel]
      exact Prod.ext (Prod.ext (by simp only [Execution.charge]; congr 1 <;> omega) rfl) (by omega)
  have hf574 := fetch_levelDispatchInstrs 1 (by decide) e1 (by rw [pe1])
  have hcc : COMPRESSION_CYCLES = 8 := rfl
  by_cases h14 : x29 = 14
  · have heq : e1.getReg .x29 = e1.getReg .x7 := by rw [he1_29, h14, he1_7]
    have he2_eq : e2 = e1.setPC (e1.pc + signExtend13 (BitVec.ofNat 13 8)) := beq_taken_eq e1 .x29 .x7 _ heq
    have pe2 : e2.pc = wordPC 576 := by rw [he2_eq, pc_setPC, pe1, se13_ofNat_lt 8 (by omega)]; rfl
    let t := execInstrBr e2 (.JAL .x0 (BitVec.ofNat 21 2095792))
    have pt : t.pc = wordPC 236 := by
      rw [pc_jal_x0 e2, pe2]
      exact se21_neg_at 576 1360 236 (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
    have htm : t.mem = w.mem := (mem_jal_x0 e2 _).trans (by rw [he2_eq, mem_setPC, he1_mem])
    have htw : readBuf32 t OUT_BUF = readBuf32 w OUT_BUF :=
      readBuffer_congr t w OUT_BUF 32
        (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, htm])
    have hres_eq : readBuf32 t OUT_BUF = (if x29 = 14 then ans else wideStore ans) := by
      simp only [h14, ↓reduceIte]
      exact htw.trans (writeBits_readBuf32 c1 ans (by norm_num [OUT_BUF, CheckHard.OUT_BUF, COMPRESSION_OUTPUT_LENGTH, MEM_CAP]))
    refine ⟨t, 10, 17, pt, hres_eq,
      by decide, by decide,
      fun r h7 h10 h12 => (getReg_jal_x0 e2 _ r).trans (by rw [he2_eq, getReg_pc4]; exact he1_reg r h7 h10 h12),
      fun b hb hbd => by
        have hg : t.getByte (BitVec.ofNat 64 b) = w.getByte (BitVec.ofNat 64 b) := by
          simp [MachineState.getByte, MachineState.getMem, htm]
        rw [hg, writeBits_getByte_lt c1 OUT_BUF ans b (by norm_num [OUT_BUF, CheckHard.OUT_BUF, COMPRESSION_OUTPUT_LENGTH]) hb,
            if_neg (by norm_num [OUT_BUF, CheckHard.OUT_BUF, COMPRESSION_OUTPUT_LENGTH] at hbd ⊢; omega)]
        simp [MachineState.getByte, MachineState.getMem, hc1_mem],
      fun f => ?_⟩
    rw [show 10 + f = 8 + (1 + (1 + f)) by omega, hpre8 (1 + (1 + f)),
        eval_record_step_one oracle e1 e2 _ _ hf574 (ord_beq e1 _ _ _),
        eval_record_step_one oracle e2 t _ _ (fetch_levelDispatchInstrs 3 (by decide) e2 (by rw [pe2])) (ord_jal e2 _ _)]
    cases hres : checkEvaluation oracle (recordRows (execute cimg f t false)) with
    | mk pq m =>
      rcases pq with ⟨ex, rs⟩; cases ex
      simp only [Execution.charge, hcc,
        show instructionCycles (.base (levelDispatchInstrs.getD 1 .EBREAK)) = 1 by decide +kernel,
        show instructionCycles (.base (levelDispatchInstrs.getD 2 .EBREAK)) = 1 by decide +kernel,
        show instructionCycles (.base (levelDispatchInstrs.getD 3 .EBREAK)) = 1 by decide +kernel]
      exact Prod.ext (Prod.ext (by simp only [Execution.charge, Nat.zero_add, ← Nat.add_assoc]) rfl) rfl
  · have hne : e1.getReg .x29 ≠ e1.getReg .x7 := by
      rw [he1_29, he1_7]; intro h; have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x29 < 2 ^ 64),
          Nat.mod_eq_of_lt (by decide : 14 < 2 ^ 64)] at ht
      exact h14 ht
    have he2_eq : e2 = e1.setPC (e1.pc + 4) := beq_not_eq e1 .x29 .x7 _ hne
    have pe2 : e2.pc = wordPC 575 := by rw [he2_eq, pc_setPC, pe1, wordPC_add4]
    let e3 := execInstrBr e2 (.SH .x23 .x0 (BitVec.ofNat 12 30))
    let t := execInstrBr e3 (.JAL .x0 (BitVec.ofNat 21 2095792))
    have pe3 : e3.pc = wordPC 576 := pc_sh e2 _ _ _ 575 pe2
    have pt : t.pc = wordPC 236 := by
      rw [pc_jal_x0 e3, pe3]
      exact se21_neg_at 576 1360 236 (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
    have he2_23 : e2.getReg .x23 = BitVec.ofNat 64 OUT_BUF := by
      rw [he2_eq, getReg_pc4]; exact (he1_reg .x23 (by decide) (by decide) (by decide)).trans hx23
    have h30 : e2.getReg .x23 + signExtend12 (BitVec.ofNat 12 30) = BitVec.ofNat 64 (OUT_BUF + 30) := by
      rw [he2_23, se12_ofNat_lt 30 (by omega)]; exact bv_add_ofNat OUT_BUF 30 (by unfold OUT_BUF CheckHard.OUT_BUF; norm_num)
    have htm : t.mem = (w.setHalfword (BitVec.ofNat 64 (OUT_BUF + 30)) 0).mem := by
      rw [mem_jal_x0 e3, mem_sh e2, h30, getReg_x0]
      have hm2 : e2.mem = w.mem := by rw [he2_eq, mem_setPC, he1_mem]
      simp only [MachineState.setHalfword, MachineState.setMem, MachineState.getMem, hm2]; rfl
    have htw : readBuf32 t OUT_BUF = readBuf32 (w.setHalfword (BitVec.ofNat 64 (OUT_BUF + 30)) 0) OUT_BUF :=
      readBuffer_congr t (w.setHalfword (BitVec.ofNat 64 (OUT_BUF + 30)) 0) OUT_BUF 32
        (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, htm])
    have hres_eq : readBuf32 t OUT_BUF = (if x29 = 14 then ans else wideStore ans) := by
      simp only [h14, ↓reduceIte]
      exact htw.trans ((sh_zero_hi16_effect w OUT_BUF (by unfold OUT_BUF CheckHard.OUT_BUF; decide) (by unfold OUT_BUF CheckHard.OUT_BUF MEM_CAP; norm_num)).trans
        (congrArg wideStore (writeBits_readBuf32 c1 ans (by norm_num [OUT_BUF, CheckHard.OUT_BUF, COMPRESSION_OUTPUT_LENGTH, MEM_CAP]))))
    refine ⟨t, 11, 18, pt, hres_eq,
      by decide, by decide,
      fun r h7 h10 h12 => (getReg_jal_x0 e3 _ r).trans ((reg_sh e2 _ _ _ r).trans (by rw [he2_eq, getReg_pc4]; exact he1_reg r h7 h10 h12)),
      fun b hb hbd => by
        have hg : t.getByte (BitVec.ofNat 64 b) = (w.setHalfword (BitVec.ofNat 64 (OUT_BUF + 30)) 0).getByte (BitVec.ofNat 64 b) := by
          simp [MachineState.getByte, MachineState.getMem, htm]
        rw [hg, getByte_setHalfword_lt w (OUT_BUF + 30) 0 b (by unfold OUT_BUF CheckHard.OUT_BUF; decide)
            (by unfold OUT_BUF CheckHard.OUT_BUF MEM_CAP; norm_num) hb,
            if_neg (by norm_num [OUT_BUF, CheckHard.OUT_BUF] at hbd ⊢; omega),
            if_neg (by norm_num [OUT_BUF, CheckHard.OUT_BUF] at hbd ⊢; omega),
            writeBits_getByte_lt c1 OUT_BUF ans b (by norm_num [OUT_BUF, CheckHard.OUT_BUF, COMPRESSION_OUTPUT_LENGTH]) hb,
            if_neg (by norm_num [OUT_BUF, CheckHard.OUT_BUF, COMPRESSION_OUTPUT_LENGTH] at hbd ⊢; omega)]
        simp [MachineState.getByte, MachineState.getMem, hc1_mem],
      fun f => ?_⟩
    rw [show 11 + f = 8 + (1 + (1 + (1 + f))) by omega, hpre8 (1 + (1 + (1 + f))),
        eval_record_step_one oracle e1 e2 _ _ hf574 (ord_beq e1 _ _ _),
        eval_record_step_one oracle e2 e3 _ _ (fetch_levelDispatchInstrs 2 (by decide) e2 (by rw [pe2]))
          (ord_sh e2 _ _ _
            (by rw [h30, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show OUT_BUF + 30 < 2 ^ 64 by norm_num [OUT_BUF, CheckHard.OUT_BUF])]; norm_num [OUT_BUF, CheckHard.OUT_BUF])
            (by rw [h30, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show OUT_BUF + 30 < 2 ^ 64 by norm_num [OUT_BUF, CheckHard.OUT_BUF])]; norm_num [OUT_BUF, CheckHard.OUT_BUF, MEM_CAP])),
        eval_record_step_one oracle e3 t _ _ (fetch_levelDispatchInstrs 3 (by decide) e3 (by rw [pe3])) (ord_jal e3 _ _)]
    cases hres : checkEvaluation oracle (recordRows (execute cimg f t false)) with
    | mk pq m =>
      rcases pq with ⟨ex, rs⟩; cases ex
      simp only [Execution.charge, hcc,
        show instructionCycles (.base (levelDispatchInstrs.getD 1 .EBREAK)) = 1 by decide +kernel,
        show instructionCycles (.base (levelDispatchInstrs.getD 2 .EBREAK)) = 1 by decide +kernel,
        show instructionCycles (.base (levelDispatchInstrs.getD 3 .EBREAK)) = 1 by decide +kernel]
      exact Prod.ext (Prod.ext (by simp only [Execution.charge, Nat.zero_add, ← Nat.add_assoc]) rfl) rfl

/-- `ch[232] -> 577..581 -> 621` when `x29 = 9` (`6` steps / `6` cycles / `0` calls). -/
theorem low_to_narrow9_run (s : MachineState)
    (hpc : s.pc = wordPC 232)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 PAIR_BUF)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 9) :
    ∃ t : MachineState,
      t.pc = wordPC 621 ∧
      t.getReg .x10 = BitVec.ofNat 64 PAIR_BUF ∧
      (∀ r, r ≠ .x7 → r ≠ .x10 → t.getReg r = s.getReg r) ∧
      t.mem = s.mem ∧
      (∀ f : Nat, execute cimg (6 + f) s false =
        (do let z ← execute cimg f t false; pure (z.charge 6 0))) := by
  let j1 := execInstrBr s (.JAL .x0 (BitVec.ofNat 21 1380))
  let d1 := execInstrBr j1 (.ADDI .x10 .x24 (BitVec.ofNat 12 0))
  let d2 := execInstrBr d1 (.ADDI .x7 .x0 (BitVec.ofNat 12 10))
  let d3 := execInstrBr d2 (.BGEU .x29 .x7 (BitVec.ofNat 13 6808))
  let d4 := execInstrBr d3 (.ADDI .x7 .x0 (BitVec.ofNat 12 9))
  let t := execInstrBr d4 (.BEQ .x29 .x7 (BitVec.ofNat 13 160))
  have pj1 : j1.pc = wordPC 577 := by
    rw [pc_jal_x0 s, hpc]; exact se21_pos_at 232 1380 577 (by decide) (by decide) (by decide) (by decide)
  have pd1 : d1.pc = wordPC 578 := pc_addi j1 _ _ _ 577 pj1
  have pd2 : d2.pc = wordPC 579 := pc_addi d1 _ _ _ 578 pd1
  have hlt : BitVec.ult (d2.getReg .x29) (d2.getReg .x7) = true := by
    rw [reg_addi_ne d1 .x7 .x0 _ .x29 (by decide), reg_addi_ne j1 .x10 .x24 _ .x29 (by decide),
        getReg_jal_x0 s _ .x29, hx29, reg_addi_eq d1 .x7 .x0 _ (by decide), getReg_x0,
        se12_ofNat_lt 10 (by omega), show (0 : Word) + 10#64 = BitVec.ofNat 64 10 from rfl,
        bv_ult_iff_nat 9 10 (by decide) (by decide)]; decide
  have hd3_eq : d3 = d2.setPC (d2.pc + 4) := bgeu_not_eq d2 .x29 .x7 _ hlt
  have pd3 : d3.pc = wordPC 580 := by rw [hd3_eq, pc_setPC, pd2, wordPC_add4]
  have pd4 : d4.pc = wordPC 581 := pc_addi d3 _ _ _ 580 pd3
  have hd4_reg : ∀ r, r ≠ .x7 → r ≠ .x10 → d4.getReg r = s.getReg r := fun r h7 h10 =>
    (reg_addi_ne d3 .x7 .x0 _ r h7).trans (by
      rw [hd3_eq, getReg_pc4]
      exact (reg_addi_ne d1 .x7 .x0 _ r h7).trans ((reg_addi_ne j1 .x10 .x24 _ r h10).trans (getReg_jal_x0 s _ r)))
  have heq : d4.getReg .x29 = d4.getReg .x7 := by
    rw [hd4_reg .x29 (by decide) (by decide), hx29, reg_addi_eq d3 .x7 .x0 _ (by decide),
        getReg_x0, se12_ofNat_lt 9 (by omega), show (0 : Word) + 9#64 = BitVec.ofNat 64 9 from rfl]
  have ht_eq : t = d4.setPC (d4.pc + signExtend13 (BitVec.ofNat 13 160)) := beq_taken_eq d4 .x29 .x7 _ heq
  have pt : t.pc = wordPC 621 := by
    rw [ht_eq, pc_setPC, pd4, se13_ofNat_lt 160 (by omega)]; rfl
  refine ⟨t, pt,
    by rw [ht_eq, getReg_pc4, reg_addi_ne d3 .x7 .x0 _ .x10 (by decide), hd3_eq, getReg_pc4,
           reg_addi_ne d1 .x7 .x0 _ .x10 (by decide), reg_addi_eq j1 .x10 .x24 _ (by decide),
           getReg_jal_x0 s _ .x24, hx24, se12_ofNat_lt 0 (by omega), BitVec.add_zero],
    fun r h7 h10 => by rw [ht_eq, getReg_pc4]; exact hd4_reg r h7 h10,
    by rw [ht_eq, mem_setPC, mem_addi d3, hd3_eq, mem_setPC, mem_addi d1, mem_addi j1, mem_jal_x0 s],
    fun f => ?_⟩
  rw [show 6 + f = 1 + (1 + (1 + (1 + (1 + (1 + f))))) by omega,
      exec_step_one s j1 _ _ (fetch_levelHighInstrs 84 (by decide) s (by rw [hpc])) (ord_jal s _ _),
      exec_step_one j1 d1 _ _ (fetch_levelDispatchInstrs 4 (by decide) j1 (by rw [pj1])) (ord_addi j1 _ _ _),
      exec_step_one d1 d2 _ _ (fetch_levelDispatchInstrs 5 (by decide) d1 (by rw [pd1])) (ord_addi d1 _ _ _),
      exec_step_one d2 d3 _ _ (fetch_levelDispatchInstrs 6 (by decide) d2 (by rw [pd2])) (ord_bgeu d2 _ _ _),
      exec_step_one d3 d4 _ _ (fetch_levelDispatchInstrs 7 (by decide) d3 (by rw [pd3])) (ord_addi d3 _ _ _),
      exec_step_one d4 t _ _ (fetch_levelDispatchInstrs 8 (by decide) d4 (by rw [pd4])) (ord_beq d4 _ _ _)]
  simp only [bind_assoc, pure_bind, charge_eq, instructionCycles]; rfl

/-- `ch[232] -> 577..588 -> 1585` when `1 ≤ x29 ≤ 8` (`12`/`13` steps, `0` calls). -/
theorem low_to_hard_run (s : MachineState) (x29 node : Nat)
    (hlo : 1 ≤ x29) (hhi : x29 ≤ 8) (hnode : node < 2 ^ 64)
    (hpc : s.pc = wordPC 232)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 node)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 PAIR_BUF)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 x29) :
    ∃ (t : MachineState) (steps : Nat),
      t.pc = wordPC 1585 ∧
      t.getReg .x10 = BitVec.ofNat 64 PAIR_BUF ∧
      t.getReg .x28 = BitVec.ofNat 64 (PAIR_BUF + (if node % 2 = 1 then 28 else 60)) ∧
      steps ≤ 13 ∧
      (∀ r, r ≠ .x7 → r ≠ .x10 → r ≠ .x28 → t.getReg r = s.getReg r) ∧
      t.mem = s.mem ∧
      (∀ f : Nat, execute cimg (steps + f) s false =
        (do let z ← execute cimg f t false; pure (z.charge steps 0))) := by
  let j1 := execInstrBr s (.JAL .x0 (BitVec.ofNat 21 1380))
  let d1 := execInstrBr j1 (.ADDI .x10 .x24 (BitVec.ofNat 12 0))
  let d2 := execInstrBr d1 (.ADDI .x7 .x0 (BitVec.ofNat 12 10))
  let d3 := execInstrBr d2 (.BGEU .x29 .x7 (BitVec.ofNat 13 6808))
  let d4 := execInstrBr d3 (.ADDI .x7 .x0 (BitVec.ofNat 12 9))
  let d5 := execInstrBr d4 (.BEQ .x29 .x7 (BitVec.ofNat 13 160))
  have pj1 : j1.pc = wordPC 577 := by
    rw [pc_jal_x0 s, hpc]; exact se21_pos_at 232 1380 577 (by decide) (by decide) (by decide) (by decide)
  have pd1 : d1.pc = wordPC 578 := pc_addi j1 _ _ _ 577 pj1
  have pd2 : d2.pc = wordPC 579 := pc_addi d1 _ _ _ 578 pd1
  have hlt10 : BitVec.ult (d2.getReg .x29) (d2.getReg .x7) = true := by
    rw [reg_addi_ne d1 .x7 .x0 _ .x29 (by decide), reg_addi_ne j1 .x10 .x24 _ .x29 (by decide),
        getReg_jal_x0 s _ .x29, hx29, reg_addi_eq d1 .x7 .x0 _ (by decide), getReg_x0,
        se12_ofNat_lt 10 (by omega), show (0 : Word) + 10#64 = BitVec.ofNat 64 10 from rfl, bv_ult_iff_nat x29 10 (by omega) (by decide)]
    omega
  have hd3_eq : d3 = d2.setPC (d2.pc + 4) := bgeu_not_eq d2 .x29 .x7 _ hlt10
  have pd3 : d3.pc = wordPC 580 := by rw [hd3_eq, pc_setPC, pd2, wordPC_add4]
  have pd4 : d4.pc = wordPC 581 := pc_addi d3 _ _ _ 580 pd3
  have hd4_reg : ∀ r, r ≠ .x7 → r ≠ .x10 → d4.getReg r = s.getReg r := fun r h7 h10 =>
    (reg_addi_ne d3 .x7 .x0 _ r h7).trans (by
      rw [hd3_eq, getReg_pc4]
      exact (reg_addi_ne d1 .x7 .x0 _ r h7).trans ((reg_addi_ne j1 .x10 .x24 _ r h10).trans (getReg_jal_x0 s _ r)))
  have hne9 : d4.getReg .x29 ≠ d4.getReg .x7 := by
    rw [hd4_reg .x29 (by decide) (by decide), hx29, reg_addi_eq d3 .x7 .x0 _ (by decide),
        getReg_x0, se12_ofNat_lt 9 (by omega), show (0 : Word) + 9#64 = BitVec.ofNat 64 9 from rfl]
    intro h; have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x29 < 2 ^ 64),
        Nat.mod_eq_of_lt (by decide : 9 < 2 ^ 64)] at ht
    omega
  have hd5_eq : d5 = d4.setPC (d4.pc + 4) := beq_not_eq d4 .x29 .x7 _ hne9
  have pd5 : d5.pc = wordPC 582 := by rw [hd5_eq, pc_setPC, pd4, wordPC_add4]
  let d6 := execInstrBr d5 (.ANDI .x7 .x6 (BitVec.ofNat 12 1))
  let d7 := execInstrBr d6 (.ADDI .x28 .x24 (BitVec.ofNat 12 60))
  let d8 := execInstrBr d7 (.BEQ .x7 .x0 (BitVec.ofNat 13 8))
  have pd6 : d6.pc = wordPC 583 := pc_andi d5 _ _ _ 582 pd5
  have pd7 : d7.pc = wordPC 584 := pc_addi d6 _ _ _ 583 pd6
  have hd7_7 : d7.getReg .x7 = BitVec.ofNat 64 (node % 2) := by
    rw [reg_addi_ne d6 .x28 .x24 _ .x7 (by decide), reg_andi_eq d5 .x7 .x6 _ (by decide),
        hd5_eq, getReg_pc4, hd4_reg .x6 (by decide) (by decide), hx6,
        se12_ofNat_lt 1 (by omega), bv_and_ofNat node 1 hnode (by decide)]
    congr 1; exact Nat.and_two_pow_sub_one_eq_mod node 1
  have hd7_10 : d7.getReg .x10 = BitVec.ofNat 64 PAIR_BUF := by
    rw [reg_addi_ne d6 .x28 .x24 _ .x10 (by decide), reg_andi_ne d5 .x7 .x6 _ .x10 (by decide),
        hd5_eq, getReg_pc4, reg_addi_ne d3 .x7 .x0 _ .x10 (by decide), hd3_eq, getReg_pc4,
        reg_addi_ne d1 .x7 .x0 _ .x10 (by decide), reg_addi_eq j1 .x10 .x24 _ (by decide),
        getReg_jal_x0 s _ .x24, hx24, se12_ofNat_lt 0 (by omega), BitVec.add_zero]
  have hd7_24 : d7.getReg .x24 = BitVec.ofNat 64 PAIR_BUF :=
    (reg_addi_ne d6 .x28 .x24 _ .x24 (by decide)).trans
      ((reg_andi_ne d5 .x7 .x6 _ .x24 (by decide)).trans (by rw [hd5_eq, getReg_pc4]; exact (hd4_reg .x24 (by decide) (by decide)).trans hx24))
  have hd7_28 : d7.getReg .x28 = BitVec.ofNat 64 (PAIR_BUF + 60) := by
    rw [reg_addi_eq d6 .x28 .x24 _ (by decide), reg_andi_ne d5 .x7 .x6 _ .x24 (by decide),
        hd5_eq, getReg_pc4, hd4_reg .x24 (by decide) (by decide), hx24, se12_ofNat_lt 60 (by omega)]
    exact bv_add_ofNat PAIR_BUF 60 (by unfold PAIR_BUF CheckHard.PAIR_BUF; norm_num)
  have hd7_reg : ∀ r, r ≠ .x7 → r ≠ .x10 → r ≠ .x28 → d7.getReg r = s.getReg r := fun r h7 h10 h28 =>
    (reg_addi_ne d6 .x28 .x24 _ r h28).trans
      ((reg_andi_ne d5 .x7 .x6 _ r h7).trans (by rw [hd5_eq, getReg_pc4]; exact hd4_reg r h7 h10))
  have hd7_mem : d7.mem = s.mem :=
    (mem_addi d6 _ _ _).trans ((mem_andi d5 _ _ _).trans (by
      rw [hd5_eq, mem_setPC, mem_addi d3, hd3_eq, mem_setPC, mem_addi d1, mem_addi j1, mem_jal_x0 s]))
  -- Shared exit `ch[586..588]` (`3` steps -> `1585`, regardless of whether `x29 = 1`).
  have h586 : ∀ (u : MachineState),
      u.pc = wordPC 586 → u.getReg .x29 = BitVec.ofNat 64 x29 →
      ∃ t : MachineState,
        t.pc = wordPC 1585 ∧
        (∀ r, r ≠ .x7 → t.getReg r = u.getReg r) ∧
        t.mem = u.mem ∧
        (∀ f : Nat, execute cimg (3 + f) u false =
          (do let z ← execute cimg f t false; pure (z.charge 3 0))) := fun u upc u29 => by
    let g1 := execInstrBr u (.ADDI .x7 .x0 (BitVec.ofNat 12 1))
    let g2 := execInstrBr g1 (.BEQ .x29 .x7 (BitVec.ofNat 13 4))
    have pg1 : g1.pc = wordPC 587 := pc_addi u _ _ _ 586 upc
    have pg2 : g2.pc = wordPC 588 := by
      by_cases h1 : x29 = 1
      · have heq : g1.getReg .x29 = g1.getReg .x7 := by
          rw [reg_addi_ne u .x7 .x0 _ .x29 (by decide), u29, h1,
              reg_addi_eq u .x7 .x0 _ (by decide), getReg_x0, se12_ofNat_lt 1 (by omega)]; rfl
        dsimp only [g2]
        rw [beq_taken_eq g1 .x29 .x7 _ heq, pc_setPC, pg1, se13_ofNat_lt 4 (by omega)]; rfl
      · have hne : g1.getReg .x29 ≠ g1.getReg .x7 := by
          rw [reg_addi_ne u .x7 .x0 _ .x29 (by decide), u29,
              reg_addi_eq u .x7 .x0 _ (by decide), getReg_x0, se12_ofNat_lt 1 (by omega)]
          intro h; have ht := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat] at ht
          change x29 % 2 ^ 64 = (0 + 1#64 : Word).toNat at ht
          rw [Nat.mod_eq_of_lt (by omega : x29 < 2 ^ 64)] at ht
          exact h1 ht
        dsimp only [g2]
        rw [beq_not_eq g1 .x29 .x7 _ hne, pc_setPC, pg1, wordPC_add4]
    have hg2_reg : ∀ r, r ≠ .x7 → g2.getReg r = u.getReg r := fun r h7 => by
      have hsame : g2.getReg r = g1.getReg r := by
        by_cases hb : g1.getReg .x29 = g1.getReg .x7
        · rw [show g2 = g1.setPC (g1.pc + signExtend13 (BitVec.ofNat 13 4)) from beq_taken_eq g1 .x29 .x7 _ hb, getReg_pc4]
        · rw [show g2 = g1.setPC (g1.pc + 4) from beq_not_eq g1 .x29 .x7 _ hb, getReg_pc4]
      exact hsame.trans (reg_addi_ne u .x7 .x0 _ r h7)
    have hg2_mem : g2.mem = u.mem := by
      have hsame : g2.mem = g1.mem := by
        by_cases hb : g1.getReg .x29 = g1.getReg .x7
        · rw [show g2 = g1.setPC (g1.pc + signExtend13 (BitVec.ofNat 13 4)) from beq_taken_eq g1 .x29 .x7 _ hb, mem_setPC]
        · rw [show g2 = g1.setPC (g1.pc + 4) from beq_not_eq g1 .x29 .x7 _ hb, mem_setPC]
      exact hsame.trans (mem_addi u _ _ _)
    let t := execInstrBr g2 (.JAL .x0 (BitVec.ofNat 21 3988))
    have pt : t.pc = wordPC 1585 := by
      rw [pc_jal_x0 g2, pg2]; exact se21_pos_at 588 3988 1585 (by decide) (by decide) (by decide) (by decide)
    refine ⟨t, pt, fun r h7 => (getReg_jal_x0 g2 _ r).trans (hg2_reg r h7), (mem_jal_x0 g2 _).trans hg2_mem, fun f => ?_⟩
    rw [show 3 + f = 1 + (1 + (1 + f)) by omega,
        exec_step_one u g1 _ _ (fetch_levelDispatchInstrs 13 (by decide) u (by rw [upc])) (ord_addi u _ _ _),
        exec_step_one g1 g2 _ _ (fetch_levelDispatchInstrs 14 (by decide) g1 (by rw [pg1])) (ord_beq g1 _ _ _),
        exec_step_one g2 t _ _ (fetch_levelDispatchInstrs 15 (by decide) g2 (by rw [pg2])) (ord_jal g2 _ _)]
    simp only [bind_assoc, pure_bind, charge_eq, instructionCycles]; rfl
  have hpre8 : ∀ f : Nat, execute cimg (8 + f) s false =
      (do let z ← execute cimg f d7 false; pure (z.charge 8 0)) := fun f => by
    rw [show 8 + f = 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + f))))))) by omega,
        exec_step_one s j1 _ _ (fetch_levelHighInstrs 84 (by decide) s (by rw [hpc])) (ord_jal s _ _),
        exec_step_one j1 d1 _ _ (fetch_levelDispatchInstrs 4 (by decide) j1 (by rw [pj1])) (ord_addi j1 _ _ _),
        exec_step_one d1 d2 _ _ (fetch_levelDispatchInstrs 5 (by decide) d1 (by rw [pd1])) (ord_addi d1 _ _ _),
        exec_step_one d2 d3 _ _ (fetch_levelDispatchInstrs 6 (by decide) d2 (by rw [pd2])) (ord_bgeu d2 _ _ _),
        exec_step_one d3 d4 _ _ (fetch_levelDispatchInstrs 7 (by decide) d3 (by rw [pd3])) (ord_addi d3 _ _ _),
        exec_step_one d4 d5 _ _ (fetch_levelDispatchInstrs 8 (by decide) d4 (by rw [pd4])) (ord_beq d4 _ _ _),
        exec_step_one d5 d6 _ _ (fetch_levelDispatchInstrs 9 (by decide) d5 (by rw [pd5])) (ord_andi d5 _ _ _),
        exec_step_one d6 d7 _ _ (fetch_levelDispatchInstrs 10 (by decide) d6 (by rw [pd6])) (ord_addi d6 _ _ _)]
    simp only [bind_assoc, pure_bind, charge_eq, instructionCycles]; rfl
  have hf584 := fetch_levelDispatchInstrs 11 (by decide) d7 (by rw [pd7])
  by_cases he : node % 2 = 0
  · have h0 : node % 2 ≠ 1 := by omega
    have heq : d7.getReg .x7 = d7.getReg .x0 := by rw [hd7_7, he, getReg_x0]; rfl
    have hd8_eq : d8 = d7.setPC (d7.pc + signExtend13 (BitVec.ofNat 13 8)) := beq_taken_eq d7 .x7 .x0 _ heq
    have pd8 : d8.pc = wordPC 586 := by rw [hd8_eq, pc_setPC, pd7, se13_ofNat_lt 8 (by omega)]; rfl
    obtain ⟨t, pt, treg, tmem, trun⟩ := h586 d8 pd8 (by rw [hd8_eq, getReg_pc4, hd7_reg .x29 (by decide) (by decide) (by decide), hx29])
    refine ⟨t, 12, pt, by rw [treg .x10 (by decide), hd8_eq, getReg_pc4, hd7_10],
      by rw [if_neg h0, treg .x28 (by decide), hd8_eq, getReg_pc4, hd7_28], by decide,
      fun r h7 h10 h28 => (treg r h7).trans (by rw [hd8_eq, getReg_pc4]; exact hd7_reg r h7 h10 h28),
      tmem.trans (by rw [hd8_eq, mem_setPC, hd7_mem]),
      fun f => ?_⟩
    rw [show 12 + f = 8 + (1 + (3 + f)) by omega, hpre8,
        exec_step_one d7 d8 _ _ hf584 (ord_beq d7 _ _ _), trun f]
    simp only [bind_assoc, pure_bind, charge_eq, instructionCycles]; rfl
  · have h1 : node % 2 = 1 := by omega
    have hne : d7.getReg .x7 ≠ d7.getReg .x0 := by
      rw [hd7_7, h1, getReg_x0]; intro h; have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat] at ht; change 1 % 2 ^ 64 = 0 at ht; omega
    have hd8_eq : d8 = d7.setPC (d7.pc + 4) := beq_not_eq d7 .x7 .x0 _ hne
    have pd8 : d8.pc = wordPC 585 := by rw [hd8_eq, pc_setPC, pd7, wordPC_add4]
    let d9 := execInstrBr d8 (.ADDI .x28 .x24 (BitVec.ofNat 12 28))
    have pd9 : d9.pc = wordPC 586 := pc_addi d8 _ _ _ 585 pd8
    have hd9_28 : d9.getReg .x28 = BitVec.ofNat 64 (PAIR_BUF + 28) := by
      rw [reg_addi_eq d8 .x28 .x24 _ (by decide), hd8_eq, getReg_pc4, hd7_24, se12_ofNat_lt 28 (by omega)]
      exact bv_add_ofNat PAIR_BUF 28 (by unfold PAIR_BUF CheckHard.PAIR_BUF; norm_num)
    obtain ⟨t, pt, treg, tmem, trun⟩ := h586 d9 pd9 ((reg_addi_ne d8 .x28 .x24 _ .x29 (by decide)).trans
      (by rw [hd8_eq, getReg_pc4, hd7_reg .x29 (by decide) (by decide) (by decide), hx29]))
    refine ⟨t, 13, pt, by rw [treg .x10 (by decide), reg_addi_ne d8 .x28 .x24 _ .x10 (by decide), hd8_eq, getReg_pc4, hd7_10],
      by rw [if_pos h1, treg .x28 (by decide), hd9_28], by decide,
      fun r h7 h10 h28 => (treg r h7).trans ((reg_addi_ne d8 .x28 .x24 _ r h28).trans (by rw [hd8_eq, getReg_pc4]; exact hd7_reg r h7 h10 h28)),
      tmem.trans ((mem_addi d8 _ _ _).trans (by rw [hd8_eq, mem_setPC, hd7_mem])),
      fun f => ?_⟩
    rw [show 13 + f = 8 + (1 + (1 + (3 + f))) by omega, hpre8,
        exec_step_one d7 d8 _ _ hf584 (ord_beq d7 _ _ _),
        exec_step_one d8 d9 _ _ (fetch_levelDispatchInstrs 12 (by decide) d8 (by rw [pd8])) (ord_addi d8 _ _ _),
        trun f]
    simp only [bind_assoc, pure_bind, charge_eq, instructionCycles]; rfl

/-- Framed variant of `CheckHard.hard_dispatch_d15` (`ch[1585..1827]`, `19` steps/cycles, `0` calls)
exposing the exact `mem` frame `∀ a ≠ sibBase + 24, t.getMem a = s.getMem a`. -/
theorem hard_dispatch_d15_framed (oracle : Oracle) (s : MachineState) (node : Nat)
    (hpc : s.pc = wordPC 1585)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 8)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (PAIR_BUF + (if node % 2 = 1 then 28 else 60))) :
    let sibBase := PAIR_BUF + (if node % 2 = 1 then 0 else 32)
    let othBase := PAIR_BUF + (if node % 2 = 1 then 32 else 0)
    ∃ t : MachineState,
      t.pc = wordPC 621 ∧
      readBuf32 t sibBase = BitVec.ofNat 256 (low 238 (readBuf32 s sibBase)) ∧
      readBuf32 t othBase = readBuf32 s othBase ∧
      readBuf32 t OUT_BUF = readBuf32 s OUT_BUF ∧
      (∀ r, r ≠ .x7 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
      (∀ a, a ≠ BitVec.ofNat 64 (sibBase + 24) → t.getMem a = s.getMem a) ∧
      (∀ f : Nat,
        let rest := checkEvaluation oracle (recordRows (execute cimg f t false))
        checkEvaluation oracle (recordRows (execute cimg (19 + f) s false)) =
          ((rest.1.1.charge 19 0, rest.1.2), rest.2)) := by
  intro sibBase othBase
  obtain ⟨u, upc, ureg, umem, urun⟩ :=
    hard_skip_arms oracle s 8 7 0 5 (by decide) (by decide) hpc hx29 (fun a _ ha => by omega) (by norm_num)
  have hupc : u.pc = wordPC 1823 := by simpa using upc
  have hux28 : u.getReg .x28 = BitVec.ofNat 64 (sibBase + 28) := by
    rw [ureg .x28 (by decide), hx28]; congr 1; dsimp only [sibBase]; split <;> omega
  have hfmask : ∀ j < 4, ∀ w : MachineState, w.pc = wordPC (1823 + j) →
      fetch cimg w = some (.base (([
        .LHU .x31 .x28 (BitVec.ofNat 12 0),
        .SLLI .x31 .x31 (BitVec.ofNat 6 50),
        .SRLI .x31 .x31 (BitVec.ofNat 6 50),
        .SW .x28 .x31 (BitVec.ofNat 12 0)
      ] : List Instr).getD j .EBREAK)) := fun j hj w wpc => by
    have hf := fetch_hardDispatchInstrs (238 + j) (by omega) w (by rw [wpc]; congr 1; omega)
    interval_cases j <;> simpa [hardDispatchInstrs] using hf
  obtain ⟨v, vpc, hv_sib, hv_reg, hv_mem, hv_run⟩ :=
    mask_tail_run u sibBase 28 50 1823 238 hfmask hupc hux28
      (by dsimp only [sibBase]; unfold PAIR_BUF CheckHard.PAIR_BUF; split <;> norm_num) rfl (by decide) (by decide)
      (by dsimp only [sibBase]; unfold PAIR_BUF CheckHard.PAIR_BUF MEM_CAP; split <;> norm_num)
  have hvpc' : v.pc = wordPC 1827 := by simpa using vpc
  have hfjal : fetch cimg v = some (.base (.JAL .x0 (BitVec.ofNat 21 2092328))) := by
    have hf := fetch_hardDispatchInstrs 242 (by decide) v hvpc'
    simpa [hardDispatchInstrs] using hf
  let t := execInstrBr v (.JAL .x0 (BitVec.ofNat 21 2092328))
  have htpc : t.pc = wordPC 621 := by rw [pc_jal_x0 v, hvpc']; exact se21_d15_621
  have htm : t.mem = v.mem := mem_jal_x0 v _
  have hmem_t : ∀ a, a ≠ BitVec.ofNat 64 (sibBase + 24) → t.getMem a = s.getMem a := fun a hne => by
    have h1 : t.getMem a = v.getMem a := by simp only [MachineState.getMem, htm]
    exact h1.trans ((hv_mem a hne).trans (by simp only [MachineState.getMem, umem]))
  have hrun0 : checkEvaluation oracle (recordRows (execute cimg 19 s false)) =
      ((⟨.unfinished, t, 19, 0⟩, []), 0) := by
    rw [show (19 : Nat) = 2 * (7 - 0) + 5 by decide, urun,
        show (5 : Nat) = 4 + 1 by decide,
        eval_record_exec_bind oracle u v 4 0 4 hv_run 1,
        eval_record_step_one oracle v t _ 0 hfjal (ord_jal v _ _)]
    unfold execute
    simp only [record_rows_pure, check_evaluation_pure, Execution.charge, instructionCycles, Nat.add_zero]
  refine ⟨t, htpc,
    by unfold readBuf32 at hv_sib ⊢
       rw [readBuffer_congr t v sibBase 32 (fun _ _ => by simp only [MachineState.getByte, MachineState.getMem, htm]),
           hv_sib, readBuffer_congr u s sibBase 32 (fun _ _ => by simp only [MachineState.getByte, MachineState.getMem, umem])],
    readBuffer_congr t s othBase 32 (fun i hi => by
      unfold MachineState.getByte; apply congrArg (fun w => extractByte w _)
      apply hmem_t
      rw [alignToDword_ofNat_lt _ (by dsimp only [othBase]; unfold PAIR_BUF CheckHard.PAIR_BUF; split <;> omega)]
      intro heq; have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by dsimp only [othBase]; unfold PAIR_BUF CheckHard.PAIR_BUF; split <;> omega : othBase + i - (othBase + i) % 8 < 2 ^ 64),
          Nat.mod_eq_of_lt (by dsimp only [sibBase]; unfold PAIR_BUF CheckHard.PAIR_BUF; split <;> omega : sibBase + 24 < 2 ^ 64)] at this
      dsimp only [othBase, sibBase] at this; unfold PAIR_BUF CheckHard.PAIR_BUF at this; split at this <;> omega),
    readBuffer_congr t s OUT_BUF 32 (fun i hi => by
      unfold MachineState.getByte; apply congrArg (fun w => extractByte w _)
      apply hmem_t
      rw [alignToDword_ofNat_lt _ (by unfold OUT_BUF CheckHard.OUT_BUF; omega)]
      intro heq; have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold OUT_BUF CheckHard.OUT_BUF; omega : OUT_BUF + i - (OUT_BUF + i) % 8 < 2 ^ 64),
          Nat.mod_eq_of_lt (by dsimp only [sibBase]; unfold PAIR_BUF CheckHard.PAIR_BUF; split <;> omega : sibBase + 24 < 2 ^ 64)] at this
      dsimp only [sibBase] at this; unfold OUT_BUF CheckHard.OUT_BUF PAIR_BUF CheckHard.PAIR_BUF at this; split at this <;> omega),
    fun r h7 h31 => (getReg_jal_x0 v _ r).trans ((hv_reg r h31).trans (ureg r h7)),
    hmem_t,
    fun f => by simpa only [List.nil_append, Nat.zero_add] using eval_record_add oracle s t 19 f 19 0 [] hrun0⟩

/-- `ch[236..239]`: `x21 += x30 (=32)`, `x6 >>>= 1`, `x29 -= 1`, `BNE x29, x0 -> 63` (else `240`). -/
theorem level_tail_step (s : MachineState) (x29 node sibSrc : Nat)
    (hlo : 1 ≤ x29) (hhi : x29 ≤ 14) (hnode : node < 2 ^ 64) (hfit : sibSrc + 32 < 2 ^ 64)
    (hpc : s.pc = wordPC 236)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 node)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sibSrc)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 x29)
    (hx30 : s.getReg .x30 = BitVec.ofNat 64 32) :
    ∃ t : MachineState,
      t.pc = (if x29 = 1 then wordPC 240 else wordPC 63) ∧
      t.getReg .x6 = BitVec.ofNat 64 (node / 2) ∧
      t.getReg .x21 = BitVec.ofNat 64 (sibSrc + 32) ∧
      t.getReg .x29 = BitVec.ofNat 64 (x29 - 1) ∧
      (∀ r, r ≠ .x6 → r ≠ .x21 → r ≠ .x29 → t.getReg r = s.getReg r) ∧
      t.mem = s.mem ∧
      (∀ f : Nat, execute cimg (4 + f) s false =
        (do let z ← execute cimg f t false; pure (z.charge 4 0))) := by
  let a1 := execInstrBr s (.ADD .x21 .x21 .x30)
  let a2 := execInstrBr a1 (.SRLI .x6 .x6 (BitVec.ofNat 6 1))
  let a3 := execInstrBr a2 (.ADDI .x29 .x29 (BitVec.ofNat 12 4095))
  let t := execInstrBr a3 (.BNE .x29 .x0 (BitVec.ofNat 13 7488))
  have pa1 : a1.pc = wordPC 237 := pc_add_reg s _ _ _ 236 hpc
  have pa2 : a2.pc = wordPC 238 := pc_srli a1 _ _ _ 237 pa1
  have pa3 : a3.pc = wordPC 239 := pc_addi a2 _ _ _ 238 pa2
  have h21_1 : a1.getReg .x21 = BitVec.ofNat 64 (sibSrc + 32) := by
    rw [reg_add_eq s .x21 .x21 .x30 (by decide), hx21, hx30]; exact bv_add_ofNat sibSrc 32 hfit
  have h6_2 : a2.getReg .x6 = BitVec.ofNat 64 (node / 2) := by
    rw [reg_srli_eq a1 .x6 .x6 _ (by decide), reg_add_ne s .x21 .x21 .x30 .x6 (by decide), hx6,
        show (BitVec.ofNat 6 1).toNat = 1 from rfl, bv_shr_ofNat node 1 hnode]; rfl
  have h29_3 : a3.getReg .x29 = BitVec.ofNat 64 (x29 - 1) := by
    rw [reg_addi_eq a2 .x29 .x29 _ (by decide), reg_srli_ne a1 .x6 .x6 _ .x29 (by decide),
        reg_add_ne s .x21 .x21 .x30 .x29 (by decide), hx29]
    exact bv_sub_ofNat x29 1 hlo (by omega) (by decide) (by decide)
  have h21_3 : a3.getReg .x21 = BitVec.ofNat 64 (sibSrc + 32) :=
    (reg_addi_ne a2 .x29 .x29 _ .x21 (by decide)).trans ((reg_srli_ne a1 .x6 .x6 _ .x21 (by decide)).trans h21_1)
  have h6_3 : a3.getReg .x6 = BitVec.ofNat 64 (node / 2) :=
    (reg_addi_ne a2 .x29 .x29 _ .x6 (by decide)).trans h6_2
  have ha3_reg : ∀ r, r ≠ .x6 → r ≠ .x21 → r ≠ .x29 → a3.getReg r = s.getReg r := fun r h6 h21 h29 =>
    (reg_addi_ne a2 .x29 .x29 _ r h29).trans
      ((reg_srli_ne a1 .x6 .x6 _ r h6).trans (reg_add_ne s .x21 .x21 .x30 r h21))
  have ha3_mem : a3.mem = s.mem := (mem_addi a2 _ _ _).trans ((mem_srli a1 _ _ _).trans (mem_add s _ _ _))
  have ht_pc : t.pc = (if x29 = 1 then wordPC 240 else wordPC 63) := by
    by_cases h1 : x29 = 1
    · have heq : a3.getReg .x29 = a3.getReg .x0 := by
        rw [h29_3, h1, getReg_x0]; rfl
      have ht_eq : t = a3.setPC (a3.pc + 4) :=
        bne_not_eq a3 .x29 .x0 (BitVec.ofNat 13 7488) heq
      rw [if_pos h1, ht_eq, pc_setPC, pa3, wordPC_add4]
    · have hlt64 : x29 - 1 < 2 ^ 64 := by omega
      have hne : a3.getReg .x29 ≠ a3.getReg .x0 := by
        rw [h29_3, getReg_x0]; intro h; have ht := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at ht
        change x29 - 1 = 0 at ht; omega
      have ht_eq : t = a3.setPC (a3.pc + signExtend13 (BitVec.ofNat 13 7488)) :=
        bne_taken_eq a3 .x29 .x0 (BitVec.ofNat 13 7488) hne
      rw [if_neg h1, ht_eq, pc_setPC, pa3]
      exact se13_neg_at 239 704 (by decide) (by decide) (by decide) (by decide) (by decide)
  have ht_eq_cases : t = a3.setPC (a3.pc + signExtend13 (BitVec.ofNat 13 7488)) ∨ t = a3.setPC (a3.pc + 4) := by
    by_cases hb : a3.getReg .x29 = a3.getReg .x0
    · exact Or.inr (bne_not_eq a3 .x29 .x0 _ hb)
    · exact Or.inl (bne_taken_eq a3 .x29 .x0 _ hb)
  have ht_reg : ∀ r, t.getReg r = a3.getReg r := fun r => by
    rcases ht_eq_cases with h | h <;> rw [h, getReg_pc4]
  have ht_mem : t.mem = a3.mem := by
    rcases ht_eq_cases with h | h <;> rw [h, mem_setPC]
  refine ⟨t, ht_pc, (ht_reg .x6).trans h6_3, (ht_reg .x21).trans h21_3, (ht_reg .x29).trans h29_3,
    fun r h6 h21 h29 => (ht_reg r).trans (ha3_reg r h6 h21 h29), ht_mem.trans ha3_mem, fun f => ?_⟩
  have h1 := exec_step_one s a1 _ (3 + f) (fetch_levelTailInstrs 0 (by decide) s (by rw [hpc])) (ord_add s _ _ _)
  have h2 := exec_step_one a1 a2 _ (2 + f) (fetch_levelTailInstrs 1 (by decide) a1 (by rw [pa1])) (ord_srli a1 _ _ _)
  have h3 := exec_step_one a2 a3 _ (1 + f) (fetch_levelTailInstrs 2 (by decide) a2 (by rw [pa2])) (ord_addi a2 _ _ _)
  have h4 := exec_step_one a3 t _ f (fetch_levelTailInstrs 3 (by decide) a3 (by rw [pa3])) (ord_bne a3 _ _ _)
  have hc0 : instructionCycles (.base (levelTailInstrs.getD 0 .EBREAK)) = 1 := by decide +kernel
  have hc1 : instructionCycles (.base (levelTailInstrs.getD 1 .EBREAK)) = 1 := by decide +kernel
  have hc2 : instructionCycles (.base (levelTailInstrs.getD 2 .EBREAK)) = 1 := by decide +kernel
  have hc3 : instructionCycles (.base (levelTailInstrs.getD 3 .EBREAK)) = 1 := by decide +kernel
  rw [show 4 + f = 1 + (3 + f) by omega, h1, show 3 + f = 1 + (2 + f) by omega, h2,
      show 2 + f = 1 + (1 + f) by omega, h3, h4]
  simp only [bind_assoc, pure_bind, charge_eq, hc0, hc1, hc2, hc3]


end CommitGolfCandidate.W64C7.HonestSteps
