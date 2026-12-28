import CommitGolfCandidate.Check.Base

/-! Phase 3 decoder building blocks:
- `ck_parse_len_check` (`613..658` → `659` or reject `370`)
- `ck_u5_loop` (`677..691` → `692`), `ck_u3_loop` (`697..711` → `712`)
- `ck_low28_loop` (`719..737` → `738`)
- Parameterized `ck_d1_read_loop10`, `ck_d1_read_loop11_806`, `ck_d1_digit_loop`, `ck_d1_tail_loop`
- `ck_cap32_loop` (`193..206` → `207`) -/

namespace CommitGolfCandidate
open CommitGolf CommitGolf.Riscv CommitGolf.ArtifactEncoding RiscvZkvm.Rv64 OracleComp

/-! ### Phase 3a: Stash `ml0`/`ml0+ml5` & Check `expectedProofLen` (`613..658`) -/

theorem ck_parse_len_check {b c : Nat}
    (k ml0 ml5 ml6 mh proofLen : Nat)
    (hk_pos : 1 ≤ k) (hk_le : k ≤ LENGTH)
    (hml_lt : ml0 + ml5 + ml6 < LENGTH) (hmh_lt : mh < 64)
    (hplen_le : proofLen ≤ submission.sizes.proof)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 613))
    (hx8 : state.getReg .x8 = BitVec.ofNat 64 ml0)
    (hx23 : state.getReg .x23 = BitVec.ofNat 64 proofLen)
    (hx27 : state.getReg .x27 = BitVec.ofNat 64 k)
    (hx28 : state.getReg .x28 = BitVec.ofNat 64 (ml0 + ml5))
    (hx29 : state.getReg .x29 = BitVec.ofNat 64 (ml0 + ml5 + ml6))
    (hx31 : state.getReg .x31 = BitVec.ofNat 64 mh)
    {comp : OracleComp World Bool}
    (hcont : proofLen = expectedProofLen k ml0 ml5 ml6 mh →
      ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 659) →
      s'.getReg .x1 = BitVec.ofNat 64 SCRATCH_IO →
      s'.getReg .x7 = BitVec.ofNat 64 (11 * (ml5 / 15) + ml5 % 15) →
      s'.getReg .x14 = BitVec.ofNat 64 (5 * (ml0 / 9) + ml0 % 9) →
      s'.getReg .x15 = BitVec.ofNat 64 (7 * (ml6 / 10) + ml6 % 10) →
      s'.getReg .x30 = BitVec.ofNat 64 (ml5 / 15) →
      (∀ r, r ∉ [.x1, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x30] → s'.getReg r = state.getReg r) →
      s'.getMem (BitVec.ofNat 64 SCRATCH_IO) = BitVec.ofNat 64 ml0 →
      s'.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8)) = BitVec.ofNat 64 (ml0 + ml5) →
      (∀ a, a < 2 ^ 64 → a < SCRATCH_IO → s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      CheckReach b s' comp c) :
    CheckReach (49 + b) state
      (if proofLen ≠ expectedProofLen k ml0 ml5 ml6 mh then pure false else comp) c := by
  have hM := ck_mem_eq; have hL := ck_len_eq
  have hps : submission.sizes.proof = 48 * LENGTH := rfl
  have hml0_lt : ml0 < 2 ^ 64 := by omega
  have hml5_lt : ml5 < 2 ^ 64 := by omega
  have hml6_lt : ml6 < 2 ^ 64 := by omega
  have hml_lt64 : ml0 + ml5 + ml6 < 2 ^ 64 := by omega
  have hio : SCRATCH_IO = 2 ^ 34 := rfl
  -- Execute 4 linear blocks: 613..624, 625..636, 637..648, 649..657
  let s1 := ckb_613_624.foldl execInstrBr state
  let s2 := ckb_625_636.foldl execInstrBr s1
  let s3 := ckb_637_648.foldl execInstrBr s2
  let s4 := ckb_649_657.foldl execInstrBr s3
  have hs1_val : ∀ (i : Nat) (hi : i < ckb_613_624.length),
      memoryArgumentsValid ((ckb_613_624.take i).foldl execInstrBr state) ckb_613_624[i] = true := by
    intro i hi; simp only [ckb_613_624, List.length_cons, List.length_nil] at hi
    interval_cases i
    · rfl
    · rfl
    · simp only [ckb_613_624, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
        List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]
      decide
    · simp only [ckb_613_624, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
        List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
        MachineState.getReg_setPC, setMem_getReg, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]
      decide
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 625) := by
    rw [pc_foldl_linear ckb_613_624 state (by decide), hpc, ← BitVec.ofNat_add]; rfl
  have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 637) := by
    rw [pc_foldl_linear ckb_625_636 s1 (by decide), hs1_pc, ← BitVec.ofNat_add]; rfl
  have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 649) := by
    rw [pc_foldl_linear ckb_637_648 s2 (by decide), hs2_pc, ← BitVec.ofNat_add]; rfl
  have hs4_pc : s4.pc = BitVec.ofNat 64 (0x1000 + 4 * 658) := by
    rw [pc_foldl_linear ckb_649_657 s3 (by decide), hs3_pc, ← BitVec.ofNat_add]; rfl
  have hs1_reg : ∀ r, r ∉ [.x1, .x6, .x12, .x14, .x15] → s1.getReg r = state.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved ckb_613_624 state r (reg_not_in_block ckb_613_624 [.x1, .x6, .x12, .x14, .x15] (by decide) r hr)
  have hs2_reg : ∀ r, r ∉ [.x6, .x7, .x11, .x12, .x15, .x16, .x30] → s2.getReg r = s1.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved ckb_625_636 s1 r (reg_not_in_block ckb_625_636 [.x6, .x7, .x11, .x12, .x15, .x16, .x30] (by decide) r hr)
  have hs3_reg : ∀ r, r ∉ [.x6, .x10, .x11] → s3.getReg r = s2.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved ckb_637_648 s2 r (reg_not_in_block ckb_637_648 [.x6, .x10, .x11] (by decide) r hr)
  have hs4_reg : ∀ r, r ∉ [.x6, .x10, .x11] → s4.getReg r = s3.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved ckb_649_657 s3 r (reg_not_in_block ckb_649_657 [.x6, .x10, .x11] (by decide) r hr)
  have hs4_reg0 : ∀ r, r ∉ [.x1, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x30] → s4.getReg r = state.getReg r := fun r hr =>
    (hs4_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
      ((hs3_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
        ((hs2_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
          (hs1_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm)))))
  have hs1_mem : ∀ a, s1.getMem a =
      ((state.setMem (BitVec.ofNat 64 SCRATCH_IO) (BitVec.ofNat 64 ml0)).setMem
        (BitVec.ofNat 64 (SCRATCH_IO + 8)) (BitVec.ofNat 64 (ml0 + ml5))).getMem a := fun a => by
    simp only [s1, ckb_613_624, List.foldl_cons, List.foldl_nil, execInstrBr,
      setPC_getMem, setReg_getMem, MachineState.getReg_setPC, setMem_getReg,
      getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, hx8, hx28]
    have hio0 : ((0#64 + signExtend12 0x1#12) <<< (0x22#6).toNat) + signExtend12 0x0#12 = BitVec.ofNat 64 SCRATCH_IO := by decide
    have hio8 : ((0#64 + signExtend12 0x1#12) <<< (0x22#6).toNat) + signExtend12 0x8#12 = BitVec.ofNat 64 (SCRATCH_IO + 8) := by decide
    rw [hio0, hio8]
    exact ck_setMem_getMem_congr (fun x => ck_setMem_getMem_congr (fun y => by simp only [setPC_getMem, setReg_getMem]) _ _ x) _ _ a
  have hs4_mem : ∀ a, s4.getMem a = s1.getMem a := fun a =>
    (foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_649_657 s3 a (by decide) (by simp)).trans
      ((foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_637_648 s2 a (by decide) (by simp)).trans
        (foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_625_636 s1 a (by decide) (by simp)))
  -- Key registers after s1: x1 = SCRATCH_IO, x14 = 5*(ml0/9) + ml0%9, x12 = ml5, x6 = 15
  have hs1_x1 : s1.getReg .x1 = BitVec.ofNat 64 SCRATCH_IO := by
    simp only [s1, ckb_613_624, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, setMem_getReg, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
  have hs1_x6 : s1.getReg .x6 = BitVec.ofNat 64 15 := by
    simp only [s1, ckb_613_624, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, setMem_getReg, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
  have hs1_x12 : s1.getReg .x12 = BitVec.ofNat 64 ml5 := by
    simp only [s1, ckb_613_624, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, setMem_getReg, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, hx8, hx28]
    rw [ck_ofNat_sub (by omega) (by omega)]; congr 1; omega
  have hs1_x14 : s1.getReg .x14 = BitVec.ofNat 64 (5 * (ml0 / 9) + ml0 % 9) := by
    simp only [s1, ckb_613_624, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, setMem_getReg, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, hx8,
      show 0#64 + signExtend12 0x9#12 = BitVec.ofNat 64 9 by decide,
      show 0#64 + signExtend12 0x5#12 = BitVec.ofNat 64 5 by decide,
      ck_rv64_divu hml0_lt (by decide : 9 < 2 ^ 64) (by decide),
      ck_rv64_remu hml0_lt (by decide : 9 < 2 ^ 64) (by decide),
      ck_ofNat_mul, ck_ofNat_add]
    congr 1; omega
  -- Key registers after s2: x30 = ml5/15, x7 = 11*(ml5/15) + ml5%15, x15 = 7*(ml6/10) + ml6%10
  have hs1_x28 : s1.getReg .x28 = BitVec.ofNat 64 (ml0 + ml5) := (hs1_reg .x28 (by decide)).trans hx28
  have hs1_x29 : s1.getReg .x29 = BitVec.ofNat 64 (ml0 + ml5 + ml6) := (hs1_reg .x29 (by decide)).trans hx29
  have hs2_x30 : s2.getReg .x30 = BitVec.ofNat 64 (ml5 / 15) := by
    simp only [s2, ckb_625_636, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      hs1_x12, hs1_x6, ck_rv64_divu hml5_lt (by decide : 15 < 2 ^ 64) (by decide)]
  have hs2_x7 : s2.getReg .x7 = BitVec.ofNat 64 (11 * (ml5 / 15) + ml5 % 15) := by
    simp only [s2, ckb_625_636, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      hs1_x12, hs1_x6, show 0#64 + signExtend12 0xb#12 = BitVec.ofNat 64 11 by decide,
      ck_rv64_divu hml5_lt (by decide : 15 < 2 ^ 64) (by decide),
      ck_rv64_remu hml5_lt (by decide : 15 < 2 ^ 64) (by decide),
      ck_ofNat_mul, ck_ofNat_add]
    congr 1; omega
  have hs2_x15 : s2.getReg .x15 = BitVec.ofNat 64 (7 * (ml6 / 10) + ml6 % 10) := by
    have hsub6 : BitVec.ofNat 64 (ml0 + ml5 + ml6) - BitVec.ofNat 64 (ml0 + ml5) = BitVec.ofNat 64 ml6 := by
      rw [ck_ofNat_sub (by omega) hml_lt64]; congr 1; omega
    simp only [s2, ckb_625_636, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      hs1_x28, hs1_x29, hsub6,
      show 0#64 + signExtend12 0xa#12 = BitVec.ofNat 64 10 by decide,
      show 0#64 + signExtend12 0x7#12 = BitVec.ofNat 64 7 by decide,
      ck_rv64_divu hml6_lt (by decide : 10 < 2 ^ 64) (by decide),
      ck_rv64_remu hml6_lt (by decide : 10 < 2 ^ 64) (by decide),
      ck_ofNat_mul, ck_ofNat_add]
    congr 1; omega
  -- Key registers after s3 & s4: x10 = expectedProofLen k ml0 ml5 ml6 mh
  have hs2_x14 : s2.getReg .x14 = BitVec.ofNat 64 (5 * (ml0 / 9) + ml0 % 9) := (hs2_reg .x14 (by decide)).trans hs1_x14
  have hs2_x27 : s2.getReg .x27 = BitVec.ofNat 64 k := (hs2_reg .x27 (by decide)).trans ((hs1_reg .x27 (by decide)).trans hx27)
  have hs2_x29 : s2.getReg .x29 = BitVec.ofNat 64 (ml0 + ml5 + ml6) := (hs2_reg .x29 (by decide)).trans hs1_x29
  have hs3_x10 : s3.getReg .x10 = BitVec.ofNat 64 (k * 14 + (ml0 + ml5 + ml6) * 28 +
      (5 * (ml0 / 9) + ml0 % 9) + (11 * (ml5 / 15) + ml5 % 15) + (7 * (ml6 / 10) + ml6 % 10)) := by
    simp only [s3, ckb_637_648, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      hs2_x27, hs2_x29, hs2_x14, hs2_x7, hs2_x15,
      show 0#64 + signExtend12 0xe#12 = BitVec.ofNat 64 14 by decide,
      show 0#64 + signExtend12 0x1c#12 = BitVec.ofNat 64 28 by decide,
      ck_ofNat_mul, ck_ofNat_add]
  have hs3_x11 : s3.getReg .x11 = BitVec.ofNat 64 ((5 * k + 7) / 8) := by
    have hk5 : k * 5 + 7 < 2 ^ 64 := by omega
    simp only [s3, ckb_637_648, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      hs2_x27, show 0#64 + signExtend12 0x5#12 = BitVec.ofNat 64 5 by decide,
      show signExtend12 0x7#12 = BitVec.ofNat 64 7 by decide,
      show (0x3#6).toNat = 3 from rfl, ck_ofNat_mul, ck_ofNat_add, ck_ofNat_shr _ 3 hk5]
    congr 1; rw [show 2 ^ 3 = 8 by decide, Nat.mul_comm]
  have hs4_x10 : s4.getReg .x10 = BitVec.ofNat 64 (expectedProofLen k ml0 ml5 ml6 mh) := by
    have hs3_x29 : s3.getReg .x29 = BitVec.ofNat 64 (ml0 + ml5 + ml6) := (hs3_reg .x29 (by decide)).trans hs2_x29
    have hs3_x30 : s3.getReg .x30 = BitVec.ofNat 64 (ml5 / 15) := (hs3_reg .x30 (by decide)).trans hs2_x30
    have hs3_x31 : s3.getReg .x31 = BitVec.ofNat 64 mh :=
      (hs3_reg .x31 (by decide)).trans ((hs2_reg .x31 (by decide)).trans ((hs1_reg .x31 (by decide)).trans hx31))
    have hq5_le : ml5 / 15 ≤ ml5 := Nat.div_le_self _ _
    have hp3_lt : (ml0 + ml5 + ml6 + ml5 / 15) * 3 + 7 < 2 ^ 64 := by omega
    simp only [s4, ckb_649_657, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      hs3_x10, hs3_x11, hs3_x29, hs3_x30, hs3_x31,
      show 0#64 + signExtend12 0x3#12 = BitVec.ofNat 64 3 by decide,
      show signExtend12 0x7#12 = BitVec.ofNat 64 7 by decide,
      show (0x3#6).toNat = 3 from rfl, show (0x5#6).toNat = 5 from rfl,
      ck_ofNat_mul, ck_ofNat_add, ck_ofNat_shl, ck_ofNat_shr _ 3 hp3_lt]
    congr 1
    have hk0 : ¬(k = 0) := by omega
    unfold expectedProofLen; simp only [hk0, ↓reduceIte]
    rw [show (2 ^ 3 : Nat) = 8 by decide, show (2 ^ 5 : Nat) = 32 by decide,
        Nat.mul_comm (ml0 + ml5 + ml6 + ml5 / 15) 3, Nat.mul_comm k 14,
        Nat.mul_comm (ml0 + ml5 + ml6) 28, Nat.mul_comm mh 32]
  have hexp_lt64 : expectedProofLen k ml0 ml5 ml6 mh < 2 ^ 64 := by
    have hk0 : ¬(k = 0) := by omega
    unfold expectedProofLen; simp only [hk0, ↓reduceIte]
    have : ml0 / 9 ≤ ml0 := Nat.div_le_self _ _; have : ml0 % 9 < 9 := Nat.mod_lt _ (by decide)
    have : ml5 / 15 ≤ ml5 := Nat.div_le_self _ _; have : ml5 % 15 < 15 := Nat.mod_lt _ (by decide)
    have : ml6 / 10 ≤ ml6 := Nat.div_le_self _ _; have : ml6 % 10 < 10 := Nat.mod_lt _ (by decide)
    have : (5 * k + 7) / 8 ≤ 5 * k + 7 := Nat.div_le_self _ _
    have : (3 * (ml0 + ml5 + ml6 + ml5 / 15) + 7) / 8 ≤ 3 * (ml0 + ml5 + ml6 + ml5 / 15) + 7 := Nat.div_le_self _ _
    omega
  -- Execute 613..657 then branch 658 (`BNE x10 x23 -1152 -> 370`)
  let sBr := execInstrBr s4 (.BNE .x10 .x23 0x1b80#13)
  have hBr_reg : ∀ r, sBr.getReg r = s4.getReg r := fun r => getReg_execInstrBr_of_ne s4 _ r (by simp [instrDestReg])
  have hBr_mem : ∀ a, sBr.getMem a = s4.getMem a := fun a => getMem_execInstrBr_of_no_write s4 _ a rfl
  have hs4_x23 : s4.getReg .x23 = BitVec.ofNat 64 proofLen := (hs4_reg0 .x23 (by decide)).trans hx23
  refine checkReach_mono (b1 := ckb_613_624.length + (ckb_625_636.length + (ckb_637_648.length + (ckb_649_657.length + (1 + (3 + b)))))) ?_
    (by change 12 + (12 + (12 + (9 + (1 + (3 + b))))) ≤ _; omega) le_rfl
  apply checkReach_linear ckb_613_624 ckbm_613_624 (by decide) (by decide) state hpc hs1_val
  apply checkReach_linear ckb_625_636 ckbm_625_636 (by decide) (by decide) s1 hs1_pc
    (fun i hi => by simp only [ckb_625_636, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
  apply checkReach_linear ckb_637_648 ckbm_637_648 (by decide) (by decide) s2 hs2_pc
    (fun i hi => by simp only [ckb_637_648, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
  apply checkReach_linear ckb_649_657 ckbm_649_657 (by decide) (by decide) s3 hs3_pc
    (fun i hi => by simp only [ckb_649_657, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
  apply checkReach_single (.BNE .x10 .x23 0x1b80#13) (by decide) ckd_658 (by simp) s4 hs4_pc rfl
  by_cases hne : proofLen ≠ expectedProofLen k ml0 ml5 ml6 mh
  · rw [if_pos hne]
    have hpc_rej : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 370) := by
      have hnz : (s4.getReg .x10 != s4.getReg .x23) = true := bne_iff_ne.mpr (by
        rw [hs4_x10, hs4_x23]; exact ck_bv64_ne hexp_lt64 (by omega) hne.symm)
      simp only [sBr, execInstrBr, hnz, ↓reduceIte, setPC_pc, hs4_pc]
      rw [ck_se13_neg 1152 (by decide) (by decide),
          show (0x1000 + 4 * 658 : Nat) = (0x1000 + 4 * 370) + 1152 by decide, ck_add_neg _ 1152 (by decide)]
    exact checkReach_mono (checkReach_reject sBr hpc_rej) (by omega) (Nat.zero_le _)
  · rw [if_neg hne]
    have heq : proofLen = expectedProofLen k ml0 ml5 ml6 mh := Classical.not_not.mp hne
    have hpc_ok : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 659) := by
      have hsame : s4.getReg .x10 = s4.getReg .x23 := by rw [hs4_x10, hs4_x23, heq]
      simp only [sBr, execInstrBr, hsame, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, setPC_pc, hs4_pc, pc_add_4]
    refine checkReach_mono (hcont heq sBr hpc_ok
      ((hBr_reg .x1).trans ((hs4_reg .x1 (by decide)).trans ((hs3_reg .x1 (by decide)).trans ((hs2_reg .x1 (by decide)).trans hs1_x1))))
      ((hBr_reg .x7).trans ((hs4_reg .x7 (by decide)).trans ((hs3_reg .x7 (by decide)).trans hs2_x7)))
      ((hBr_reg .x14).trans ((hs4_reg .x14 (by decide)).trans ((hs3_reg .x14 (by decide)).trans hs2_x14)))
      ((hBr_reg .x15).trans ((hs4_reg .x15 (by decide)).trans ((hs3_reg .x15 (by decide)).trans hs2_x15)))
      ((hBr_reg .x30).trans ((hs4_reg .x30 (by decide)).trans ((hs3_reg .x30 (by decide)).trans hs2_x30)))
      (fun r hr => (hBr_reg r).trans (hs4_reg0 r hr))
      (by rw [hBr_mem, hs4_mem, hs1_mem, MachineState.getMem_setMem_ne (by decide), MachineState.getMem_setMem_eq])
      (by rw [hBr_mem, hs4_mem, hs1_mem, MachineState.getMem_setMem_eq])
      (fun a ha hlt_a => by
        rw [hBr_mem, hs4_mem, hs1_mem,
            MachineState.getMem_setMem_ne (ck_bv64_ne ha (by unfold SCRATCH_IO; omega) (by omega)),
            MachineState.getMem_setMem_ne (ck_bv64_ne ha (by unfold SCRATCH_IO; omega) (by omega))]))
      (by omega) le_rfl

theorem ck_u5_loop {b c : Nat}
    (bits5Base : Nat) (bits5Bytes : List Byte)
    (n : Nat) (hn_lt : n < 3 * LENGTH)
    (hsrc_mem : bits5Base + bits5Bytes.length ≤ MEMORY_BYTES)
    (hsrc_lt_5b : bits5Base + bits5Bytes.length ≤ SCRATCH_5BIT)
    (i rem : Nat) (hsum : i + rem = n)
    (prev : List Nat) (hprev_len : prev.length = i) (hprev_lt : ∀ v ∈ prev, v < 32)
    (buf bits pos : Nat) (hbits : bits < 8) (hbuf : buf < 2 ^ bits)
    (hpos_le : pos ≤ bits5Bytes.length) (hlen_rem : bits5Bytes.length - pos = (5 * rem + 7 - bits) / 8)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 677))
    (hx10 : state.getReg .x10 = BitVec.ofNat 64 buf)
    (hx11 : state.getReg .x11 = BitVec.ofNat 64 bits)
    (hx27 : state.getReg .x27 = BitVec.ofNat 64 n)
    (hx13 : state.getReg .x13 = 5#64)
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 i)
    (hx22 : state.getReg .x22 = BitVec.ofNat 64 (bits5Base + pos))
    (hx23 : state.getReg .x23 = BitVec.ofNat 64 SCRATCH_5BIT)
    (hsrc : ∀ j (hj : j < bits5Bytes.length),
      state.getByte (BitVec.ofNat 64 (bits5Base + j)) = bits5Bytes[j])
    (hprev : ∀ j (hj : j < i),
      state.getByte (BitVec.ofNat 64 (SCRATCH_5BIT + j)) = BitVec.ofNat 8 (prev[j]'(hprev_len.symm ▸ hj)))
    {f : List Nat → OracleComp World Bool}
    (hcont : ∀ ys, unpack5Loop rem (bits5Bytes.drop pos) buf bits = some ys →
      (∀ v ∈ prev ++ ys, v < 32) → (hpy : (prev ++ ys).length = n) →
      ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 692) →
      s'.getReg .x22 = BitVec.ofNat 64 (bits5Base + bits5Bytes.length) →
      s'.getReg .x23 = BitVec.ofNat 64 SCRATCH_5BIT →
      s'.getReg .x20 = BitVec.ofNat 64 n →
      (∀ r, r ∉ [.x6, .x7, .x10, .x11, .x20, .x22] → s'.getReg r = state.getReg r) →
      (∀ j (hj : j < n),
        s'.getByte (BitVec.ofNat 64 (SCRATCH_5BIT + j)) = BitVec.ofNat 8 ((prev ++ ys)[j]'(hpy.symm ▸ hj))) →
      (∀ a, a < 2 ^ 64 → (a < SCRATCH_5BIT ∨ SCRATCH_5BIT + 3 * LENGTH ≤ a) →
        s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      CheckReach b s' (f (prev ++ ys)) c) :
    CheckReach (14 * rem + 5 + b) state
      (match unpack5Loop rem (bits5Bytes.drop pos) buf bits with
       | none => pure false
       | some ys => f (prev ++ ys)) c := by
  have hM := ck_mem_eq; have hL := ck_len_eq
  have h5b_lt : SCRATCH_5BIT + 3 * LENGTH ≤ MEMORY_BYTES := by unfold SCRATCH_5BIT; omega
  induction rem generalizing i prev buf bits pos state with
  | zero =>
    have hi_eq : i = n := by omega
    have hpos_eq : pos = bits5Bytes.length := by omega
    have hdrop_nil : bits5Bytes.drop pos = [] := List.drop_eq_nil_of_le (by omega)
    let s115 := execInstrBr state (.BGEU .x20 .x27 0x38#13)
    let sEnd := execInstrBr s115 (.BNE .x10 .x0 0x1afc#13)
    have h115_pc : s115.pc = BitVec.ofNat 64 (0x1000 + 4 * 691) := by
      have hult : BitVec.ult (BitVec.ofNat 64 i) (BitVec.ofNat 64 n) = false := ck_ult_of_ge (by omega) (by omega) (by omega)
      simp only [s115, execInstrBr, hx20, hx27, hpc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0x0038#13 = BitVec.ofNat 64 56 by decide, ck_ofNat_add]
    have h115_reg : ∀ r, s115.getReg r = state.getReg r := fun r => getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    have h115_mem : ∀ a, s115.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    have hEnd_reg : ∀ r, sEnd.getReg r = state.getReg r := fun r => (getReg_execInstrBr_of_ne s115 _ r (by simp [instrDestReg])).trans (h115_reg r)
    have hEnd_mem : ∀ a, sEnd.getMem a = state.getMem a := fun a => (getMem_execInstrBr_of_no_write s115 _ a rfl).trans (h115_mem a)
    have hbuf_lt64 : buf < 2 ^ 64 := lt_of_lt_of_le hbuf (Nat.pow_le_pow_right (by decide) (by omega))
    simp only [Nat.mul_zero, Nat.zero_add, hdrop_nil, unpack5Loop, List.isEmpty_nil, true_and]
    rw [show 5 + b = 1 + (1 + (3 + b)) by omega]
    apply checkReach_single (.BGEU .x20 .x27 0x38#13) (by decide) ckd_677 (by simp) state hpc rfl
    apply checkReach_single (.BNE .x10 .x0 0x1afc#13) (by decide) ckd_691 (by simp) s115 h115_pc rfl
    by_cases hbz : buf = 0
    · simp only [hbz, ↓reduceIte]
      have hEnd_pc : sEnd.pc = BitVec.ofNat 64 (0x1000 + 4 * 692) := by
        have h10 : s115.getReg .x10 = 0#64 := by rw [h115_reg, hx10, hbz]
        simp only [sEnd, execInstrBr, h10, getReg_x0, h115_pc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
      exact checkReach_mono (hcont [] (by simp [hdrop_nil, unpack5Loop, hbz])
        (by simpa using hprev_lt) (by simp [hprev_len, hi_eq]) sEnd hEnd_pc
        (by rw [hEnd_reg, hx22, hpos_eq]) ((hEnd_reg .x23).trans hx23)
        (by rw [hEnd_reg, hx20, hi_eq])
        (fun r _ => hEnd_reg r)
        (fun j hj => by
          rw [ck_getByte_of_getMem_eq sEnd state _ (hEnd_mem _)]
          simp only [List.append_nil]
          exact hprev j (by omega))
        (fun a _ _ => hEnd_mem _)) (by omega) le_rfl
    · simp only [hbz, ↓reduceIte]
      have hEnd_pc : sEnd.pc = BitVec.ofNat 64 (0x1000 + 4 * 370) := by
        have h10 : s115.getReg .x10 = BitVec.ofNat 64 buf := (h115_reg .x10).trans hx10
        have hneq : (BitVec.ofNat 64 buf != 0#64) = true := by
          simp only [bne_iff_ne]; exact ck_bv64_ne hbuf_lt64 (by decide) hbz
        simp only [sEnd, execInstrBr, h10, getReg_x0, h115_pc, hneq, ↓reduceIte, setPC_pc]
        rw [show signExtend13 0x1afc#13 = BitVec.ofNat 64 (2 ^ 64 - 1284) by decide, ck_ofNat_add]
        apply BitVec.eq_of_toNat_eq; decide
      exact checkReach_mono (checkReach_reject sEnd hEnd_pc) (by omega) (Nat.zero_le _)
  | succ rem' ih =>
    have hi_lt : i < n := by omega
    -- Helper: from pc = 110 with updated `(buf', bits', pos')` (`5 ≤ bits' < 13`, `buf' < 2 ^ bits'`)
    have htail : ∀ (s108 : MachineState) (buf' bits' pos' : Nat),
        5 ≤ bits' → bits' < 13 → buf' < 2 ^ bits' →
        pos' ≤ bits5Bytes.length → bits5Bytes.length - pos' = (5 * rem' + 7 - (bits' - 5)) / 8 →
        s108.pc = BitVec.ofNat 64 (0x1000 + 4 * 684) →
        s108.getReg .x10 = BitVec.ofNat 64 buf' →
        s108.getReg .x11 = BitVec.ofNat 64 bits' →
        s108.getReg .x27 = BitVec.ofNat 64 n →
        s108.getReg .x13 = 5#64 →
        s108.getReg .x20 = BitVec.ofNat 64 i →
        s108.getReg .x22 = BitVec.ofNat 64 (bits5Base + pos') →
        s108.getReg .x23 = BitVec.ofNat 64 SCRATCH_5BIT →
        (∀ r, r ∉ [.x6, .x7, .x10, .x11, .x20, .x22] → s108.getReg r = state.getReg r) →
        (∀ a, s108.getMem a = state.getMem a) →
        (unpack5Loop (rem' + 1) (bits5Bytes.drop pos) buf bits =
          (unpack5Loop rem' (bits5Bytes.drop pos') (buf' >>> 5) (bits' - 5)).map ((buf' % 32) :: ·)) →
        CheckReach (7 + (14 * rem' + 5 + b)) s108
          (match unpack5Loop (rem' + 1) (bits5Bytes.drop pos) buf bits with
           | none => pure false
           | some ys => f (prev ++ ys)) c := by
      intro s108 buf' bits' pos' hbits'_ge hbits'_lt hbuf'_lt hpos'_le hlen'_rem
        hs107_pc hs107_10 hs107_11 hs107_12 hs107_13 hs107_20 hs107_22 hs107_23 hs107_reg hs107_mem hunp_eq
      let v := buf' % 32
      have hv_lt : v < 32 := Nat.mod_lt _ (by decide)
      have hbuf'_lt64 : buf' < 2 ^ 64 := lt_of_lt_of_le hbuf'_lt (Nat.pow_le_pow_right (by decide) (by omega))
      let s114 := checkBlk_108_113.foldl execInstrBr s108
      let sJ := execInstrBr s114 (.JAL .x0 0x1fffcc#21)
      have h108_val : ∀ (k : Nat) (hk : k < checkBlk_108_113.length),
          memoryArgumentsValid ((checkBlk_108_113.take k).foldl execInstrBr s108) checkBlk_108_113[k] = true := by
        intro k hk
        simp only [checkBlk_108_113, List.length_cons, List.length_nil] at hk
        interval_cases k
        · rfl
        · rfl
        · simp only [checkBlk_108_113, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
            List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
            MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hs107_23, hs107_20,
            ck_ofNat_add, show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
          exact ck_accessValid_1 _ (by unfold SCRATCH_5BIT; omega)
        · rfl
        · rfl
        · rfl
      have h114_pc : s114.pc = BitVec.ofNat 64 (0x1000 + 4 * 690) := by
        rw [pc_foldl_linear checkBlk_108_113 s108 (by decide), hs107_pc, ← BitVec.ofNat_add]; rfl
      have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 677) := by
        simp only [sJ, execInstrBr, setPC_pc, h114_pc]
        rw [show signExtend21 0x1fffcc#21 = BitVec.ofNat 64 (2 ^ 64 - 52) by decide, ck_ofNat_add]
        apply BitVec.eq_of_toNat_eq; decide
      have hJ_reg : ∀ r, r ∉ [.x6, .x7, .x10, .x11, .x20] → sJ.getReg r = s108.getReg r := fun r hr =>
        (ck_getReg_jal_x0 s114 _ r).trans
          (foldl_execInstrBr_getReg_preserved checkBlk_108_113 s108 r
            (reg_not_in_block checkBlk_108_113 [.x6, .x7, .x10, .x11, .x20] (by decide) r hr))
      have hJ_x10 : sJ.getReg .x10 = BitVec.ofNat 64 (buf' >>> 5) := by
        rw [ck_getReg_jal_x0]
        simp only [s114, checkBlk_108_113, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, ck_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hs107_10, show (0x05#6).toNat = 5 from rfl, ck_ofNat_shr _ 5 hbuf'_lt64, Nat.shiftRight_eq_div_pow]
      have hJ_x11 : sJ.getReg .x11 = BitVec.ofNat 64 (bits' - 5) := by
        rw [ck_getReg_jal_x0]
        simp only [s114, checkBlk_108_113, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, ck_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hs107_11, show signExtend12 0xffb#12 = BitVec.ofNat 64 (2 ^ 64 - 5) by decide, ck_ofNat_add]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]
        rw [show bits' + (2 ^ 64 - 5) = (bits' - 5) + 2 ^ 64 by omega, Nat.add_mod_right]
      have hJ_x20 : sJ.getReg .x20 = BitVec.ofNat 64 (i + 1) := by
        rw [ck_getReg_jal_x0]
        simp only [s114, checkBlk_108_113, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, ck_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hs107_20, show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
      have hJ_mem : ∀ a, sJ.getMem a = (state.setByte (BitVec.ofNat 64 (SCRATCH_5BIT + i)) (BitVec.ofNat 8 v)).getMem a := by
        intro a
        have htrunc : (BitVec.ofNat 64 buf' &&& signExtend12 0x01f#12).truncate 8 = BitVec.ofNat 8 v := by
          rw [show signExtend12 0x01f#12 = BitVec.ofNat 64 (2 ^ 5 - 1) by decide,
            ck_ofNat_and_pow2 _ 5 (by decide), ck_truncate8_ofNat]; rfl
        rw [getMem_execInstrBr_of_no_write s114 _ a rfl]
        simp only [s114, checkBlk_108_113, List.foldl_cons, List.foldl_nil, execInstrBr,
          setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hs107_10, hs107_20, hs107_23, ck_ofNat_add, show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero, htrunc]
        exact ck_setByte_getMem_congr (fun x => by simp only [setPC_getMem, setReg_getMem, hs107_mem]) _ _ a
      have hJ_byte : ∀ a, sJ.getByte a = (state.setByte (BitVec.ofNat 64 (SCRATCH_5BIT + i)) (BitVec.ofNat 8 v)).getByte a := fun a => by
        simp only [MachineState.getByte, hJ_mem]
      have hmatch_eq : (match unpack5Loop (rem' + 1) (bits5Bytes.drop pos) buf bits with
            | none => pure false | some ys => f (prev ++ ys)) =
          (match unpack5Loop rem' (bits5Bytes.drop pos') (buf' >>> 5) (bits' - 5) with
            | none => pure false | some ys => f ((prev ++ [v]) ++ ys)) := by
        rw [hunp_eq]
        cases unpack5Loop rem' (bits5Bytes.drop pos') (buf' >>> 5) (bits' - 5) with
        | none => rfl
        | some ys => simp [v, List.append_assoc]
      rw [hmatch_eq, show 7 + (14 * rem' + 5 + b) = checkBlk_108_113.length + (1 + (14 * rem' + 5 + b)) by
        change 7 + _ = 6 + (1 + _); omega]
      apply checkReach_linear checkBlk_108_113 ckbm_u5_ext (by decide) (by decide) s108 hs107_pc h108_val
      apply checkReach_single (.JAL .x0 0x1fffcc#21) (by decide) ckd_690 (by simp) s114 h114_pc rfl
      have hbuf'_shr_lt : buf' >>> 5 < 2 ^ (bits' - 5) := by
        rw [Nat.shiftRight_eq_div_pow]
        apply Nat.div_lt_of_lt_mul
        rw [← Nat.pow_add, show 5 + (bits' - 5) = bits' by omega]; exact hbuf'_lt
      exact ih (i + 1) (by omega) (prev ++ [v]) (by simp [hprev_len])
        (fun w hw => by simp only [List.mem_append, List.mem_singleton] at hw; rcases hw with hw | rfl; exact hprev_lt w hw; exact hv_lt)
        (buf' >>> 5) (bits' - 5) pos' (by omega) hbuf'_shr_lt hpos'_le hlen'_rem sJ hJ_pc
        hJ_x10 hJ_x11 ((hJ_reg .x27 (by decide)).trans hs107_12) ((hJ_reg .x13 (by decide)).trans hs107_13)
        hJ_x20 ((hJ_reg .x22 (by decide)).trans hs107_22) ((hJ_reg .x23 (by decide)).trans hs107_23)
        (fun j hj => by
          rw [hJ_byte, ck_setByte_getByte_of_ne _ (bits5Base + j) (SCRATCH_5BIT + i) _
            (by omega) (by unfold SCRATCH_5BIT; omega) (by unfold SCRATCH_5BIT at *; omega)]
          exact hsrc j hj)
        (fun j hj => by
          rw [hJ_byte]
          by_cases hji : j = i
          · subst hji; rw [ck_setByte_getByte_eq]
            simp only [List.getElem_append_right (by omega : prev.length ≤ j), hprev_len, Nat.sub_self, List.getElem_singleton]
          · rw [ck_setByte_getByte_of_ne _ (SCRATCH_5BIT + j) (SCRATCH_5BIT + i) _
              (by unfold SCRATCH_5BIT; omega) (by unfold SCRATCH_5BIT; omega) (by omega),
              List.getElem_append_left (by omega : j < prev.length)]
            exact hprev j (by omega))
        (fun ys hys hall_lt hlen_ys s' hpc' hx22' hx23' hx20' hreg' hbytes' hmem' => by
          have hys_full : unpack5Loop (rem' + 1) (bits5Bytes.drop pos) buf bits = some (v :: ys) := by
            rw [hunp_eq, hys]; rfl
          have heq_l : (prev ++ [v]) ++ ys = prev ++ (v :: ys) := by simp
          have hall_lt' : ∀ w ∈ prev ++ (v :: ys), w < 32 := by rw [← heq_l]; exact hall_lt
          have hlen_ys' : (prev ++ (v :: ys)).length = n := by rw [← heq_l]; exact hlen_ys
          rw [heq_l]
          exact hcont (v :: ys) hys_full hall_lt' hlen_ys' s' hpc' hx22' hx23' hx20'
            (fun r hr => (hreg' r hr).trans ((hJ_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans (hs107_reg r hr)))
            (fun j hj => by
              have hget : ∀ (l1 l2 : List Nat) (hl : l1 = l2) (h1 : j < l1.length),
                  l1[j]'h1 = l2[j]'(hl ▸ h1) := by rintro l _ rfl _; rfl
              exact (hbytes' j hj).trans (congrArg (BitVec.ofNat 8) (hget _ _ heq_l _)))
            (fun a ha hout => (hmem' a ha hout).trans (by
              rw [hJ_mem, ck_setByte_getMem_of_region_disj _ a (SCRATCH_5BIT + i) SCRATCH_5BIT (SCRATCH_5BIT + 3 * LENGTH) _
                ha (by unfold SCRATCH_5BIT; omega) (by unfold SCRATCH_5BIT; omega) (by omega) hout])))
    let s102 := execInstrBr state (.BGEU .x20 .x27 0x38#13)
    have h102_pc : s102.pc = BitVec.ofNat 64 (0x1000 + 4 * 678) := by
      have hult : BitVec.ult (BitVec.ofNat 64 i) (BitVec.ofNat 64 n) = true := ck_ult_of_lt (by omega) (by omega) hi_lt
      simp only [s102, execInstrBr, hx20, hx27, hpc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
    have h102_reg : ∀ r, s102.getReg r = state.getReg r := fun r => getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    have h102_mem : ∀ a, s102.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    let sBr := execInstrBr s102 (.BGEU .x11 .x13 0x0018#13)
    have hBr_reg : ∀ r, sBr.getReg r = state.getReg r := fun r => (getReg_execInstrBr_of_ne s102 _ r (by simp [instrDestReg])).trans (h102_reg r)
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => (getMem_execInstrBr_of_no_write s102 _ a rfl).trans (h102_mem a)
    by_cases h5 : bits < 5
    · have hpos_lt : pos < bits5Bytes.length := by omega
      have hdrop_cons : bits5Bytes.drop pos = bits5Bytes[pos]'hpos_lt :: bits5Bytes.drop (pos + 1) :=
        List.drop_eq_getElem_cons hpos_lt
      let b0 := bits5Bytes[pos]'hpos_lt
      let buf' := buf ||| (b0.toNat <<< bits)
      have hb0_sh_lt : b0.toNat <<< bits < 2 ^ (bits + 8) := by
        rw [Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_comm (2 ^ bits)]
        have hb0 : b0.toNat < 2 ^ 8 := b0.isLt
        exact Nat.mul_lt_mul_of_pos_right hb0 (by positivity)
      have hbuf'_lt : buf' < 2 ^ (bits + 8) :=
        Nat.or_lt_two_pow (lt_of_lt_of_le hbuf (Nat.pow_le_pow_right (by decide) (by omega))) hb0_sh_lt
      have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 679) := by
        have hult : BitVec.ult (BitVec.ofNat 64 bits) 5#64 = true := ck_ult_of_lt (by omega) (by decide) h5
        simp only [sBr, execInstrBr, h102_reg, hx11, hx13, h102_pc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
      let s108 := checkBlk_103_107.foldl execInstrBr sBr
      have h103_val : ∀ (k : Nat) (hk : k < checkBlk_103_107.length),
          memoryArgumentsValid ((checkBlk_103_107.take k).foldl execInstrBr sBr) checkBlk_103_107[k] = true := by
        intro k hk
        simp only [checkBlk_103_107, List.length_cons, List.length_nil] at hk
        interval_cases k
        · simp only [List.take_zero, List.foldl_nil, checkBlk_103_107, List.getElem_cons_zero,
            memoryArgumentsValid, memAccess, hBr_reg, hx22, show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
          exact ck_accessValid_1 _ (by omega)
        · rfl
        · rfl
        · rfl
        · rfl
      have h108_pc : s108.pc = BitVec.ofNat 64 (0x1000 + 4 * 684) := by
        rw [pc_foldl_linear checkBlk_103_107 sBr (by decide), hBr_pc, ← BitVec.ofNat_add]; rfl
      have h108_mem : ∀ a, s108.getMem a = state.getMem a := fun a =>
        (foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_103_107 sBr a (by decide) (by simp)).trans (hBr_mem a)
      have h108_reg : ∀ r, r ∉ [.x6, .x10, .x11, .x22] → s108.getReg r = state.getReg r := fun r hr =>
        (foldl_execInstrBr_getReg_preserved checkBlk_103_107 sBr r
          (reg_not_in_block checkBlk_103_107 [.x6, .x10, .x11, .x22] (by decide) r hr)).trans (hBr_reg r)
      have h108_x10 : s108.getReg .x10 = BitVec.ofNat 64 buf' := by
        have hbuf_lt64 : buf < 2 ^ 64 := lt_of_lt_of_le hbuf (Nat.pow_le_pow_right (by decide) (by omega))
        have hb0_lt64 : b0.toNat <<< bits < 2 ^ 64 := lt_of_lt_of_le hb0_sh_lt (Nat.pow_le_pow_right (by decide) (by omega))
        have hgb : sBr.getByte (BitVec.ofNat 64 (bits5Base + pos)) = b0 :=
          (ck_getByte_of_getMem_eq sBr state _ (hBr_mem _)).trans (hsrc pos hpos_lt)
        simp only [s108, checkBlk_103_107, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hBr_reg, hx10, hx11, hx22, show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero,
          hgb, ck_zeroExtend64_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bits < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : bits < 64), ck_ofNat_shl, ← Nat.shiftLeft_eq,
          ck_ofNat_or buf (b0.toNat <<< bits) hbuf_lt64 hb0_lt64]; rfl
      have h108_x11 : s108.getReg .x11 = BitVec.ofNat 64 (bits + 8) := by
        simp only [s108, checkBlk_103_107, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hBr_reg, hx11, show signExtend12 0x008#12 = BitVec.ofNat 64 8 by decide, ck_ofNat_add]
      have h108_x22 : s108.getReg .x22 = BitVec.ofNat 64 (bits5Base + (pos + 1)) := by
        simp only [s108, checkBlk_103_107, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hBr_reg, hx22, show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      rw [show 14 * (rem' + 1) + 5 + b = 1 + (1 + (checkBlk_103_107.length + (7 + (14 * rem' + 5 + b)))) by
        change 14 * (rem' + 1) + 5 + b = 1 + (1 + (5 + (7 + (14 * rem' + 5 + b)))); omega]
      apply checkReach_single (.BGEU .x20 .x27 0x38#13) (by decide) ckd_677 (by simp) state hpc rfl
      apply checkReach_single (.BGEU .x11 .x13 0x0018#13) (by decide) ckd_678 (by simp) s102 h102_pc rfl
      apply checkReach_linear checkBlk_103_107 ckbm_u5_refill (by decide) (by decide) sBr hBr_pc h103_val
      exact htail s108 buf' (bits + 8) (pos + 1) (by omega) (by omega) hbuf'_lt (by omega) (by omega)
        h108_pc h108_x10 h108_x11 ((h108_reg .x27 (by decide)).trans hx27) ((h108_reg .x13 (by decide)).trans hx13)
        ((h108_reg .x20 (by decide)).trans hx20) h108_x22 ((h108_reg .x23 (by decide)).trans hx23)
        (fun r hr => h108_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))) h108_mem
        (by rw [hdrop_cons, unpack5Loop]; simp only [h5, ↓reduceIte]; rfl)
    · have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 684) := by
        have hult : BitVec.ult (BitVec.ofNat 64 bits) 5#64 = false := ck_ult_of_ge (by omega) (by decide) (by omega)
        simp only [sBr, execInstrBr, h102_reg, hx11, hx13, h102_pc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
        rw [show signExtend13 0x0018#13 = BitVec.ofNat 64 24 by decide, ck_ofNat_add]
      refine checkReach_mono (b1 := 1 + (1 + (7 + (14 * rem' + 5 + b)))) ?_ (by omega) le_rfl
      apply checkReach_single (.BGEU .x20 .x27 0x38#13) (by decide) ckd_677 (by simp) state hpc rfl
      apply checkReach_single (.BGEU .x11 .x13 0x0018#13) (by decide) ckd_678 (by simp) s102 h102_pc rfl
      exact htail sBr buf bits pos (by omega) (by omega) hbuf hpos_le (by omega)
        hBr_pc ((hBr_reg .x10).trans hx10) ((hBr_reg .x11).trans hx11) ((hBr_reg .x27).trans hx27)
        ((hBr_reg .x13).trans hx13) ((hBr_reg .x20).trans hx20) ((hBr_reg .x22).trans hx22) ((hBr_reg .x23).trans hx23)
        (fun r _ => hBr_reg r) hBr_mem (by dsimp only [unpack5Loop]; simp only [h5, ↓reduceIte])


theorem ck_u3_loop {b c : Nat}
    (bits5Base : Nat) (bits5Bytes : List Byte)
    (n : Nat) (hn_lt : n < 3 * LENGTH)
    (hsrc_mem : bits5Base + bits5Bytes.length ≤ MEMORY_BYTES)
    (hsrc_lt_5b : bits5Base + bits5Bytes.length ≤ SCRATCH_5BIT)
    (i rem : Nat) (hsum : i + rem = n)
    (prev : List Nat) (hprev_len : prev.length = i) (hprev_lt : ∀ v ∈ prev, v < 32)
    (buf bits pos : Nat) (hbits : bits < 8) (hbuf : buf < 2 ^ bits)
    (hpos_le : pos ≤ bits5Bytes.length) (hlen_rem : bits5Bytes.length - pos = (3 * rem + 7 - bits) / 8)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 697))
    (hx10 : state.getReg .x10 = BitVec.ofNat 64 buf)
    (hx11 : state.getReg .x11 = BitVec.ofNat 64 bits)
    (hx12 : state.getReg .x12 = BitVec.ofNat 64 n)
    (hx13 : state.getReg .x13 = 3#64)
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 i)
    (hx22 : state.getReg .x22 = BitVec.ofNat 64 (bits5Base + pos))
    (hx23 : state.getReg .x23 = BitVec.ofNat 64 SCRATCH_5BIT)
    (hsrc : ∀ j (hj : j < bits5Bytes.length),
      state.getByte (BitVec.ofNat 64 (bits5Base + j)) = bits5Bytes[j])
    (hprev : ∀ j (hj : j < i),
      state.getByte (BitVec.ofNat 64 (SCRATCH_5BIT + j)) = BitVec.ofNat 8 (prev[j]'(hprev_len.symm ▸ hj)))
    {f : List Nat → OracleComp World Bool}
    (hcont : ∀ ys, unpack3Loop rem (bits5Bytes.drop pos) buf bits = some ys →
      (∀ v ∈ prev ++ ys, v < 32) → (hpy : (prev ++ ys).length = n) →
      ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 712) →
      s'.getReg .x22 = BitVec.ofNat 64 (bits5Base + bits5Bytes.length) →
      s'.getReg .x23 = BitVec.ofNat 64 SCRATCH_5BIT →
      s'.getReg .x20 = BitVec.ofNat 64 n →
      (∀ r, r ∉ [.x6, .x7, .x10, .x11, .x20, .x22] → s'.getReg r = state.getReg r) →
      (∀ j (hj : j < n),
        s'.getByte (BitVec.ofNat 64 (SCRATCH_5BIT + j)) = BitVec.ofNat 8 ((prev ++ ys)[j]'(hpy.symm ▸ hj))) →
      (∀ a, a < 2 ^ 64 → (a < SCRATCH_5BIT ∨ SCRATCH_5BIT + 3 * LENGTH ≤ a) →
        s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      CheckReach b s' (f (prev ++ ys)) c) :
    CheckReach (14 * rem + 5 + b) state
      (match unpack3Loop rem (bits5Bytes.drop pos) buf bits with
       | none => pure false
       | some ys => f (prev ++ ys)) c := by
  have hM := ck_mem_eq; have hL := ck_len_eq
  have h5b_lt : SCRATCH_5BIT + 3 * LENGTH ≤ MEMORY_BYTES := by unfold SCRATCH_5BIT; omega
  induction rem generalizing i prev buf bits pos state with
  | zero =>
    have hi_eq : i = n := by omega
    have hpos_eq : pos = bits5Bytes.length := by omega
    have hdrop_nil : bits5Bytes.drop pos = [] := List.drop_eq_nil_of_le (by omega)
    let s115 := execInstrBr state (.BGEU .x20 .x12 0x0038#13)
    let sEnd := execInstrBr s115 (.BNE .x10 .x0 0x1aac#13)
    have h115_pc : s115.pc = BitVec.ofNat 64 (0x1000 + 4 * 711) := by
      have hult : BitVec.ult (BitVec.ofNat 64 i) (BitVec.ofNat 64 n) = false := ck_ult_of_ge (by omega) (by omega) (by omega)
      simp only [s115, execInstrBr, hx20, hx12, hpc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0x0038#13 = BitVec.ofNat 64 56 by decide, ck_ofNat_add]
    have h115_reg : ∀ r, s115.getReg r = state.getReg r := fun r => getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    have h115_mem : ∀ a, s115.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    have hEnd_reg : ∀ r, sEnd.getReg r = state.getReg r := fun r => (getReg_execInstrBr_of_ne s115 _ r (by simp [instrDestReg])).trans (h115_reg r)
    have hEnd_mem : ∀ a, sEnd.getMem a = state.getMem a := fun a => (getMem_execInstrBr_of_no_write s115 _ a rfl).trans (h115_mem a)
    have hbuf_lt64 : buf < 2 ^ 64 := lt_of_lt_of_le hbuf (Nat.pow_le_pow_right (by decide) (by omega))
    simp only [Nat.mul_zero, Nat.zero_add, hdrop_nil, unpack3Loop, List.isEmpty_nil, true_and]
    rw [show 5 + b = 1 + (1 + (3 + b)) by omega]
    apply checkReach_single (.BGEU .x20 .x12 0x0038#13) (by decide) ckd_697 (by simp) state hpc rfl
    apply checkReach_single (.BNE .x10 .x0 0x1aac#13) (by decide) ckd_711 (by simp) s115 h115_pc rfl
    by_cases hbz : buf = 0
    · simp only [hbz, ↓reduceIte]
      have hEnd_pc : sEnd.pc = BitVec.ofNat 64 (0x1000 + 4 * 712) := by
        have h10 : s115.getReg .x10 = 0#64 := by rw [h115_reg, hx10, hbz]
        simp only [sEnd, execInstrBr, h10, getReg_x0, h115_pc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
      exact checkReach_mono (hcont [] (by simp [hdrop_nil, unpack3Loop, hbz])
        (by simpa using hprev_lt) (by simp [hprev_len, hi_eq]) sEnd hEnd_pc
        (by rw [hEnd_reg, hx22, hpos_eq]) ((hEnd_reg .x23).trans hx23)
        (by rw [hEnd_reg, hx20, hi_eq])
        (fun r _ => hEnd_reg r)
        (fun j hj => by
          rw [ck_getByte_of_getMem_eq sEnd state _ (hEnd_mem _)]
          simp only [List.append_nil]
          exact hprev j (by omega))
        (fun a _ _ => hEnd_mem _)) (by omega) le_rfl
    · simp only [hbz, ↓reduceIte]
      have hEnd_pc : sEnd.pc = BitVec.ofNat 64 (0x1000 + 4 * 370) := by
        have h10 : s115.getReg .x10 = BitVec.ofNat 64 buf := (h115_reg .x10).trans hx10
        have hneq : (BitVec.ofNat 64 buf != 0#64) = true := by
          simp only [bne_iff_ne]; exact ck_bv64_ne hbuf_lt64 (by decide) hbz
        simp only [sEnd, execInstrBr, h10, getReg_x0, h115_pc, hneq, ↓reduceIte, setPC_pc]
        rw [show signExtend13 0x1aac#13 = BitVec.ofNat 64 (2 ^ 64 - 1364) by decide, ck_ofNat_add]
        apply BitVec.eq_of_toNat_eq; decide
      exact checkReach_mono (checkReach_reject sEnd hEnd_pc) (by omega) (Nat.zero_le _)
  | succ rem' ih =>
    have hi_lt : i < n := by omega
    -- Helper: from pc = 110 with updated `(buf', bits', pos')` (`5 ≤ bits' < 13`, `buf' < 2 ^ bits'`)
    have htail : ∀ (s108 : MachineState) (buf' bits' pos' : Nat),
        3 ≤ bits' → bits' < 11 → buf' < 2 ^ bits' →
        pos' ≤ bits5Bytes.length → bits5Bytes.length - pos' = (3 * rem' + 7 - (bits' - 3)) / 8 →
        s108.pc = BitVec.ofNat 64 (0x1000 + 4 * 704) →
        s108.getReg .x10 = BitVec.ofNat 64 buf' →
        s108.getReg .x11 = BitVec.ofNat 64 bits' →
        s108.getReg .x12 = BitVec.ofNat 64 n →
        s108.getReg .x13 = 3#64 →
        s108.getReg .x20 = BitVec.ofNat 64 i →
        s108.getReg .x22 = BitVec.ofNat 64 (bits5Base + pos') →
        s108.getReg .x23 = BitVec.ofNat 64 SCRATCH_5BIT →
        (∀ r, r ∉ [.x6, .x7, .x10, .x11, .x20, .x22] → s108.getReg r = state.getReg r) →
        (∀ a, s108.getMem a = state.getMem a) →
        (unpack3Loop (rem' + 1) (bits5Bytes.drop pos) buf bits =
          (unpack3Loop rem' (bits5Bytes.drop pos') (buf' >>> 3) (bits' - 3)).map ((buf' % 8) :: ·)) →
        CheckReach (7 + (14 * rem' + 5 + b)) s108
          (match unpack3Loop (rem' + 1) (bits5Bytes.drop pos) buf bits with
           | none => pure false
           | some ys => f (prev ++ ys)) c := by
      intro s108 buf' bits' pos' hbits'_ge hbits'_lt hbuf'_lt hpos'_le hlen'_rem
        hs107_pc hs107_10 hs107_11 hs107_12 hs107_13 hs107_20 hs107_22 hs107_23 hs107_reg hs107_mem hunp_eq
      let v := buf' % 8
      have hv_lt : v < 32 := lt_of_lt_of_le (Nat.mod_lt _ (by decide : 0 < 8)) (by decide)
      have hbuf'_lt64 : buf' < 2 ^ 64 := lt_of_lt_of_le hbuf'_lt (Nat.pow_le_pow_right (by decide) (by omega))
      let s114 := cd1Blk_641.foldl execInstrBr s108
      let sJ := execInstrBr s114 (.JAL .x0 0x1fffcc#21)
      have h108_val : ∀ (k : Nat) (hk : k < cd1Blk_641.length),
          memoryArgumentsValid ((cd1Blk_641.take k).foldl execInstrBr s108) cd1Blk_641[k] = true := by
        intro k hk
        simp only [cd1Blk_641, List.length_cons, List.length_nil] at hk
        interval_cases k
        · rfl
        · rfl
        · simp only [cd1Blk_641, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
            List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
            MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hs107_23, hs107_20,
            ck_ofNat_add, show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
          exact ck_accessValid_1 _ (by unfold SCRATCH_5BIT; omega)
        · rfl
        · rfl
        · rfl
      have h114_pc : s114.pc = BitVec.ofNat 64 (0x1000 + 4 * 710) := by
        rw [pc_foldl_linear cd1Blk_641 s108 (by decide), hs107_pc, ← BitVec.ofNat_add]; rfl
      have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 697) := by
        simp only [sJ, execInstrBr, setPC_pc, h114_pc]
        rw [show signExtend21 0x1fffcc#21 = BitVec.ofNat 64 (2 ^ 64 - 52) by decide, ck_ofNat_add]
        apply BitVec.eq_of_toNat_eq; decide
      have hJ_reg : ∀ r, r ∉ [.x6, .x7, .x10, .x11, .x20] → sJ.getReg r = s108.getReg r := fun r hr =>
        (ck_getReg_jal_x0 s114 _ r).trans
          (foldl_execInstrBr_getReg_preserved cd1Blk_641 s108 r
            (reg_not_in_block cd1Blk_641 [.x6, .x7, .x10, .x11, .x20] (by decide) r hr))
      have hJ_x10 : sJ.getReg .x10 = BitVec.ofNat 64 (buf' >>> 3) := by
        rw [ck_getReg_jal_x0]
        simp only [s114, cd1Blk_641, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, ck_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hs107_10, show (0x03#6).toNat = 3 from rfl, ck_ofNat_shr _ 3 hbuf'_lt64, Nat.shiftRight_eq_div_pow]
      have hJ_x11 : sJ.getReg .x11 = BitVec.ofNat 64 (bits' - 3) := by
        rw [ck_getReg_jal_x0]
        simp only [s114, cd1Blk_641, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, ck_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hs107_11, show signExtend12 0xffd#12 = BitVec.ofNat 64 (2 ^ 64 - 3) by decide, ck_ofNat_add]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]
        rw [show bits' + (2 ^ 64 - 3) = (bits' - 3) + 2 ^ 64 by omega, Nat.add_mod_right]
      have hJ_x20 : sJ.getReg .x20 = BitVec.ofNat 64 (i + 1) := by
        rw [ck_getReg_jal_x0]
        simp only [s114, cd1Blk_641, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, ck_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hs107_20, show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
      have hJ_mem : ∀ a, sJ.getMem a = (state.setByte (BitVec.ofNat 64 (SCRATCH_5BIT + i)) (BitVec.ofNat 8 v)).getMem a := by
        intro a
        have htrunc : (BitVec.ofNat 64 buf' &&& signExtend12 0x007#12).truncate 8 = BitVec.ofNat 8 v := by
          rw [show signExtend12 0x007#12 = BitVec.ofNat 64 (2 ^ 3 - 1) by decide,
            ck_ofNat_and_pow2 _ 3 (by decide), ck_truncate8_ofNat]; rfl
        rw [getMem_execInstrBr_of_no_write s114 _ a rfl]
        simp only [s114, cd1Blk_641, List.foldl_cons, List.foldl_nil, execInstrBr,
          setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hs107_10, hs107_20, hs107_23, ck_ofNat_add, show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero, htrunc]
        exact ck_setByte_getMem_congr (fun x => by simp only [setPC_getMem, setReg_getMem, hs107_mem]) _ _ a
      have hJ_byte : ∀ a, sJ.getByte a = (state.setByte (BitVec.ofNat 64 (SCRATCH_5BIT + i)) (BitVec.ofNat 8 v)).getByte a := fun a => by
        simp only [MachineState.getByte, hJ_mem]
      have hmatch_eq : (match unpack3Loop (rem' + 1) (bits5Bytes.drop pos) buf bits with
            | none => pure false | some ys => f (prev ++ ys)) =
          (match unpack3Loop rem' (bits5Bytes.drop pos') (buf' >>> 3) (bits' - 3) with
            | none => pure false | some ys => f ((prev ++ [v]) ++ ys)) := by
        rw [hunp_eq]
        cases unpack3Loop rem' (bits5Bytes.drop pos') (buf' >>> 3) (bits' - 3) with
        | none => rfl
        | some ys => simp [v, List.append_assoc]
      rw [hmatch_eq, show 7 + (14 * rem' + 5 + b) = cd1Blk_641.length + (1 + (14 * rem' + 5 + b)) by
        change 7 + _ = 6 + (1 + _); omega]
      apply checkReach_linear cd1Blk_641 ckbm_u3_ext (by decide) (by decide) s108 hs107_pc h108_val
      apply checkReach_single (.JAL .x0 0x1fffcc#21) (by decide) ckd_710 (by simp) s114 h114_pc rfl
      have hbuf'_shr_lt : buf' >>> 3 < 2 ^ (bits' - 3) := by
        rw [Nat.shiftRight_eq_div_pow]
        apply Nat.div_lt_of_lt_mul
        rw [← Nat.pow_add, show 3 + (bits' - 3) = bits' by omega]; exact hbuf'_lt
      exact ih (i + 1) (by omega) (prev ++ [v]) (by simp [hprev_len])
        (fun w hw => by simp only [List.mem_append, List.mem_singleton] at hw; rcases hw with hw | rfl; exact hprev_lt w hw; exact hv_lt)
        (buf' >>> 3) (bits' - 3) pos' (by omega) hbuf'_shr_lt hpos'_le hlen'_rem sJ hJ_pc
        hJ_x10 hJ_x11 ((hJ_reg .x12 (by decide)).trans hs107_12) ((hJ_reg .x13 (by decide)).trans hs107_13)
        hJ_x20 ((hJ_reg .x22 (by decide)).trans hs107_22) ((hJ_reg .x23 (by decide)).trans hs107_23)
        (fun j hj => by
          rw [hJ_byte, ck_setByte_getByte_of_ne _ (bits5Base + j) (SCRATCH_5BIT + i) _
            (by omega) (by unfold SCRATCH_5BIT; omega) (by unfold SCRATCH_5BIT at *; omega)]
          exact hsrc j hj)
        (fun j hj => by
          rw [hJ_byte]
          by_cases hji : j = i
          · subst hji; rw [ck_setByte_getByte_eq]
            simp only [List.getElem_append_right (by omega : prev.length ≤ j), hprev_len, Nat.sub_self, List.getElem_singleton]
          · rw [ck_setByte_getByte_of_ne _ (SCRATCH_5BIT + j) (SCRATCH_5BIT + i) _
              (by unfold SCRATCH_5BIT; omega) (by unfold SCRATCH_5BIT; omega) (by omega),
              List.getElem_append_left (by omega : j < prev.length)]
            exact hprev j (by omega))
        (fun ys hys hall_lt hlen_ys s' hpc' hx22' hx23' hx20' hreg' hbytes' hmem' => by
          have hys_full : unpack3Loop (rem' + 1) (bits5Bytes.drop pos) buf bits = some (v :: ys) := by
            rw [hunp_eq, hys]; rfl
          have heq_l : (prev ++ [v]) ++ ys = prev ++ (v :: ys) := by simp
          have hall_lt' : ∀ w ∈ prev ++ (v :: ys), w < 32 := by rw [← heq_l]; exact hall_lt
          have hlen_ys' : (prev ++ (v :: ys)).length = n := by rw [← heq_l]; exact hlen_ys
          rw [heq_l]
          exact hcont (v :: ys) hys_full hall_lt' hlen_ys' s' hpc' hx22' hx23' hx20'
            (fun r hr => (hreg' r hr).trans ((hJ_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans (hs107_reg r hr)))
            (fun j hj => by
              have hget : ∀ (l1 l2 : List Nat) (hl : l1 = l2) (h1 : j < l1.length),
                  l1[j]'h1 = l2[j]'(hl ▸ h1) := by rintro l _ rfl _; rfl
              exact (hbytes' j hj).trans (congrArg (BitVec.ofNat 8) (hget _ _ heq_l _)))
            (fun a ha hout => (hmem' a ha hout).trans (by
              rw [hJ_mem, ck_setByte_getMem_of_region_disj _ a (SCRATCH_5BIT + i) SCRATCH_5BIT (SCRATCH_5BIT + 3 * LENGTH) _
                ha (by unfold SCRATCH_5BIT; omega) (by unfold SCRATCH_5BIT; omega) (by omega) hout])))
    let s102 := execInstrBr state (.BGEU .x20 .x12 0x0038#13)
    have h102_pc : s102.pc = BitVec.ofNat 64 (0x1000 + 4 * 698) := by
      have hult : BitVec.ult (BitVec.ofNat 64 i) (BitVec.ofNat 64 n) = true := ck_ult_of_lt (by omega) (by omega) hi_lt
      simp only [s102, execInstrBr, hx20, hx12, hpc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
    have h102_reg : ∀ r, s102.getReg r = state.getReg r := fun r => getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    have h102_mem : ∀ a, s102.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    let sBr := execInstrBr s102 (.BGEU .x11 .x13 0x0018#13)
    have hBr_reg : ∀ r, sBr.getReg r = state.getReg r := fun r => (getReg_execInstrBr_of_ne s102 _ r (by simp [instrDestReg])).trans (h102_reg r)
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => (getMem_execInstrBr_of_no_write s102 _ a rfl).trans (h102_mem a)
    by_cases h5 : bits < 3
    · have hpos_lt : pos < bits5Bytes.length := by omega
      have hdrop_cons : bits5Bytes.drop pos = bits5Bytes[pos]'hpos_lt :: bits5Bytes.drop (pos + 1) :=
        List.drop_eq_getElem_cons hpos_lt
      let b0 := bits5Bytes[pos]'hpos_lt
      let buf' := buf ||| (b0.toNat <<< bits)
      have hb0_sh_lt : b0.toNat <<< bits < 2 ^ (bits + 8) := by
        rw [Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_comm (2 ^ bits)]
        have hb0 : b0.toNat < 2 ^ 8 := b0.isLt
        exact Nat.mul_lt_mul_of_pos_right hb0 (by positivity)
      have hbuf'_lt : buf' < 2 ^ (bits + 8) :=
        Nat.or_lt_two_pow (lt_of_lt_of_le hbuf (Nat.pow_le_pow_right (by decide) (by omega))) hb0_sh_lt
      have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 699) := by
        have hult : BitVec.ult (BitVec.ofNat 64 bits) 3#64 = true := ck_ult_of_lt (by omega) (by decide) h5
        simp only [sBr, execInstrBr, h102_reg, hx11, hx13, h102_pc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
      let s108 := checkBlk_103_107.foldl execInstrBr sBr
      have h103_val : ∀ (k : Nat) (hk : k < checkBlk_103_107.length),
          memoryArgumentsValid ((checkBlk_103_107.take k).foldl execInstrBr sBr) checkBlk_103_107[k] = true := by
        intro k hk
        simp only [checkBlk_103_107, List.length_cons, List.length_nil] at hk
        interval_cases k
        · simp only [List.take_zero, List.foldl_nil, checkBlk_103_107, List.getElem_cons_zero,
            memoryArgumentsValid, memAccess, hBr_reg, hx22, show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
          exact ck_accessValid_1 _ (by omega)
        · rfl
        · rfl
        · rfl
        · rfl
      have h108_pc : s108.pc = BitVec.ofNat 64 (0x1000 + 4 * 704) := by
        rw [pc_foldl_linear checkBlk_103_107 sBr (by decide), hBr_pc, ← BitVec.ofNat_add]; rfl
      have h108_mem : ∀ a, s108.getMem a = state.getMem a := fun a =>
        (foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_103_107 sBr a (by decide) (by simp)).trans (hBr_mem a)
      have h108_reg : ∀ r, r ∉ [.x6, .x10, .x11, .x22] → s108.getReg r = state.getReg r := fun r hr =>
        (foldl_execInstrBr_getReg_preserved checkBlk_103_107 sBr r
          (reg_not_in_block checkBlk_103_107 [.x6, .x10, .x11, .x22] (by decide) r hr)).trans (hBr_reg r)
      have h108_x10 : s108.getReg .x10 = BitVec.ofNat 64 buf' := by
        have hbuf_lt64 : buf < 2 ^ 64 := lt_of_lt_of_le hbuf (Nat.pow_le_pow_right (by decide) (by omega))
        have hb0_lt64 : b0.toNat <<< bits < 2 ^ 64 := lt_of_lt_of_le hb0_sh_lt (Nat.pow_le_pow_right (by decide) (by omega))
        have hgb : sBr.getByte (BitVec.ofNat 64 (bits5Base + pos)) = b0 :=
          (ck_getByte_of_getMem_eq sBr state _ (hBr_mem _)).trans (hsrc pos hpos_lt)
        simp only [s108, checkBlk_103_107, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hBr_reg, hx10, hx11, hx22, show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero,
          hgb, ck_zeroExtend64_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bits < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : bits < 64), ck_ofNat_shl, ← Nat.shiftLeft_eq,
          ck_ofNat_or buf (b0.toNat <<< bits) hbuf_lt64 hb0_lt64]; rfl
      have h108_x11 : s108.getReg .x11 = BitVec.ofNat 64 (bits + 8) := by
        simp only [s108, checkBlk_103_107, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hBr_reg, hx11, show signExtend12 0x008#12 = BitVec.ofNat 64 8 by decide, ck_ofNat_add]
      have h108_x22 : s108.getReg .x22 = BitVec.ofNat 64 (bits5Base + (pos + 1)) := by
        simp only [s108, checkBlk_103_107, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hBr_reg, hx22, show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      rw [show 14 * (rem' + 1) + 5 + b = 1 + (1 + (checkBlk_103_107.length + (7 + (14 * rem' + 5 + b)))) by
        change 14 * (rem' + 1) + 5 + b = 1 + (1 + (5 + (7 + (14 * rem' + 5 + b)))); omega]
      apply checkReach_single (.BGEU .x20 .x12 0x0038#13) (by decide) ckd_697 (by simp) state hpc rfl
      apply checkReach_single (.BGEU .x11 .x13 0x0018#13) (by decide) ckd_698 (by simp) s102 h102_pc rfl
      apply checkReach_linear checkBlk_103_107 ckbm_u3_refill (by decide) (by decide) sBr hBr_pc h103_val
      exact htail s108 buf' (bits + 8) (pos + 1) (by omega) (by omega) hbuf'_lt (by omega) (by omega)
        h108_pc h108_x10 h108_x11 ((h108_reg .x12 (by decide)).trans hx12) ((h108_reg .x13 (by decide)).trans hx13)
        ((h108_reg .x20 (by decide)).trans hx20) h108_x22 ((h108_reg .x23 (by decide)).trans hx23)
        (fun r hr => h108_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))) h108_mem
        (by rw [hdrop_cons, unpack3Loop]; simp only [h5, ↓reduceIte]; rfl)
    · have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 704) := by
        have hult : BitVec.ult (BitVec.ofNat 64 bits) 3#64 = false := ck_ult_of_ge (by omega) (by decide) (by omega)
        simp only [sBr, execInstrBr, h102_reg, hx11, hx13, h102_pc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
        rw [show signExtend13 0x0018#13 = BitVec.ofNat 64 24 by decide, ck_ofNat_add]
      refine checkReach_mono (b1 := 1 + (1 + (7 + (14 * rem' + 5 + b)))) ?_ (by omega) le_rfl
      apply checkReach_single (.BGEU .x20 .x12 0x0038#13) (by decide) ckd_697 (by simp) state hpc rfl
      apply checkReach_single (.BGEU .x11 .x13 0x0018#13) (by decide) ckd_698 (by simp) s102 h102_pc rfl
      exact htail sBr buf bits pos (by omega) (by omega) hbuf hpos_le (by omega)
        hBr_pc ((hBr_reg .x10).trans hx10) ((hBr_reg .x11).trans hx11) ((hBr_reg .x12).trans hx12)
        ((hBr_reg .x13).trans hx13) ((hBr_reg .x20).trans hx20) ((hBr_reg .x22).trans hx22) ((hBr_reg .x23).trans hx23)
        (fun r _ => hBr_reg r) hBr_mem (by dsimp only [unpack3Loop]; simp only [h5, ↓reduceIte])


theorem ck_low28_loop {b c : Nat}
    (low28Base : Nat) (low28Bytes : List Byte)
    (low5 : List Nat) (ml base5 : Nat) (hml_lt : ml < LENGTH)
    (hbase5_lo : SCRATCH_5BIT ≤ base5) (hbase5_hi : base5 + ml ≤ SCRATCH_5BIT + 3 * LENGTH)
    (hl28_len : low28Bytes.length = 28 * ml) (hl5_len : low5.length = ml) (hl5_lt : ∀ v ∈ low5, v < 32)
    (hsrc_lt : low28Base + 28 * ml ≤ SCRATCH_SIB_LOW)
    (t rem : Nat) (hsum : t + rem = ml)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 719))
    (hx9 : state.getReg .x9 = BitVec.ofNat 64 (low28Base + 28 * t))
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 t)
    (hx23 : state.getReg .x23 = BitVec.ofNat 64 base5)
    (hx28 : state.getReg .x28 = BitVec.ofNat 64 SCRATCH_SIB_LOW)
    (hx29 : state.getReg .x29 = BitVec.ofNat 64 ml)
    (hsrc : ∀ j (hj : j < low28Bytes.length), state.getByte (BitVec.ofNat 64 (low28Base + j)) = low28Bytes[j])
    (h5 : ∀ s (hs : s < ml), state.getByte (BitVec.ofNat 64 (base5 + s)) = BitVec.ofNat 8 (low5[s]'(hl5_len.symm ▸ hs)))
    (hdone : ∀ s (hs : s < t),
      readBuffer state (SCRATCH_SIB_LOW + 32 * s) 32 =
        BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * s)).take 28) + low5[s]'(by omega) * 2 ^ 224))
    {comp : OracleComp World Bool}
    (hcont : ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 738) →
      (∀ r, r ∉ [.x6, .x7, .x9, .x10, .x11, .x12, .x20] → s'.getReg r = state.getReg r) →
      (∀ s (hs : s < ml),
        readBuffer s' (SCRATCH_SIB_LOW + 32 * s) 32 =
          BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * s)).take 28) + low5[s]'(by omega) * 2 ^ 224)) →
      (∀ a, a < 2 ^ 64 → (a < SCRATCH_SIB_LOW ∨ SCRATCH_SIB_LOW + 32 * LENGTH ≤ a) →
        s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      CheckReach b s' comp c) :
    CheckReach (181 * rem + 1 + b) state comp c := by
  have hM := ck_mem_eq; have hL := ck_len_eq
  have hlow_rg : SCRATCH_SIB_LOW + 32 * LENGTH ≤ MEMORY_BYTES := by unfold SCRATCH_SIB_LOW; omega
  have hlow_lt_5b : SCRATCH_SIB_LOW + 32 * LENGTH ≤ SCRATCH_5BIT := by unfold SCRATCH_SIB_LOW SCRATCH_5BIT; omega
  induction rem generalizing t state with
  | zero =>
    have ht_eq : t = ml := by omega
    let sBr := execInstrBr state (.BGEU .x20 .x29 0x004c#13)
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 738) := by
      have hult : BitVec.ult (BitVec.ofNat 64 t) (BitVec.ofNat 64 ml) = false := ck_ult_of_ge (by omega) (by omega) (by omega)
      simp only [sBr, execInstrBr, hx20, hx29, hpc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0x004c#13 = BitVec.ofNat 64 76 by decide, ck_ofNat_add]
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    have hBr_reg : ∀ r, sBr.getReg r = state.getReg r := fun r => getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    simp only [Nat.mul_zero, Nat.zero_add]
    apply checkReach_single (.BGEU .x20 .x29 0x004c#13) (by decide) ckd_719 (by simp) state hpc rfl
    exact hcont sBr hBr_pc (fun r _ => hBr_reg r)
      (fun s hs => (read_digest_congr sBr state _ (by unfold SCRATCH_SIB_LOW; omega) (fun _ _ => hBr_mem _)).trans (hdone s (by omega)))
      (fun a _ _ => hBr_mem _)
  | succ rem' ih =>
    have ht_lt : t < ml := by omega
    let s123 := execInstrBr state (.BGEU .x20 .x29 0x004c#13)
    let s127 := checkBlk_123_126.foldl execInstrBr s123
    have h123_pc : s123.pc = BitVec.ofNat 64 (0x1000 + 4 * 720) := by
      have hult : BitVec.ult (BitVec.ofNat 64 t) (BitVec.ofNat 64 ml) = true := ck_ult_of_lt (by omega) (by omega) ht_lt
      simp only [s123, execInstrBr, hx20, hx29, hpc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
    have h123_reg : ∀ r, s123.getReg r = state.getReg r := fun r => getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    have h123_mem : ∀ a, s123.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    have h127_pc : s127.pc = BitVec.ofNat 64 (0x1000 + 4 * 724) := by
      rw [pc_foldl_linear checkBlk_123_126 s123 (by decide), h123_pc, ← BitVec.ofNat_add]; rfl
    have h127_mem : ∀ a, s127.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_123_126 s123 a (by decide) (by simp)).trans (h123_mem a)
    have h127_reg : ∀ r, r ∉ [.x6, .x10, .x11, .x12] → s127.getReg r = state.getReg r := fun r hr =>
      (foldl_execInstrBr_getReg_preserved checkBlk_123_126 s123 r
        (reg_not_in_block checkBlk_123_126 [.x6, .x10, .x11, .x12] (by decide) r hr)).trans (h123_reg r)
    have h127_x10 : s127.getReg .x10 = BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * t + 0) := by
      simp only [s127, checkBlk_123_126, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        h123_reg, hx20, hx28, show (0x05#6).toNat = 5 from rfl, ck_ofNat_shl, ck_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have h127_x11 : s127.getReg .x11 = BitVec.ofNat 64 0 := by
      simp only [s127, checkBlk_123_126, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0x000#12 = 0 by decide]; rfl
    have h127_x12 : s127.getReg .x12 = BitVec.ofNat 64 28 := by
      simp only [s127, checkBlk_123_126, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0x01c#12 = BitVec.ofNat 64 28 by decide, ck_bv64_zero64_add]
    rw [show 181 * (rem' + 1) + 1 + b = 1 + (checkBlk_123_126.length + (6 * 28 + (checkBlk_133_139.length + (1 + (181 * rem' + 1 + b))))) by
      change 181 * (rem' + 1) + 1 + b = 1 + (4 + (168 + (7 + (1 + (181 * rem' + 1 + b))))); omega]
    apply checkReach_single (.BGEU .x20 .x29 0x004c#13) (by decide) ckd_719 (by simp) state hpc rfl
    apply checkReach_linear checkBlk_123_126 ckbm_low28_pre (by decide) (by decide) s123 h123_pc
      (fun i hi => by simp only [checkBlk_123_126, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply ck_copy_bytes_loop (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) ckbm_low28_b ckd_729
      (low28Base + 28 * t) (SCRATCH_SIB_LOW + 32 * t) 28 0 28 (by decide) rfl
      (by omega) (by unfold SCRATCH_SIB_LOW; omega) (Or.inl (by omega))
      s127 h127_pc (by simpa using (h127_reg .x9 (by decide)).trans hx9) h127_x10 h127_x11 h127_x12
    intro sCp hCp_pc hCp_x9 hCp_x10 hCp_reg hCp_bytes hCp_out hCp_mem
    have hCp_x20 : sCp.getReg .x20 = BitVec.ofNat 64 t := (hCp_reg .x20 (by decide)).trans ((h127_reg .x20 (by decide)).trans hx20)
    have hCp_x23 : sCp.getReg .x23 = BitVec.ofNat 64 base5 := (hCp_reg .x23 (by decide)).trans ((h127_reg .x23 (by decide)).trans hx23)
    let rem5Byte : Byte := BitVec.ofNat 8 (low5[t]'(hl5_len.symm ▸ ht_lt))
    have hCp_5b : sCp.getByte (BitVec.ofNat 64 (base5 + t)) = rem5Byte := by
      rw [ck_getByte_of_getMem_eq sCp s127 _ (hCp_mem (8 * ((base5 + t) / 8)) (SCRATCH_SIB_LOW + 32 * t) (SCRATCH_SIB_LOW + 32 * t + 32)
        (by unfold SCRATCH_5BIT at *; omega) (by unfold SCRATCH_SIB_LOW; omega) (by omega) (by omega)
        (Or.inr (by unfold SCRATCH_SIB_LOW SCRATCH_5BIT at *; omega))),
        ck_getByte_of_getMem_eq s127 state _ (h127_mem _)]
      exact h5 t ht_lt
    let s140 := checkBlk_133_139.foldl execInstrBr sCp
    let sJ := execInstrBr s140 (.JAL .x0 0x1fffb8#21)
    have h133_val : ∀ (k : Nat) (hk : k < checkBlk_133_139.length),
        memoryArgumentsValid ((checkBlk_133_139.take k).foldl execInstrBr sCp) checkBlk_133_139[k] = true := by
      intro k hk
      simp only [checkBlk_133_139, List.length_cons, List.length_nil] at hk
      interval_cases k
      · rfl
      · simp only [checkBlk_133_139, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hCp_x23, hCp_x20,
          ck_ofNat_add, show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
        exact ck_accessValid_1 _ (by unfold SCRATCH_5BIT at *; omega)
      · simp only [checkBlk_133_139, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hCp_x10,
          show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
        exact ck_accessValid_1 _ (by unfold SCRATCH_SIB_LOW; omega)
      · simp only [checkBlk_133_139, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, ck_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hCp_x10,
          show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
        exact ck_accessValid_1 _ (by unfold SCRATCH_SIB_LOW; omega)
      · simp only [checkBlk_133_139, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, ck_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hCp_x10,
          show signExtend12 0x002#12 = BitVec.ofNat 64 2 by decide, ck_ofNat_add]
        exact ck_accessValid_1 _ (by unfold SCRATCH_SIB_LOW; omega)
      · simp only [checkBlk_133_139, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, ck_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hCp_x10,
          show signExtend12 0x003#12 = BitVec.ofNat 64 3 by decide, ck_ofNat_add]
        exact ck_accessValid_1 _ (by unfold SCRATCH_SIB_LOW; omega)
      · rfl
    have h140_pc : s140.pc = BitVec.ofNat 64 (0x1000 + 4 * 737) := by
      rw [pc_foldl_linear checkBlk_133_139 sCp (by decide), hCp_pc, ← BitVec.ofNat_add]; rfl
    have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 719) := by
      simp only [sJ, execInstrBr, setPC_pc, h140_pc]
      rw [show signExtend21 0x1fffb8#21 = BitVec.ofNat 64 (2 ^ 64 - 72) by decide, ck_ofNat_add]
      apply BitVec.eq_of_toNat_eq; decide
    have hJ_reg : ∀ r, r ∉ [.x6, .x7, .x20] → sJ.getReg r = sCp.getReg r := fun r hr =>
      (ck_getReg_jal_x0 s140 _ r).trans
        (foldl_execInstrBr_getReg_preserved checkBlk_133_139 sCp r
          (reg_not_in_block checkBlk_133_139 [.x6, .x7, .x20] (by decide) r hr))
    have hJ_x20 : sJ.getReg .x20 = BitVec.ofNat 64 (t + 1) := by
      rw [ck_getReg_jal_x0]
      simp only [s140, checkBlk_133_139, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, ck_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hCp_x20, show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
    have hJ_mem : ∀ a, sJ.getMem a =
        ((((sCp.setByte (BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * t + 28)) rem5Byte).setByte
          (BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * t + 29)) 0#8).setByte
          (BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * t + 30)) 0#8).setByte
          (BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * t + 31)) 0#8).getMem a := by
      intro a
      rw [getMem_execInstrBr_of_no_write s140 _ a rfl]
      simp only [s140, checkBlk_133_139, List.foldl_cons, List.foldl_nil, execInstrBr,
        setPC_getMem, setReg_getMem, MachineState.getReg_setPC, ck_setByte_getReg,
        getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        hCp_x10, hCp_x20, hCp_x23, ck_ofNat_add,
        show signExtend12 0x000#12 = 0 by decide,
        show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide,
        show signExtend12 0x002#12 = BitVec.ofNat 64 2 by decide,
        show signExtend12 0x003#12 = BitVec.ofNat 64 3 by decide,
        ck_bv64_add_zero, show (0#64).truncate 8 = 0#8 from rfl]
      have hgb : ∀ pc, ((sCp.setReg .x7 (BitVec.ofNat 64 (base5 + t))).setPC pc).getByte (BitVec.ofNat 64 (base5 + t)) = rem5Byte := fun pc => by
        rw [ck_getByte_of_getMem_eq _ sCp _ (by simp)]; exact hCp_5b
      rw [hgb, ck_truncate8_zeroExtend64,
        show SCRATCH_SIB_LOW + 32 * t + 28 + 1 = SCRATCH_SIB_LOW + 32 * t + 29 by omega,
        show SCRATCH_SIB_LOW + 32 * t + 28 + 2 = SCRATCH_SIB_LOW + 32 * t + 30 by omega,
        show SCRATCH_SIB_LOW + 32 * t + 28 + 3 = SCRATCH_SIB_LOW + 32 * t + 31 by omega]
      apply ck_setByte_getMem_congr; intro x1; simp only [setPC_getMem]
      apply ck_setByte_getMem_congr; intro x2; simp only [setPC_getMem]
      apply ck_setByte_getMem_congr; intro x3; simp only [setPC_getMem]
      apply ck_setByte_getMem_congr; intro x4; simp only [setPC_getMem, setReg_getMem]
    have hJ_byte : ∀ a, sJ.getByte a =
        ((((sCp.setByte (BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * t + 28)) rem5Byte).setByte
          (BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * t + 29)) 0#8).setByte
          (BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * t + 30)) 0#8).setByte
          (BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * t + 31)) 0#8).getByte a := fun a => by
      simp only [MachineState.getByte, hJ_mem]
    have hJ_out_slot : ∀ a, a < 2 ^ 64 → (a < SCRATCH_SIB_LOW + 32 * t ∨ SCRATCH_SIB_LOW + 32 * t + 32 ≤ a) →
        sJ.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a) := fun a ha hout => by
      rw [hJ_mem]
      repeat rw [ck_setByte_getMem_of_region_disj _ a _ (SCRATCH_SIB_LOW + 32 * t) (SCRATCH_SIB_LOW + 32 * t + 32) _
        ha (by unfold SCRATCH_SIB_LOW; omega) (by unfold SCRATCH_SIB_LOW; omega) (by omega) hout]
      exact (hCp_mem a (SCRATCH_SIB_LOW + 32 * t) (SCRATCH_SIB_LOW + 32 * t + 32)
        ha (by unfold SCRATCH_SIB_LOW; omega) (by omega) (by omega) hout).trans (h127_mem _)
    have hJ_cur_dig : readBuffer sJ (SCRATCH_SIB_LOW + 32 * t) 32 =
        BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * t)).take 28) + low5[t]'(by omega) * 2 ^ 224) := by
      let bs := (low28Bytes.drop (28 * t)).take 28 ++ [rem5Byte]
      have hbs_len : bs.length = 29 := by simp [bs, hl28_len]; omega
      have hrb := ck_readBuffer_32_from_bytes sJ (SCRATCH_SIB_LOW + 32 * t) bs (by omega)
        (fun j hj => by
          rw [hJ_byte]
          by_cases hj28 : j < 28
          · repeat rw [ck_setByte_getByte_of_ne _ (SCRATCH_SIB_LOW + 32 * t + j) _ _
              (by unfold SCRATCH_SIB_LOW; omega) (by unfold SCRATCH_SIB_LOW; omega) (by omega)]
            have hc := hCp_bytes j hj28
            simp only [Nat.add_zero] at hc
            rw [hc, ck_getByte_of_getMem_eq s127 state _ (h127_mem _),
              show low28Base + 28 * t + j = low28Base + (28 * t + j) by omega, hsrc (28 * t + j) (by omega)]
            dsimp only [bs]
            rw [List.getElem_append_left (by simp only [List.length_take, List.length_drop, hl28_len]; omega)]
            simp only [List.getElem_take, List.getElem_drop]
          · have hj_eq : j = 28 := by omega
            subst hj_eq
            repeat rw [ck_setByte_getByte_of_ne _ (SCRATCH_SIB_LOW + 32 * t + 28) _ _
              (by unfold SCRATCH_SIB_LOW; omega) (by unfold SCRATCH_SIB_LOW; omega) (by omega)]
            rw [ck_setByte_getByte_eq]
            dsimp only [bs]
            rw [List.getElem_append_right (by simp only [List.length_take, List.length_drop, hl28_len]; omega)]
            simp only [List.length_take, List.length_drop, hl28_len, show min 28 (28 * ml - 28 * t) = 28 by omega, Nat.sub_self, List.getElem_singleton])
        (fun j hj1 hj2 => by
          rw [hJ_byte]
          have hj_cases : j = 29 ∨ j = 30 ∨ j = 31 := by omega
          rcases hj_cases with rfl | rfl | rfl
          · repeat rw [ck_setByte_getByte_of_ne _ (SCRATCH_SIB_LOW + 32 * t + 29) _ _
              (by unfold SCRATCH_SIB_LOW; omega) (by unfold SCRATCH_SIB_LOW; omega) (by omega)]
            rw [ck_setByte_getByte_eq]
          · rw [ck_setByte_getByte_of_ne _ (SCRATCH_SIB_LOW + 32 * t + 30) _ _
              (by unfold SCRATCH_SIB_LOW; omega) (by unfold SCRATCH_SIB_LOW; omega) (by omega),
              ck_setByte_getByte_eq]
          · rw [ck_setByte_getByte_eq])
      rw [hrb]
      have hbn_append : ∀ (xs : List Byte) (b : Byte),
          bytesToNatLE (xs ++ [b]) = bytesToNatLE xs + b.toNat * 2 ^ (8 * xs.length) := by
        intro xs b
        induction xs with
        | nil => simp [bytesToNatLE]
        | cons x rest ihx =>
          rw [List.cons_append, bytesToNatLE, bytesToNatLE, ihx, List.length_cons, Nat.mul_succ, Nat.pow_add]
          have h258 : 2 ^ 8 = 256 := rfl
          rw [h258]; ring
      have hlen28 : ((low28Bytes.drop (28 * t)).take 28).length = 28 := by simp [hl28_len]; omega
      have hrem5_lt : low5[t]'(hl5_len.symm ▸ ht_lt) < 256 := lt_trans (hl5_lt _ (List.getElem_mem _)) (by decide)
      dsimp only [bs]
      rw [hbn_append, hlen28]
      simp only [rem5Byte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem5_lt]
    apply checkReach_linear checkBlk_133_139 ckbm_low28_post (by decide) (by decide) sCp hCp_pc h133_val
    apply checkReach_single (.JAL .x0 0x1fffb8#21) (by decide) ckd_737 (by simp) s140 h140_pc rfl
    exact ih (t + 1) (by omega) sJ hJ_pc
      (by rw [hJ_reg .x9 (by decide), hCp_x9]; exact congrArg (BitVec.ofNat 64) (by omega))
      hJ_x20
      ((hJ_reg .x23 (by decide)).trans hCp_x23)
      ((hJ_reg .x28 (by decide)).trans ((hCp_reg .x28 (by decide)).trans ((h127_reg .x28 (by decide)).trans hx28)))
      ((hJ_reg .x29 (by decide)).trans ((hCp_reg .x29 (by decide)).trans ((h127_reg .x29 (by decide)).trans hx29)))
      (fun j hj => by
        rw [ck_getByte_of_getMem_eq sJ state _ (hJ_out_slot _ (by omega) (Or.inl (by omega)))]
        exact hsrc j hj)
      (fun s hs => by
        rw [ck_getByte_of_getMem_eq sJ state _ (hJ_out_slot _ (by unfold SCRATCH_5BIT at *; omega)
          (Or.inr (by unfold SCRATCH_SIB_LOW SCRATCH_5BIT at *; omega)))]
        exact h5 s hs)
      (fun s hs => by
        by_cases hst : s = t
        · subst hst; exact hJ_cur_dig
        · exact (read_digest_congr sJ state _ (by unfold SCRATCH_SIB_LOW; omega)
            (fun j hj => hJ_out_slot _ (by unfold SCRATCH_SIB_LOW; omega) (Or.inl (by omega)))).trans (hdone s (by omega)))
      (fun s' hpc' hreg' hdig' hout' =>
        hcont s' hpc'
          (fun r hr => (hreg' r hr).trans ((hJ_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
            ((hCp_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
              (h127_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))))))
          hdig'
          (fun a ha hout => (hout' a ha hout).trans (hJ_out_slot a ha (by rcases hout with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]))))


theorem ck_d1_or_word3_digest (state : MachineState) (ptr lo224 rem5 d : Nat)
    (hptr_al : ptr % 8 = 0) (hptr_lt : ptr + 32 < 2 ^ 64)
    (hlo : lo224 < 2 ^ 224) (hrem5 : rem5 < 8) (hd : d < 128)
    (hrb : readBuffer state ptr 32 = BitVec.ofNat 256 (lo224 + rem5 * 2 ^ 224)) :
    let w3 := state.getMem (BitVec.ofNat 64 (ptr + 24))
    let w3' := w3 ||| ((BitVec.ofNat 64 d) <<< 35)
    readBuffer (state.setMem (BitVec.ofNat 64 (ptr + 24)) w3') ptr 32 =
      BitVec.ofNat 256 (lo224 + rem5 * 2 ^ 224 + d * 2 ^ 227) := by
  intro w3 w3'
  have hval_lt : lo224 + rem5 * 2 ^ 224 < 2 ^ 227 := by
    have : (rem5 + 1) * 2 ^ 224 ≤ 8 * 2 ^ 224 := Nat.mul_le_mul_right _ (by omega)
    have hp : 8 * 2 ^ 224 = 2 ^ 227 := by decide
    omega
  have hval_lt256 : lo224 + rem5 * 2 ^ 224 < 2 ^ 256 := lt_trans hval_lt (by decide)
  have hnew_lt256 : lo224 + rem5 * 2 ^ 224 + d * 2 ^ 227 < 2 ^ 256 := by
    have : d * 2 ^ 227 ≤ 127 * 2 ^ 227 := Nat.mul_le_mul_right _ (by omega)
    have hp : 128 * 2 ^ 227 < 2 ^ 256 := by decide
    omega
  have hw3_val : w3 = BitVec.ofNat 64 ((lo224 + rem5 * 2 ^ 224) / 2 ^ 192) := by
    have h1 := readBuffer_32_eq_ofWords4 state ptr hptr_al
    have h2 : wordOf256 (readBuffer state ptr 32) 3 = w3 := by
      rw [h1]; exact (wordOf256_ofWords4 _ _ _ _).2.2.2
    rw [← h2, hrb]
    simp only [wordOf256, BitVec.extractLsb', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hval_lt256,
      Nat.shiftRight_eq_div_pow]
  have hw3_lt : (lo224 + rem5 * 2 ^ 224) / 2 ^ 192 < 2 ^ 35 := by
    apply Nat.div_lt_of_lt_mul
    have hp : 2 ^ 35 * 2 ^ 192 = 2 ^ 227 := by decide
    omega
  have hw3'_eq : w3' = BitVec.ofNat 64 ((lo224 + rem5 * 2 ^ 224) / 2 ^ 192 + d * 2 ^ 35) := by
    dsimp only [w3']
    rw [hw3_val, ck_ofNat_shl]
    exact ck_bv_or_shift_add hw3_lt (by have : d * 2 ^ 35 < 128 * 2 ^ 35 := Nat.mul_lt_mul_of_pos_right hd (by positivity); exact lt_trans (Nat.add_lt_add hw3_lt this) (by decide))
  apply BitVec.eq_of_toNat_eq
  have hrb_words : ∀ (st : MachineState),
      (readBuffer st ptr 32).toNat =
        (st.getMem (BitVec.ofNat 64 (ptr + 0))).toNat +
        (st.getMem (BitVec.ofNat 64 (ptr + 8))).toNat * 2 ^ 64 +
        (st.getMem (BitVec.ofNat 64 (ptr + 16))).toNat * 2 ^ 128 +
        (st.getMem (BitVec.ofNat 64 (ptr + 24))).toNat * 2 ^ 192 := by
    intro st
    rw [readBuffer_32_eq_ofWords4 st ptr hptr_al]
    unfold ofWords4
    have hor : ∀ a b : Nat, b < 2 ^ 64 → (a * 2 ^ 64 ||| b) = a * 2 ^ 64 + b := fun a b hb => by
      rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq]
    simp only [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.add_zero]
    have h0 := (st.getMem (BitVec.ofNat 64 ptr)).isLt
    have h1 := (st.getMem (BitVec.ofNat 64 (ptr + 8))).isLt
    have h2 := (st.getMem (BitVec.ofNat 64 (ptr + 16))).isLt
    rw [hor _ _ h2, hor _ _ h1, hor _ _ h0]
    ring
  have hsum_old := hrb_words state
  rw [hrb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hval_lt256] at hsum_old
  rw [hrb_words, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnew_lt256]
  rw [MachineState.getMem_setMem_ne (ck_bv64_ne (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (ck_bv64_ne (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (ck_bv64_ne (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_eq, hw3'_eq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : d * 2 ^ 35 < 128 * 2 ^ 35 := Nat.mul_lt_mul_of_pos_right hd (by positivity); exact lt_trans (Nat.add_lt_add hw3_lt this) (by decide))]
  have hw3_toNat : (state.getMem (BitVec.ofNat 64 (ptr + 24))).toNat = (lo224 + rem5 * 2 ^ 224) / 2 ^ 192 := by
    rw [show state.getMem (BitVec.ofNat 64 (ptr + 24)) = w3 from rfl, hw3_val, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (lt_trans hw3_lt (by decide))]
  have hp : 2 ^ 35 * 2 ^ 192 = 2 ^ 227 := by decide
  linarith

/-! ### D1 parse: base-67 digit loops (`725..735`, `738..748`) -/

theorem ck_bytesToNatLE_take_succ (bs : List Byte) (i : Nat) (hi : i < bs.length) :
    bytesToNatLE (bs.take (i + 1)) = bytesToNatLE (bs.take i) + (bs[i]).toNat * 2 ^ (i * 2 ^ 3) := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons b rest ih =>
    cases i with
    | zero => simp [bytesToNatLE]
    | succ i' =>
      simp only [List.take_succ_cons, bytesToNatLE, List.getElem_cons_succ]
      rw [ih i' (by simpa using hi)]
      have : 2 ^ ((i' + 1) * 2 ^ 3) = 256 * 2 ^ (i' * 2 ^ 3) := by
        rw [show (i' + 1) * 2 ^ 3 = 8 + i' * 2 ^ 3 by omega, Nat.pow_add]
      rw [this]; ring


theorem ck_d1_schoolbook (hi lo H L : Nat) (hH : H = lo / 2 ^ 32 + hi * 2 ^ 32)
    (hLd : L = lo % 2 ^ 32 + H % 1350125107 * 2 ^ 32) :
    (hi * 2 ^ 64 + lo) / 1350125107 = H / 1350125107 * 2 ^ 32 + L / 1350125107 ∧
    (hi * 2 ^ 64 + lo) % 1350125107 = L % 1350125107 := by
  constructor <;> omega

theorem ck_bytesToNatLE_split (bs : List Byte) (n : Nat) (hn : n ≤ bs.length) :
    bytesToNatLE bs = bytesToNatLE (bs.take n) + 2 ^ (8 * n) * bytesToNatLE (bs.drop n) := by
  induction n generalizing bs with
  | zero => simp [bytesToNatLE]
  | succ m ih =>
    cases bs with
    | nil => simp at hn
    | cons b rest =>
      simp only [List.take_succ_cons, List.drop_succ_cons, bytesToNatLE]
      rw [ih rest (by simpa using hn), show 8 * (m + 1) = 8 + 8 * m by omega, Nat.pow_add]
      ring

theorem ck_shl_shr_32 (a : Nat) : BitVec.ofNat 64 (a * 2 ^ 32) >>> 32 = BitVec.ofNat 64 (a % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem ck_setPC_getByte (s : MachineState) (pc a : Word) : (s.setPC pc).getByte a = s.getByte a := by
  simp only [MachineState.getByte, setPC_getMem]

theorem ck_setReg_getByte (s : MachineState) (r : Reg) (v a : Word) : (s.setReg r v).getByte a = s.getByte a := by
  simp only [MachineState.getByte, setReg_getMem]

theorem ck_d1_digit_low (X k : Nat) (hk : k < 5) :
    (X % 1350125107) / 67 ^ k % 67 = X / 67 ^ k % 67 := by
  interval_cases k <;> norm_num <;> omega

theorem ck_tail_mapM_cons (M : Nat) (b0 : Byte) (rest : List Byte) :
    (b0 :: rest).mapM (decodeTailDigit M) =
      if b0.toNat < M then (rest.mapM (decodeTailDigit M)).map (b0.toNat :: ·) else none := by
  rw [List.mapM_cons]
  by_cases h : b0.toNat < M
  · have hd : decodeTailDigit M b0 = some b0.toNat := by simp [decodeTailDigit, h]
    rw [hd, if_pos h]
    cases rest.mapM (decodeTailDigit M) <;> rfl
  · have hd : decodeTailDigit M b0 = none := by simp [decodeTailDigit, h]
    rw [hd, if_neg h]; rfl


theorem ck_unpack3Loop_vals_lt (n : Nat) (bs : List Byte) (buf bits : Nat) (vs : List Nat)
    (h : unpack3Loop n bs buf bits = some vs) :
    ∀ v ∈ vs, v < 8 := by
  induction n generalizing bs buf bits vs with
  | zero =>
    simp only [unpack3Loop] at h
    split_ifs at h
    cases h; simp
  | succ n ih =>
    simp only [unpack3Loop] at h
    split_ifs at h with hlt
    · cases bs with
      | nil => cases h
      | cons b rest =>
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨tail, htail, rfl⟩ := h
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hmem
        · exact Nat.mod_lt _ (by decide)
        · exact ih rest _ _ tail htail v hmem
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨tail, htail, rfl⟩ := h
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hmem
      · exact Nat.mod_lt _ (by decide)
      · exact ih bs _ _ tail htail v hmem

/-! ### Initial State Input Buffer Lemmas & Top-Level `check_parse_spec` (`0..204`) -/

theorem ck_d1_read_loop10 {b c : Nat} (base : Nat) (hbase_lt : base + 6 < 1099)
    (hbm : BlockMatches CommitGolf.Artifact.checkCode base cd1RdBlk10)
    (hbltu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨base + 6, hbase_lt⟩) = some (.base (.BLTU .x12 .x13 0x1fe8#13)))
    (srcBase : Nat) (bytes : List Byte) (n : Nat) (hn : n ≤ 8) (hlen : bytes.length = n)
    (hsrc_mem : srcBase + n ≤ MEMORY_BYTES)
    (i rem : Nat) (hrem_pos : 1 ≤ rem) (hsum : i + rem = n)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * base))
    (hacc : state.getReg .x10 = BitVec.ofNat 64 (bytesToNatLE (bytes.take i)))
    (hx12 : state.getReg .x12 = BitVec.ofNat 64 i)
    (hx13 : state.getReg .x13 = BitVec.ofNat 64 n)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 (srcBase + i))
    (hsrc : ∀ j (hj : j < bytes.length), state.getByte (BitVec.ofNat 64 (srcBase + j)) = bytes[j])
    {comp : OracleComp World Bool}
    (hcont : ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 7)) →
      s'.getReg .x10 = BitVec.ofNat 64 (bytesToNatLE bytes) →
      s'.getReg .x21 = BitVec.ofNat 64 (srcBase + n) →
      (∀ r, r ∉ [.x6, .x7, .x10, .x12, .x21] → s'.getReg r = state.getReg r) →
      (∀ a, s'.getMem a = state.getMem a) →
      CheckReach b s' comp c) :
    CheckReach (7 * rem + b) state comp c := by
  have hM := ck_mem_eq
  induction rem generalizing i state with
  | zero => omega
  | succ rem' ih =>
    have hi_lt : i < bytes.length := by omega
    let b0 := bytes[i]'hi_lt
    have hb0 : b0.toNat < 2 ^ 8 := b0.isLt
    let sB := cd1RdBlk10.foldl execInstrBr state
    let sE := execInstrBr sB (.BLTU .x12 .x13 0x1fe8#13)
    have hB_val : ∀ (k : Nat) (hk : k < cd1RdBlk10.length),
        memoryArgumentsValid ((cd1RdBlk10.take k).foldl execInstrBr state) cd1RdBlk10[k] = true := by
      intro k hk
      simp only [cd1RdBlk10, List.length_cons, List.length_nil] at hk
      interval_cases k
      · simp only [List.take_zero, List.foldl_nil, cd1RdBlk10, List.getElem_cons_zero,
          memoryArgumentsValid, memAccess, hx21, show signExtend12 0#12 = 0 by decide, ck_bv64_add_zero]
        exact ck_accessValid_1 _ (by omega)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
    have hB_pc : sB.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 6)) := by
      rw [pc_foldl_linear cd1RdBlk10 state (by decide), hpc, ← BitVec.ofNat_add]; congr 1
    have hB_mem : ∀ a, sB.getMem a = state.getMem a := fun a =>
      foldl_execInstrBr_getMem_outside_sd .x0 [] cd1RdBlk10 state a (by decide) (by simp)
    have hB_reg : ∀ r, r ∉ [.x6, .x7, .x10, .x12, .x21] → sB.getReg r = state.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved cd1RdBlk10 state r
        (reg_not_in_block cd1RdBlk10 [.x6, .x7, .x10, .x12, .x21] (by decide) r hr)
    have htake := ck_bytesToNatLE_take_succ bytes i hi_lt
    have hacc_lt : bytesToNatLE (bytes.take i) < 2 ^ (i * 2 ^ 3) := by
      have h1 := ck_bytesToNatLE_lt (bytes.take i)
      have h2 : (bytes.take i).length = i := by rw [List.length_take]; omega
      rw [h2, show 8 * i = i * 2 ^ 3 by omega] at h1; exact h1
    have hsum_lt : bytesToNatLE (bytes.take i) + b0.toNat * 2 ^ (i * 2 ^ 3) < 2 ^ 64 := by
      rw [← htake]
      have h1 := ck_bytesToNatLE_lt (bytes.take (i + 1))
      have h2 : (bytes.take (i + 1)).length = i + 1 := by rw [List.length_take]; omega
      rw [h2] at h1
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
    have hB_acc : sB.getReg .x10 = BitVec.ofNat 64 (bytesToNatLE (bytes.take (i + 1))) := by
      have hgb : state.getByte (BitVec.ofNat 64 (srcBase + i)) = b0 := hsrc i hi_lt
      simp only [sB, cd1RdBlk10, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hacc, hx12, hx21, show signExtend12 0#12 = 0 by decide, ck_bv64_add_zero,
        hgb, ck_zeroExtend64_ofNat, show (3#6).toNat = 3 from rfl, ck_ofNat_shl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i * 2 ^ 3 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : i * 2 ^ 3 < 64)]
      rw [htake]
      exact ck_bv_or_shift_add hacc_lt hsum_lt
    have hB_x12 : sB.getReg .x12 = BitVec.ofNat 64 (i + 1) := by
      simp only [sB, cd1RdBlk10, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx12, show signExtend12 1#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
    have hB_x21 : sB.getReg .x21 = BitVec.ofNat 64 (srcBase + (i + 1)) := by
      simp only [sB, cd1RdBlk10, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx21, show signExtend12 1#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hB_x13 : sB.getReg .x13 = BitVec.ofNat 64 n := (hB_reg .x13 (by decide)).trans hx13
    have hE_reg : ∀ r, sE.getReg r = sB.getReg r := fun r => getReg_execInstrBr_of_ne sB _ r (by simp [instrDestReg])
    have hE_mem : ∀ a, sE.getMem a = state.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write sB _ a rfl).trans (hB_mem a)
    rw [show 7 * (rem' + 1) + b = cd1RdBlk10.length + (1 + (7 * rem' + b)) by
      change 7 * (rem' + 1) + b = 6 + (1 + (7 * rem' + b)); omega]
    apply checkReach_linear cd1RdBlk10 hbm (by decide) (by change 0x1000 + 4 * (base + 6) < 2 ^ 64; omega) state hpc hB_val
    apply checkReach_single (.BLTU .x12 .x13 0x1fe8#13) hbase_lt hbltu (by simp) sB hB_pc rfl
    cases rem' with
    | zero =>
      have hE_pc : sE.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 7)) := by
        have hult : BitVec.ult (BitVec.ofNat 64 (i + 1)) (BitVec.ofNat 64 n) = false :=
          ck_ult_of_ge (by omega) (by omega) (by omega)
        simp only [sE, execInstrBr, hB_x12, hB_x13, hB_pc, hult, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
        congr 1
      simp only [Nat.mul_zero, Nat.zero_add]
      exact hcont sE hE_pc
        (by rw [hE_reg, hB_acc, List.take_of_length_le (by omega)])
        (by rw [hE_reg, hB_x21]; exact congrArg (BitVec.ofNat 64) (by omega))
        (fun r hr => (hE_reg r).trans (hB_reg r hr)) hE_mem
    | succ rem'' =>
      have hE_pc : sE.pc = BitVec.ofNat 64 (0x1000 + 4 * base) := by
        have hult : BitVec.ult (BitVec.ofNat 64 (i + 1)) (BitVec.ofNat 64 n) = true :=
          ck_ult_of_lt (by omega) (by omega) (by omega)
        simp only [sE, execInstrBr, hB_x12, hB_x13, hB_pc, hult, ↓reduceIte, setPC_pc]
        rw [ck_se13_neg 24 (by decide) (by decide), show 0x1000 + 4 * (base + 6) = (0x1000 + 4 * base) + 24 by omega, ck_add_neg _ 24 (by decide)]
      exact ih (i + 1) (by omega) (by omega) sE hE_pc ((hE_reg _).trans hB_acc) ((hE_reg _).trans hB_x12)
        ((hE_reg _).trans hB_x13) ((hE_reg _).trans hB_x21)
        (fun j hj => (ck_getByte_of_getMem_eq sE state _ (hE_mem _)).trans (hsrc j hj))
        (fun s' hpc' hacc' hx21' hreg' hmem' =>
          hcont s' hpc' hacc' hx21'
            (fun r hr => (hreg' r hr).trans ((hE_reg r).trans (hB_reg r hr)))
            (fun a => (hmem' a).trans (hE_mem a)))


theorem ck_d1_read_loop11_806 {b c : Nat}
    (srcBase : Nat) (bytes : List Byte) (n : Nat) (hn : n ≤ 8) (hlen : bytes.length = n)
    (hsrc_mem : srcBase + n ≤ MEMORY_BYTES)
    (i rem : Nat) (hrem_pos : 1 ≤ rem) (hsum : i + rem = n)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 806))
    (hacc : state.getReg .x11 = BitVec.ofNat 64 (bytesToNatLE (bytes.take i)))
    (hx12 : state.getReg .x12 = BitVec.ofNat 64 i)
    (hx13 : state.getReg .x13 = BitVec.ofNat 64 n)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 (srcBase + i))
    (hsrc : ∀ j (hj : j < bytes.length), state.getByte (BitVec.ofNat 64 (srcBase + j)) = bytes[j])
    {comp : OracleComp World Bool}
    (hcont : ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 813) →
      s'.getReg .x11 = BitVec.ofNat 64 (bytesToNatLE bytes) →
      s'.getReg .x21 = BitVec.ofNat 64 (srcBase + n) →
      (∀ r, r ∉ [.x6, .x7, .x11, .x12, .x21] → s'.getReg r = state.getReg r) →
      (∀ a, s'.getMem a = state.getMem a) →
      CheckReach b s' comp c) :
    CheckReach (7 * rem + b) state comp c := by
  have hM := ck_mem_eq
  induction rem generalizing i state with
  | zero => omega
  | succ rem' ih =>
    have hi_lt : i < bytes.length := by omega
    let b0 := bytes[i]'hi_lt
    have hb0 : b0.toNat < 2 ^ 8 := b0.isLt
    let sB := cd1RdBlk11.foldl execInstrBr state
    let sE := execInstrBr sB (.BLTU .x12 .x13 0x1fe8#13)
    have hB_val : ∀ (k : Nat) (hk : k < cd1RdBlk11.length),
        memoryArgumentsValid ((cd1RdBlk11.take k).foldl execInstrBr state) cd1RdBlk11[k] = true := by
      intro k hk
      simp only [cd1RdBlk11, List.length_cons, List.length_nil] at hk
      interval_cases k
      · simp only [List.take_zero, List.foldl_nil, cd1RdBlk11, List.getElem_cons_zero,
          memoryArgumentsValid, memAccess, hx21, show signExtend12 0#12 = 0 by decide, ck_bv64_add_zero]
        exact ck_accessValid_1 _ (by omega)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
    have hB_pc : sB.pc = BitVec.ofNat 64 (0x1000 + 4 * 812) := by
      rw [pc_foldl_linear cd1RdBlk11 state (by decide), hpc, ← BitVec.ofNat_add]; rfl
    have hB_mem : ∀ a, sB.getMem a = state.getMem a := fun a =>
      foldl_execInstrBr_getMem_outside_sd .x0 [] cd1RdBlk11 state a (by decide) (by simp)
    have hB_reg : ∀ r, r ∉ [.x6, .x7, .x11, .x12, .x21] → sB.getReg r = state.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved cd1RdBlk11 state r
        (reg_not_in_block cd1RdBlk11 [.x6, .x7, .x11, .x12, .x21] (by decide) r hr)
    have htake := ck_bytesToNatLE_take_succ bytes i hi_lt
    have hacc_lt : bytesToNatLE (bytes.take i) < 2 ^ (i * 2 ^ 3) := by
      have h1 := ck_bytesToNatLE_lt (bytes.take i)
      have h2 : (bytes.take i).length = i := by rw [List.length_take]; omega
      rw [h2, show 8 * i = i * 2 ^ 3 by omega] at h1; exact h1
    have hsum_lt : bytesToNatLE (bytes.take i) + b0.toNat * 2 ^ (i * 2 ^ 3) < 2 ^ 64 := by
      rw [← htake]
      have h1 := ck_bytesToNatLE_lt (bytes.take (i + 1))
      have h2 : (bytes.take (i + 1)).length = i + 1 := by rw [List.length_take]; omega
      rw [h2] at h1
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
    have hB_acc : sB.getReg .x11 = BitVec.ofNat 64 (bytesToNatLE (bytes.take (i + 1))) := by
      have hgb : state.getByte (BitVec.ofNat 64 (srcBase + i)) = b0 := hsrc i hi_lt
      simp only [sB, cd1RdBlk11, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hacc, hx12, hx21, show signExtend12 0#12 = 0 by decide, ck_bv64_add_zero,
        hgb, ck_zeroExtend64_ofNat, show (3#6).toNat = 3 from rfl, ck_ofNat_shl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i * 2 ^ 3 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : i * 2 ^ 3 < 64)]
      rw [htake]
      exact ck_bv_or_shift_add hacc_lt hsum_lt
    have hB_x12 : sB.getReg .x12 = BitVec.ofNat 64 (i + 1) := by
      simp only [sB, cd1RdBlk11, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx12, show signExtend12 1#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
    have hB_x21 : sB.getReg .x21 = BitVec.ofNat 64 (srcBase + (i + 1)) := by
      simp only [sB, cd1RdBlk11, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx21, show signExtend12 1#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hB_x13 : sB.getReg .x13 = BitVec.ofNat 64 n := (hB_reg .x13 (by decide)).trans hx13
    have hE_reg : ∀ r, sE.getReg r = sB.getReg r := fun r => getReg_execInstrBr_of_ne sB _ r (by simp [instrDestReg])
    have hE_mem : ∀ a, sE.getMem a = state.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write sB _ a rfl).trans (hB_mem a)
    rw [show 7 * (rem' + 1) + b = cd1RdBlk11.length + (1 + (7 * rem' + b)) by
      change 7 * (rem' + 1) + b = 6 + (1 + (7 * rem' + b)); omega]
    apply checkReach_linear cd1RdBlk11 ckbm_t67_rd3 (by decide) (by decide) state hpc hB_val
    apply checkReach_single (.BLTU .x12 .x13 0x1fe8#13) (by decide) ckd_812 (by simp) sB hB_pc rfl
    cases rem' with
    | zero =>
      have hE_pc : sE.pc = BitVec.ofNat 64 (0x1000 + 4 * 813) := by
        have hult : BitVec.ult (BitVec.ofNat 64 (i + 1)) (BitVec.ofNat 64 n) = false :=
          ck_ult_of_ge (by omega) (by omega) (by omega)
        simp only [sE, execInstrBr, hB_x12, hB_x13, hB_pc, hult, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
      simp only [Nat.mul_zero, Nat.zero_add]
      exact hcont sE hE_pc
        (by rw [hE_reg, hB_acc, List.take_of_length_le (by omega)])
        (by rw [hE_reg, hB_x21]; exact congrArg (BitVec.ofNat 64) (by omega))
        (fun r hr => (hE_reg r).trans (hB_reg r hr)) hE_mem
    | succ rem'' =>
      have hE_pc : sE.pc = BitVec.ofNat 64 (0x1000 + 4 * 806) := by
        have hult : BitVec.ult (BitVec.ofNat 64 (i + 1)) (BitVec.ofNat 64 n) = true :=
          ck_ult_of_lt (by omega) (by omega) (by omega)
        simp only [sE, execInstrBr, hB_x12, hB_x13, hB_pc, hult, ↓reduceIte, setPC_pc]
        rw [show signExtend13 0x1fe8#13 = BitVec.ofNat 64 (2 ^ 64 - 24) by decide, ck_ofNat_add]
        apply BitVec.eq_of_toNat_eq; decide
      exact ih (i + 1) (by omega) (by omega) sE hE_pc ((hE_reg _).trans hB_acc) ((hE_reg _).trans hB_x12)
        ((hE_reg _).trans hB_x13) ((hE_reg _).trans hB_x21)
        (fun j hj => (ck_getByte_of_getMem_eq sE state _ (hE_mem _)).trans (hsrc j hj))
        (fun s' hpc' hacc' hx21' hreg' hmem' =>
          hcont s' hpc' hacc' hx21'
            (fun r hr => (hreg' r hr).trans ((hE_reg r).trans (hB_reg r hr)))
            (fun a => (hmem' a).trans (hE_mem a)))


theorem ck_d1_digit_loop {b c : Nat} (base M : Nat) (hbase_lt : base + 10 < 1099)
    (hM_pos : 0 < M) (hM_le : M ≤ 128)
    (hbm : BlockMatches CommitGolf.Artifact.checkCode base cd1DigitBlk)
    (hbltu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨base + 10, hbase_lt⟩) = some (.base (.BLTU .x12 .x13 0x1fd8#13)))
    (low28Bytes : List Byte) (low3 : List Nat) (ml : Nat) (hml_lt : ml < LENGTH)
    (hl28_len : low28Bytes.length = 28 * ml) (hl3_len : low3.length = ml) (hl3_lt : ∀ v ∈ low3, v < 8)
    (t0 stop : Nat) (j rem : Nat) (hrem_pos : 1 ≤ rem) (hsum : j + rem = stop) (hstop : t0 + stop ≤ ml)
    (acc : Nat) (hacc_lt : acc < 2 ^ 64)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * base))
    (hx9 : state.getReg .x9 = BitVec.ofNat 64 M)
    (hx10 : state.getReg .x10 = BitVec.ofNat 64 acc)
    (hx11 : state.getReg .x11 = BitVec.ofNat 64 t0)
    (hx12 : state.getReg .x12 = BitVec.ofNat 64 j)
    (hx13 : state.getReg .x13 = BitVec.ofNat 64 stop)
    (hx28 : state.getReg .x28 = BitVec.ofNat 64 SCRATCH_SIB_LOW)
    (hlow_rem : ∀ s (hs : s < ml), t0 + j ≤ s →
      readBuffer state (SCRATCH_SIB_LOW + 32 * s) 32 =
        BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * s)).take 28) + low3[s]'(by omega) * 2 ^ 224))
    {comp : OracleComp World Bool}
    (hcont : ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 11)) →
      s'.getReg .x10 = BitVec.ofNat 64 (acc / M ^ rem) →
      s'.getReg .x12 = BitVec.ofNat 64 stop →
      (∀ r, r ∉ [.x6, .x7, .x10, .x12, .x14, .x17] → s'.getReg r = state.getReg r) →
      (∀ k (hk : k < rem),
        readBuffer s' (SCRATCH_SIB_LOW + 32 * (t0 + j + k)) 32 =
          BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * (t0 + j + k))).take 28) +
            low3[t0 + j + k]'(by omega) * 2 ^ 224 + ((acc / M ^ k) % M) * 2 ^ 227)) →
      (∀ a, a < 2 ^ 64 →
        (a < SCRATCH_SIB_LOW + 32 * (t0 + j) ∨ SCRATCH_SIB_LOW + 32 * (t0 + j + rem) ≤ a) →
        s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      CheckReach b s' comp c) :
    CheckReach (11 * rem + b) state comp c := by
  have hM := ck_mem_eq; have hL := ck_len_eq
  induction rem generalizing j acc state with
  | zero => omega
  | succ rem' ih =>
    have ht_lt : t0 + j < ml := by omega
    have hstop_lt : stop < 2 ^ 64 := by omega
    let t := t0 + j
    let sB := cd1DigitBlk.foldl execInstrBr state
    let sE := execInstrBr sB (.BLTU .x12 .x13 0x1fd8#13)
    have hB_val : ∀ (k : Nat) (hk : k < cd1DigitBlk.length),
        memoryArgumentsValid ((cd1DigitBlk.take k).foldl execInstrBr state) cd1DigitBlk[k] = true := by
      intro k hk
      simp only [cd1DigitBlk, List.length_cons, List.length_nil] at hk
      interval_cases k
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · simp only [cd1DigitBlk, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx11, hx12, hx28,
          show (0x05#6).toNat = 5 from rfl, ck_ofNat_shl, ck_ofNat_add,
          show signExtend12 0x018#12 = BitVec.ofNat 64 24 by decide]
        exact ck_accessValid_8 _ (by unfold SCRATCH_SIB_LOW; omega) (by unfold SCRATCH_SIB_LOW; omega)
      · rfl
      · simp only [cd1DigitBlk, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx11, hx12, hx28,
          show (0x05#6).toNat = 5 from rfl, ck_ofNat_shl, ck_ofNat_add,
          show signExtend12 0x018#12 = BitVec.ofNat 64 24 by decide]
        exact ck_accessValid_8 _ (by unfold SCRATCH_SIB_LOW; omega) (by unfold SCRATCH_SIB_LOW; omega)
      · rfl
    have hB_pc : sB.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 10)) := by
      rw [pc_foldl_linear cd1DigitBlk state (by decide), hpc, ← BitVec.ofNat_add]; congr 1
    have hB_reg : ∀ r, r ∉ [.x6, .x7, .x10, .x12, .x14, .x17] → sB.getReg r = state.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved cd1DigitBlk state r
        (reg_not_in_block cd1DigitBlk [.x6, .x7, .x10, .x12, .x14, .x17] (by decide) r hr)
    have hB_x10 : sB.getReg .x10 = BitVec.ofNat 64 (acc / M) := by
      simp only [sB, cd1DigitBlk, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, setMem_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx9, hx10, ck_rv64_divu hacc_lt (by omega : M < 2 ^ 64) (by omega)]
    have hB_x12 : sB.getReg .x12 = BitVec.ofNat 64 (j + 1) := by
      simp only [sB, cd1DigitBlk, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, setMem_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx12, show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
    have hB_x13 : sB.getReg .x13 = BitVec.ofNat 64 stop := (hB_reg .x13 (by decide)).trans hx13
    let w3 := state.getMem (BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * t + 24))
    let w3' := w3 ||| ((BitVec.ofNat 64 (acc % M)) <<< 35)
    have hE_mem : ∀ a, sE.getMem a = (state.setMem (BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * t + 24)) w3').getMem a := by
      intro a
      rw [getMem_execInstrBr_of_no_write sB _ a rfl]
      simp only [sB, cd1DigitBlk, List.foldl_cons, List.foldl_nil, execInstrBr,
        setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx9, hx10, hx11, hx12, hx28,
        ck_rv64_remu hacc_lt (by omega : M < 2 ^ 64) (by omega),
        show (0x23#6).toNat = 35 from rfl, show (0x05#6).toNat = 5 from rfl,
        ck_ofNat_shl, ck_ofNat_add, show signExtend12 0x018#12 = BitVec.ofNat 64 24 by decide]
      rw [show SCRATCH_SIB_LOW + (t0 + j) * 2 ^ 5 + 24 = SCRATCH_SIB_LOW + 32 * t + 24 by omega]
      dsimp only [w3, w3']
      rw [ck_ofNat_shl]
      exact ck_setMem_getMem_congr (fun x => by simp only [setPC_getMem, setReg_getMem]) _ _ a
    have hE_reg : ∀ r, r ∉ [.x6, .x7, .x10, .x12, .x14, .x17] → sE.getReg r = state.getReg r := fun r hr =>
      (getReg_execInstrBr_of_ne sB _ r (by simp [instrDestReg])).trans (hB_reg r hr)
    have hE_x10 : sE.getReg .x10 = BitVec.ofNat 64 (acc / M) :=
      (getReg_execInstrBr_of_ne sB _ .x10 (by simp [instrDestReg])).trans hB_x10
    have hE_x12 : sE.getReg .x12 = BitVec.ofNat 64 (j + 1) :=
      (getReg_execInstrBr_of_ne sB _ .x12 (by simp [instrDestReg])).trans hB_x12
    have hE_cur_dig : readBuffer sE (SCRATCH_SIB_LOW + 32 * t) 32 =
        BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * t)).take 28) +
          low3[t]'(by omega) * 2 ^ 224 + (acc % M) * 2 ^ 227) := by
      rw [read_digest_congr sE (state.setMem (BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * t + 24)) w3') _
        (by unfold SCRATCH_SIB_LOW; omega) (fun _ _ => hE_mem _)]
      have hlo_lt : bytesToNatLE ((low28Bytes.drop (28 * t)).take 28) < 2 ^ 224 := by
        have h1 := ck_bytesToNatLE_lt ((low28Bytes.drop (28 * t)).take 28)
        have h2 : ((low28Bytes.drop (28 * t)).take 28).length = 28 := by simp [hl28_len]; omega
        rw [h2] at h1; exact h1
      exact ck_d1_or_word3_digest state (SCRATCH_SIB_LOW + 32 * t)
        (bytesToNatLE ((low28Bytes.drop (28 * t)).take 28)) (low3[t]'(by omega)) (acc % M)
        (by unfold SCRATCH_SIB_LOW; omega) (by unfold SCRATCH_SIB_LOW; omega)
        hlo_lt (hl3_lt _ (List.getElem_mem _)) (by have := Nat.mod_lt acc hM_pos; omega) (hlow_rem t ht_lt le_rfl)
    rw [show 11 * (rem' + 1) + b = cd1DigitBlk.length + (1 + (11 * rem' + b)) by
      change 11 * (rem' + 1) + b = 10 + (1 + (11 * rem' + b)); omega]
    apply checkReach_linear cd1DigitBlk hbm (by decide) (by change 0x1000 + 4 * (base + 10) < 2 ^ 64; omega) state hpc hB_val
    apply checkReach_single (.BLTU .x12 .x13 0x1fd8#13) hbase_lt hbltu (by simp) sB hB_pc rfl
    cases rem' with
    | zero =>
      have hE_pc : sE.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 11)) := by
        have hult : BitVec.ult (BitVec.ofNat 64 (j + 1)) (BitVec.ofNat 64 stop) = false :=
          ck_ult_of_ge (by omega) hstop_lt (by omega)
        simp only [sE, execInstrBr, hB_x12, hB_x13, hB_pc, hult, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
        congr 1
      simp only [Nat.mul_zero, Nat.zero_add]
      exact hcont sE hE_pc (by rw [hE_x10]; simp) (by rw [hE_x12]; exact congrArg (BitVec.ofNat 64) (by omega)) hE_reg
        (fun k hk => by
          have hk0 : k = 0 := by omega
          subst hk0
          simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one]
          exact hE_cur_dig)
        (fun a ha hout => by
          rw [hE_mem, MachineState.getMem_setMem_ne (ck_bv64_ne ha (by unfold SCRATCH_SIB_LOW; omega)
            (by rcases hout with h | h <;> omega))])
    | succ rem'' =>
      have hE_pc : sE.pc = BitVec.ofNat 64 (0x1000 + 4 * base) := by
        have hult : BitVec.ult (BitVec.ofNat 64 (j + 1)) (BitVec.ofNat 64 stop) = true :=
          ck_ult_of_lt (by omega) hstop_lt (by omega)
        simp only [sE, execInstrBr, hB_x12, hB_x13, hB_pc, hult, ↓reduceIte, setPC_pc]
        rw [ck_se13_neg 40 (by decide) (by decide), show 0x1000 + 4 * (base + 10) = (0x1000 + 4 * base) + 40 by omega, ck_add_neg _ 40 (by decide)]
      exact ih (j + 1) (by omega) (by omega) (acc / M) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hacc_lt) sE hE_pc
        ((hE_reg .x9 (by decide)).trans hx9) hE_x10 ((hE_reg .x11 (by decide)).trans hx11) hE_x12
        ((hE_reg .x13 (by decide)).trans hx13) ((hE_reg .x28 (by decide)).trans hx28)
        (fun s hs hsge => (read_digest_congr sE state _ (by unfold SCRATCH_SIB_LOW; omega)
          (fun w hw => by rw [hE_mem, MachineState.getMem_setMem_ne (ck_bv64_ne (by unfold SCRATCH_SIB_LOW; omega)
            (by unfold SCRATCH_SIB_LOW; omega) (by omega))])).trans (hlow_rem s hs (by omega)))
        (fun s' hpc' hx10' hx12' hreg' hdig' hout' =>
          hcont s' hpc'
            (by rw [hx10', Nat.div_div_eq_div_mul, ← Nat.pow_succ'])
            hx12'
            (fun r hr => (hreg' r hr).trans (hE_reg r hr))
            (fun k hk => by
              cases k with
              | zero =>
                simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one]
                exact (read_digest_congr s' sE _ (by unfold SCRATCH_SIB_LOW; omega)
                  (fun w hw => hout' _ (by unfold SCRATCH_SIB_LOW; omega) (Or.inl (by omega)))).trans hE_cur_dig
              | succ k' =>
                have h1 := hdig' k' (by omega)
                have hidx : t0 + (j + 1) + k' = t0 + j + (k' + 1) := by omega
                simpa only [hidx, Nat.div_div_eq_div_mul, ← Nat.pow_succ'] using h1)
            (fun a ha hout => (hout' a ha (by rcases hout with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])).trans
              (by rw [hE_mem, MachineState.getMem_setMem_ne (ck_bv64_ne ha (by unfold SCRATCH_SIB_LOW; omega)
                (by rcases hout with h | h <;> omega))])))



/-! ### Parameterized Tail Digit Loop (`773`, `867`, `917`) -/

theorem ck_d1_tail_loop {b c : Nat}
    (base M exitPC rejNeg : Nat) (stopReg : Reg) (exitImm : BitVec 13)
    (hbase_lt : base + 11 < 1099)
    (hM_pos : 0 < M) (hM_le : M ≤ 128)
    (hstop_ne : stopReg ∉ [.x6, .x7, .x9, .x14, .x17, .x21, .x28])
    (hrej1 : 1 ≤ rejNeg) (hrej2 : rejNeg ≤ 4096)
    (hrej_eq : 0x1000 + 4 * (base + 3) = (0x1000 + 4 * 370) + rejNeg)
    (hexit_eq : BitVec.ofNat 64 (0x1000 + 4 * base) + signExtend13 exitImm = BitVec.ofNat 64 (0x1000 + 4 * exitPC))
    (hd_bgeu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨base, by omega⟩) =
      some (.base (.BGEU .x14 stopReg exitImm)))
    (hbm_rd : BlockMatches CommitGolf.Artifact.checkCode (base + 1) [.LBU .x6 .x21 0x0#12, .ADDI .x21 .x21 0x1#12])
    (hd_rej : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨base + 3, by omega⟩) =
      some (.base (.BGEU .x6 .x9 (BitVec.ofNat 13 (8192 - rejNeg)))))
    (hbm_body : BlockMatches CommitGolf.Artifact.checkCode (base + 4) cd1TailBody)
    (hd_jal : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨base + 11, hbase_lt⟩) =
      some (.base (.JAL .x0 0x1fffd4#21)))
    (tailBase : Nat) (tailBytes low28Bytes : List Byte) (low3 : List Nat) (ml : Nat)
    (hml_lt : ml < LENGTH) (hl28_len : low28Bytes.length = 28 * ml)
    (hl3_len : low3.length = ml) (hl3_lt : ∀ v ∈ low3, v < 8)
    (T0 stop : Nat) (htb_len : tailBytes.length = stop - T0) (hT0_le : T0 ≤ stop) (hstop_le : stop ≤ ml)
    (hsrc_lt : tailBase + tailBytes.length ≤ SCRATCH_SIB_LOW)
    (i rem : Nat) (hsum : i + rem = tailBytes.length)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * base))
    (hx9 : state.getReg .x9 = BitVec.ofNat 64 M)
    (hx14 : state.getReg .x14 = BitVec.ofNat 64 (T0 + i))
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 (tailBase + i))
    (hx28 : state.getReg .x28 = BitVec.ofNat 64 SCRATCH_SIB_LOW)
    (hxstop : state.getReg stopReg = BitVec.ofNat 64 stop)
    (hsrc : ∀ j (hj : j < tailBytes.length), state.getByte (BitVec.ofNat 64 (tailBase + j)) = tailBytes[j])
    (hlow_rem : ∀ s (hs : s < stop), T0 + i ≤ s →
      readBuffer state (SCRATCH_SIB_LOW + 32 * s) 32 =
        BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * s)).take 28) + low3[s]'(by omega) * 2 ^ 224))
    {f : List Nat → OracleComp World Bool}
    (hcont : ∀ tl, (tailBytes.drop i).mapM (decodeTailDigit M) = some tl →
      tl.length = rem →
      ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * exitPC) →
      s'.getReg .x21 = BitVec.ofNat 64 (tailBase + tailBytes.length) →
      (∀ r, r ∉ [.x6, .x7, .x14, .x17, .x21] → s'.getReg r = state.getReg r) →
      (∀ k (hk : k < rem),
        readBuffer s' (SCRATCH_SIB_LOW + 32 * (T0 + i + k)) 32 =
          BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * (T0 + i + k))).take 28) +
            low3[T0 + i + k]'(by omega) * 2 ^ 224 + tl.getD k 0 * 2 ^ 227)) →
      (∀ a, a < 2 ^ 64 →
        (a < SCRATCH_SIB_LOW + 32 * (T0 + i) ∨ SCRATCH_SIB_LOW + 32 * (T0 + i + rem) ≤ a) →
        s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      CheckReach b s' (f tl) c) :
    CheckReach (12 * rem + 7 + b) state
      (match (tailBytes.drop i).mapM (decodeTailDigit M) with
       | none => pure false
       | some tl => f tl) c := by
  have hM := ck_mem_eq; have hL := ck_len_eq
  have hSL : SCRATCH_SIB_LOW = 0x440000000 := rfl
  induction rem generalizing i state f with
  | zero =>
    have hdrop_nil : tailBytes.drop i = [] := List.drop_eq_nil_of_le (by omega)
    let sBr := execInstrBr state (.BGEU .x14 stopReg exitImm)
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * exitPC) := by
      have hult : BitVec.ult (BitVec.ofNat 64 (T0 + i)) (BitVec.ofNat 64 stop) = false :=
        ck_ult_of_ge (by omega) (by omega) (by omega)
      simp only [sBr, execInstrBr, hx14, hxstop, hpc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc, hexit_eq]
    have hBr_reg : ∀ r, sBr.getReg r = state.getReg r := fun r => getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    simp only [Nat.mul_zero, Nat.zero_add, hdrop_nil, List.mapM_nil, pure]
    refine checkReach_mono (b1 := 1 + b) ?_ (by omega) le_rfl
    apply checkReach_single (.BGEU .x14 stopReg exitImm) (by omega) hd_bgeu (by simp) state hpc rfl
    exact hcont [] (by simp [hdrop_nil]) rfl sBr hBr_pc (by rw [hBr_reg, hx21]; congr 1; omega)
      (fun r _ => hBr_reg r) (fun _ hk => absurd hk (Nat.not_lt_zero _)) (fun _ _ _ => hBr_mem _)
  | succ rem' ih =>
    have hi_lt : i < tailBytes.length := by omega
    have hTi_lt : T0 + i < stop := by omega
    have hdrop_cons : tailBytes.drop i = tailBytes[i]'hi_lt :: tailBytes.drop (i + 1) := List.drop_eq_getElem_cons hi_lt
    let b0 := tailBytes[i]'hi_lt
    let s1 := execInstrBr state (.BGEU .x14 stopReg exitImm)
    let rdBlk : List Instr := [.LBU .x6 .x21 0x0#12, .ADDI .x21 .x21 0x1#12]
    let sRd := rdBlk.foldl execInstrBr s1
    let sChk := execInstrBr sRd (.BGEU .x6 .x9 (BitVec.ofNat 13 (8192 - rejNeg)))
    have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 1)) := by
      have hult : BitVec.ult (BitVec.ofNat 64 (T0 + i)) (BitVec.ofNat 64 stop) = true := ck_ult_of_lt (by omega) (by omega) hTi_lt
      simp only [s1, execInstrBr, hx14, hxstop, hpc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
      congr 1
    have hs1_reg : ∀ r, s1.getReg r = state.getReg r := fun r => getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    have hs1_mem : ∀ a, s1.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    have hRd_val : ∀ (k : Nat) (hk : k < rdBlk.length),
        memoryArgumentsValid ((rdBlk.take k).foldl execInstrBr s1) rdBlk[k] = true := by
      intro k hk; simp only [rdBlk, List.length_cons, List.length_nil] at hk
      interval_cases k
      · simp only [rdBlk, List.take_zero, List.foldl_nil, List.getElem_cons_zero, memoryArgumentsValid, memAccess,
          hs1_reg, hx21, show signExtend12 0x0#12 = 0 by decide, ck_bv64_add_zero]
        exact ck_accessValid_1 _ (by omega)
      · rfl
    have hRd_pc : sRd.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 3)) := by
      rw [pc_foldl_linear rdBlk s1 (by decide), hs1_pc, ← BitVec.ofNat_add]; congr 1
    have hRd_mem : ∀ a, sRd.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] rdBlk s1 a (by decide) (by simp)).trans (hs1_mem a)
    have hRd_reg : ∀ r, r ∉ [.x6, .x21] → sRd.getReg r = state.getReg r := fun r hr =>
      (foldl_execInstrBr_getReg_preserved rdBlk s1 r (reg_not_in_block rdBlk [.x6, .x21] (by decide) r hr)).trans (hs1_reg r)
    have hRd_x6 : sRd.getReg .x6 = BitVec.ofNat 64 b0.toNat := by
      simp only [sRd, rdBlk, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
        getReg_setReg_if, reduceCtorEq, ↓reduceIte, hs1_reg, hx21, show signExtend12 0x0#12 = 0 by decide, ck_bv64_add_zero]
      rw [ck_getByte_of_getMem_eq s1 state _ (hs1_mem _), hsrc i hi_lt, ck_zeroExtend64_ofNat]
    have hRd_x21 : sRd.getReg .x21 = BitVec.ofNat 64 (tailBase + (i + 1)) := by
      simp only [sRd, rdBlk, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
        getReg_setReg_if, reduceCtorEq, ↓reduceIte, hs1_reg, hx21,
        show signExtend12 0x1#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
      congr 1
    have hChk_reg : ∀ r, r ∉ [.x6, .x21] → sChk.getReg r = state.getReg r := fun r hr =>
      (getReg_execInstrBr_of_ne sRd _ r (by simp [instrDestReg])).trans (hRd_reg r hr)
    have hChk_mem : ∀ a, sChk.getMem a = state.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write sRd _ a rfl).trans (hRd_mem a)
    rw [hdrop_cons, ck_tail_mapM_cons M b0 (tailBytes.drop (i + 1))]
    by_cases hltM : b0.toNat < M
    · simp only [hltM, ↓reduceIte]
      have hChk_pc : sChk.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 4)) := by
        have hult : BitVec.ult (BitVec.ofNat 64 b0.toNat) (BitVec.ofNat 64 M) = true := ck_ult_of_lt (by have := b0.isLt; omega) (by omega) hltM
        simp only [sChk, execInstrBr, hRd_x6, hRd_reg .x9 (by decide), hx9, hRd_pc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
        congr 1
      have hChk_x6 : sChk.getReg .x6 = BitVec.ofNat 64 b0.toNat := (getReg_execInstrBr_of_ne sRd _ .x6 (by simp [instrDestReg])).trans hRd_x6
      have hChk_x21 : sChk.getReg .x21 = BitVec.ofNat 64 (tailBase + (i + 1)) := (getReg_execInstrBr_of_ne sRd _ .x21 (by simp [instrDestReg])).trans hRd_x21
      let sB := cd1TailBody.foldl execInstrBr sChk
      let sJ := execInstrBr sB (.JAL .x0 0x1fffd4#21)
      have hB_val : ∀ (k : Nat) (hk : k < cd1TailBody.length),
          memoryArgumentsValid ((cd1TailBody.take k).foldl execInstrBr sChk) cd1TailBody[k] = true := by
        intro k hk; simp only [cd1TailBody, List.length_cons, List.length_nil] at hk
        interval_cases k
        · rfl
        · rfl
        · rfl
        · simp only [cd1TailBody, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
            List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
            MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
            hChk_reg .x14 (by decide), hx14, hChk_reg .x28 (by decide), hx28,
            show (0x05#6).toNat = 5 from rfl, ck_ofNat_shl, ck_ofNat_add,
            show signExtend12 0x018#12 = BitVec.ofNat 64 24 by decide]
          exact ck_accessValid_8 _ (by omega) (by omega)
        · rfl
        · simp only [cd1TailBody, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
            List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
            MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
            hChk_reg .x14 (by decide), hx14, hChk_reg .x28 (by decide), hx28,
            show (0x05#6).toNat = 5 from rfl, ck_ofNat_shl, ck_ofNat_add,
            show signExtend12 0x018#12 = BitVec.ofNat 64 24 by decide]
          exact ck_accessValid_8 _ (by omega) (by omega)
        · rfl
      have hB_pc : sB.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 11)) := by
        rw [pc_foldl_linear cd1TailBody sChk (by decide), hChk_pc, ← BitVec.ofNat_add]; congr 1
      have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * base) := by
        simp only [sJ, execInstrBr, setPC_pc, hB_pc]
        rw [ck_se21_neg 44 (by decide) (by decide), show 0x1000 + 4 * (base + 11) = (0x1000 + 4 * base) + 44 by omega, ck_add_neg _ 44 (by decide)]
      have hB_reg : ∀ r, r ∉ [.x6, .x7, .x14, .x17] → sB.getReg r = sChk.getReg r := fun r hr =>
        foldl_execInstrBr_getReg_preserved cd1TailBody sChk r (reg_not_in_block cd1TailBody [.x6, .x7, .x14, .x17] (by decide) r hr)
      have hJ_reg : ∀ r, r ∉ [.x6, .x7, .x14, .x17, .x21] → sJ.getReg r = state.getReg r := fun r hr =>
        (ck_getReg_jal_x0 sB _ r).trans ((hB_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
          (hChk_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))))
      have hJ_x14 : sJ.getReg .x14 = BitVec.ofNat 64 (T0 + (i + 1)) := by
        rw [ck_getReg_jal_x0]
        simp only [sB, cd1TailBody, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, setMem_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hChk_reg .x14 (by decide), hx14, show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
        congr 1
      have hJ_x21 : sJ.getReg .x21 = BitVec.ofNat 64 (tailBase + (i + 1)) :=
        (ck_getReg_jal_x0 sB _ .x21).trans ((hB_reg .x21 (by decide)).trans hChk_x21)
      have hslot_addr : SCRATCH_SIB_LOW + (T0 + i) * 2 ^ 5 + 24 = SCRATCH_SIB_LOW + 32 * (T0 + i) + 24 := by omega
      have hJ_mem : ∀ a, sJ.getMem a =
          (state.setMem (BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * (T0 + i) + 24))
            (state.getMem (BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * (T0 + i) + 24)) |||
              BitVec.ofNat 64 (b0.toNat * 2 ^ 35))).getMem a := fun a => by
        rw [getMem_execInstrBr_of_no_write sB _ a rfl]
        simp only [sB, cd1TailBody, List.foldl_cons, List.foldl_nil, execInstrBr,
          setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hChk_x6, hChk_reg .x14 (by decide), hx14, hChk_reg .x28 (by decide), hx28,
          show (0x23#6).toNat = 35 from rfl, show (0x05#6).toNat = 5 from rfl,
          ck_ofNat_shl, ck_ofNat_add, show signExtend12 0x018#12 = BitVec.ofNat 64 24 by decide,
          hslot_addr, hChk_mem]
        exact ck_setMem_getMem_congr (fun x => by simp only [setPC_getMem, setReg_getMem, hChk_mem]) _ _ a
      have hJ_cur : readBuffer sJ (SCRATCH_SIB_LOW + 32 * (T0 + i)) 32 =
          BitVec.ofNat 256 (bytesToNatLE ((low28Bytes.drop (28 * (T0 + i))).take 28) +
            low3[T0 + i]'(by omega) * 2 ^ 224 + b0.toNat * 2 ^ 227) := by
        rw [read_digest_congr sJ (state.setMem (BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * (T0 + i) + 24))
          (state.getMem (BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * (T0 + i) + 24)) |||
            ((BitVec.ofNat 64 b0.toNat) <<< 35))) _ (by omega)
          (fun _ _ => by rw [hJ_mem, ck_ofNat_shl])]
        have hlo_lt : bytesToNatLE ((low28Bytes.drop (28 * (T0 + i))).take 28) < 2 ^ 224 := by
          have h1 := ck_bytesToNatLE_lt ((low28Bytes.drop (28 * (T0 + i))).take 28)
          have htl : ((low28Bytes.drop (28 * (T0 + i))).take 28).length = 28 := by simp [hl28_len]; omega
          rw [htl] at h1; exact h1
        exact ck_d1_or_word3_digest state (SCRATCH_SIB_LOW + 32 * (T0 + i))
          (bytesToNatLE ((low28Bytes.drop (28 * (T0 + i))).take 28)) (low3[T0 + i]'(by omega)) b0.toNat
          (by omega) (by omega) hlo_lt (hl3_lt _ (List.getElem_mem _)) (by omega) (hlow_rem (T0 + i) hTi_lt le_rfl)
      have hJ_out : ∀ a, a < 2 ^ 64 → (a < SCRATCH_SIB_LOW + 32 * (T0 + i) ∨ SCRATCH_SIB_LOW + 32 * (T0 + i + 1) ≤ a) →
          sJ.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a) := fun a ha hout => by
        rw [hJ_mem, MachineState.getMem_setMem_ne (ck_bv64_ne ha (by omega) (by omega))]
      rw [show 12 * (rem' + 1) + 7 + b = 1 + (rdBlk.length + (1 + (cd1TailBody.length + (1 + (12 * rem' + 7 + b))))) by
        change _ = 1 + (2 + (1 + (7 + (1 + _)))); omega]
      apply checkReach_single (.BGEU .x14 stopReg exitImm) (by omega) hd_bgeu (by simp) state hpc rfl
      apply checkReach_linear rdBlk hbm_rd (by decide) (by change 0x1000 + 4 * (base + 1 + 2) < 2 ^ 64; omega) s1 hs1_pc hRd_val
      apply checkReach_single (.BGEU .x6 .x9 (BitVec.ofNat 13 (8192 - rejNeg))) (by omega) hd_rej (by simp) sRd hRd_pc rfl
      apply checkReach_linear cd1TailBody hbm_body (by decide) (by change 0x1000 + 4 * (base + 4 + 7) < 2 ^ 64; omega) sChk hChk_pc hB_val
      apply checkReach_single (.JAL .x0 0x1fffd4#21) hbase_lt hd_jal (by simp) sB hB_pc rfl
      have hrec := ih (i + 1) (by omega) sJ hJ_pc ((hJ_reg .x9 (by decide)).trans hx9) hJ_x14 hJ_x21
        ((hJ_reg .x28 (by decide)).trans hx28) ((hJ_reg stopReg (fun hm => hstop_ne (ck_mem_subset _ _ (by decide) hm))).trans hxstop)
        (fun j hj => by
          rw [ck_getByte_of_getMem_eq sJ state _ (hJ_out _ (by omega) (Or.inl (by omega)))]
          exact hsrc j hj)
        (fun s hs hge => by
          rw [read_digest_congr sJ state _ (by omega) (fun w hw => hJ_out _ (by omega) (Or.inr (by omega)))]
          exact hlow_rem s hs (by omega))
        (f := fun rest => f (b0.toNat :: rest))
        (fun tl htl htl_len s' hpc' hx21' hreg' hdig' hout' =>
          hcont (b0.toNat :: tl) (by rw [hdrop_cons, ck_tail_mapM_cons M, if_pos hltM, htl]; rfl) (by simp [htl_len])
            s' hpc' hx21'
            (fun r hr => (hreg' r hr).trans (hJ_reg r hr))
            (fun k hk => by
              cases k with
              | zero =>
                simp only [Nat.add_zero, List.getD_cons_zero]
                rw [read_digest_congr s' sJ _ (by omega) (fun w hw => hout' _ (by omega) (Or.inl (by omega)))]
                exact hJ_cur
              | succ k' =>
                simp only [List.getD_cons_succ]
                have heq : T0 + (i + 1) + k' = T0 + i + (k' + 1) := by omega
                simpa only [heq] using hdig' k' (by omega))
            (fun a ha hout =>
              (hout' a ha (by rcases hout with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])).trans
                (hJ_out a ha (by rcases hout with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]))))
      cases hnext : (tailBytes.drop (i + 1)).mapM (decodeTailDigit M) with
      | none => simp only [hnext] at hrec ⊢; exact hrec
      | some rest => simp only [hnext] at hrec ⊢; exact hrec
    · simp only [hltM, ↓reduceIte]
      have hChk_pc : sChk.pc = BitVec.ofNat 64 (0x1000 + 4 * 370) := by
        have hult : BitVec.ult (BitVec.ofNat 64 b0.toNat) (BitVec.ofNat 64 M) = false :=
          ck_ult_of_ge (by have := b0.isLt; omega) (by omega) (by omega)
        simp only [sChk, execInstrBr, hRd_x6, hRd_reg .x9 (by decide), hx9, hRd_pc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
        rw [ck_se13_neg rejNeg hrej1 hrej2, hrej_eq, ck_add_neg _ rejNeg (by omega)]
      refine checkReach_mono (b1 := 1 + (rdBlk.length + (1 + 3))) ?_ (by change 1 + (2 + (1 + 3)) ≤ _; omega) (Nat.zero_le _)
      apply checkReach_single (.BGEU .x14 stopReg exitImm) (by omega) hd_bgeu (by simp) state hpc rfl
      apply checkReach_linear rdBlk hbm_rd (by decide) (by change 0x1000 + 4 * (base + 1 + 2) < 2 ^ 64; omega) s1 hs1_pc hRd_val
      apply checkReach_single (.BGEU .x6 .x9 (BitVec.ofNat 13 (8192 - rejNeg))) (by omega) hd_rej (by simp) sRd hRd_pc rfl
      exact checkReach_reject sChk hChk_pc

/-! ### Phase 3e: Cap-32 Sibling Copy (`193..206` → `207`) -/

theorem ck_cap32_loop {b c : Nat}
    (cap32Base : Nat) (cap32Bytes : List Byte) (mh : Nat) (hmh_lt : mh < 64)
    (hc32_len : cap32Bytes.length = 32 * mh)
    (hsrc_lt : cap32Base + 32 * mh ≤ SCRATCH_SIB_CAP)
    (t rem : Nat) (hsum : t + rem = mh)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 193))
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 t)
    (hx22 : state.getReg .x22 = BitVec.ofNat 64 (cap32Base + 32 * t))
    (hx30 : state.getReg .x30 = BitVec.ofNat 64 SCRATCH_SIB_CAP)
    (hx31 : state.getReg .x31 = BitVec.ofNat 64 mh)
    (hsrc : ∀ j (hj : j < cap32Bytes.length), state.getByte (BitVec.ofNat 64 (cap32Base + j)) = cap32Bytes[j])
    (hdone : ∀ s, s < t →
      readBuffer state (SCRATCH_SIB_CAP + 32 * s) 32 =
        BitVec.ofNat 256 (bytesToNatLE ((cap32Bytes.drop (32 * s)).take 32)))
    {comp : OracleComp World Bool}
    (hcont : ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 207) →
      (∀ r, r ∉ [.x6, .x10, .x11, .x12, .x20, .x22] → s'.getReg r = state.getReg r) →
      (∀ s, s < mh →
        readBuffer s' (SCRATCH_SIB_CAP + 32 * s) 32 =
          BitVec.ofNat 256 (bytesToNatLE ((cap32Bytes.drop (32 * s)).take 32))) →
      (∀ a, a < 2 ^ 64 → (a < SCRATCH_SIB_CAP ∨ SCRATCH_SIB_CAP + 32 * 64 ≤ a) →
        s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      CheckReach b s' comp c) :
    CheckReach (200 * rem + 1 + b) state comp c := by
  have hM := ck_mem_eq
  have hcap_rg : SCRATCH_SIB_CAP + 32 * 64 ≤ MEMORY_BYTES := by unfold SCRATCH_SIB_CAP; omega
  induction rem generalizing t state with
  | zero =>
    let sBr := execInstrBr state (.BGEU .x20 .x31 0x0038#13)
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 207) := by
      have hult : BitVec.ult (BitVec.ofNat 64 t) (BitVec.ofNat 64 mh) = false := ck_ult_of_ge (by omega) (by omega) (by omega)
      simp only [sBr, execInstrBr, hx20, hx31, hpc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0x0038#13 = BitVec.ofNat 64 56 by decide, ck_ofNat_add]
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    have hBr_reg : ∀ r, sBr.getReg r = state.getReg r := fun r => getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    simp only [Nat.mul_zero, Nat.zero_add]
    apply checkReach_single (.BGEU .x20 .x31 0x0038#13) (by decide) cdm_190 (by simp) state hpc rfl
    exact hcont sBr hBr_pc (fun r _ => hBr_reg r)
      (fun s hs => (read_digest_congr sBr state _ (by unfold SCRATCH_SIB_CAP; omega) (fun _ _ => hBr_mem _)).trans (hdone s (by omega)))
      (fun a _ _ => hBr_mem _)
  | succ rem' ih =>
    have ht_lt : t < mh := by omega
    let s194 := execInstrBr state (.BGEU .x20 .x31 0x0038#13)
    let s198 := checkBlk_191_194.foldl execInstrBr s194
    have h194_pc : s194.pc = BitVec.ofNat 64 (0x1000 + 4 * 194) := by
      have hult : BitVec.ult (BitVec.ofNat 64 t) (BitVec.ofNat 64 mh) = true := ck_ult_of_lt (by omega) (by omega) ht_lt
      simp only [s194, execInstrBr, hx20, hx31, hpc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
    have h194_reg : ∀ r, s194.getReg r = state.getReg r := fun r => getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    have h194_mem : ∀ a, s194.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    have h198_pc : s198.pc = BitVec.ofNat 64 (0x1000 + 4 * 198) := by
      rw [pc_foldl_linear checkBlk_191_194 s194 (by decide), h194_pc, ← BitVec.ofNat_add]; rfl
    have h198_mem : ∀ a, s198.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_191_194 s194 a (by decide) (by simp)).trans (h194_mem a)
    have h198_reg : ∀ r, r ∉ [.x6, .x10, .x11, .x12] → s198.getReg r = state.getReg r := fun r hr =>
      (foldl_execInstrBr_getReg_preserved checkBlk_191_194 s194 r
        (reg_not_in_block checkBlk_191_194 [.x6, .x10, .x11, .x12] (by decide) r hr)).trans (h194_reg r)
    have h198_x10 : s198.getReg .x10 = BitVec.ofNat 64 (SCRATCH_SIB_CAP + 32 * t + 0) := by
      simp only [s198, checkBlk_191_194, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        h194_reg, hx20, hx30, show (0x05#6).toNat = 5 from rfl, ck_ofNat_shl, ck_ofNat_add]
      congr 1; omega
    have h198_x11 : s198.getReg .x11 = BitVec.ofNat 64 0 := by
      simp only [s198, checkBlk_191_194, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0x000#12 = 0 by decide, BitVec.zero_add]; rfl
    have h198_x12 : s198.getReg .x12 = BitVec.ofNat 64 32 := by
      simp only [s198, checkBlk_191_194, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0x020#12 = BitVec.ofNat 64 32 by decide, BitVec.zero_add]
    rw [show 200 * (rem' + 1) + 1 + b = 1 + (checkBlk_191_194.length + (6 * 32 + (checkBlk_201_202.length + (1 + (200 * rem' + 1 + b))))) by
      change _ = 1 + (4 + (192 + (2 + (1 + _)))); omega]
    apply checkReach_single (.BGEU .x20 .x31 0x0038#13) (by decide) cdm_190 (by simp) state hpc rfl
    apply checkReach_linear checkBlk_191_194 cbm_191_194 (by decide) (by decide) s194 h194_pc
      (fun i hi => by simp only [checkBlk_191_194, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply ck_copy_bytes_loop (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) cbm_195_199 cdm_200
      (cap32Base + 32 * t) (SCRATCH_SIB_CAP + 32 * t) 32 0 32 (by decide) rfl
      (by unfold SCRATCH_SIB_CAP at *; omega) (by unfold SCRATCH_SIB_CAP; omega) (Or.inl (by omega))
      s198 h198_pc (by rw [h198_reg .x22 (by decide), hx22, Nat.add_zero]) h198_x10 h198_x11 h198_x12
    intro sCp hCp_pc hCp_x22 _hCp_x10 hCp_reg hCp_bytes _hCp_bout hCp_mem
    let s206 := checkBlk_201_202.foldl execInstrBr sCp
    let sJ := execInstrBr s206 (.JAL .x0 0x1fffcc#21)
    have h206_pc : s206.pc = BitVec.ofNat 64 (0x1000 + 4 * 206) := by
      rw [pc_foldl_linear checkBlk_201_202 sCp (by decide), hCp_pc, ← BitVec.ofNat_add]; rfl
    have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 193) := by
      simp only [sJ, execInstrBr, setPC_pc, h206_pc]
      rw [ck_se21_neg 52 (by decide) (by decide), show (0x1000 + 4 * 206 : Nat) = (0x1000 + 4 * 193) + 52 by decide, ck_add_neg _ 52 (by decide)]
    have hJ_reg : ∀ r, r ∉ [.x6, .x20] → sJ.getReg r = sCp.getReg r := fun r hr =>
      (ck_getReg_jal_x0 s206 _ r).trans
        (foldl_execInstrBr_getReg_preserved checkBlk_201_202 sCp r
          (reg_not_in_block checkBlk_201_202 [.x6, .x20] (by decide) r hr))
    have hJ_x20 : sJ.getReg .x20 = BitVec.ofNat 64 (t + 1) := by
      rw [ck_getReg_jal_x0]
      simp only [s206, checkBlk_201_202, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        hCp_reg .x20 (by decide), h198_reg .x20 (by decide), hx20,
        show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
    have hJ_mem : ∀ a, sJ.getMem a = sCp.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write s206 _ a rfl).trans
        (foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_201_202 sCp a (by decide) (by simp))
    have hJ_out_slot : ∀ a, a < 2 ^ 64 → (a < SCRATCH_SIB_CAP + 32 * t ∨ SCRATCH_SIB_CAP + 32 * t + 32 ≤ a) →
        sJ.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a) := fun a ha hout => by
      rw [hJ_mem]
      exact (hCp_mem a (SCRATCH_SIB_CAP + 32 * t) (SCRATCH_SIB_CAP + 32 * t + 32)
        ha (by unfold SCRATCH_SIB_CAP; omega) (by omega) (by omega) hout).trans (h198_mem _)
    have hJ_cur_dig : readBuffer sJ (SCRATCH_SIB_CAP + 32 * t) 32 =
        BitVec.ofNat 256 (bytesToNatLE ((cap32Bytes.drop (32 * t)).take 32)) := by
      have hlen32 : ((cap32Bytes.drop (32 * t)).take 32).length = 32 := by simp [hc32_len]; omega
      exact ck_readBuffer_32_from_bytes sJ (SCRATCH_SIB_CAP + 32 * t) ((cap32Bytes.drop (32 * t)).take 32) (by omega)
        (fun j hj => by
          rw [ck_getByte_of_getMem_eq sJ sCp _ (hJ_mem _)]
          have hc := hCp_bytes j (by omega)
          simp only [Nat.add_zero] at hc
          rw [hc, ck_getByte_of_getMem_eq s198 state _ (h198_mem _),
            show cap32Base + 32 * t + j = cap32Base + (32 * t + j) by omega, hsrc (32 * t + j) (by omega),
            List.getElem_take, List.getElem_drop])
        (fun j hj1 hj2 => by omega)
    apply checkReach_linear checkBlk_201_202 cbm_201_202 (by decide) (by decide) sCp hCp_pc
      (fun i hi => by simp only [checkBlk_201_202, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply checkReach_single (.JAL .x0 0x1fffcc#21) (by decide) cdm_203 (by simp) s206 h206_pc rfl
    exact ih (t + 1) (by omega) sJ hJ_pc hJ_x20
      (by rw [hJ_reg .x22 (by decide), hCp_x22]; congr 1)
      ((hJ_reg .x30 (by decide)).trans ((hCp_reg .x30 (by decide)).trans ((h198_reg .x30 (by decide)).trans hx30)))
      ((hJ_reg .x31 (by decide)).trans ((hCp_reg .x31 (by decide)).trans ((h198_reg .x31 (by decide)).trans hx31)))
      (fun j hj => by
        rw [ck_getByte_of_getMem_eq sJ state _ (hJ_out_slot _ (by unfold SCRATCH_SIB_CAP at *; omega)
          (Or.inl (by unfold SCRATCH_SIB_CAP at *; omega)))]
        exact hsrc j hj)
      (fun s hs => by
        by_cases hst : s = t
        · subst hst; exact hJ_cur_dig
        · exact (read_digest_congr sJ state _ (by unfold SCRATCH_SIB_CAP; omega)
            (fun w hw => hJ_out_slot _ (by unfold SCRATCH_SIB_CAP; omega) (Or.inl (by omega)))).trans (hdone s (by omega)))
      (fun s' hpc' hreg' hdig' hout' =>
        hcont s' hpc'
          (fun r hr => (hreg' r hr).trans ((hJ_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
            ((hCp_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))).trans
              (h198_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))))))
          hdig'
          (fun a ha hout => (hout' a ha hout).trans (hJ_out_slot a ha (by rcases hout with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]))))

end CommitGolfCandidate
