import CommitGolfCandidate.C19B.Checked
import CommitGolfCandidate.C19B.WCount

/-! Specialized block rules using the weighted flag counter `wcnt` (1 on [1,255],
12 on [256,511]). Each conclusion uses the checked annotation for the exact
interval of C18 words and the universal supported-execution rule. -/
namespace C19B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem holds_nil (s : MachineState) : Holds [] s := fun _ => Itv.mem_top _

theorem holds_pair {s : MachineState} {x y : Reg} {l h a b : Nat}
    (hx : l ≤ regs s x ∧ regs s x ≤ h) (hy : a ≤ regs s y ∧ regs s y ≤ b) :
    Holds [(x.toNat,⟨l,h⟩),(y.toNat,⟨a,b⟩)] s := by
  intro r
  simp only [aget]
  split
  · rename_i e; rw [← reg_toNat_inj e]; exact hx
  split
  · rename_i e; rw [← reg_toNat_inj e]; exact hy
  exact Itv.mem_top _

theorem get_fixed {s : MachineState} {a : AState} (h : Holds a s)
    (r : Reg) (v : Nat) (e : aget a r.toNat = ⟨v,v⟩) : regs s r = v := by
  have g := h r
  rw [e] at g
  exact Nat.le_antisymm g.2 g.1

theorem cnt_zero (s : MachineState) : cnt s 0 = 0 := by simp [cnt,flags]

theorem blockNoUnsafeSB_join {b : Block} {p m n : Nat}
    (h1 : blockNoUnsafeSB b p m = true) (h2 : blockNoUnsafeSB b (p + m) n = true) :
    blockNoUnsafeSB b p (m + n) = true := by
  induction m generalizing p with
  | zero => simpa only [Nat.zero_add, Nat.add_zero] using h2
  | succ k ih =>
    simp only [Nat.succ_add, blockNoUnsafeSB, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih h1.2 (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h2)⟩

private theorem jal_x0_regs (s : MachineState) (imm : BitVec 21) (r : Reg) :
    regs (execInstrBr s (.JAL .x0 imm)) r = regs s r := by
  simp [regs, execInstrBr, MachineState.getReg_setPC, MachineState.setReg]

private theorem jal_x0_wcnt (s : MachineState) (imm : BitVec 21) (t : Nat) :
    wcnt (execInstrBr s (.JAL .x0 imm)) t = wcnt s t := by
  rfl

-- Helper steps for direct `wrun_marks` proof (pc 13..36)
private theorem step_srli_x4 {s : MachineState} {p T C : Nat} {sh : BitVec 6}
    (hp : At p s) (small : p < 14349) (hi : instr p = some (.SRLI .x4 .x4 sh))
    (tail : ∀ n, At (p + 1) n →
      regs n .x4 = regs s .x4 >>> sh.toNat →
      regs n .x1 = regs s .x1 → regs n .x2 = regs s .x2 →
      regs n .x3 = regs s .x3 → regs n .x9 = regs s .x9 →
      regs n .x14 = regs s .x14 → regs n .x16 = regs s .x16 →
      wcnt n 511 = wcnt s 511 → PosOK n → Safe n T C)
    (hpos : PosOK s) :
    Safe s (T + 1) C := by
  apply ordinary hp hi rfl rfl
  intro _
  apply tail
  · exact pc_next hp (by omega)
  · simp only [regs, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq (by decide : Reg.x4 ≠ .x0), BitVec.toNat_ushiftRight]
  · simp [regs, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne]
  · simp [regs, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne]
  · simp [regs, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne]
  · simp [regs, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne]
  · simp [regs, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne]
  · simp [regs, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne]
  · simp only [execInstrBr, wcnt_pc, wcnt_reg]
  · exact posOK_pc _ _ (posOK_reg _ _ _ hpos)

private theorem step_sb_x4_gen {s : MachineState} {p T C d : Nat}
    (hp : At p s) (small : p < 14349) (hi : instr p = some (.SB .x4 .x3 1024))
    (hb4 : regs s .x4 ≤ 1024)
    (hw : ∀ (x : Word) (v : BitVec 8),
      x = s.getReg .x4 + signExtend12 1024 →
      wcnt (s.setByte x v) 511 ≤ wcnt s 511 + d)
    (hpos : PosOK s)
    (tail : ∀ n, At (p + 1) n →
      regs n .x4 = regs s .x4 →
      regs n .x1 = regs s .x1 → regs n .x2 = regs s .x2 →
      regs n .x3 = regs s .x3 → regs n .x9 = regs s .x9 →
      regs n .x14 = regs s .x14 → regs n .x16 = regs s .x16 →
      wcnt n 511 ≤ wcnt s 511 + d → PosOK n → Safe n T C) :
    Safe s (T + 1) C := by
  apply ordinary hp hi rfl rfl
  intro _
  apply tail
  · exact pc_next hp (by omega)
  · simp [regs, execInstrBr, getReg_setByte]
  · simp [regs, execInstrBr, getReg_setByte]
  · simp [regs, execInstrBr, getReg_setByte]
  · simp [regs, execInstrBr, getReg_setByte]
  · simp [regs, execInstrBr, getReg_setByte]
  · simp [regs, execInstrBr, getReg_setByte]
  · simp [regs, execInstrBr, getReg_setByte]
  · simp only [execInstrBr, wcnt_pc]
    exact hw _ _ rfl
  · simp only [execInstrBr]
    apply posOK_pc _ _ (posOK_setByte_low _ _ _ ?_ hpos)
    rw [BitVec.toNat_add, show (signExtend12 1024).toNat = 1024 by decide, two_pow_64]
    change (regs s .x4 + 1024) % 18446744073709551616 < 4096
    omega

private theorem addr1024_toNat (s : MachineState) (hb : regs s .x4 ≤ 1024) :
    (s.getReg .x4 + signExtend12 1024).toNat = regs s .x4 + 1024 := by
  rw [BitVec.toNat_add, show (signExtend12 1024).toNat = 1024 by decide, two_pow_64]
  change (regs s .x4 + 1024) % 18446744073709551616 = regs s .x4 + 1024
  omega

private theorem step_sb_out {s : MachineState} {p T C : Nat}
    (hp : At p s) (small : p < 14349) (hi : instr p = some (.SB .x4 .x3 1024))
    (hx : 512 ≤ regs s .x4 ∧ regs s .x4 ≤ 1024) (hpos : PosOK s)
    (tail : ∀ n, At (p + 1) n →
      regs n .x4 = regs s .x4 →
      regs n .x1 = regs s .x1 → regs n .x2 = regs s .x2 →
      regs n .x3 = regs s .x3 → regs n .x9 = regs s .x9 →
      regs n .x14 = regs s .x14 → regs n .x16 = regs s .x16 →
      wcnt n 511 = wcnt s 511 → PosOK n → Safe n T C) :
    Safe s (T + 1) C := by
  apply ordinary hp hi rfl rfl
  intro _
  apply tail
  · exact pc_next hp (by omega)
  · simp [regs, execInstrBr, getReg_setByte]
  · simp [regs, execInstrBr, getReg_setByte]
  · simp [regs, execInstrBr, getReg_setByte]
  · simp [regs, execInstrBr, getReg_setByte]
  · simp [regs, execInstrBr, getReg_setByte]
  · simp [regs, execInstrBr, getReg_setByte]
  · simp [regs, execInstrBr, getReg_setByte]
  · simp only [execInstrBr, wcnt_pc]
    exact wcnt_byte_out _ _ _ le_rfl (.inl (by rw [addr1024_toNat s hx.2]; omega))
  · simp only [execInstrBr]
    apply posOK_pc _ _ (posOK_setByte_low _ _ _ ?_ hpos)
    rw [addr1024_toNat s hx.2]; omega

theorem run_emptyB {s : MachineState} (pc : At 1 s) : Safe s 7 0 := by
  have z := span emptyB_valid (by decide) pc (holds_nil s) (t := 0) (by decide)
    (T := 2) (C := 0) le_rfl fun n hp h _ =>
      (stop hp rfl (get_fixed h .x5 1 rfl)).mono (by decide) (Nat.zero_le _)
  rw [cnt_zero] at z
  exact z

theorem run_startB_pos {s : MachineState} {T C : Nat} (pc : At 7 s)
    (hx13 : regs s .x13 = 17179869184) (hpos : PosOK s)
    (tail : ∀ n, At 11 n →
        regs n .x1 = 17179869184 →
        regs n .x9 = 16384 →
        regs n .x14 = regs s .x14 →
        regs n .x16 = regs s .x16 →
        PosOK n →
        Safe n T (C + wcnt n 511)) :
    Safe s (T + 4) (C + wcnt s 511) := by
  rw [show T + 4 = (T + 3) + 1 by omega]
  apply ordinary (i := .ADDI .x8 .x11 0) pc (by decide +kernel) rfl rfl
  intro _
  set s8 := execInstrBr s (.ADDI .x8 .x11 0)
  have p8 : At 8 s8 := pc_next pc (by decide)
  rw [show T + 3 = (T + 2) + 1 by omega]
  apply ordinary (i := .LUI .x9 4) p8 (by decide +kernel) rfl rfl
  intro _
  set s9 := execInstrBr s8 (.LUI .x9 4)
  have p9 : At 9 s9 := pc_next p8 (by decide)
  rw [show T + 2 = (T + 1) + 1 by omega]
  apply ordinary (i := .ADDI .x18 .x13 0) p9 (by decide +kernel) rfl rfl
  intro _
  set s10 := execInstrBr s9 (.ADDI .x18 .x13 0)
  have p10 : At 10 s10 := pc_next p9 (by decide)
  apply ordinary (i := .ADDI .x1 .x13 0) p10 (by decide +kernel) rfl rfl
  intro _
  set s11 := execInstrBr s10 (.ADDI .x1 .x13 0)
  have p11 : At 11 s11 := pc_next p10 (by decide)
  exact tail s11 p11
    (by
      simp [s11, s10, s9, s8, regs, execInstrBr, MachineState.getReg_setPC,
        MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne]
      rw [show (signExtend12 0#12).toNat = 0 by decide]
      change (regs s .x13 + 0) % 18446744073709551616 = 17179869184
      rw [hx13])
    (by
      simp [s11, s10, s9, s8, regs, execInstrBr, MachineState.getReg_setPC,
        MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
    (by simp [s11, s10, s9, s8, regs, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne])
    (by simp [s11, s10, s9, s8, regs, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne])
    (posOK_pc _ _ (posOK_reg _ _ _ (posOK_pc _ _ (posOK_reg _ _ _ (posOK_pc _ _ (posOK_reg _ _ _ (posOK_pc _ _ (posOK_reg _ _ _ hpos))))))))

theorem run_setup_pos {s : MachineState} {T C : Nat} (pc : At 12 s) (hpos : PosOK s)
    (tail : ∀ n, At 13 n →
        regs n .x1 = regs s .x1 →
        regs n .x2 = regs s .x2 →
        regs n .x9 = regs s .x9 →
        regs n .x14 = regs s .x14 →
        regs n .x16 = regs s .x16 →
        PosOK n →
        Safe n T (C + wcnt n 511)) :
    Safe s (T + 1) (C + wcnt s 511) := by
  apply ordinary (i := .ADDI .x3 .x0 1) pc (by decide +kernel) rfl rfl
  intro _
  set s13 := execInstrBr s (.ADDI .x3 .x0 1)
  have p13 : At 13 s13 := pc_next pc (by decide)
  exact tail s13 p13
    (by simp [s13, regs, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne])
    (by simp [s13, regs, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne])
    (by simp [s13, regs, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne])
    (by simp [s13, regs, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne])
    (by simp [s13, regs, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne])
    (posOK_pc _ _ (posOK_reg _ _ _ hpos))

theorem run_marks {s : MachineState} {T C : Nat} (pc : At 13 s)
    (h1lo : 17179869184 ≤ regs s .x1) (h1hi : regs s .x1 < 17314086912)
    (h1al : regs s .x1 % 8 = 0) (hpos : PosOK s)
    (tail : ∀ n, At 36 n →
        regs n .x1 = regs s .x1 + 8 →
        regs n .x2 = regs s .x2 →
        regs n .x9 = regs s .x9 →
        regs n .x14 = regs s .x14 →
        regs n .x16 = regs s .x16 →
        PosOK n →
        Safe n T (C + wcnt n 511)) :
    Safe s (T + 23) (C + wcnt s 511 + 25) := by
  -- pc 13: LD x4, 0(x1)
  rw [show T + 23 = (T + 22) + 1 by omega]
  apply ordinary (i := .LD .x4 .x1 0) pc (by decide +kernel) rfl rfl
  intro _
  set s14 := execInstrBr s (.LD .x4 .x1 0)
  have p14 : At 14 s14 := pc_next pc (by decide)
  have h4_14 : regs s14 .x4 < 16777216 := by
    have addr_eq : s.getReg .x1 + signExtend12 0 = s.getReg .x1 := by
      rw [show signExtend12 0 = 0#64 by decide, BitVec.add_zero]
    simp only [s14, execInstrBr, regs, MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq (by decide : Reg.x4 ≠ .x0), addr_eq]
    exact hpos (s.getReg .x1) h1lo h1hi h1al
  have r1_14 : regs s14 .x1 = regs s .x1 := by simp [s14, regs, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne]
  have r2_14 : regs s14 .x2 = regs s .x2 := by simp [s14, regs, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne]
  have r9_14 : regs s14 .x9 = regs s .x9 := by simp [s14, regs, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne]
  have r14_14 : regs s14 .x14 = regs s .x14 := by simp [s14, regs, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne]
  have r16_14 : regs s14 .x16 = regs s .x16 := by simp [s14, regs, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne]
  have w14 : wcnt s14 511 = wcnt s 511 := by simp only [s14, execInstrBr, wcnt_pc, wcnt_reg]
  have pos14 : PosOK s14 := posOK_pc _ _ (posOK_reg _ _ _ hpos)
  -- pc 14: SRLI x4, x4, 15
  rw [show T + 22 = (T + 21) + 1 by omega]
  apply step_srli_x4 (sh := 15) p14 (by decide) (by decide +kernel) _ pos14
  intro s15 p15 h4_15 r1_15 r2_15 _ r9_15 r14_15 r16_15 w15 pos15
  -- pc 15: ADDI x4, x4, 512
  rw [show T + 21 = (T + 20) + 1 by omega]
  apply ordinary (i := .ADDI .x4 .x4 512) p15 (by decide +kernel) rfl rfl
  intro _
  set s16 := execInstrBr s15 (.ADDI .x4 .x4 512)
  have p16 : At 16 s16 := pc_next p15 (by decide)
  have h4_16 : 512 ≤ regs s16 .x4 ∧ regs s16 .x4 ≤ 1023 := by
    have hlt15 : regs s15 .x4 < 512 := by
      have : (15 : BitVec 6).toNat = 15 := by decide
      rw [h4_15, this, Nat.shiftRight_eq_div_pow]; omega
    have e : regs s16 .x4 = (regs s15 .x4 + (signExtend12 512).toNat) % 18446744073709551616 := by
      simp only [s16, regs, execInstrBr, MachineState.getReg_setPC,
        MachineState.getReg_setReg_eq (by decide : Reg.x4 ≠ .x0), BitVec.toNat_add, two_pow_64]
    rw [show (signExtend12 512).toNat = 512 by decide] at e
    omega
  have r1_16 : regs s16 .x1 = regs s15 .x1 := by simp [s16, regs, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne]
  have r2_16 : regs s16 .x2 = regs s15 .x2 := by simp [s16, regs, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne]
  have r9_16 : regs s16 .x9 = regs s15 .x9 := by simp [s16, regs, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne]
  have r14_16 : regs s16 .x14 = regs s15 .x14 := by simp [s16, regs, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne]
  have r16_16 : regs s16 .x16 = regs s15 .x16 := by simp [s16, regs, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne]
  have w16 : wcnt s16 511 = wcnt s15 511 := by simp only [s16, execInstrBr, wcnt_pc, wcnt_reg]
  have pos16 : PosOK s16 := posOK_pc _ _ (posOK_reg _ _ _ pos15)
  have hsh1 : (1 : BitVec 6).toNat = 1 := by decide
  -- pc 16: SB x3, 1024(x4) (out of [1,511])
  rw [show T + 20 = (T + 19) + 1 by omega]
  apply step_sb_out p16 (by decide) (by decide +kernel) ⟨h4_16.1, by omega⟩ pos16
  intro s17 p17 h4_17 r1_17 r2_17 _ r9_17 r14_17 r16_17 w17 pos17
  -- pc 17: SRLI 1 -> x4 in [256, 511]
  rw [show T + 19 = (T + 18) + 1 by omega]
  apply step_srli_x4 (sh := 1) p17 (by decide) (by decide +kernel) _ pos17
  intro s18 p18 h4_18 r1_18 r2_18 _ r9_18 r14_18 r16_18 w18 pos18
  have hx18 : 256 ≤ regs s18 .x4 ∧ regs s18 .x4 ≤ 511 := by
    rw [h4_18, hsh1, Nat.shiftRight_eq_div_pow]; omega
  -- pc 18: SB (hi, +12)
  rw [show T + 18 = (T + 17) + 1 by omega]
  apply step_sb_x4_gen (d := 17) p18 (by decide) (by decide +kernel) (by omega)
    (fun x v hx => by rw [hx]; exact wcnt_byte_hi _ _ _ (by rw [addr1024_toNat s18 (by omega)]; omega)) pos18
  intro s19 p19 h4_19 r1_19 r2_19 _ r9_19 r14_19 r16_19 w19 pos19
  -- pc 19..34: 8 pairs of (SRLI 1, SB lo +1)
  rw [show T + 17 = (T + 16) + 1 by omega]
  apply step_srli_x4 (sh := 1) p19 (by decide) (by decide +kernel) _ pos19
  intro s20 p20 h4_20 r1_20 r2_20 _ r9_20 r14_20 r16_20 w20 pos20
  have hx20 : 128 ≤ regs s20 .x4 ∧ regs s20 .x4 ≤ 255 := by
    rw [h4_20, hsh1, Nat.shiftRight_eq_div_pow]; omega
  rw [show T + 16 = (T + 15) + 1 by omega]
  apply step_sb_x4_gen (d := 1) p20 (by decide) (by decide +kernel) (by omega)
    (fun x v hx => by rw [hx]; exact wcnt_byte_lo _ _ _ (by rw [addr1024_toNat s20 (by omega)]; omega)) pos20
  intro s21 p21 h4_21 r1_21 r2_21 _ r9_21 r14_21 r16_21 w21 pos21
  rw [show T + 15 = (T + 14) + 1 by omega]
  apply step_srli_x4 (sh := 1) p21 (by decide) (by decide +kernel) _ pos21
  intro s22 p22 h4_22 r1_22 r2_22 _ r9_22 r14_22 r16_22 w22 pos22
  have hx22 : 64 ≤ regs s22 .x4 ∧ regs s22 .x4 ≤ 127 := by
    rw [h4_22, hsh1, Nat.shiftRight_eq_div_pow]; omega
  rw [show T + 14 = (T + 13) + 1 by omega]
  apply step_sb_x4_gen (d := 1) p22 (by decide) (by decide +kernel) (by omega)
    (fun x v hx => by rw [hx]; exact wcnt_byte_lo _ _ _ (by rw [addr1024_toNat s22 (by omega)]; omega)) pos22
  intro s23 p23 h4_23 r1_23 r2_23 _ r9_23 r14_23 r16_23 w23 pos23
  rw [show T + 13 = (T + 12) + 1 by omega]
  apply step_srli_x4 (sh := 1) p23 (by decide) (by decide +kernel) _ pos23
  intro s24 p24 h4_24 r1_24 r2_24 _ r9_24 r14_24 r16_24 w24 pos24
  have hx24 : 32 ≤ regs s24 .x4 ∧ regs s24 .x4 ≤ 63 := by
    rw [h4_24, hsh1, Nat.shiftRight_eq_div_pow]; omega
  rw [show T + 12 = (T + 11) + 1 by omega]
  apply step_sb_x4_gen (d := 1) p24 (by decide) (by decide +kernel) (by omega)
    (fun x v hx => by rw [hx]; exact wcnt_byte_lo _ _ _ (by rw [addr1024_toNat s24 (by omega)]; omega)) pos24
  intro s25 p25 h4_25 r1_25 r2_25 _ r9_25 r14_25 r16_25 w25 pos25
  rw [show T + 11 = (T + 10) + 1 by omega]
  apply step_srli_x4 (sh := 1) p25 (by decide) (by decide +kernel) _ pos25
  intro s26 p26 h4_26 r1_26 r2_26 _ r9_26 r14_26 r16_26 w26 pos26
  have hx26 : 16 ≤ regs s26 .x4 ∧ regs s26 .x4 ≤ 31 := by
    rw [h4_26, hsh1, Nat.shiftRight_eq_div_pow]; omega
  rw [show T + 10 = (T + 9) + 1 by omega]
  apply step_sb_x4_gen (d := 1) p26 (by decide) (by decide +kernel) (by omega)
    (fun x v hx => by rw [hx]; exact wcnt_byte_lo _ _ _ (by rw [addr1024_toNat s26 (by omega)]; omega)) pos26
  intro s27 p27 h4_27 r1_27 r2_27 _ r9_27 r14_27 r16_27 w27 pos27
  rw [show T + 9 = (T + 8) + 1 by omega]
  apply step_srli_x4 (sh := 1) p27 (by decide) (by decide +kernel) _ pos27
  intro s28 p28 h4_28 r1_28 r2_28 _ r9_28 r14_28 r16_28 w28 pos28
  have hx28 : 8 ≤ regs s28 .x4 ∧ regs s28 .x4 ≤ 15 := by
    rw [h4_28, hsh1, Nat.shiftRight_eq_div_pow]; omega
  rw [show T + 8 = (T + 7) + 1 by omega]
  apply step_sb_x4_gen (d := 1) p28 (by decide) (by decide +kernel) (by omega)
    (fun x v hx => by rw [hx]; exact wcnt_byte_lo _ _ _ (by rw [addr1024_toNat s28 (by omega)]; omega)) pos28
  intro s29 p29 h4_29 r1_29 r2_29 _ r9_29 r14_29 r16_29 w29 pos29
  rw [show T + 7 = (T + 6) + 1 by omega]
  apply step_srli_x4 (sh := 1) p29 (by decide) (by decide +kernel) _ pos29
  intro s30 p30 h4_30 r1_30 r2_30 _ r9_30 r14_30 r16_30 w30 pos30
  have hx30 : 4 ≤ regs s30 .x4 ∧ regs s30 .x4 ≤ 7 := by
    rw [h4_30, hsh1, Nat.shiftRight_eq_div_pow]; omega
  rw [show T + 6 = (T + 5) + 1 by omega]
  apply step_sb_x4_gen (d := 1) p30 (by decide) (by decide +kernel) (by omega)
    (fun x v hx => by rw [hx]; exact wcnt_byte_lo _ _ _ (by rw [addr1024_toNat s30 (by omega)]; omega)) pos30
  intro s31 p31 h4_31 r1_31 r2_31 _ r9_31 r14_31 r16_31 w31 pos31
  rw [show T + 5 = (T + 4) + 1 by omega]
  apply step_srli_x4 (sh := 1) p31 (by decide) (by decide +kernel) _ pos31
  intro s32 p32 h4_32 r1_32 r2_32 _ r9_32 r14_32 r16_32 w32 pos32
  have hx32 : 2 ≤ regs s32 .x4 ∧ regs s32 .x4 ≤ 3 := by
    rw [h4_32, hsh1, Nat.shiftRight_eq_div_pow]; omega
  rw [show T + 4 = (T + 3) + 1 by omega]
  apply step_sb_x4_gen (d := 1) p32 (by decide) (by decide +kernel) (by omega)
    (fun x v hx => by rw [hx]; exact wcnt_byte_lo _ _ _ (by rw [addr1024_toNat s32 (by omega)]; omega)) pos32
  intro s33 p33 h4_33 r1_33 r2_33 _ r9_33 r14_33 r16_33 w33 pos33
  rw [show T + 3 = (T + 2) + 1 by omega]
  apply step_srli_x4 (sh := 1) p33 (by decide) (by decide +kernel) _ pos33
  intro s34 p34 h4_34 r1_34 r2_34 _ r9_34 r14_34 r16_34 w34 pos34
  have hx34 : 1 ≤ regs s34 .x4 ∧ regs s34 .x4 ≤ 1 := by
    rw [h4_34, hsh1, Nat.shiftRight_eq_div_pow]; omega
  rw [show T + 2 = (T + 1) + 1 by omega]
  apply step_sb_x4_gen (d := 1) p34 (by decide) (by decide +kernel) (by omega)
    (fun x v hx => by rw [hx]; exact wcnt_byte_lo _ _ _ (by rw [addr1024_toNat s34 (by omega)]; omega)) pos34
  intro s35 p35 _ r1_35 r2_35 _ r9_35 r14_35 r16_35 w35 pos35
  -- pc 35: ADDI x1, x1, 8
  apply ordinary (i := .ADDI .x1 .x1 8) p35 (by decide +kernel) rfl rfl
  intro _
  set s36 := execInstrBr s35 (.ADDI .x1 .x1 8)
  have p36 : At 36 s36 := pc_next p35 (by decide)
  have w36 : wcnt s36 511 = wcnt s35 511 := by simp only [s36, execInstrBr, wcnt_pc, wcnt_reg]
  have pos36 : PosOK s36 := posOK_pc _ _ (posOK_reg _ _ _ pos35)
  have r1_36 : regs s36 .x1 = regs s .x1 + 8 := by
    have e : regs s36 .x1 = (regs s35 .x1 + (signExtend12 8).toNat) % 18446744073709551616 := by
      simp only [s36, regs, execInstrBr, MachineState.getReg_setPC,
        MachineState.getReg_setReg_eq (by decide : Reg.x1 ≠ .x0), BitVec.toNat_add, two_pow_64]
    rw [show (signExtend12 8).toNat = 8 by decide] at e
    omega
  have res := tail s36 p36 r1_36
    (by rw [show regs s36 .x2 = regs s35 .x2 by simp [s36, regs, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne], r2_35, r2_34, r2_33, r2_32, r2_31, r2_30, r2_29, r2_28, r2_27, r2_26, r2_25, r2_24, r2_23, r2_22, r2_21, r2_20, r2_19, r2_18, r2_17, r2_16, r2_15, r2_14])
    (by rw [show regs s36 .x9 = regs s35 .x9 by simp [s36, regs, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne], r9_35, r9_34, r9_33, r9_32, r9_31, r9_30, r9_29, r9_28, r9_27, r9_26, r9_25, r9_24, r9_23, r9_22, r9_21, r9_20, r9_19, r9_18, r9_17, r9_16, r9_15, r9_14])
    (by rw [show regs s36 .x14 = regs s35 .x14 by simp [s36, regs, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne], r14_35, r14_34, r14_33, r14_32, r14_31, r14_30, r14_29, r14_28, r14_27, r14_26, r14_25, r14_24, r14_23, r14_22, r14_21, r14_20, r14_19, r14_18, r14_17, r14_16, r14_15, r14_14])
    (by rw [show regs s36 .x16 = regs s35 .x16 by simp [s36, regs, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne], r16_35, r16_34, r16_33, r16_32, r16_31, r16_30, r16_29, r16_28, r16_27, r16_26, r16_25, r16_24, r16_23, r16_22, r16_21, r16_20, r16_19, r16_18, r16_17, r16_16, r16_15, r16_14])
    pos36
  exact res.mono le_rfl (by omega)

-- Zero-weight scan blocks need no kernel check for `noUnsafeSB`!
theorem run_scan {s : MachineState} {T C t : Nat} (pc : At 38 s)
    (ht : t ≤ 511) (hT : 2 ≤ T)
    (tail : ∀ n, At 4398 n →
        regs n .x9 = regs s .x9 →
        regs n .x14 = regs s .x14 →
        regs n .x16 = regs s .x16 →
        Safe n T (C + wcnt n t)) :
    Safe s (T + 8972) (C + wcnt s t) := by
  have h1 := wspan_zero_weight scanStartB_valid (fun _ => rfl) (by decide) pc (holds_nil s) ht
    (T := T + 8968) (C := C) (by omega) (by
      intro n1 hp1 h1 g1
      have r9_1 : regs n1 .x9 = regs s .x9 := congrArg BitVec.toNat (g1 .x9 (by decide))
      have r14_1 : regs n1 .x14 = regs s .x14 := congrArg BitVec.toNat (g1 .x14 (by decide))
      have r16_1 : regs n1 .x16 = regs s .x16 := congrArg BitVec.toNat (g1 .x16 (by decide))
      have r21_1 : regs n1 .x21 = 8192 := get_fixed h1 .x21 8192 rfl
      rw [show T + 8968 = (T + 8967) + 1 by omega]
      apply ordinary (i := .JAL .x0 21188) hp1 (by decide +kernel) rfl rfl
      intro _
      have pt1 : At 5339 (execInstrBr n1 (.JAL .x0 21188)) :=
        pc_branch hp1 (signExtend21 21188) rfl (by decide +kernel)
      have h2 := wspan_zero_weight scanDfsB_valid (fun _ => rfl) (by decide) pt1
        (by
          have hpre : scanDfsB.pre scanDfsB.first = [(21, ⟨8192, 8192⟩)] := by decide
          intro r; rw [hpre]; simp only [aget]
          split
          · rename_i e; have e' : Reg.x21.toNat = r.toNat := e
            rw [← reg_toNat_inj e']
            change ({ lo := 8192, hi := 8192 } : Itv).Mem (regs (execInstrBr n1 (.JAL .x0 21188)) .x21)
            rw [jal_x0_regs, r21_1]; exact ⟨le_rfl, le_rfl⟩
          · exact Itv.mem_top _)
        ht (T := T + 23) (C := C) (by omega) (by
          intro n2 hp2 _ g2
          have r9_2 : regs n2 .x9 = regs s .x9 :=
            (congrArg BitVec.toNat (g2 .x9 (by decide))).trans ((jal_x0_regs ..).trans r9_1)
          have r14_2 : regs n2 .x14 = regs s .x14 :=
            (congrArg BitVec.toNat (g2 .x14 (by decide))).trans ((jal_x0_regs ..).trans r14_1)
          have r16_2 : regs n2 .x16 = regs s .x16 :=
            (congrArg BitVec.toNat (g2 .x16 (by decide))).trans ((jal_x0_regs ..).trans r16_1)
          rw [show T + 23 = (T + 22) + 1 by omega]
          apply ordinary (i := .JAL .x0 (BitVec.ofNat 21 2057524)) hp2 (by decide +kernel) rfl rfl
          intro _
          have pt2 : At 4376 (execInstrBr n2 (.JAL .x0 (BitVec.ofNat 21 2057524))) :=
            pc_branch hp2 (signExtend21 (BitVec.ofNat 21 2057524)) rfl (by decide +kernel)
          have h3 := wspan_zero_weight scanTailB_valid (fun _ => rfl) (by decide) pt2 (holds_nil _) ht (T := T) (C := C) hT (by
              intro n3 hp3 _ g3
              exact tail n3 hp3
                ((congrArg BitVec.toNat (g3 .x9 (by decide))).trans ((jal_x0_regs ..).trans r9_2))
                ((congrArg BitVec.toNat (g3 .x14 (by decide))).trans ((jal_x0_regs ..).trans r14_2))
                ((congrArg BitVec.toNat (g3 .x16 (by decide))).trans ((jal_x0_regs ..).trans r16_2)))
          exact h3.mono (by simp [scanTailB, Block.time]) (by rw [jal_x0_wcnt]; simp [scanTailB]))
      exact h2.mono (by simp [scanDfsB, Block.time]) (by rw [jal_x0_wcnt]; simp [scanDfsB]))
  exact h1.mono (by simp [scanStartB, Block.time]) (by simp [scanStartB])

private theorem recordB1_nosb : blockNoUnsafeSB recordB1 4398 1 = true := by decide +kernel
private theorem trampEvenB_nosb : blockNoUnsafeSB trampEvenB 302 31 = true := by decide +kernel
private theorem trampOddB_nosb : blockNoUnsafeSB trampOddB 340 65 = true := by decide +kernel
private theorem recordB2_nosb_0 : blockNoUnsafeSB recordB2 4438 128 = true := by decide +kernel
private theorem recordB2_nosb_1 : blockNoUnsafeSB recordB2 4566 128 = true := by decide +kernel
private theorem recordB2_nosb_2 : blockNoUnsafeSB recordB2 4694 128 = true := by decide +kernel
private theorem recordB2_nosb_3 : blockNoUnsafeSB recordB2 4822 128 = true := by decide +kernel
private theorem recordB2_nosb_4 : blockNoUnsafeSB recordB2 4950 128 = true := by decide +kernel
private theorem recordB2_nosb_5 : blockNoUnsafeSB recordB2 5078 58 = true := by decide +kernel
set_option maxRecDepth 65536 in
private theorem recordB2_nosb : blockNoUnsafeSB recordB2 4438 698 = true :=
  blockNoUnsafeSB_join (blockNoUnsafeSB_join (blockNoUnsafeSB_join (blockNoUnsafeSB_join
    (blockNoUnsafeSB_join recordB2_nosb_0 recordB2_nosb_1) recordB2_nosb_2) recordB2_nosb_3)
    recordB2_nosb_4) recordB2_nosb_5
private theorem recordB3_nosb : blockNoUnsafeSB recordB3 5181 35 = true := by decide +kernel

private theorem run_recordB2 {s : MachineState} {T C t : Nat} (pc : At 4438 s)
    (h14 : 17179869184 ≤ regs s .x14 ∧ regs s .x14 ≤ 34359738368)
    (h9 : 16384 ≤ regs s .x9 ∧ regs s .x9 ≤ 16384)
    (ht : t ≤ 511) (hT : 2 ≤ T)
    (tail : ∀ n, At 5216 n →
        regs n .x14 = regs s .x14 →
        regs n .x9 = regs s .x9 →
        regs n .x16 = regs s .x16 →
        Safe n T (C + wcnt n t)) :
    Safe s (T + 734) (C + wcnt s t + 72) := by
  have ht2 : recordB2.time recordB2.first = 698 := by decide
  have hw2 : recordB2.weight recordB2.first = 72 := by decide
  have ht3 : recordB3.time recordB3.first = 35 := by decide
  have hw3 : recordB3.weight recordB3.first = 0 := by decide
  have h2 := wspan_of_all recordB2_valid (by decide) pc
    (holds_pair (x := .x9) (y := .x14) h9 h14)
    ht (T := T + 36) (C := C) (by omega) recordB2_nosb (by
      intro n3 hp3 _ g3
      have r14_3 : regs n3 .x14 = regs s .x14 := congrArg BitVec.toNat (g3 .x14 (by decide))
      have r9_3 : regs n3 .x9 = regs s .x9 := congrArg BitVec.toNat (g3 .x9 (by decide))
      have r16_3 : regs n3 .x16 = regs s .x16 := congrArg BitVec.toNat (g3 .x16 (by decide))
      rw [show T + 36 = (T + 35) + 1 by omega]
      apply ordinary (i := .JAL .x0 180) hp3 (by decide +kernel) rfl rfl
      intro _
      have pt3 : At 5181 (execInstrBr n3 (.JAL .x0 180)) :=
        pc_branch hp3 (signExtend21 180) rfl (by decide +kernel)
      have h3 := wspan_of_all recordB3_valid (by decide) pt3
        (by
          have hpre3' : recordB3.pre recordB3.first = [(9, ⟨16384, 16384⟩)] := by decide
          intro r; rw [hpre3']; simp only [aget]
          split
          · rename_i e; have e' : Reg.x9.toNat = r.toNat := e
            rw [← reg_toNat_inj e']
            change ({ lo := 16384, hi := 16384 } : Itv).Mem (regs (execInstrBr n3 (.JAL .x0 180)) .x9)
            rw [jal_x0_regs, r9_3]; exact h9
          · exact Itv.mem_top _)
        ht (T := T) (C := C) hT recordB3_nosb (by
          intro n4 hp4 _ g4
          exact tail n4 hp4
            ((congrArg BitVec.toNat (g4 .x14 (by decide))).trans ((jal_x0_regs ..).trans r14_3))
            ((congrArg BitVec.toNat (g4 .x9 (by decide))).trans ((jal_x0_regs ..).trans r9_3))
            ((congrArg BitVec.toNat (g4 .x16 (by decide))).trans ((jal_x0_regs ..).trans r16_3)))
      exact h3.mono (by rw [ht3]) (by rw [hw3, jal_x0_wcnt]; omega))
  exact h2.mono (by rw [ht2]) (by rw [hw2])

private theorem run_trampOdd {s : MachineState} {T C t : Nat} (pc : At 340 s)
    (h14 : 17179869184 ≤ regs s .x14 ∧ regs s .x14 ≤ 34359738368)
    (h9 : 16384 ≤ regs s .x9 ∧ regs s .x9 ≤ 16384)
    (ht : t ≤ 511) (hT : 2 ≤ T)
    (tail : ∀ n, At 5216 n →
        regs n .x14 = regs s .x14 →
        regs n .x9 = regs s .x9 →
        regs n .x16 = regs s .x16 →
        Safe n T (C + wcnt n t)) :
    Safe s (T + 800) (C + wcnt s t + 75) := by
  have hto : trampOddB.time trampOddB.first = 65 := by decide
  have hwo : trampOddB.weight trampOddB.first = 3 := by decide
  have ho := wspan_of_all trampOddB_valid (by decide) pc
    (holds_pair (x := .x9) (y := .x14) h9 h14)
    ht (T := T + 735) (C := C + 72) (by omega) trampOddB_nosb (by
      intro n2 hp2 _ g2
      have r14_2 : regs n2 .x14 = regs s .x14 := congrArg BitVec.toNat (g2 .x14 (by decide))
      have r9_2 : regs n2 .x9 = regs s .x9 := congrArg BitVec.toNat (g2 .x9 (by decide))
      have r16_2 : regs n2 .x16 = regs s .x16 := congrArg BitVec.toNat (g2 .x16 (by decide))
      rw [show T + 735 = (T + 734) + 1 by omega]
      apply ordinary (i := .JAL .x0 16132) hp2 (by decide +kernel) rfl rfl
      intro _
      have pt2 : At 4438 (execInstrBr n2 (.JAL .x0 16132)) :=
        pc_branch hp2 (signExtend21 16132) rfl (by decide +kernel)
      have br14 : regs (execInstrBr n2 (.JAL .x0 16132)) .x14 = regs s .x14 := (jal_x0_regs ..).trans r14_2
      have br9 : regs (execInstrBr n2 (.JAL .x0 16132)) .x9 = regs s .x9 := (jal_x0_regs ..).trans r9_2
      have br16 : regs (execInstrBr n2 (.JAL .x0 16132)) .x16 = regs s .x16 := (jal_x0_regs ..).trans r16_2
      exact (run_recordB2 pt2 (by rw [br14]; exact h14) (by rw [br9]; exact h9) ht hT
        (fun n hn a b c => tail n hn (a.trans br14) (b.trans br9) (c.trans br16))).mono
        le_rfl (by rw [jal_x0_wcnt]; omega))
  exact ho.mono (by rw [hto]) (by rw [hwo]; omega)

private theorem run_trampEven {s : MachineState} {T C t : Nat} (pc : At 302 s)
    (h14 : 17179869184 ≤ regs s .x14 ∧ regs s .x14 ≤ 34359738368)
    (h9 : 16384 ≤ regs s .x9 ∧ regs s .x9 ≤ 16384)
    (ht : t ≤ 511) (hT : 2 ≤ T)
    (tail : ∀ n, At 5216 n →
        regs n .x14 = regs s .x14 →
        regs n .x9 = regs s .x9 →
        regs n .x16 = regs s .x16 →
        Safe n T (C + wcnt n t)) :
    Safe s (T + 766) (C + wcnt s t + 75) := by
  have hte : trampEvenB.time trampEvenB.first = 31 := by decide
  have hwe : trampEvenB.weight trampEvenB.first = 3 := by decide
  have he := wspan_of_all trampEvenB_valid (by decide) pc
    (holds_pair (x := .x9) (y := .x14) h9 h14)
    ht (T := T + 735) (C := C + 72) (by omega) trampEvenB_nosb (by
      intro n2 hp2 _ g2
      have r14_2 : regs n2 .x14 = regs s .x14 := congrArg BitVec.toNat (g2 .x14 (by decide))
      have r9_2 : regs n2 .x9 = regs s .x9 := congrArg BitVec.toNat (g2 .x9 (by decide))
      have r16_2 : regs n2 .x16 = regs s .x16 := congrArg BitVec.toNat (g2 .x16 (by decide))
      rw [show T + 735 = (T + 734) + 1 by omega]
      apply ordinary (i := .JAL .x0 16420) hp2 (by decide +kernel) rfl rfl
      intro _
      have pt2 : At 4438 (execInstrBr n2 (.JAL .x0 16420)) :=
        pc_branch hp2 (signExtend21 16420) rfl (by decide +kernel)
      have br14 : regs (execInstrBr n2 (.JAL .x0 16420)) .x14 = regs s .x14 := (jal_x0_regs ..).trans r14_2
      have br9 : regs (execInstrBr n2 (.JAL .x0 16420)) .x9 = regs s .x9 := (jal_x0_regs ..).trans r9_2
      have br16 : regs (execInstrBr n2 (.JAL .x0 16420)) .x16 = regs s .x16 := (jal_x0_regs ..).trans r16_2
      exact (run_recordB2 pt2 (by rw [br14]; exact h14) (by rw [br9]; exact h9) ht hT
        (fun n hn a b c => tail n hn (a.trans br14) (b.trans br9) (c.trans br16))).mono
        le_rfl (by rw [jal_x0_wcnt]; omega))
  exact he.mono (by rw [hte]) (by rw [hwe]; omega)

private theorem run_trampDispatch {s : MachineState} {T C t : Nat} (pc : At 300 s)
    (h14 : 17179869184 ≤ regs s .x14 ∧ regs s .x14 ≤ 34359738368)
    (h9 : 16384 ≤ regs s .x9 ∧ regs s .x9 ≤ 16384)
    (ht : t ≤ 511) (hT : 2 ≤ T)
    (tail : ∀ n, At 5216 n →
        regs n .x14 = regs s .x14 →
        regs n .x9 = regs s .x9 →
        regs n .x16 = regs s .x16 →
        Safe n T (C + wcnt n t)) :
    Safe s (T + 802) (C + wcnt s t + 75) := by
  rw [show T + 802 = (T + 801) + 1 by omega]
  apply ordinary (i := .ANDI .x1 .x19 1) pc (by decide +kernel) rfl rfl
  intro _
  let m1 := execInstrBr s (.ANDI .x1 .x19 1)
  have pm1 : At 301 m1 := pc_next pc (by decide)
  have m1_14 : regs m1 .x14 = regs s .x14 := by
    simp only [m1, regs, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ .x14)]
  have m1_9 : regs m1 .x9 = regs s .x9 := by
    simp only [m1, regs, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ .x9)]
  have m1_16 : regs m1 .x16 = regs s .x16 := by
    simp only [m1, regs, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ .x16)]
  have m1_w : wcnt m1 t = wcnt s t := by simp only [m1, execInstrBr, wcnt_pc, wcnt_reg]
  rw [show T + 801 = (T + 800) + 1 by omega]
  apply ordinary (i := .BNE .x1 .x0 156) pm1 (by decide +kernel) rfl rfl
  intro _
  let m2 := execInstrBr m1 (.BNE .x1 .x0 156)
  by_cases hodd : (m1.getReg .x1 != m1.getReg .x0) = true
  · have pm2 : At 340 m2 := by
      simp only [m2, execInstrBr, hodd, ↓reduceIte]
      exact pc_branch pm1 (signExtend13 156) rfl (by decide +kernel)
    have m2_14 : regs m2 .x14 = regs s .x14 := by
      simp only [m2, execInstrBr, hodd, ↓reduceIte, regs, MachineState.getReg_setPC]; exact m1_14
    have m2_9 : regs m2 .x9 = regs s .x9 := by
      simp only [m2, execInstrBr, hodd, ↓reduceIte, regs, MachineState.getReg_setPC]; exact m1_9
    have m2_16 : regs m2 .x16 = regs s .x16 := by
      simp only [m2, execInstrBr, hodd, ↓reduceIte, regs, MachineState.getReg_setPC]; exact m1_16
    have m2_w : wcnt m2 t = wcnt s t := by simp only [m2, execInstrBr, hodd, ↓reduceIte, m1_w, wcnt_pc]
    exact (run_trampOdd pm2 (by rw [m2_14]; exact h14) (by rw [m2_9]; exact h9) ht hT
      (fun n hn a b c => tail n hn (a.trans m2_14) (b.trans m2_9) (c.trans m2_16))).mono
      le_rfl (by rw [m2_w])
  · have pm2 : At 302 m2 := by
      simp only [m2, execInstrBr, hodd, Bool.false_eq_true, ↓reduceIte]
      exact pc_next pm1 (by decide)
    have m2_14 : regs m2 .x14 = regs s .x14 := by
      simp only [m2, execInstrBr, hodd, Bool.false_eq_true, ↓reduceIte, regs, MachineState.getReg_setPC]; exact m1_14
    have m2_9 : regs m2 .x9 = regs s .x9 := by
      simp only [m2, execInstrBr, hodd, Bool.false_eq_true, ↓reduceIte, regs, MachineState.getReg_setPC]; exact m1_9
    have m2_16 : regs m2 .x16 = regs s .x16 := by
      simp only [m2, execInstrBr, hodd, Bool.false_eq_true, ↓reduceIte, regs, MachineState.getReg_setPC]; exact m1_16
    have m2_w : wcnt m2 t = wcnt s t := by simp only [m2, execInstrBr, hodd, Bool.false_eq_true, ↓reduceIte, m1_w, wcnt_pc]
    exact (run_trampEven pm2 (by rw [m2_14]; exact h14) (by rw [m2_9]; exact h9) ht hT
      (fun n hn a b c => tail n hn (a.trans m2_14) (b.trans m2_9) (c.trans m2_16))).mono
      (by omega) (by rw [m2_w])

theorem run_recordB {s : MachineState} {T C t : Nat} (pc : At 4398 s)
    (h14 : 17179869184 ≤ regs s .x14 ∧ regs s .x14 ≤ 34359738368)
    (h9 : 16384 ≤ regs s .x9 ∧ regs s .x9 ≤ 16384)
    (ht : t ≤ 511) (hT : 2 ≤ T)
    (tail : ∀ n, At 5216 n →
        regs n .x14 = regs s .x14 →
        regs n .x9 = regs s .x9 →
        regs n .x16 = regs s .x16 →
        Safe n T (C + wcnt n t)) :
    Safe s (T + 851) (C + wcnt s t + 75) := by
  have ht1 : recordB1.time recordB1.first = 1 := by decide
  have hw1 : recordB1.weight recordB1.first = 0 := by decide
  have h1 := wspan_of_all recordB1_valid (by decide) pc
    (holds_pair (x := .x14) (y := .x9) h14 h9) ht (T := T + 803) (C := C + 75) (by omega)
    recordB1_nosb (by
      intro n1 hp1 _ g1
      have r14_1 : regs n1 .x14 = regs s .x14 := congrArg BitVec.toNat (g1 .x14 (by decide))
      have r9_1 : regs n1 .x9 = regs s .x9 := congrArg BitVec.toNat (g1 .x9 (by decide))
      have r16_1 : regs n1 .x16 = regs s .x16 := congrArg BitVec.toNat (g1 .x16 (by decide))
      rw [show T + 803 = (T + 802) + 1 by omega]
      apply ordinary (i := .JAL .x0 (BitVec.ofNat 21 2080756)) hp1 (by decide +kernel) rfl rfl
      intro _
      let m0 := execInstrBr n1 (.JAL .x0 (BitVec.ofNat 21 2080756))
      have pm0 : At 300 m0 := pc_branch hp1 (signExtend21 (BitVec.ofNat 21 2080756)) rfl (by decide +kernel)
      have m0_14 : regs m0 .x14 = regs s .x14 := (jal_x0_regs ..).trans r14_1
      have m0_9 : regs m0 .x9 = regs s .x9 := (jal_x0_regs ..).trans r9_1
      have m0_16 : regs m0 .x16 = regs s .x16 := (jal_x0_regs ..).trans r16_1
      exact (run_trampDispatch pm0 (by rw [m0_14]; exact h14) (by rw [m0_9]; exact h9) ht hT
        (fun n hn a b c => tail n hn (a.trans m0_14) (b.trans m0_9) (c.trans m0_16))).mono
        le_rfl (by rw [jal_x0_wcnt]; omega))
  exact h1.mono (by rw [ht1]; omega) (by rw [hw1]; omega)

private theorem advanceB_nosb : blockNoUnsafeSB advanceB 5217 1 = true := by decide +kernel
theorem run_advanceB {s : MachineState} {T C t : Nat} (pc : At 5217 s)
    (ht : t ≤ 511) (hT : 2 ≤ T)
    (tail : ∀ n, At 5218 n →
        regs n .x14 = regs s .x14 →
        regs n .x9 = regs s .x9 →
        regs n .x16 = regs s .x16 →
        Safe n T (C + wcnt n t)) :
    Safe s (T + 1) (C + wcnt s t) := by
  apply wspan_of_all advanceB_valid (by decide) pc (holds_nil s) ht hT advanceB_nosb (C := C)
  intro n hp _ g
  exact tail n hp
    (congrArg BitVec.toNat (g .x14 (by decide)))
    (congrArg BitVec.toNat (g .x9 (by decide)))
    (congrArg BitVec.toNat (g .x16 (by decide)))

private theorem frontB_nosb : blockNoUnsafeSB frontB 5223 49 = true := by decide +kernel
theorem run_frontB {s : MachineState} {T C t : Nat} (pc : At 5223 s)
    (h26 : 0 ≤ regs s .x26 ∧ regs s .x26 ≤ 65535)
    (h9 : 16384 ≤ regs s .x9 ∧ regs s .x9 ≤ 16384)
    (ht : t ≤ 511) (hT : 2 ≤ T)
    (tail : ∀ n, At 5272 n →
        regs n .x20 = regs s .x20 →
        regs n .x9 = regs s .x9 →
        Safe n T (C + wcnt n t)) :
    Safe s (T + 27) (C + wcnt s t) := by
  apply wspan_of_all frontB_valid (by decide) pc (holds_pair (x := .x26) (y := .x9) h26 h9)
    ht hT frontB_nosb (C := C)
  intro n hp _ g
  exact tail n hp
    (congrArg BitVec.toNat (g .x20 (by decide)))
    (congrArg BitVec.toNat (g .x9 (by decide)))

private theorem padB_nosb : blockNoUnsafeSB padB 5274 4 = true := by decide +kernel
private theorem padTailB_nosb : blockNoUnsafeSB padTailB 14284 3 = true := by decide +kernel
theorem run_padB {s : MachineState} {T C t : Nat} (pc : At 5274 s)
    (ht : t ≤ 511) (hT : 2 ≤ T)
    (tail : ∀ n, At 14287 n →
        regs n .x26 = 511 →
        regs n .x9 = regs s .x9 →
        Safe n T (C + wcnt n t)) :
    Safe s (T + 8) (C + wcnt s t) := by
  have h1 := wspan_of_all padB_valid (by decide) pc (holds_nil s) ht (T := T + 4) (C := C) (by omega)
    padB_nosb (by
      intro n1 hp1 _ g1
      have r9_1 : regs n1 .x9 = regs s .x9 := congrArg BitVec.toNat (g1 .x9 (by decide))
      rw [show T + 4 = (T + 3) + 1 by omega]
      apply ordinary (i := .JAL .x0 36024) hp1 (by decide +kernel) rfl rfl
      intro _
      have pt1 : At 14284 (execInstrBr n1 (.JAL .x0 36024)) :=
        pc_branch hp1 (signExtend21 36024) rfl (by decide +kernel)
      have h2 := wspan_of_all padTailB_valid (by decide) pt1 (holds_nil _) ht (T := T) (C := C) hT
        padTailB_nosb (by
          intro n2 hp2 h2 g2
          exact tail n2 hp2 (get_fixed h2 .x26 511 rfl)
            ((congrArg BitVec.toNat (g2 .x9 (by decide))).trans ((jal_x0_regs ..).trans r9_1)))
      exact h2.mono (by simp [padTailB, Block.time]) (by rw [jal_x0_wcnt]; simp [padTailB]))
  exact h1.mono (by simp [padB, Block.time]) (by simp [padB])

private theorem loopAB_nosb : blockNoUnsafeSB loopAB 14287 58 = true := by decide +kernel
theorem run_loopAB {s : MachineState} {T C t : Nat} (pc : At 14287 s)
    (h9 : 16384 ≤ regs s .x9 ∧ regs s .x9 ≤ 16384)
    (h26 : 256 ≤ regs s .x26 ∧ regs s .x26 ≤ 511)
    (ht : t ≤ 511) (hT : 2 ≤ T)
    (tail : ∀ n, At 14345 n →
        regs n .x9 = regs s .x9 →
        regs n .x26 = regs s .x26 →
        Safe n T (C + wcnt n t)) :
    Safe s (T + 58) (C + wcnt s t + 17) := by
  have h1 := wspan_of_all loopAB_valid (by decide) pc (holds_pair (x := .x9) (y := .x26) h9 h26)
    ht hT loopAB_nosb (C := C) (by
      intro n hp _ g
      exact tail n hp
        (congrArg BitVec.toNat (g .x9 (by decide)))
        (congrArg BitVec.toNat (g .x26 (by decide))))
  exact h1.mono (by simp [loopAB, Block.time]) (by simp [loopAB])

private theorem capB_nosb : blockNoUnsafeSB capB 5283 8 = true := by decide +kernel
theorem run_capB {s : MachineState} {T C t : Nat} (pc : At 5283 s)
    (h9 : 16384 ≤ regs s .x9 ∧ regs s .x9 ≤ 16384)
    (h26 : 1 ≤ regs s .x26 ∧ regs s .x26 ≤ 255)
    (ht : t ≤ 511) (hT : 2 ≤ T)
    (tail : ∀ n, At 5291 n →
        regs n .x9 = regs s .x9 →
        regs n .x26 = regs s .x26 →
        Safe n T (C + wcnt n t)) :
    Safe s (T + 8) (C + wcnt s t + 1) := by
  apply wspan_of_all capB_valid (by decide) pc (holds_pair (x := .x9) (y := .x26) h9 h26)
    ht hT capB_nosb (C := C)
  intro n hp _ g
  exact tail n hp
    (congrArg BitVec.toNat (g .x9 (by decide)))
    (congrArg BitVec.toNat (g .x26 (by decide)))

theorem run_rootB {s : MachineState} (pc : At 5293 s) : Safe s 21 0 := by
  have z := span rootB_valid (by decide) pc (holds_nil s) (t := 0) (by decide)
    (T := 2) (C := 0) le_rfl fun n hp h _ =>
      (stop hp rfl (get_fixed h .x5 1 rfl)).mono (by decide) (Nat.zero_le _)
  rw [cnt_zero] at z
  exact z

end C19B
