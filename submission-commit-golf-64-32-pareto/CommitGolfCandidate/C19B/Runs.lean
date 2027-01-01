import CommitGolfCandidate.C19B.Checked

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

theorem jal_x0_regs (s : MachineState) (imm : BitVec 21) (r : Reg) :
    regs (execInstrBr s (.JAL .x0 imm)) r = regs s r := by
  simp [regs, execInstrBr, MachineState.getReg_setPC, MachineState.setReg]

theorem jal_x0_wcnt (s : MachineState) (imm : BitVec 21) (t : Nat) :
    wcnt (execInstrBr s (.JAL .x0 imm)) t = wcnt s t := by
  rfl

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

/-! ### P93 mark pass (pc 13..29): six byte marks per position.
`sb 1536(x4)` (height-15 node, outside the counted array), `sb 1280(x4)` (height 16, +17),
`sb 1152(x4)` (height 17, +1), `sb 1056(x4)` (T_j, +1), `sb 1040(x4)` (U_k, +1),
`sb 1025(x0)` (root, counted as a constant: +0). -/

def Fix (s n : MachineState) : Prop :=
  regs n .x1 = regs s .x1 ∧ regs n .x2 = regs s .x2 ∧ regs n .x3 = regs s .x3 ∧
  regs n .x9 = regs s .x9 ∧ regs n .x14 = regs s .x14 ∧ regs n .x16 = regs s .x16

theorem Fix.trans {a b c : MachineState} (h : Fix a b) (g : Fix b c) : Fix a c :=
  ⟨g.1.trans h.1, g.2.1.trans h.2.1, g.2.2.1.trans h.2.2.1, g.2.2.2.1.trans h.2.2.2.1,
   g.2.2.2.2.1.trans h.2.2.2.2.1, g.2.2.2.2.2.trans h.2.2.2.2.2⟩

private theorem step_srli4 {s : MachineState} {p T C : Nat} {sh : BitVec 6}
    (hp : At p s) (small : p < 15367) (hi : instr p = some (.SRLI .x4 .x4 sh)) (hpos : PosOK s)
    (tail : ∀ n, At (p + 1) n → regs n .x4 = regs s .x4 / 2 ^ sh.toNat → Fix s n →
      wcnt n 511 = wcnt s 511 → PosOK n → Safe n T C) :
    Safe s (T + 1) C := by
  apply ordinary hp hi rfl rfl
  intro _
  apply tail
  · exact pc_next hp (by omega)
  · simp only [regs, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq (by decide : Reg.x4 ≠ .x0), BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [regs, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne]
  · simp only [execInstrBr, wcnt_pc, wcnt_reg]
  · exact posOK_pc _ _ (posOK_reg _ _ _ hpos)

private theorem step_addi6 {s : MachineState} {p T C : Nat} {u : BitVec 12}
    (hp : At p s) (small : p < 15367) (hi : instr p = some (.ADDI .x6 .x0 u)) (hpos : PosOK s)
    (tail : ∀ n, At (p + 1) n → regs n .x6 = (signExtend12 u).toNat → regs n .x4 = regs s .x4 →
      Fix s n → wcnt n 511 = wcnt s 511 → PosOK n → Safe n T C) :
    Safe s (T + 1) C := by
  apply ordinary hp hi rfl rfl
  intro _
  apply tail
  · exact pc_next hp (by omega)
  · simp only [regs, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq (by decide : Reg.x6 ≠ .x0)]
    rw [show s.getReg .x0 = 0#64 from rfl, BitVec.zero_add]
  · simp [regs, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [regs, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne]
  · simp only [execInstrBr, wcnt_pc, wcnt_reg]
  · exact posOK_pc _ _ (posOK_reg _ _ _ hpos)

private theorem step_mul4 {s : MachineState} {p T C : Nat}
    (hp : At p s) (small : p < 15367) (hi : instr p = some (.MUL .x4 .x4 .x6)) (hpos : PosOK s)
    (tail : ∀ n, At (p + 1) n → regs n .x4 = (regs s .x4 * regs s .x6) % 18446744073709551616 →
      Fix s n → wcnt n 511 = wcnt s 511 → PosOK n → Safe n T C) :
    Safe s (T + 1) C := by
  apply ordinary hp hi rfl rfl
  intro _
  apply tail
  · exact pc_next hp (by omega)
  · simp only [regs, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq (by decide : Reg.x4 ≠ .x0), BitVec.toNat_mul, two_pow_64]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [regs, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne]
  · simp only [execInstrBr, wcnt_pc, wcnt_reg]
  · exact posOK_pc _ _ (posOK_reg _ _ _ hpos)

private theorem step_sb4 {s : MachineState} {p T C d : Nat} {off : BitVec 12} {o : Nat}
    (hp : At p s) (small : p < 15367) (hi : instr p = some (.SB .x4 .x3 off))
    (ho : (signExtend12 off).toNat = o) (hb : regs s .x4 + o < 4096)
    (hw : ∀ (x : Word) (v : BitVec 8), x.toNat = regs s .x4 + o →
      wcnt (s.setByte x v) 511 ≤ wcnt s 511 + d)
    (hpos : PosOK s)
    (tail : ∀ n, At (p + 1) n → regs n .x4 = regs s .x4 → Fix s n →
      wcnt n 511 ≤ wcnt s 511 + d → PosOK n → Safe n T C) :
    Safe s (T + 1) C := by
  have addr : (s.getReg .x4 + signExtend12 off).toNat = regs s .x4 + o := by
    rw [BitVec.toNat_add, ho, two_pow_64]
    change (regs s .x4 + o) % 18446744073709551616 = regs s .x4 + o
    omega
  apply ordinary hp hi rfl rfl
  intro _
  apply tail
  · exact pc_next hp (by omega)
  · simp [regs, execInstrBr, getReg_setByte]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [regs, execInstrBr, getReg_setByte]
  · simp only [execInstrBr, wcnt_pc]
    exact hw _ _ addr
  · simp only [execInstrBr]
    exact posOK_pc _ _ (posOK_setByte_low _ _ _ (by rw [addr] <;> omega) hpos)

private theorem step_sb_root {s : MachineState} {p T C : Nat}
    (hp : At p s) (small : p < 15367) (hi : instr p = some (.SB .x0 .x3 1025)) (hpos : PosOK s)
    (tail : ∀ n, At (p + 1) n → Fix s n → wcnt n 511 = wcnt s 511 → PosOK n → Safe n T C) :
    Safe s (T + 1) C := by
  have addr : (s.getReg .x0 + signExtend12 1025).toNat = 1025 := by
    rw [show s.getReg .x0 = 0#64 from rfl]; decide
  apply ordinary hp hi rfl rfl
  intro _
  apply tail
  · exact pc_next hp (by omega)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [regs, execInstrBr, getReg_setByte]
  · simp only [execInstrBr, wcnt_pc]
    exact wcnt_byte_one _ _ _ addr
  · simp only [execInstrBr]
    exact posOK_pc _ _ (posOK_setByte_low _ _ _ (by rw [addr] <;> omega) hpos)

theorem run_marks {s : MachineState} {T C : Nat} (pc : At 13 s)
    (h1lo : 17179869184 ≤ regs s .x1) (h1hi : regs s .x1 < 17314086912)
    (h1al : regs s .x1 % 8 = 0) (hpos : PosOK s)
    (tail : ∀ n, At 30 n →
        regs n .x1 = regs s .x1 + 8 →
        regs n .x2 = regs s .x2 →
        regs n .x9 = regs s .x9 →
        regs n .x14 = regs s .x14 →
        regs n .x16 = regs s .x16 →
        PosOK n →
        Safe n T (C + wcnt n 511)) :
    Safe s (T + 17) (C + wcnt s 511 + 20) := by
  -- pc 13: LD x4, 0(x1)
  rw [show T + 17 = (T + 16) + 1 by omega]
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
  have f14 : Fix s s14 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [s14, regs, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne]
  have w14 : wcnt s14 511 = wcnt s 511 := by simp only [s14, execInstrBr, wcnt_pc, wcnt_reg]
  have pos14 : PosOK s14 := posOK_pc _ _ (posOK_reg _ _ _ hpos)
  -- pc 14: SRLI x4, 15  (x4 < 512)
  rw [show T + 16 = (T + 15) + 1 by omega]
  apply step_srli4 (sh := 15) p14 (by decide) (by decide +kernel) pos14
  intro s15 p15 h4_15 f15 w15 pos15
  simp only [show (15 : BitVec 6).toNat = 15 by decide, Nat.reducePow] at h4_15
  -- pc 15: SB 1536(x4): outside the counted array
  rw [show T + 15 = (T + 14) + 1 by omega]
  apply step_sb4 (d := 0) (o := 1536) (off := 1536) p15 (by decide) (by decide +kernel) (by decide) (by omega)
    (fun x v hx => by
      rw [wcnt_byte_out _ _ _ le_rfl (.inl (by omega))]; omega) pos15
  intro s16 p16 h4_16 f16 w16 pos16
  -- pc 16: SRLI x4, 1 (x4 < 256)
  rw [show T + 14 = (T + 13) + 1 by omega]
  apply step_srli4 (sh := 1) p16 (by decide) (by decide +kernel) pos16
  intro s17 p17 h4_17 f17 w17 pos17
  simp only [show (1 : BitVec 6).toNat = 1 by decide, Nat.reducePow] at h4_17
  -- pc 17: SB 1280(x4): height 16, +17
  rw [show T + 13 = (T + 12) + 1 by omega]
  apply step_sb4 (d := 17) (o := 1280) (off := 1280) p17 (by decide) (by decide +kernel) (by decide) (by omega)
    (fun x v hx => wcnt_byte_hi _ _ _ (by omega)) pos17
  intro s18 p18 h4_18 f18 w18 pos18
  -- pc 18: SRLI x4, 1 (x4 < 128)
  rw [show T + 12 = (T + 11) + 1 by omega]
  apply step_srli4 (sh := 1) p18 (by decide) (by decide +kernel) pos18
  intro s19 p19 h4_19 f19 w19 pos19
  simp only [show (1 : BitVec 6).toNat = 1 by decide, Nat.reducePow] at h4_19
  -- pc 19: SB 1152(x4): height 17, +1
  rw [show T + 11 = (T + 10) + 1 by omega]
  apply step_sb4 (d := 1) (o := 1152) (off := 1152) p19 (by decide) (by decide +kernel) (by decide) (by omega)
    (fun x v hx => wcnt_byte_lo _ _ _ (by omega)) pos19
  intro s20 p20 h4_20 f20 w20 pos20
  -- pc 20..22: x4 := (x4 * 43) >>> 8  (< 22)
  rw [show T + 10 = (T + 9) + 1 by omega]
  apply step_addi6 (u := 43) p20 (by decide) (by decide +kernel) pos20
  intro s21 p21 h6_21 h4_21 f21 w21 pos21
  rw [show (signExtend12 (43 : BitVec 12)).toNat = 43 by decide] at h6_21
  rw [show T + 9 = (T + 8) + 1 by omega]
  apply step_mul4 p21 (by decide) (by decide +kernel) pos21
  intro s22 p22 h4_22 f22 w22 pos22
  rw [show T + 8 = (T + 7) + 1 by omega]
  apply step_srli4 (sh := 8) p22 (by decide) (by decide +kernel) pos22
  intro s23 p23 h4_23 f23 w23 pos23
  simp only [show (8 : BitVec 6).toNat = 8 by decide, Nat.reducePow] at h4_23
  have hx23 : regs s23 .x4 ≤ 21 := by
    have hm : regs s22 .x4 = regs s21 .x4 * 43 := by
      rw [h4_22, h6_21]; apply Nat.mod_eq_of_lt; omega
    omega
  -- pc 23: SB 1056(x4): T_j, +1
  rw [show T + 7 = (T + 6) + 1 by omega]
  apply step_sb4 (d := 1) (o := 1056) (off := 1056) p23 (by decide) (by decide +kernel) (by decide) (by omega)
    (fun x v hx => wcnt_byte_lo _ _ _ (by omega)) pos23
  intro s24 p24 h4_24 f24 w24 pos24
  -- pc 24..26: x4 := (x4 * 52) >>> 8  (< 5)
  rw [show T + 6 = (T + 5) + 1 by omega]
  apply step_addi6 (u := 52) p24 (by decide) (by decide +kernel) pos24
  intro s25 p25 h6_25 h4_25 f25 w25 pos25
  rw [show (signExtend12 (52 : BitVec 12)).toNat = 52 by decide] at h6_25
  rw [show T + 5 = (T + 4) + 1 by omega]
  apply step_mul4 p25 (by decide) (by decide +kernel) pos25
  intro s26 p26 h4_26 f26 w26 pos26
  rw [show T + 4 = (T + 3) + 1 by omega]
  apply step_srli4 (sh := 8) p26 (by decide) (by decide +kernel) pos26
  intro s27 p27 h4_27 f27 w27 pos27
  simp only [show (8 : BitVec 6).toNat = 8 by decide, Nat.reducePow] at h4_27
  have hx27 : regs s27 .x4 ≤ 4 := by
    have hm : regs s26 .x4 = regs s25 .x4 * 52 := by
      rw [h4_26, h6_25]; apply Nat.mod_eq_of_lt; omega
    omega
  -- pc 27: SB 1040(x4): U_k, +1
  rw [show T + 3 = (T + 2) + 1 by omega]
  apply step_sb4 (d := 1) (o := 1040) (off := 1040) p27 (by decide) (by decide +kernel) (by decide) (by omega)
    (fun x v hx => wcnt_byte_lo _ _ _ (by omega)) pos27
  intro s28 p28 _ f28 w28 pos28
  -- pc 28: SB 1025(x0): root, +0
  rw [show T + 2 = (T + 1) + 1 by omega]
  apply step_sb_root p28 (by decide) (by decide +kernel) pos28
  intro s29 p29 f29 w29 pos29
  -- pc 29: ADDI x1, x1, 8
  apply ordinary (i := .ADDI .x1 .x1 8) p29 (by decide +kernel) rfl rfl
  intro _
  set s30 := execInstrBr s29 (.ADDI .x1 .x1 8)
  have p30 : At 30 s30 := pc_next p29 (by decide)
  have w30 : wcnt s30 511 = wcnt s29 511 := by simp only [s30, execInstrBr, wcnt_pc, wcnt_reg]
  have pos30 : PosOK s30 := posOK_pc _ _ (posOK_reg _ _ _ pos29)
  have F : Fix s s29 :=
    ((((((((((((((f14.trans f15).trans f16).trans f17).trans f18).trans f19).trans f20).trans
      f21).trans f22).trans f23).trans f24).trans f25).trans f26).trans f27).trans f28).trans f29
  have r1_30 : regs s30 .x1 = regs s .x1 + 8 := by
    have e : regs s30 .x1 = (regs s29 .x1 + (signExtend12 8).toNat) % 18446744073709551616 := by
      simp only [s30, regs, execInstrBr, MachineState.getReg_setPC,
        MachineState.getReg_setReg_eq (by decide : Reg.x1 ≠ .x0), BitVec.toNat_add, two_pow_64]
    rw [show (signExtend12 8).toNat = 8 by decide, F.1] at e
    omega
  have same (r : Reg) (hr : r ≠ .x1) : regs s30 r = regs s29 r := by
    simp only [s30, regs, execInstrBr, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have res := tail s30 p30 r1_30
    ((same .x2 (by decide)).trans F.2.1)
    ((same .x9 (by decide)).trans F.2.2.2.1)
    ((same .x14 (by decide)).trans F.2.2.2.2.1)
    ((same .x16 (by decide)).trans F.2.2.2.2.2)
    pos30
  exact res.mono le_rfl (by omega)

-- Zero-weight scan blocks need no kernel check for `noUnsafeSB`!
theorem run_scan {s : MachineState} {T C t : Nat} (pc : At 32 s)
    (ht : t ≤ 511) (hT : 2 ≤ T)
    (tail : ∀ n, At 4396 n →
        regs n .x9 = regs s .x9 →
        regs n .x14 = regs s .x14 →
        regs n .x16 = regs s .x16 →
        Safe n T (C + wcnt n t)) :
    Safe s (T + 8211) (C + wcnt s t) := by
  have h1 := wspan_zero_weight scanStartB_valid (fun _ => rfl) (by decide) pc (holds_nil s) ht
    (T := T + 8206) (C := C) (by omega) (by
      intro n1 hp1 h1 g1
      have r9_1 : regs n1 .x9 = regs s .x9 := congrArg BitVec.toNat (g1 .x9 (by decide))
      have r14_1 : regs n1 .x14 = regs s .x14 := congrArg BitVec.toNat (g1 .x14 (by decide))
      have r16_1 : regs n1 .x16 = regs s .x16 := congrArg BitVec.toNat (g1 .x16 (by decide))
      have r21_1 : regs n1 .x21 = 8192 := get_fixed h1 .x21 8192 rfl
      rw [show T + 8206 = (T + 8205) + 1 by omega]
      apply ordinary (i := .JAL .x0 28340) hp1 (by decide +kernel) rfl rfl
      intro _
      have pt1 : At 7122 (execInstrBr n1 (.JAL .x0 28340)) :=
        pc_branch hp1 (signExtend21 28340) rfl (by decide +kernel)
      have h2 := wspan_zero_weight scanDfsB_valid (fun _ => rfl) (by decide) pt1
        (by
          have hpre : scanDfsB.pre scanDfsB.first = [(21, ⟨8192, 8192⟩)] := by decide
          intro r; rw [hpre]; simp only [aget]
          split
          · rename_i e; have e' : Reg.x21.toNat = r.toNat := e
            rw [← reg_toNat_inj e']
            change ({ lo := 8192, hi := 8192 } : Itv).Mem (regs (execInstrBr n1 (.JAL .x0 28340)) .x21)
            rw [jal_x0_regs, r21_1]; exact ⟨le_rfl, le_rfl⟩
          · exact Itv.mem_top _)
        ht (T := T + 26) (C := C) (by omega) (by
          intro n2 hp2 _ g2
          have r9_2 : regs n2 .x9 = regs s .x9 :=
            (congrArg BitVec.toNat (g2 .x9 (by decide))).trans ((jal_x0_regs ..).trans r9_1)
          have r14_2 : regs n2 .x14 = regs s .x14 :=
            (congrArg BitVec.toNat (g2 .x14 (by decide))).trans ((jal_x0_regs ..).trans r14_1)
          have r16_2 : regs n2 .x16 = regs s .x16 :=
            (congrArg BitVec.toNat (g2 .x16 (by decide))).trans ((jal_x0_regs ..).trans r16_1)
          rw [show T + 26 = (T + 25) + 1 by omega]
          apply ordinary (i := .JAL .x0 (BitVec.ofNat 21 2053432)) hp2 (by decide +kernel) rfl rfl
          intro _
          have pt2 : At 4371 (execInstrBr n2 (.JAL .x0 (BitVec.ofNat 21 2053432))) :=
            pc_branch hp2 (signExtend21 (BitVec.ofNat 21 2053432)) rfl (by decide +kernel)
          have h3 := wspan_zero_weight scanTailB_valid (fun _ => rfl) (by decide) pt2 (holds_nil _) ht (T := T) (C := C) hT (by
              intro n3 hp3 _ g3
              exact tail n3 hp3
                ((congrArg BitVec.toNat (g3 .x9 (by decide))).trans ((jal_x0_regs ..).trans r9_2))
                ((congrArg BitVec.toNat (g3 .x14 (by decide))).trans ((jal_x0_regs ..).trans r14_2))
                ((congrArg BitVec.toNat (g3 .x16 (by decide))).trans ((jal_x0_regs ..).trans r16_2)))
          exact h3.mono (by simp [scanTailB, Block.time]) (by rw [jal_x0_wcnt]; simp [scanTailB]))
      exact h2.mono (by simp [scanDfsB, Block.time]) (by rw [jal_x0_wcnt]; simp [scanDfsB]))
  exact h1.mono (by simp [scanStartB, Block.time]) (by simp [scanStartB])

set_option maxRecDepth 65536 in

private theorem run_recordB2 {s : MachineState} {T C t : Nat} (pc : At 4436 s)
    (h14 : 17179869184 ≤ regs s .x14 ∧ regs s .x14 ≤ 34359738368)
    (h9 : 16384 ≤ regs s .x9 ∧ regs s .x9 ≤ 16384)
    (ht : t ≤ 511) (hT : 2 ≤ T)
    (tail : ∀ n, At 5218 n →
        regs n .x14 = regs s .x14 →
        regs n .x9 = regs s .x9 →
        regs n .x16 = regs s .x16 →
        Safe n T (C + wcnt n t)) :
    Safe s (T + 721) (C + wcnt s t + 76) := by
  have ht2 : recordB2.time recordB2.first = 685 := by decide
  have hw2 : recordB2.weight recordB2.first = 76 := by decide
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
      apply ordinary (i := .JAL .x0 248) hp3 (by decide +kernel) rfl rfl
      intro _
      have pt3 : At 5183 (execInstrBr n3 (.JAL .x0 248)) :=
        pc_branch hp3 (signExtend21 248) rfl (by decide +kernel)
      have h3 := wspan_of_all recordB3_valid (by decide) pt3
        (by
          have hpre3' : recordB3.pre recordB3.first = [(9, ⟨16384, 16384⟩)] := by decide
          intro r; rw [hpre3']; simp only [aget]
          split
          · rename_i e; have e' : Reg.x9.toNat = r.toNat := e
            rw [← reg_toNat_inj e']
            change ({ lo := 16384, hi := 16384 } : Itv).Mem (regs (execInstrBr n3 (.JAL .x0 248)) .x9)
            rw [jal_x0_regs, r9_3]; exact h9
          · exact Itv.mem_top _)
        ht (T := T) (C := C) hT recordB3_nosb (by
          intro n4 hp4 _ g4
          exact tail n4 hp4
            ((congrArg BitVec.toNat (g4 .x14 (by decide))).trans ((jal_x0_regs ..).trans r14_3))
            ((congrArg BitVec.toNat (g4 .x9 (by decide))).trans ((jal_x0_regs ..).trans r9_3))
            ((congrArg BitVec.toNat (g4 .x16 (by decide))).trans ((jal_x0_regs ..).trans r16_3)))
      exact h3.mono (by rw [ht3]) (by rw [hw3, jal_x0_wcnt] <;> omega))
  exact h2.mono (by rw [ht2]) (by rw [hw2])

private theorem run_trampOdd {s : MachineState} {T C t : Nat} (pc : At 335 s)
    (h14 : 17179869184 ≤ regs s .x14 ∧ regs s .x14 ≤ 34359738368)
    (h9 : 16384 ≤ regs s .x9 ∧ regs s .x9 ≤ 16384)
    (ht : t ≤ 511) (hT : 2 ≤ T)
    (tail : ∀ n, At 5218 n →
        regs n .x14 = regs s .x14 →
        regs n .x9 = regs s .x9 →
        regs n .x16 = regs s .x16 →
        Safe n T (C + wcnt n t)) :
    Safe s (T + 787) (C + wcnt s t + 79) := by
  have hto : trampOddB.time trampOddB.first = 65 := by decide
  have hwo : trampOddB.weight trampOddB.first = 3 := by decide
  have ho := wspan_of_all trampOddB_valid (by decide) pc
    (holds_pair (x := .x9) (y := .x14) h9 h14)
    ht (T := T + 722) (C := C + 76) (by omega) trampOddB_nosb (by
      intro n2 hp2 _ g2
      have r14_2 : regs n2 .x14 = regs s .x14 := congrArg BitVec.toNat (g2 .x14 (by decide))
      have r9_2 : regs n2 .x9 = regs s .x9 := congrArg BitVec.toNat (g2 .x9 (by decide))
      have r16_2 : regs n2 .x16 = regs s .x16 := congrArg BitVec.toNat (g2 .x16 (by decide))
      rw [show T + 722 = (T + 721) + 1 by omega]
      apply ordinary (i := .JAL .x0 16144) hp2 (by decide +kernel) rfl rfl
      intro _
      have pt2 : At 4436 (execInstrBr n2 (.JAL .x0 16144)) :=
        pc_branch hp2 (signExtend21 16144) rfl (by decide +kernel)
      have br14 : regs (execInstrBr n2 (.JAL .x0 16144)) .x14 = regs s .x14 := (jal_x0_regs ..).trans r14_2
      have br9 : regs (execInstrBr n2 (.JAL .x0 16144)) .x9 = regs s .x9 := (jal_x0_regs ..).trans r9_2
      have br16 : regs (execInstrBr n2 (.JAL .x0 16144)) .x16 = regs s .x16 := (jal_x0_regs ..).trans r16_2
      exact (run_recordB2 pt2 (by rw [br14]; exact h14) (by rw [br9]; exact h9) ht hT
        (fun n hn a b c => tail n hn (a.trans br14) (b.trans br9) (c.trans br16))).mono
        le_rfl (by rw [jal_x0_wcnt] <;> omega))
  exact ho.mono (by rw [hto]) (by rw [hwo] <;> omega)

private theorem run_trampEven {s : MachineState} {T C t : Nat} (pc : At 297 s)
    (h14 : 17179869184 ≤ regs s .x14 ∧ regs s .x14 ≤ 34359738368)
    (h9 : 16384 ≤ regs s .x9 ∧ regs s .x9 ≤ 16384)
    (ht : t ≤ 511) (hT : 2 ≤ T)
    (tail : ∀ n, At 5218 n →
        regs n .x14 = regs s .x14 →
        regs n .x9 = regs s .x9 →
        regs n .x16 = regs s .x16 →
        Safe n T (C + wcnt n t)) :
    Safe s (T + 753) (C + wcnt s t + 79) := by
  have hte : trampEvenB.time trampEvenB.first = 31 := by decide
  have hwe : trampEvenB.weight trampEvenB.first = 3 := by decide
  have he := wspan_of_all trampEvenB_valid (by decide) pc
    (holds_pair (x := .x9) (y := .x14) h9 h14)
    ht (T := T + 722) (C := C + 76) (by omega) trampEvenB_nosb (by
      intro n2 hp2 _ g2
      have r14_2 : regs n2 .x14 = regs s .x14 := congrArg BitVec.toNat (g2 .x14 (by decide))
      have r9_2 : regs n2 .x9 = regs s .x9 := congrArg BitVec.toNat (g2 .x9 (by decide))
      have r16_2 : regs n2 .x16 = regs s .x16 := congrArg BitVec.toNat (g2 .x16 (by decide))
      rw [show T + 722 = (T + 721) + 1 by omega]
      apply ordinary (i := .JAL .x0 16432) hp2 (by decide +kernel) rfl rfl
      intro _
      have pt2 : At 4436 (execInstrBr n2 (.JAL .x0 16432)) :=
        pc_branch hp2 (signExtend21 16432) rfl (by decide +kernel)
      have br14 : regs (execInstrBr n2 (.JAL .x0 16432)) .x14 = regs s .x14 := (jal_x0_regs ..).trans r14_2
      have br9 : regs (execInstrBr n2 (.JAL .x0 16432)) .x9 = regs s .x9 := (jal_x0_regs ..).trans r9_2
      have br16 : regs (execInstrBr n2 (.JAL .x0 16432)) .x16 = regs s .x16 := (jal_x0_regs ..).trans r16_2
      exact (run_recordB2 pt2 (by rw [br14]; exact h14) (by rw [br9]; exact h9) ht hT
        (fun n hn a b c => tail n hn (a.trans br14) (b.trans br9) (c.trans br16))).mono
        le_rfl (by rw [jal_x0_wcnt] <;> omega))
  exact he.mono (by rw [hte]) (by rw [hwe] <;> omega)

private theorem run_trampDispatch {s : MachineState} {T C t : Nat} (pc : At 295 s)
    (h14 : 17179869184 ≤ regs s .x14 ∧ regs s .x14 ≤ 34359738368)
    (h9 : 16384 ≤ regs s .x9 ∧ regs s .x9 ≤ 16384)
    (ht : t ≤ 511) (hT : 2 ≤ T)
    (tail : ∀ n, At 5218 n →
        regs n .x14 = regs s .x14 →
        regs n .x9 = regs s .x9 →
        regs n .x16 = regs s .x16 →
        Safe n T (C + wcnt n t)) :
    Safe s (T + 789) (C + wcnt s t + 79) := by
  rw [show T + 789 = (T + 788) + 1 by omega]
  apply ordinary (i := .ANDI .x1 .x19 1) pc (by decide +kernel) rfl rfl
  intro _
  let m1 := execInstrBr s (.ANDI .x1 .x19 1)
  have pm1 : At 296 m1 := pc_next pc (by decide)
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
  rw [show T + 788 = (T + 787) + 1 by omega]
  apply ordinary (i := .BNE .x1 .x0 156) pm1 (by decide +kernel) rfl rfl
  intro _
  let m2 := execInstrBr m1 (.BNE .x1 .x0 156)
  by_cases hodd : (m1.getReg .x1 != m1.getReg .x0) = true
  · have pm2 : At 335 m2 := by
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
  · have pm2 : At 297 m2 := by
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

theorem run_recordB {s : MachineState} {T C t : Nat} (pc : At 4396 s)
    (h14 : 17179869184 ≤ regs s .x14 ∧ regs s .x14 ≤ 34359738368)
    (h9 : 16384 ≤ regs s .x9 ∧ regs s .x9 ≤ 16384)
    (ht : t ≤ 511) (hT : 2 ≤ T)
    (tail : ∀ n, At 5218 n →
        regs n .x14 = regs s .x14 →
        regs n .x9 = regs s .x9 →
        regs n .x16 = regs s .x16 →
        Safe n T (C + wcnt n t)) :
    Safe s (T + 791) (C + wcnt s t + 79) := by
  have ht1 : recordB1.time recordB1.first = 1 := by decide
  have hw1 : recordB1.weight recordB1.first = 0 := by decide
  have h1 := wspan_of_all recordB1_valid (by decide) pc
    (holds_pair (x := .x14) (y := .x9) h14 h9) ht (T := T + 790) (C := C + 79) (by omega)
    recordB1_nosb (by
      intro n1 hp1 _ g1
      have r14_1 : regs n1 .x14 = regs s .x14 := congrArg BitVec.toNat (g1 .x14 (by decide))
      have r9_1 : regs n1 .x9 = regs s .x9 := congrArg BitVec.toNat (g1 .x9 (by decide))
      have r16_1 : regs n1 .x16 = regs s .x16 := congrArg BitVec.toNat (g1 .x16 (by decide))
      rw [show T + 790 = (T + 789) + 1 by omega]
      apply ordinary (i := .JAL .x0 (BitVec.ofNat 21 2080744)) hp1 (by decide +kernel) rfl rfl
      intro _
      let m0 := execInstrBr n1 (.JAL .x0 (BitVec.ofNat 21 2080744))
      have pm0 : At 295 m0 := pc_branch hp1 (signExtend21 (BitVec.ofNat 21 2080744)) rfl (by decide +kernel)
      have m0_14 : regs m0 .x14 = regs s .x14 := (jal_x0_regs ..).trans r14_1
      have m0_9 : regs m0 .x9 = regs s .x9 := (jal_x0_regs ..).trans r9_1
      have m0_16 : regs m0 .x16 = regs s .x16 := (jal_x0_regs ..).trans r16_1
      exact (run_trampDispatch pm0 (by rw [m0_14]; exact h14) (by rw [m0_9]; exact h9) ht hT
        (fun n hn a b c => tail n hn (a.trans m0_14) (b.trans m0_9) (c.trans m0_16))).mono
        le_rfl (by rw [jal_x0_wcnt] <;> omega))
  exact h1.mono (by rw [ht1] <;> omega) (by rw [hw1] <;> omega)

theorem run_advanceB {s : MachineState} {T C t : Nat} (pc : At 5219 s)
    (ht : t ≤ 511) (hT : 2 ≤ T)
    (tail : ∀ n, At 5220 n →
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

theorem run_frontA {s : MachineState} {T C t : Nat} (pc : At 5225 s)
    (h26 : 0 ≤ regs s .x26 ∧ regs s .x26 ≤ 65535)
    (h9 : 16384 ≤ regs s .x9 ∧ regs s .x9 ≤ 16384)
    (ht : t ≤ 511) (hT : 2 ≤ T)
    (tail : ∀ n, At 5228 n → Holds (frontA.pre frontA.stop) n →
        regs n .x20 = regs s .x20 → regs n .x26 = regs s .x26 → regs n .x9 = regs s .x9 →
        Safe n T (C + wcnt n t)) :
    Safe s (T + 3) (C + wcnt s t) := by
  apply wspan_of_all frontA_valid (by decide) pc (holds_pair (x := .x26) (y := .x9) h26 h9)
    ht hT frontA_nosb (C := C)
  intro n hp h g
  exact tail n hp h
    (congrArg BitVec.toNat (g .x20 (by decide)))
    (congrArg BitVec.toNat (g .x26 (by decide)))
    (congrArg BitVec.toNat (g .x9 (by decide)))

theorem run_frontW {s : MachineState} {T C t : Nat} (pc : At 5229 s)
    (h : Holds (frontW.pre frontW.first) s)
    (ht : t ≤ 511) (hT : 2 ≤ T)
    (tail : ∀ n, At 5251 n → regs n .x20 = regs s .x20 → regs n .x9 = regs s .x9 →
        Safe n T (C + wcnt n t)) :
    Safe s (T + 22) (C + wcnt s t) := by
  apply wspan_of_all frontW_valid (by decide) pc h ht hT frontW_nosb (C := C)
  intro n hp _ g
  exact tail n hp (congrArg BitVec.toNat (g .x20 (by decide))) (congrArg BitVec.toNat (g .x9 (by decide)))

theorem run_frontS {s : MachineState} {T C t : Nat} (pc : At 5254 s)
    (h : Holds (frontS.pre frontS.first) s)
    (ht : t ≤ 511) (hT : 2 ≤ T)
    (tail : ∀ n, At 5276 n → regs n .x20 = regs s .x20 → regs n .x9 = regs s .x9 →
        Safe n T (C + wcnt n t)) :
    Safe s (T + 22) (C + wcnt s t) := by
  apply wspan_of_all frontS_valid (by decide) pc h ht hT frontS_nosb (C := C)
  intro n hp _ g
  exact tail n hp (congrArg BitVec.toNat (g .x20 (by decide))) (congrArg BitVec.toNat (g .x9 (by decide)))

theorem run_frontP {s : MachineState} {T C t : Nat} (pc : At 5278 s)
    (h : Holds (frontP.pre frontP.first) s)
    (ht : t ≤ 511) (hT : 2 ≤ T)
    (tail : ∀ n, At 5287 n → regs n .x20 = regs s .x20 → regs n .x9 = regs s .x9 →
        Safe n T (C + wcnt n t)) :
    Safe s (T + 9) (C + wcnt s t) := by
  apply wspan_of_all frontP_valid (by decide) pc h ht hT frontP_nosb (C := C)
  intro n hp _ g
  exact tail n hp (congrArg BitVec.toNat (g .x20 (by decide))) (congrArg BitVec.toNat (g .x9 (by decide)))

theorem run_padB {s : MachineState} {T C t : Nat} (pc : At 5289 s)
    (ht : t ≤ 511) (hT : 2 ≤ T)
    (tail : ∀ n, At 15305 n →
        regs n .x26 = 511 →
        regs n .x9 = regs s .x9 →
        Safe n T (C + wcnt n t)) :
    Safe s (T + 8) (C + wcnt s t) := by
  have h1 := wspan_of_all padB_valid (by decide) pc (holds_nil s) ht (T := T + 4) (C := C) (by omega)
    padB_nosb (by
      intro n1 hp1 _ g1
      have r9_1 : regs n1 .x9 = regs s .x9 := congrArg BitVec.toNat (g1 .x9 (by decide))
      rw [show T + 4 = (T + 3) + 1 by omega]
      apply ordinary (i := .JAL .x0 40036) hp1 (by decide +kernel) rfl rfl
      intro _
      have pt1 : At 15302 (execInstrBr n1 (.JAL .x0 40036)) :=
        pc_branch hp1 (signExtend21 40036) rfl (by decide +kernel)
      have h2 := wspan_of_all padTailB_valid (by decide) pt1 (holds_nil _) ht (T := T) (C := C) hT
        padTailB_nosb (by
          intro n2 hp2 h2 g2
          exact tail n2 hp2 (get_fixed h2 .x26 511 rfl)
            ((congrArg BitVec.toNat (g2 .x9 (by decide))).trans ((jal_x0_regs ..).trans r9_1)))
      exact h2.mono (by simp [padTailB, Block.time]) (by rw [jal_x0_wcnt]; simp [padTailB]))
  exact h1.mono (by simp [padB, Block.time]) (by simp [padB])

theorem run_loopAB {s : MachineState} {T C t : Nat} (pc : At 15305 s)
    (h9 : 16384 ≤ regs s .x9 ∧ regs s .x9 ≤ 16384)
    (h26 : 256 ≤ regs s .x26 ∧ regs s .x26 ≤ 511)
    (ht : t ≤ 511) (hT : 2 ≤ T)
    (tail : ∀ n, At 15363 n →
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

theorem run_capB {s : MachineState} {T C t : Nat} (pc : At 5298 s)
    (h9 : 16384 ≤ regs s .x9 ∧ regs s .x9 ≤ 16384)
    (h26 : 128 ≤ regs s .x26 ∧ regs s .x26 ≤ 255)
    (ht : t ≤ 511) (hT : 2 ≤ T)
    (tail : ∀ n, At 5306 n →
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

theorem run_rootB {s : MachineState} (pc : At 7076 s) : Safe s 21 0 := by
  have z := span rootB_valid (by decide) pc (holds_nil s) (t := 0) (by decide)
    (T := 2) (C := 0) le_rfl fun n hp h _ =>
      (stop hp rfl (get_fixed h .x5 1 rfl)).mono (by decide) (Nat.zero_le _)
  rw [cnt_zero] at z
  exact z

end C19B
