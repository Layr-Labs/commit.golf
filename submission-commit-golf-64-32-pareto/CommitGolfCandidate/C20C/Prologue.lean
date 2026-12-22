import CommitGolfCandidate.C20C.Ops
import CommitGolfCandidate.C20C.Level
set_option linter.deprecated false

/-! # C20-C. The record prologue (4398–4436): value compressions, salt, tags, permutation, digest -/
namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

def pseg1 : List Instr :=
  [.LD .x19 .x18 0, .ADDI .x10 .x14 0, .ADDI .x11 .x0 64, .ADDI .x12 .x14 32, .ADDI .x13 .x0 0]
def pseg2 : List Instr := [.ADDI .x10 .x14 192, .ADDI .x12 .x10 0]
def pseg3b : List Instr :=
  [.SRLI .x1 .x19 12, .SH .x14 .x1 62, .SRLI .x1 .x19 1, .ADDI .x2 .x0 416,
   .MUL .x1 .x1 .x2, .ANDI .x2 .x19 1, .ADDI .x3 .x0 216, .MUL .x3 .x2 .x3, .ADD .x1 .x1 .x3,
   .SH .x14 .x1 222, .ADDI .x10 .x14 40, .ADDI .x11 .x0 200, .ADDI .x12 .x0 128, .ADDI .x13 .x0 1]
def saltT1 : List Instr :=
  [.LD .x1 .x15 0, .SD .x14 .x1 224, .ADDI .x15 .x15 8,
   .LD .x1 .x22 0, .SRL .x1 .x1 .x23, .ADDI .x2 .x23 56, .ADDI .x3 .x0 64]
def saltT3 : List Instr :=
  [.ADDI .x23 .x2 0, .SLLI .x1 .x1 8, .SRLI .x1 .x1 8,
   .LD .x4 .x14 232, .SRLI .x4 .x4 56, .SLLI .x4 .x4 56, .OR .x1 .x1 .x4, .SD .x14 .x1 232]
def pseg4 : List Instr :=
  [.ADDI .x2 .x2 4095, .ANDI .x1 .x2 184, .ADDI .x26 .x1 120, .ANDI .x1 .x2 144, .LD .x3 .x1 152,
   .LD .x1 .x14 32, .XOR .x3 .x3 .x1, .ANDI .x1 .x2 208, .SD .x1 .x3 120, .ADDI .x11 .x0 64,
   .ADDI .x13 .x0 0]

def prologA : List Instr := pseg1 ++ [.ECALL] ++ pseg2 ++ [.ECALL]
def prologB : List Instr := pseg3b ++ [.ECALL] ++ pseg4

theorem prologA_code : covers 4398 prologA = true := by decide +kernel
theorem prologB_code : covers 4412 prologB = true := by decide +kernel
theorem saltT1_code : covers 5316 saltT1 = true := by decide +kernel
theorem saltBLTU_code : instr 5323 = some (.BLTU .x2 .x3 28) := by decide +kernel
theorem saltFP2_code : covers 5324 fp2 = true := by decide +kernel
theorem saltT3_code : covers 5330 saltT3 = true := by decide +kernel
theorem saltJmpIn_code : instr 4407 = some (.JAL .x0 3636) := by decide +kernel
theorem saltJmpOut_code : instr 5338 = some (.JAL .x0 (BitVec.ofNat 21 2093448)) := by decide +kernel

theorem pseg1_run {o : Oracle} {s : MachineState} {p X v I : Nat} (pc : At p s)
    (code : covers p pseg1 = true) (r18 : s.getReg .x18 = bv X) (r14 : s.getReg .x14 = bv v)
    (mI : s.getMem (bv X) = bv I) (alX : X % 8 = 0) (hX : X + 8 ≤ 68719476736) (hv : v + 256 ≤ 68719476736) :
    Reach o s (seq s pseg1) [] ∧ At (p + 5) (seq s pseg1) ∧
      ((seq s pseg1).getReg .x19 = bv I ∧ (seq s pseg1).getReg .x10 = bv v ∧
        (seq s pseg1).getReg .x11 = bv 64 ∧ (seq s pseg1).getReg .x12 = bv (v + 32) ∧
        (seq s pseg1).getReg .x13 = bv 0) ∧
      (∀ q, q ≠ .x10 → q ≠ .x11 → q ≠ .x12 → q ≠ .x13 → q ≠ .x19 → (seq s pseg1).getReg q = s.getReg q) ∧
      (seq s pseg1).mem = s.mem := by
  have ok : linearOK s pseg1 := by sym [pseg1, r18, r14, getReg_x0']
  obtain ⟨R, A⟩ := straight (o := o) pc code ok
  refine ⟨R, A, ?_, ?_, ?_⟩
  · sym [pseg1, r18, r14, getReg_x0', mI]
  · intro q h10 h11 h12 h13 h19
    have h10' := Ne.symm h10
    have h11' := Ne.symm h11
    have h12' := Ne.symm h12
    have h13' := Ne.symm h13
    have h19' := Ne.symm h19
    sym [pseg1, h10, h11, h12, h13, h19, h10', h11', h12', h13', h19']
  · simp only [pseg1, seq, List.foldl, execInstrBr, mem_setReg]; rfl

theorem pseg2_run {o : Oracle} {s : MachineState} {p v : Nat} (pc : At p s)
    (code : covers p pseg2 = true) (r14 : s.getReg .x14 = bv v) :
    Reach o s (seq s pseg2) [] ∧ At (p + 2) (seq s pseg2) ∧
      ((seq s pseg2).getReg .x10 = bv (v + 192) ∧ (seq s pseg2).getReg .x12 = bv (v + 192)) ∧
      (∀ q, q ≠ .x10 → q ≠ .x12 → (seq s pseg2).getReg q = s.getReg q) ∧
      (seq s pseg2).mem = s.mem := by
  have ok : linearOK s pseg2 := by sym [pseg2, r14]
  obtain ⟨R, A⟩ := straight (o := o) pc code ok
  refine ⟨R, A, ?_, ?_, ?_⟩
  · sym [pseg2, r14]
  · intro q h10 h12
    have h10' := Ne.symm h10
    have h12' := Ne.symm h12
    sym [pseg2, h10, h12, h10', h12']
  · simp only [pseg2, seq, List.foldl, execInstrBr, mem_setReg]; rfl

theorem saltT1_run {o : Oracle} {s : MachineState} {v A B u : Nat} (pc : At 5316 s)
    (r14 : s.getReg .x14 = bv v) (r15 : s.getReg .x15 = bv A)
    (r22 : s.getReg .x22 = bv B) (r23 : s.getReg .x23 = bv u) (hu : u < 64)
    (alv : v % 8 = 0) (hv : v + 256 ≤ 68719476736)
    (alA : A % 8 = 0) (hA : A + 8 ≤ 68719476736) (hvA : v + 256 ≤ A)
    (alB : B % 8 = 0) (hB : B + 16 ≤ 68719476736) (hvB : v + 256 ≤ B) :
    Reach o s (seq s saltT1) [] ∧ At 5323 (seq s saltT1) ∧
      ((seq s saltT1).getReg .x15 = bv (A + 8) ∧
        (seq s saltT1).getReg .x1 = s.getMem (bv B) >>> u ∧
        (seq s saltT1).getReg .x2 = bv (u + 56) ∧
        (seq s saltT1).getReg .x3 = bv 64 ∧
        (seq s saltT1).getMem (bv (v + 224)) = s.getMem (bv A)) ∧
      (∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x3 → q ≠ .x15 → (seq s saltT1).getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → a ≠ v + 224 →
        (seq s saltT1).getMem (bv a) = s.getMem (bv a)) := by
  have eu : (bv u).toNat % 64 = u := by rw [bv_toNat (by omega)]; omega
  have ok : linearOK s saltT1 := by sym [saltT1, r14, r15, r22, r23, getReg_x0', eu]
  obtain ⟨R, Q⟩ := straight (o := o) pc saltT1_code ok
  refine ⟨R, Q, ?_, ?_, ?_⟩
  · sym [saltT1, r14, r15, r22, r23, getReg_x0', eu]
  · intro q h1 h2 h3 h15
    have h1' := Ne.symm h1; have h2' := Ne.symm h2; have h3' := Ne.symm h3; have h15' := Ne.symm h15
    sym [saltT1, h1, h2, h3, h15, h1', h2', h3', h15']
  · intro a al ha ne
    sym [saltT1, r14, r15, r22, r23, getReg_x0', eu, ne]

theorem saltFP2_run {o : Oracle} {s : MachineState} {B u : Nat} {w1 : Word} (pc : At 5324 s)
    (r1 : s.getReg .x1 = w1) (r2 : s.getReg .x2 = bv (u + 56)) (r3 : s.getReg .x3 = bv 64)
    (r22 : s.getReg .x22 = bv B) (r23 : s.getReg .x23 = bv u)
    (hu : u < 64) (big : 64 ≤ u + 56) (alB : B % 8 = 0) (hB : B + 16 ≤ 68719476736) :
    Reach o s (seq s fp2) [] ∧ At 5330 (seq s fp2) ∧
      ((seq s fp2).getReg .x1 = w1 ||| (s.getMem (bv (B + 8)) <<< (64 - u)) ∧
        (seq s fp2).getReg .x2 = bv (u + 56 - 64) ∧
        (seq s fp2).getReg .x22 = bv (B + 8)) ∧
      (∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x3 → q ≠ .x4 → q ≠ .x22 → (seq s fp2).getReg q = s.getReg q) ∧
      (seq s fp2).mem = s.mem := by
  have es : bv 64 - bv u = bv (64 - u) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, bv_toNat (by omega), bv_toNat (by omega), bv_toNat (by omega), two64]
    omega
  have em : (bv (64 - u)).toNat % 64 = 64 - u := by rw [bv_toNat (by omega)]; omega
  have ex : bv (u + 56) + bv 18446744073709551552 = bv (u + 56 - 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv_toNat (by omega), bv_toNat (by omega), bv_toNat (by omega)]
    omega
  have ok : linearOK s fp2 := by symx [fp2, se_m64, se12, r1, r2, r3, r22, r23, es, em, ex]
  obtain ⟨R, Q⟩ := straight (o := o) pc saltFP2_code ok
  refine ⟨R, Q, ?_, ?_, ?_⟩
  · symx [fp2, se_m64, se12, r1, r2, r3, r22, r23, es, em, ex]
  · intro q h1 h2 h3 h4 h22
    have h1' := h1.symm; have h2' := h2.symm; have h3' := h3.symm
    have h4' := h4.symm; have h22' := h22.symm
    simp (disch := assumption) only [fp2, seq, List.foldl, execInstrBr,
      MachineState.getReg_setPC, MachineState.getReg_setReg_ne]
  · simp only [fp2, seq, List.foldl, execInstrBr]; rfl

theorem saltT3_run {o : Oracle} {s : MachineState} {v u' : Nat} {w1 : Word} (pc : At 5330 s)
    (r1 : s.getReg .x1 = w1) (r2 : s.getReg .x2 = bv u') (r14 : s.getReg .x14 = bv v)
    (alv : v % 8 = 0) (hv : v + 256 ≤ 68719476736) :
    Reach o s (seq s saltT3) [] ∧ At 5338 (seq s saltT3) ∧
      ((seq s saltT3).getReg .x23 = bv u' ∧
        ((seq s saltT3).getMem (bv (v + 232))).toNat =
          ((w1 <<< 8) >>> 8).toNat + 2 ^ 56 * ((s.getMem (bv (v + 232))).toNat / 2 ^ 56)) ∧
      (∀ q, q ≠ .x1 → q ≠ .x4 → q ≠ .x23 → (seq s saltT3).getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → a ≠ v + 232 →
        (seq s saltT3).getMem (bv a) = s.getMem (bv a)) := by
  have ok : linearOK s saltT3 := by sym [saltT3, r1, r2, r14]
  obtain ⟨R, Q⟩ := straight (o := o) pc saltT3_code ok
  refine ⟨R, Q, ?_, ?_, ?_⟩
  · constructor
    · sym [saltT3, r1, r2, r14]
    · have hw : (seq s saltT3).getMem (bv (v + 232)) =
          ((w1 <<< 8) >>> 8) ||| (((s.getMem (bv (v + 232))) >>> 56) <<< 56) := by
        sym [saltT3, r1, r2, r14]
      rw [hw]
      exact lo56_or_hi8_toNat w1 (s.getMem (bv (v + 232)))
  · intro q h1 h4 h23
    have h1' := Ne.symm h1; have h4' := Ne.symm h4; have h23' := Ne.symm h23
    sym [saltT3, h1, h4, h23, h1', h4', h23']
  · intro a al ha ne
    sym [saltT3, r1, r2, r14, ne]

theorem saltTramp_run {o : Oracle} {s : MachineState} {v A B u : Nat} (pc : At 4407 s)
    (r14 : s.getReg .x14 = bv v) (r15 : s.getReg .x15 = bv A)
    (r22 : s.getReg .x22 = bv B) (r23 : s.getReg .x23 = bv u) (hu : u < 64)
    (alv : v % 8 = 0) (hv : v + 256 ≤ 68719476736)
    (alA : A % 8 = 0) (hA : A + 8 ≤ 68719476736) (hvA : v + 256 ≤ A)
    (alB : B % 8 = 0) (hB : B + 16 ≤ 68719476736) (hvB : v + 256 ≤ B) :
    ∃ t, Reach o s t [] ∧ At 4412 t ∧
      (t.getReg .x15 = bv (A + 8) ∧
        t.getReg .x22 = bv (B + 8 * ((u + 56) / 64)) ∧
        t.getReg .x23 = bv ((u + 56) % 64) ∧
        t.getMem (bv (v + 224)) = s.getMem (bv A) ∧
        (t.getMem (bv (v + 232))).toNat =
          window2 (s.getMem (bv B)) (s.getMem (bv (B + 8))) u 56 +
            2 ^ 56 * ((s.getMem (bv (v + 232))).toNat / 2 ^ 56)) ∧
      (∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x3 → q ≠ .x4 → q ≠ .x15 → q ≠ .x22 → q ≠ .x23 →
        t.getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → a ≠ v + 224 → a ≠ v + 232 →
        t.getMem (bv a) = s.getMem (bv a)) := by
  have jal_ok : ∀ (u0 : MachineState) (k : BitVec 21),
      ordinaryStep u0 (.base (.JAL .x0 k)) = some (execInstrBr u0 (.JAL .x0 k)) := by
    intro u0 k; simp [ordinaryStep, memoryArgumentsValid, memAccess]
  -- 1. Jump 4407 → 5316
  have st0 := one_step (o := o) pc saltJmpIn_code (by decide) (jal_ok s _)
  have e_in : signExtend21 (3636 : BitVec 21) = bv 3636 := by decide
  have j0 : execInstrBr s (.JAL .x0 3636) = s.setPC (s.pc + bv 3636) := by
    show s.setPC (s.pc + signExtend21 3636) = _; rw [e_in]
  rw [j0] at st0
  have A0 : At 5316 (s.setPC (s.pc + bv 3636)) := by
    unfold At C19B.At at pc ⊢
    change (s.pc + bv 3636).toNat = _
    rw [BitVec.toNat_add, pc, bv_toNat (by omega), two64]
  obtain ⟨s0, hs0⟩ : ∃ s0, s0 = s.setPC (s.pc + bv 3636) := ⟨_, rfl⟩
  rw [← hs0] at st0 A0
  have G0 : ∀ q, s0.getReg q = s.getReg q := fun q => by rw [hs0]; rfl
  have M0 : ∀ a, s0.getMem a = s.getMem a := fun a => by rw [hs0]; rfl
  -- 2. saltT1 (5316 → 5323)
  obtain ⟨R1, A1, ⟨x15_1, x1_1, x2_1, x3_1, m224_1⟩, G1, M1⟩ :=
    saltT1_run (o := o) A0 (by rw [G0]; exact r14) (by rw [G0]; exact r15)
      (by rw [G0]; exact r22) (by rw [G0]; exact r23) hu alv hv alA hA hvA alB hB hvB
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = seq s0 saltT1 := ⟨_, rfl⟩
  rw [← hs1] at R1 A1 x15_1 x1_1 x2_1 x3_1 m224_1 G1 M1
  rw [M0] at x1_1 m224_1
  -- helper for final jump 5338 → 4412
  have fin_jmp : ∀ (s4 : MachineState), At 5338 s4 →
      ∃ t, Reach o s4 t [] ∧ At 4412 t ∧ (∀ q, t.getReg q = s4.getReg q) ∧ (∀ a, t.getMem a = s4.getMem a) := by
    intro s4 A4
    have stf := one_step (o := o) A4 saltJmpOut_code (by decide) (jal_ok s4 _)
    have hpc4 : s4.pc = bv (4096 + 4 * 5338) := by
      apply BitVec.eq_of_toNat_eq
      rw [A4, bv_toNat (by omega)]
    have dest : bv (4096 + 4 * 5338) + signExtend21 (BitVec.ofNat 21 2093448) = bv (4096 + 4 * 4412) := by
      decide +kernel
    have jf : execInstrBr s4 (.JAL .x0 (BitVec.ofNat 21 2093448)) = s4.setPC (bv (4096 + 4 * 4412)) := by
      show s4.setPC (s4.pc + signExtend21 _) = _; rw [hpc4, dest]
    rw [jf] at stf
    have Af : At 4412 (s4.setPC (bv (4096 + 4 * 4412))) := by
      unfold At C19B.At
      change (bv (4096 + 4 * 4412)).toNat = _
      exact bv_toNat (by omega)
    exact ⟨s4.setPC (bv (4096 + 4 * 4412)), stf, Af,
      fun _ => MachineState.getReg_setPC, fun _ => MachineState.getMem_setPC⟩
  -- 3. BLTU at 5323
  have branch_ok : ∀ (u0 : MachineState) (a b : Reg) (k : BitVec 13),
      ordinaryStep u0 (.base (.BLTU a b k)) = some (execInstrBr u0 (.BLTU a b k)) := by
    intro u0 a b k; simp [ordinaryStep, memoryArgumentsValid, memAccess]
  have stb := one_step (o := o) A1 saltBLTU_code (by decide) (branch_ok _ _ _ _)
  by_cases small : u + 56 < 64
  · have cond : BitVec.ult (s1.getReg .x2) (s1.getReg .x3) = true := by
      rw [x2_1, x3_1, ult_bv (by omega) (by omega)]; simp [small]
    have e13 : signExtend13 (28 : BitVec 13) = bv (4 * 7) := se13 28 (by norm_num)
    have jb : execInstrBr s1 (.BLTU .x2 .x3 28) = s1.setPC (s1.pc + bv (4 * 7)) := by
      simp only [execInstrBr, cond, ite_true, e13]
    rw [jb] at stb
    have A2 : At 5330 (s1.setPC (s1.pc + bv (4 * 7))) := by
      have := at_jump (k := 7) A1 (by omega) _ rfl; simpa using this
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = s1.setPC (s1.pc + bv (4 * 7)) := ⟨_, rfl⟩
    rw [← hs2] at stb A2
    have G2 : ∀ q, s2.getReg q = s1.getReg q := fun q => by rw [hs2]; rfl
    have M2 : ∀ a, s2.getMem a = s1.getMem a := fun a => by rw [hs2]; rfl
    obtain ⟨R3, A3, ⟨x23_3, m232_3⟩, G3, M3⟩ :=
      saltT3_run (o := o) (w1 := s.getMem (bv B) >>> u) A2 (by rw [G2]; exact x1_1) (by rw [G2]; exact x2_1)
        (by rw [G2, G1 _ (by decide) (by decide) (by decide) (by decide), G0]; exact r14) alv hv
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = seq s2 saltT3 := ⟨_, rfl⟩
    rw [← hs3] at R3 A3 x23_3 m232_3 G3 M3
    obtain ⟨t, Rf, Af, Gf, Mf⟩ := fin_jmp s3 A3
    have q0 : (u + 56) / 64 = 0 := by omega
    have q1 : (u + 56) % 64 = u + 56 := by omega
    refine ⟨t, st0.trans (R1.trans (stb.trans (R3.trans Rf))), Af, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [Gf, G3 _ (by decide) (by decide) (by decide), G2]; exact x15_1
    · rw [Gf, G3 _ (by decide) (by decide) (by decide), G2,
        G1 _ (by decide) (by decide) (by decide) (by decide), G0, r22, q0]; rfl
    · rw [Gf, x23_3, q1]
    · rw [Mf, M3 _ (by omega) (by omega) (by omega), M2]; exact m224_1
    · rw [Mf, m232_3, M2, M1 _ (by omega) (by omega) (by omega), M0]
      have hw := window_small (s.getMem (bv B)) (s.getMem (bv (B + 8))) u 56 small (by decide)
      change (((s.getMem (bv B) >>> u) <<< 8) >>> 8).toNat = _ at hw
      rw [hw]
    · intro q h1 h2 h3 h4 h15 h22 h23
      rw [Gf, G3 q h1 h4 h23, G2, G1 q h1 h2 h3 h15, G0]
    · intro a al ha n224 n232
      rw [Mf, M3 a al ha n232, M2, M1 a al ha n224, M0]
  · have cond : BitVec.ult (s1.getReg .x2) (s1.getReg .x3) = false := by
      rw [x2_1, x3_1, ult_bv (by omega) (by omega)]; simp [small]
    have jb : execInstrBr s1 (.BLTU .x2 .x3 28) = s1.setPC (s1.pc + 4) := by
      simp only [execInstrBr, cond]; rfl
    rw [jb] at stb
    have A2 : At 5324 (s1.setPC (s1.pc + 4)) := at_step A1 (by omega)
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = s1.setPC (s1.pc + 4) := ⟨_, rfl⟩
    rw [← hs2] at stb A2
    have G2 : ∀ q, s2.getReg q = s1.getReg q := fun q => by rw [hs2]; rfl
    have M2 : ∀ a, s2.getMem a = s1.getMem a := fun a => by rw [hs2]; rfl
    obtain ⟨R2, A2', ⟨x1_2, x2_2, x22_2⟩, G2', M2'⟩ :=
      saltFP2_run (o := o) (w1 := s.getMem (bv B) >>> u) A2 (by rw [G2]; exact x1_1)
        (by rw [G2]; exact x2_1) (by rw [G2]; exact x3_1)
        (by rw [G2, G1 _ (by decide) (by decide) (by decide) (by decide), G0]; exact r22)
        (by rw [G2, G1 _ (by decide) (by decide) (by decide) (by decide), G0]; exact r23)
        hu (by omega) alB hB
    obtain ⟨s2', hs2'⟩ : ∃ s2', s2' = seq s2 fp2 := ⟨_, rfl⟩
    rw [← hs2'] at R2 A2' x1_2 x2_2 x22_2 G2' M2'
    have gm2' : ∀ a, s2'.getMem a = s2.getMem a := fun a => by unfold MachineState.getMem; rw [M2']
    obtain ⟨R3, A3, ⟨x23_3, m232_3⟩, G3, M3⟩ :=
      saltT3_run (o := o) A2' x1_2 x2_2
        (by rw [G2' _ (by decide) (by decide) (by decide) (by decide) (by decide), G2,
          G1 _ (by decide) (by decide) (by decide) (by decide), G0]; exact r14) alv hv
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = seq s2' saltT3 := ⟨_, rfl⟩
    rw [← hs3] at R3 A3 x23_3 m232_3 G3 M3
    obtain ⟨t, Rf, Af, Gf, Mf⟩ := fin_jmp s3 A3
    have q0 : (u + 56) / 64 = 1 := by omega
    have q1 : (u + 56) % 64 = u + 56 - 64 := by omega
    refine ⟨t, st0.trans (R1.trans (stb.trans (R2.trans (R3.trans Rf)))), Af, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [Gf, G3 _ (by decide) (by decide) (by decide),
        G2' _ (by decide) (by decide) (by decide) (by decide) (by decide), G2]; exact x15_1
    · rw [Gf, G3 _ (by decide) (by decide) (by decide), x22_2, q0]
    · rw [Gf, x23_3, q1]
    · rw [Mf, M3 _ (by omega) (by omega) (by omega), gm2', M2]; exact m224_1
    · rw [Mf, m232_3, gm2', M2, M2, M1 _ (by omega) (by omega) (by omega),
        M1 _ (by omega) (by omega) (by omega), M0, M0]
      have hw := window_cross (s.getMem (bv B)) (s.getMem (bv (B + 8))) u 56 hu (by decide) (by omega) (by decide)
      change (((s.getMem (bv B) >>> u ||| s.getMem (bv (B + 8)) <<< (64 - u)) <<< 8) >>> 8).toNat = _ at hw
      rw [hw]
    · intro q h1 h2 h3 h4 h15 h22 h23
      rw [Gf, G3 q h1 h4 h23, G2' q h1 h2 h3 h4 h22, G2, G1 q h1 h2 h3 h15, G0]
    · intro a al ha n224 n232
      rw [Mf, M3 a al ha n232, gm2', M2, M1 a al ha n224, M0]

theorem pseg3b_run {o : Oracle} {s : MachineState} {p v I : Nat} (pc : At p s)
    (code : covers p pseg3b = true) (r14 : s.getReg .x14 = bv v)
    (r19 : s.getReg .x19 = bv I) (hI : I < 2 ^ 24)
    (alv : v % 8 = 0) (hv : v + 256 ≤ 68719476736) :
    Reach o s (seq s pseg3b) [] ∧ At (p + 14) (seq s pseg3b) ∧
      ((seq s pseg3b).getReg .x2 = bv (I % 2) ∧
        (seq s pseg3b).getReg .x10 = bv (v + 40) ∧ (seq s pseg3b).getReg .x11 = bv 200 ∧
        (seq s pseg3b).getReg .x12 = bv 128 ∧ (seq s pseg3b).getReg .x13 = bv 1 ∧
        (seq s pseg3b).getMem (bv (v + 56)) =
          replaceHalfword (s.getMem (bv (v + 56))) 3 ((bv (I / 4096)).truncate 16) ∧
        (seq s pseg3b).getMem (bv (v + 216)) =
          replaceHalfword (s.getMem (bv (v + 216))) 3 ((bv (I / 2 * 416 + I % 2 * 216)).truncate 16)) ∧
      (∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x3 → q ≠ .x10 → q ≠ .x11 → q ≠ .x12 → q ≠ .x13 →
        (seq s pseg3b).getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → a ≠ v + 56 → a ≠ v + 216 →
        (seq s pseg3b).getMem (bv a) = s.getMem (bv a)) := by
  have ok : linearOK s pseg3b := by
    sym [pseg3b, r14, r19, getReg_x0', bv_shr, bv_mul, bv_and1]
  obtain ⟨R, Q⟩ := straight (o := o) pc code ok
  refine ⟨R, Q, ?_, ?_, ?_⟩
  · sym [pseg3b, r14, r19, getReg_x0', bv_shr, bv_mul, bv_and1,
      getMem_setHalfword_ne, getMem_setHalfword_hi, Nat.reducePow, Nat.pow_one]
  · intro q h1 h2 h3 h10 h11 h12 h13
    have h1' := Ne.symm h1; have h2' := Ne.symm h2; have h3' := Ne.symm h3
    have h10' := Ne.symm h10; have h11' := Ne.symm h11; have h12' := Ne.symm h12; have h13' := Ne.symm h13
    sym [pseg3b, h1, h2, h3, h10, h11, h12, h13, h1', h2', h3', h10', h11', h12', h13']
  · intro a al ha n56 n216
    sym [pseg3b, r14, r19, getReg_x0', bv_shr, bv_mul, bv_and1,
      getMem_setHalfword_ne, getMem_setHalfword_hi, Nat.reducePow, Nat.pow_one]

theorem pseg3_run {o : Oracle} {s : MachineState} {v A B u I : Nat} (pc : At 4407 s)
    (code : covers 4412 pseg3b = true) (r14 : s.getReg .x14 = bv v) (r15 : s.getReg .x15 = bv A)
    (r22 : s.getReg .x22 = bv B) (r23 : s.getReg .x23 = bv u) (hu : u < 64)
    (r19 : s.getReg .x19 = bv I) (hI : I < 2 ^ 24)
    (alv : v % 8 = 0) (hv : v + 256 ≤ 68719476736) (alA : A % 8 = 0) (hA : A + 8 ≤ 68719476736)
    (hvA : v + 256 ≤ A) (alB : B % 8 = 0) (hB : B + 16 ≤ 68719476736) (hvB : v + 256 ≤ B) :
    ∃ t, Reach o s t [] ∧ At 4426 t ∧
      (t.getReg .x15 = bv (A + 8) ∧
        t.getReg .x22 = bv (B + 8 * ((u + 56) / 64)) ∧
        t.getReg .x23 = bv ((u + 56) % 64) ∧
        t.getReg .x2 = bv (I % 2) ∧
        t.getReg .x10 = bv (v + 40) ∧ t.getReg .x11 = bv 200 ∧
        t.getReg .x12 = bv 128 ∧ t.getReg .x13 = bv 1 ∧
        t.getMem (bv (v + 224)) = s.getMem (bv A) ∧
        (t.getMem (bv (v + 232))).toNat =
          window2 (s.getMem (bv B)) (s.getMem (bv (B + 8))) u 56 +
            2 ^ 56 * ((s.getMem (bv (v + 232))).toNat / 2 ^ 56) ∧
        t.getMem (bv (v + 56)) =
          replaceHalfword (s.getMem (bv (v + 56))) 3 ((bv (I / 4096)).truncate 16) ∧
        t.getMem (bv (v + 216)) =
          replaceHalfword (s.getMem (bv (v + 216))) 3 ((bv (I / 2 * 416 + I % 2 * 216)).truncate 16)) ∧
      (∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x3 → q ≠ .x4 → q ≠ .x10 → q ≠ .x11 → q ≠ .x12 → q ≠ .x13 →
        q ≠ .x15 → q ≠ .x22 → q ≠ .x23 → t.getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → a ≠ v + 56 → a ≠ v + 216 → a ≠ v + 224 → a ≠ v + 232 →
        t.getMem (bv a) = s.getMem (bv a)) := by
  obtain ⟨u1, R1, A1, ⟨u15, u22, u23, w224, w232⟩, G1, M1⟩ :=
    saltTramp_run (o := o) pc r14 r15 r22 r23 hu alv hv alA hA hvA alB hB hvB
  obtain ⟨R2, A2, ⟨v2, v10, v11, v12, v13, w56, w216⟩, G2, M2⟩ :=
    pseg3b_run (o := o) A1 code
      (by rw [G1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r14)
      (by rw [G1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r19)
      hI alv hv
  refine ⟨seq u1 pseg3b, R1.trans R2, A2, ⟨?_, ?_, ?_, v2, v10, v11, v12, v13, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [G2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact u15
  · rw [G2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact u22
  · rw [G2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact u23
  · rw [M2 _ (by omega) (by omega) (by omega) (by omega)]; exact w224
  · rw [M2 _ (by omega) (by omega) (by omega) (by omega)]; exact w232
  · rw [w56, M1 _ (by omega) (by omega) (by omega) (by omega)]
  · rw [w216, M1 _ (by omega) (by omega) (by omega) (by omega)]
  · intro q h1 h2 h3 h4 h10 h11 h12 h13 h15 h22 h23
    rw [G2 q h1 h2 h3 h10 h11 h12 h13, G1 q h1 h2 h3 h4 h15 h22 h23]
  · intro a al ha n56 n216 n224 n232
    rw [M2 a al ha n56 n216, M1 a al ha n224 n232]

theorem p4k0 : bv 18446744073709551616 = bv 0 := by decide
theorem p4e1 : bv 18446744073709551615 &&& 184#64 = bv 184 := by decide
theorem p4e2 : bv 18446744073709551615 &&& 144#64 = bv 144 := by decide
theorem p4e3 : bv 18446744073709551615 &&& 208#64 = bv 208 := by decide
theorem p4o1 : bv 0 &&& 184#64 = bv 0 := by decide
theorem p4o2 : bv 0 &&& 144#64 = bv 0 := by decide
theorem p4o3 : bv 0 &&& 208#64 = bv 0 := by decide

theorem pseg4_run {o : Oracle} {s : MachineState} {p v I : Nat} (pc : At p s)
    (code : covers p pseg4 = true) (r14 : s.getReg .x14 = bv v) (r2 : s.getReg .x2 = bv (I % 2))
    (alv : v % 8 = 0) (hv : v + 256 ≤ 68719476736) :
    Reach o s (seq s pseg4) [] ∧ At (p + 11) (seq s pseg4) ∧
      ((seq s pseg4).getReg .x26 = bv ((1 - I % 2) * 184 + 120) ∧
        (seq s pseg4).getReg .x11 = bv 64 ∧ (seq s pseg4).getReg .x13 = bv 0 ∧
        (seq s pseg4).getMem (bv ((1 - I % 2) * 208 + 120)) =
          s.getMem (bv ((1 - I % 2) * 144 + 152)) ^^^ s.getMem (bv (v + 32))) ∧
      (∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x3 → q ≠ .x11 → q ≠ .x13 → q ≠ .x26 →
        (seq s pseg4).getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → a ≠ (1 - I % 2) * 208 + 120 →
        (seq s pseg4).getMem (bv a) = s.getMem (bv a)) := by
  obtain h | h : I % 2 = 0 ∨ I % 2 = 1 := by omega
  all_goals rw [h] at r2 ⊢
  all_goals simp only [Nat.sub_zero, Nat.sub_self, Nat.one_mul, Nat.zero_mul, Nat.zero_add, Nat.reduceAdd]
  all_goals
    have ok : linearOK s pseg4 := by sym [pseg4, r14, r2, getReg_x0', p4k0, p4e1, p4e2, p4e3, p4o1, p4o2, p4o3]
    obtain ⟨R, Q⟩ := straight (o := o) pc code ok
    refine ⟨R, Q, ?_, ?_, ?_⟩
    · sym [pseg4, r14, r2, getReg_x0', p4k0, p4e1, p4e2, p4e3, p4o1, p4o2, p4o3]
    · intro q h1 h2 h3 h11 h13 h26
      have h1' := Ne.symm h1
      have h2' := Ne.symm h2
      have h3' := Ne.symm h3
      have h11' := Ne.symm h11
      have h13' := Ne.symm h13
      have h26' := Ne.symm h26
      sym [pseg4, r14, r2, getReg_x0', h1, h2, h3, h11, h13, h26, h1', h2', h3', h11', h13', h26', p4k0, p4e1, p4e2, p4e3, p4o1, p4o2, p4o3]
    · intro a al ha ne
      sym [pseg4, r14, r2, getReg_x0', ne, p4k0, p4e1, p4e2, p4e3, p4o1, p4o2, p4o3]

theorem nw_add (s : MachineState) (a m n : Nat) :
    nw s a (m + n) = nw s a m + 2 ^ (64 * m) * nw s (a + 8 * m) n := by
  induction m generalizing a with
  | zero => simp [nw]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega, nw_succ, ih, nw_succ,
      show a + 8 + 8 * m = a + 8 * (m + 1) by ring]
    ring

theorem words_of_nw4 (s : MachineState) (d : Nat) :
    (s.getMem (bv d)).toNat = nw s d 4 % 2 ^ 64 ∧
    (s.getMem (bv (d + 8))).toNat = nw s d 4 / 2 ^ 64 % 2 ^ 64 ∧
    (s.getMem (bv (d + 16))).toNat = nw s d 4 / 2 ^ 128 % 2 ^ 64 ∧
    (s.getMem (bv (d + 24))).toNat = nw s d 4 / 2 ^ 192 := by
  rw [nw_four]
  have a0 := (s.getMem (bv d)).isLt
  have a1 := (s.getMem (bv (d + 8))).isLt
  have a2 := (s.getMem (bv (d + 16))).isLt
  have a3 := (s.getMem (bv (d + 24))).isLt
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem xor_word0 (C0 Y : Nat) (h : C0 < 2 ^ 64) :
    (C0 ^^^ Y % 2 ^ 64) + 2 ^ 64 * (Y / 2 ^ 64 % 2 ^ 64) + 2 ^ 128 * (Y / 2 ^ 128 % 2 ^ 64) +
      2 ^ 192 * (Y / 2 ^ 192 % 2 ^ 64) = (Y % 2 ^ 256) ^^^ C0 := by
  rw [xor_low (Y % 2 ^ 256) C0 h, Nat.mod_mod_of_dvd _ (by norm_num : 2 ^ 64 ∣ 2 ^ 256), Nat.xor_comm]
  omega

/-- The leaf digest in memory order as a number: the reply words beside the folded word. -/
def digN (n P M : Nat) : Nat :=
  if n = 0 then P / 2 ^ (64 * 22) % 2 ^ 192 + 2 ^ 192 * ((P / 2 ^ (64 * 21) % 2 ^ 64) ^^^ M)
  else ((P / 2 ^ (64 * 3) % 2 ^ 64) ^^^ M) + 2 ^ 64 * (P % 2 ^ 192)

/-- The 200-byte permutation input as a number: tagged `q` window, middle words, tagged `r`, salt. -/
def pinN (Qn Mn Rn Sn tileN offN : Nat) : Nat :=
  (Qn / 2 ^ 64 % 2 ^ 176 + 2 ^ 176 * tileN) + 2 ^ 192 * Mn +
    2 ^ 1216 * (Rn % 2 ^ 240 + 2 ^ 240 * offN) + 2 ^ 1472 * Sn

end C20C
