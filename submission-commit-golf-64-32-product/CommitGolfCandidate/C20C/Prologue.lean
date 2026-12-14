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
def pseg3 : List Instr :=
  fieldA2 .x14 224 ++ [.SRLI .x1 .x19 12, .SH .x14 .x1 62, .SRLI .x1 .x19 1, .ADDI .x2 .x0 416,
    .MUL .x1 .x1 .x2, .ANDI .x2 .x19 1, .ADDI .x3 .x0 200, .MUL .x3 .x2 .x3, .ADD .x1 .x1 .x3,
    .SH .x14 .x1 222, .ADDI .x10 .x14 40, .ADDI .x11 .x0 200, .ADDI .x12 .x0 128, .ADDI .x13 .x0 1]
def pseg4 : List Instr :=
  [.XORI .x2 .x2 1, .ADDI .x1 .x0 168, .MUL .x2 .x2 .x1, .ADDI .x26 .x2 128, .LD .x1 .x14 32,
   .LD .x2 .x26 0, .XOR .x1 .x1 .x2, .SD .x26 .x1 0, .ADDI .x11 .x0 64, .ADDI .x13 .x0 0]

def prolog : List Instr :=
  pseg1 ++ [.ECALL] ++ pseg2 ++ [.ECALL] ++ pseg3 ++ [.ECALL] ++ pseg4

theorem prolog_code : covers 4398 prolog = true := by decide +kernel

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

theorem pseg3_run {o : Oracle} {s : MachineState} {p v A I : Nat} (pc : At p s)
    (code : covers p pseg3 = true) (r14 : s.getReg .x14 = bv v) (r15 : s.getReg .x15 = bv A)
    (r19 : s.getReg .x19 = bv I) (hI : I < 2 ^ 24)
    (alv : v % 8 = 0) (hv : v + 256 ≤ 68719476736) (alA : A % 8 = 0) (hA : A + 16 ≤ 68719476736)
    (hvA : v + 256 ≤ A) :
    Reach o s (seq s pseg3) [] ∧ At (p + 19) (seq s pseg3) ∧
      ((seq s pseg3).getReg .x15 = bv (A + 16) ∧ (seq s pseg3).getReg .x2 = bv (I % 2) ∧
        (seq s pseg3).getReg .x10 = bv (v + 40) ∧ (seq s pseg3).getReg .x11 = bv 200 ∧
        (seq s pseg3).getReg .x12 = bv 128 ∧ (seq s pseg3).getReg .x13 = bv 1 ∧
        (seq s pseg3).getMem (bv (v + 224)) = s.getMem (bv A) ∧
        (seq s pseg3).getMem (bv (v + 232)) = s.getMem (bv (A + 8)) ∧
        (seq s pseg3).getMem (bv (v + 56)) =
          replaceHalfword (s.getMem (bv (v + 56))) 3 ((bv (I / 4096)).truncate 16) ∧
        (seq s pseg3).getMem (bv (v + 216)) =
          replaceHalfword (s.getMem (bv (v + 216))) 3 ((bv (I / 2 * 416 + I % 2 * 200)).truncate 16)) ∧
      (∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x3 → q ≠ .x10 → q ≠ .x11 → q ≠ .x12 → q ≠ .x13 → q ≠ .x15 →
        (seq s pseg3).getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → a ≠ v + 56 → a ≠ v + 216 → a ≠ v + 224 → a ≠ v + 232 →
        (seq s pseg3).getMem (bv a) = s.getMem (bv a)) := by
  have ok : linearOK s pseg3 := by
    sym [pseg3, fieldA2, r14, r15, r19, getReg_x0', bv_shr, bv_mul, bv_and1]
  obtain ⟨R, Q⟩ := straight (o := o) pc code ok
  refine ⟨R, Q, ?_, ?_, ?_⟩
  · sym [pseg3, fieldA2, r14, r15, r19, getReg_x0', bv_shr, bv_mul, bv_and1,
      getMem_setHalfword_ne, getMem_setHalfword_hi, Nat.reducePow, Nat.pow_one]
  · intro q h1 h2 h3 h10 h11 h12 h13 h15
    have h1' := Ne.symm h1
    have h2' := Ne.symm h2
    have h3' := Ne.symm h3
    have h10' := Ne.symm h10
    have h11' := Ne.symm h11
    have h12' := Ne.symm h12
    have h13' := Ne.symm h13
    have h15' := Ne.symm h15
    sym [pseg3, fieldA2, h1, h2, h3, h10, h11, h12, h13, h15, h1', h2', h3', h10', h11', h12', h13', h15']
  · intro a al ha n56 n216 n224 n232
    sym [pseg3, fieldA2, r14, r15, r19, getReg_x0', bv_shr, bv_mul, bv_and1,
      getMem_setHalfword_ne, getMem_setHalfword_hi, Nat.reducePow, Nat.pow_one]

theorem pseg4_run {o : Oracle} {s : MachineState} {p v I : Nat} (pc : At p s)
    (code : covers p pseg4 = true) (r14 : s.getReg .x14 = bv v) (r2 : s.getReg .x2 = bv (I % 2))
    (alv : v % 8 = 0) (hv : v + 256 ≤ 68719476736) :
    Reach o s (seq s pseg4) [] ∧ At (p + 10) (seq s pseg4) ∧
      ((seq s pseg4).getReg .x26 = bv ((1 - I % 2) * 168 + 128) ∧
        (seq s pseg4).getReg .x11 = bv 64 ∧ (seq s pseg4).getReg .x13 = bv 0 ∧
        (seq s pseg4).getMem (bv ((1 - I % 2) * 168 + 128)) =
          s.getMem (bv (v + 32)) ^^^ s.getMem (bv ((1 - I % 2) * 168 + 128))) ∧
      (∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x11 → q ≠ .x13 → q ≠ .x26 → (seq s pseg4).getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → a ≠ (1 - I % 2) * 168 + 128 →
        (seq s pseg4).getMem (bv a) = s.getMem (bv a)) := by
  have x1 : bv (I % 2) ^^^ bv 1 = bv (1 - I % 2) := bv_xor1 (by omega)
  have ok : linearOK s pseg4 := by sym [pseg4, r14, r2, getReg_x0', x1, bv_mul]
  obtain ⟨R, Q⟩ := straight (o := o) pc code ok
  refine ⟨R, Q, ?_, ?_, ?_⟩
  · sym [pseg4, r14, r2, getReg_x0', x1, bv_mul]
  · intro q h1 h2 h11 h13 h26
    have h1' := Ne.symm h1
    have h2' := Ne.symm h2
    have h11' := Ne.symm h11
    have h13' := Ne.symm h13
    have h26' := Ne.symm h26
    sym [pseg4, h1, h2, h11, h13, h26, h1', h2', h11', h13', h26']
  · intro a al ha ne
    sym [pseg4, r14, r2, getReg_x0', x1, bv_mul, ne]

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

/-- The 200-byte permutation input as a number: tagged `q` window, middle words, tagged `r`, salt. -/
def pinN (Qn Mn Rn Sn tileN offN : Nat) : Nat :=
  (Qn / 2 ^ 64 % 2 ^ 176 + 2 ^ 176 * tileN) + 2 ^ 192 * Mn +
    2 ^ 1216 * (Rn % 2 ^ 240 + 2 ^ 240 * offN) + 2 ^ 1472 * Sn

end C20C
