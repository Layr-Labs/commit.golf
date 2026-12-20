import CommitGolfCandidate.Wave1B.Step

/-! # Wave 1B opening machine code specification and verification

Verifies all 544 words of `Artifact.submission.image .opening` against `openExpected`,
and provides reusable `BitVec` arithmetic lemmas for `OpenExec`, `OpenMeaning`, and `CheckExec`. -/

namespace Wave1B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open GradedParent GradedParent.C18Machine
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open GradedTwoPermutation.Sampling.Wave1B
open C19B C20A

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4800000

abbrev openImg : Image := Artifact.submission.image .opening

def instrOfPacked {n : Nat} (p : ArtifactEncoding.Packed n) (i : Nat) : Option Instr :=
  match decodeInstruction (packedWord p i) with
  | some (.base ins) => some ins
  | _ => none

/-! ### Opening machine code table (544 instructions) -/

def copy4Expected (dstBase srcReg : Reg) (srcOff dstOff : Nat) (k : Nat) : Instr :=
  match k with
  | 0 => .LD .x1 srcReg (BitVec.ofNat 12 srcOff)
  | 1 => .SD dstBase .x1 (BitVec.ofNat 12 dstOff)
  | 2 => .LD .x1 srcReg (BitVec.ofNat 12 (srcOff + 8))
  | 3 => .SD dstBase .x1 (BitVec.ofNat 12 (dstOff + 8))
  | 4 => .LD .x1 srcReg (BitVec.ofNat 12 (srcOff + 16))
  | 5 => .SD dstBase .x1 (BitVec.ofNat 12 (dstOff + 16))
  | 6 => .LD .x1 srcReg (BitVec.ofNat 12 (srcOff + 24))
  | _ => .SD dstBase .x1 (BitVec.ofNat 12 (dstOff + 24))

def sublevelExpected (shift mask sibBase dstBase j : Nat) : Instr :=
  if j = 0 then .SRLI .x1 .x19 (BitVec.ofNat 6 shift)
  else if j = 1 then .ANDI .x1 .x1 (BitVec.ofNat 12 mask)
  else if j = 2 then .XORI .x1 .x1 1
  else if j = 3 then .SLLI .x1 .x1 5
  else if j = 4 then .ADDI .x27 .x1 (BitVec.ofNat 12 sibBase)
  else if j < 13 then copy4Expected .x15 .x27 0 0 (j - 5)
  else if j = 13 then .ADDI .x15 .x15 32
  else if j = 14 then .ADDI .x10 .x0 (BitVec.ofNat 12 sibBase)
  else if j = 15 then .ADDI .x12 .x0 (BitVec.ofNat 12 dstBase)
  else if j = 16 then .ECALL
  else
    let q := j - 17
    match q % 3 with
    | 0 => .ADDI .x10 .x10 64
    | 1 => .ADDI .x12 .x12 32
    | _ => .ECALL

def highSibExpected (h j : Nat) : Instr :=
  match j with
  | 0 => .SRLI .x1 .x20 (BitVec.ofNat 6 h)
  | 1 => .XORI .x1 .x1 1
  | 2 => .SLLI .x1 .x1 5
  | 3 => .ADD .x27 .x9 .x1
  | k => copy4Expected .x15 .x27 0 (32 * (h - 6)) (k - 4)

def openHeadExpected (pc : Nat) : Instr :=
  match pc with
  | 0 => .ADDI .x9 .x12 0
  | 1 => .LUI .x28 131072
  | 2 => .ADD .x28 .x9 .x28
  | 3 => .ADDI .x18 .x13 0
  | 4 => .ADDI .x25 .x15 0
  | 5 => .LUI .x29 4096
  | 6 => .ADDI .x5 .x0 0
  | 7 => .BEQ .x16 .x0 2132
  | 8 => .LD .x19 .x18 0
  | 9 => .SRLI .x1 .x19 1
  | 10 => .SLLI .x2 .x1 8
  | 11 => .SLLI .x3 .x1 7
  | 12 => .ADD .x2 .x2 .x3
  | 13 => .SLLI .x3 .x1 5
  | 14 => .ADD .x1 .x2 .x3
  | 15 => .ADD .x26 .x28 .x1
  | 16 => .ANDI .x1 .x19 1
  | 17 => .SLLI .x2 .x1 3
  | 18 => .ADD .x2 .x26 .x2
  | 19 => .LD .x6 .x2 400
  | 20 => .SLLI .x2 .x1 5
  | 21 => .ADD .x2 .x26 .x2
  | 22 => .LD .x7 .x2 168
  | 23 => .XOR .x6 .x7 .x6
  | 24 => .SD .x2 .x6 168
  | 25 => .SLLI .x3 .x1 7
  | 26 => .SLLI .x4 .x1 6
  | 27 => .ADD .x3 .x3 .x4
  | 28 => .SLLI .x4 .x1 3
  | 29 => .ADD .x3 .x3 .x4
  | 30 => .ADD .x10 .x26 .x3
  | 31 => .ADDI .x11 .x0 200
  | 32 => .ADDI .x12 .x0 128
  | 33 => .ADDI .x13 .x0 2
  | 34 => .ECALL
  | 35 => .SD .x2 .x7 168
  | 36 => .LD .x1 .x0 312
  | 37 => .SD .x15 .x1 0
  | 38 => .LD .x1 .x0 320
  | 39 => .SD .x15 .x1 8
  | 40 => .ADDI .x15 .x15 16
  | 41 => .ANDI .x1 .x19 1
  | 42 => .XORI .x1 .x1 1
  | 43 => .SLLI .x1 .x1 5
  | 44 => .ADD .x27 .x26 .x1
  | 45 => .LD .x1 .x27 168
  | 46 => .SD .x15 .x1 0
  | 47 => .LD .x1 .x27 176
  | 48 => .SD .x15 .x1 8
  | 49 => .LD .x1 .x27 184
  | 50 => .SD .x15 .x1 16
  | 51 => .LD .x1 .x27 192
  | 52 => .SD .x15 .x1 24
  | 53 => .ADDI .x15 .x15 32
  | 54 => .SRLI .x2 .x19 6
  | 55 => .SLLI .x1 .x2 13
  | 56 => .SLLI .x3 .x2 12
  | 57 => .ADD .x1 .x1 .x3
  | 58 => .SLLI .x3 .x2 10
  | 59 => .ADD .x1 .x1 .x3
  | 60 => .ADD .x10 .x28 .x1
  | 61 => .ADDI .x10 .x10 168
  | 62 => .ADDI .x12 .x0 0
  | 63 => .ADDI .x11 .x0 64
  | 64 => .ADDI .x13 .x0 0
  | _ => .ECALL

def openExpected (pc : Nat) : Instr :=
  if pc < 66 then openHeadExpected pc
  else if pc < 159 then
    match (pc - 66) % 3 with
    | 0 => .ADDI .x10 .x10 416
    | 1 => .ADDI .x12 .x12 32
    | _ => .ECALL
  else if pc < 221 then sublevelExpected 1 31 0 1024 (pc - 159)
  else if pc < 259 then sublevelExpected 2 15 1024 1536 (pc - 221)
  else if pc < 285 then sublevelExpected 3 7 1536 1792 (pc - 259)
  else if pc < 305 then sublevelExpected 4 3 1792 1920 (pc - 285)
  else if pc < 320 then
    match pc - 305 with
    | 0 => .SRLI .x1 .x19 5
    | 1 => .ANDI .x1 .x1 1
    | 2 => .XORI .x1 .x1 1
    | 3 => .SLLI .x1 .x1 5
    | 4 => .ADDI .x27 .x1 1920
    | 13 => .ADDI .x15 .x15 32
    | 14 => .ADD .x20 .x29 .x19
    | k => copy4Expected .x15 .x27 0 0 (k - 5)
  else if pc < 536 then
    highSibExpected (6 + (pc - 320) / 12) ((pc - 320) % 12)
  else
    match pc - 536 with
    | 0 => .ADDI .x15 .x15 576
    | 1 => .ADDI .x18 .x18 8
    | 2 => .ADDI .x16 .x16 (BitVec.ofNat 12 4095)
    | 3 => .JAL .x0 (BitVec.ofNat 21 (2^21 - 2128))
    | 4 => .SUB .x11 .x15 .x25
    | 5 => .ADDI .x5 .x0 1
    | 6 => .ADDI .x10 .x0 0
    | _ => .ECALL

private def openCheckRange (lo hi : Nat) : Bool :=
  (List.range' lo (hi - lo)).all fun pc =>
    decide (instrOfPacked Artifact.openingCode pc = some (openExpected pc))

private theorem open_ok_0 : openCheckRange 0 100 = true := by decide +kernel
private theorem open_ok_1 : openCheckRange 100 200 = true := by decide +kernel
private theorem open_ok_2 : openCheckRange 200 300 = true := by decide +kernel
private theorem open_ok_3 : openCheckRange 300 400 = true := by decide +kernel
private theorem open_ok_4 : openCheckRange 400 500 = true := by decide +kernel
private theorem open_ok_5 : openCheckRange 500 544 = true := by decide +kernel

theorem open_code_eq (pc : Nat) (hlt : pc < 544) :
    instrOfPacked Artifact.openingCode pc = some (openExpected pc) := by
  have hmem : ∀ lo hi, openCheckRange lo hi = true → lo ≤ pc → pc < hi →
      instrOfPacked Artifact.openingCode pc = some (openExpected pc) := by
    intro lo hi h hlo hhi
    exact of_decide_eq_true (List.all_eq_true.mp h pc (List.mem_range'.mpr ⟨pc - lo, by omega, by omega⟩))
  by_cases h0 : pc < 100
  · exact hmem 0 100 open_ok_0 (by omega) h0
  · by_cases h1 : pc < 200
    · exact hmem 100 200 open_ok_1 (by omega) h1
    · by_cases h2 : pc < 300
      · exact hmem 200 300 open_ok_2 (by omega) h2
      · by_cases h3 : pc < 400
        · exact hmem 300 400 open_ok_3 (by omega) h3
        · by_cases h4 : pc < 500
          · exact hmem 400 500 open_ok_4 (by omega) h4
          · exact hmem 500 544 open_ok_5 (by omega) hlt

theorem fetch_open {s : MachineState} {pc : Nat}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 544) :
    fetch openImg s = some (.base (openExpected pc)) := by
  have heq := open_code_eq pc hlt
  unfold instrOfPacked at heq
  cases hd : decodeInstruction (packedWord Artifact.openingCode pc) with
  | none => simp [hd] at heq
  | some ins =>
    cases ins with
    | base b =>
      simp only [hd, Option.some.injEq] at heq
      subst b
      exact fetch_packed Artifact.openingCode rfl hpc hlt (by decide) hd
    | word _ _ _ _ => simp [hd] at heq
    | sraiw _ _ _ => simp [hd] at heq

theorem openExpected_ge320 {p : Nat} (hlo : 320 ≤ p) (hhi : p < 536) :
    openExpected p = highSibExpected (6 + (p - 320) / 12) ((p - 320) % 12) := by
  unfold openExpected
  split_ifs <;> first | rfl | omega

theorem openExpected_hashSeq {j : Nat} (hj : j < 93) :
    openExpected (66 + j) = match j % 3 with
      | 0 => .ADDI .x10 .x10 416
      | 1 => .ADDI .x12 .x12 32
      | _ => .ECALL := by
  unfold openExpected
  split_ifs <;> first | omega | simp

theorem openExpected_sub1 {j : Nat} (hj : j < 62) :
    openExpected (159 + j) = sublevelExpected 1 31 0 1024 j := by
  unfold openExpected; split_ifs <;> first | omega | (congr 1; omega)

theorem openExpected_sub2 {j : Nat} (hj : j < 38) :
    openExpected (221 + j) = sublevelExpected 2 15 1024 1536 j := by
  unfold openExpected; split_ifs <;> first | omega | (congr 1; omega)

theorem openExpected_sub3 {j : Nat} (hj : j < 26) :
    openExpected (259 + j) = sublevelExpected 3 7 1536 1792 j := by
  unfold openExpected; split_ifs <;> first | omega | (congr 1; omega)

theorem openExpected_sub4 {j : Nat} (hj : j < 20) :
    openExpected (285 + j) = sublevelExpected 4 3 1792 1920 j := by
  unfold openExpected; split_ifs <;> first | omega | (congr 1; omega)

/-! ### Shared `BitVec` and arithmetic lemmas -/

theorem pc_add4 (pc : Nat) :
    BitVec.ofNat 64 (4096 + 4 * pc) + 4 = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) := by
  have h4 : (4 : BitVec 64) = BitVec.ofNat 64 4 := rfl
  rw [h4, ← BitVec.ofNat_add]
  congr 1

theorem word_toNat_of_lt (v : Nat) (hv : v < 2 ^ 64) : (BitVec.ofNat 64 v).toNat = v := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hv

theorem signExtend12_of_lt (b : Nat) (hb : b < 2048) :
    signExtend12 (BitVec.ofNat 12 b) = BitVec.ofNat 64 b := by
  apply BitVec.eq_of_toNat_eq
  have h12 : (BitVec.ofNat 12 b).toNat = b := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hmsb : (BitVec.ofNat 12 b).msb = false := by
    unfold BitVec.msb BitVec.getMsbD BitVec.getLsbD
    simp only [h12, Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hb, Nat.zero_mod]
    decide
  simp only [signExtend12, BitVec.toNat_signExtend, BitVec.toNat_setWidth, h12, hmsb]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  rw [BitVec.toNat_ofNat]

theorem add_ofNat_small (a b : Nat) (hb : b < 2048) :
    BitVec.ofNat 64 a + signExtend12 (BitVec.ofNat 12 b) = BitVec.ofNat 64 (a + b) := by
  rw [signExtend12_of_lt b hb, ← BitVec.ofNat_add]

theorem add_ofNat_neg1 (k : Nat) (_hk : k + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (k + 1) + signExtend12 (BitVec.ofNat 12 4095) = BitVec.ofNat 64 k := by
  have he : signExtend12 (BitVec.ofNat 12 4095) = BitVec.ofNat 64 (2 ^ 64 - 1) := by decide
  rw [he, ← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, two_pow_64]
  omega

theorem word_srli (v h : Nat) (hv : v < 2 ^ 64) (hh : h < 64) :
    BitVec.ofNat 64 v >>> (BitVec.ofNat 6 h).toNat = BitVec.ofNat 64 (v / 2 ^ h) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, word_toNat_of_lt v hv, word_toNat_of_lt (v / 2 ^ h)
    (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hv)]
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh, Nat.shiftRight_eq_div_pow]

theorem word_slli (v h : Nat) (hv : v < 2 ^ 64) (hh : h < 64) :
    BitVec.ofNat 64 v <<< (BitVec.ofNat 6 h).toNat = BitVec.ofNat 64 (v * 2 ^ h) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, word_toNat_of_lt v hv, Nat.shiftLeft_eq]
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh]

theorem word_andi (v mask : Nat) (hv : v < 2 ^ 64) (hm : mask < 2048) :
    BitVec.ofNat 64 v &&& signExtend12 (BitVec.ofNat 12 mask) = BitVec.ofNat 64 (v &&& mask) := by
  rw [signExtend12_of_lt mask hm]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_and, word_toNat_of_lt v hv, word_toNat_of_lt mask (by omega)]

theorem word_xori1 (v : Nat) (hv : v < 2 ^ 64) :
    BitVec.ofNat 64 v ^^^ signExtend12 1#12 = BitVec.ofNat 64 (v ^^^ 1) := by
  have he : signExtend12 1#12 = BitVec.ofNat 64 1 := by decide
  rw [he]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_xor, word_toNat_of_lt v hv]

theorem and_xor1_lt_pow (v k : Nat) (hk : 1 ≤ k) : (v &&& (2 ^ k - 1)) ^^^ 1 < 2 ^ k := by
  have h1 : v &&& (2 ^ k - 1) = v % 2 ^ k := Nat.and_two_pow_sub_one_eq_mod v k
  rw [h1]
  cases k with
  | zero => omega
  | succ k' =>
    have hp : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
    exact Nat.xor_lt_two_pow (Nat.mod_lt v (by positivity)) (by simp [Nat.pow_succ]; omega)

theorem bitwise_and_two_pow_sub_one (v k : Nat) :
    v &&& (2 ^ k - 1) = v % 2 ^ k :=
  Nat.and_two_pow_sub_one_eq_mod v k

theorem word_slli_bv (v : Nat) (sh : BitVec 6) (hv : v < 2 ^ 64) :
    BitVec.ofNat 64 v <<< sh.toNat = BitVec.ofNat 64 (v * 2 ^ sh.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, word_toNat_of_lt v hv, Nat.shiftLeft_eq]
  simp [BitVec.toNat_ofNat]

theorem word_srli_bv (v : Nat) (sh : BitVec 6) (hv : v < 2 ^ 64) :
    BitVec.ofNat 64 v >>> sh.toNat = BitVec.ofNat 64 (v / 2 ^ sh.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, word_toNat_of_lt v hv, word_toNat_of_lt (v / 2 ^ sh.toNat)
    (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hv), Nat.shiftRight_eq_div_pow]

theorem word_andi_bv (v : Nat) (imm : BitVec 12) (hv : v < 2 ^ 64) (hi : imm.toNat < 2048) :
    BitVec.ofNat 64 v &&& signExtend12 imm = BitVec.ofNat 64 (v &&& imm.toNat) := by
  have himm_eq : BitVec.ofNat 12 imm.toNat = imm :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt imm.isLt)
  have himm : signExtend12 imm = BitVec.ofNat 64 imm.toNat := by
    calc signExtend12 imm = signExtend12 (BitVec.ofNat 12 imm.toNat) := by rw [himm_eq]
      _ = BitVec.ofNat 64 imm.toNat := signExtend12_of_lt imm.toNat hi
  rw [himm]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_and, word_toNat_of_lt v hv]

theorem add_ofNat_bv (a : Nat) (imm : BitVec 12) (hi : imm.toNat < 2048) :
    BitVec.ofNat 64 a + signExtend12 imm = BitVec.ofNat 64 (a + imm.toNat) := by
  have himm_eq : BitVec.ofNat 12 imm.toNat = imm :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt imm.isLt)
  have himm : signExtend12 imm = BitVec.ofNat 64 imm.toNat := by
    calc signExtend12 imm = signExtend12 (BitVec.ofNat 12 imm.toNat) := by rw [himm_eq]
      _ = BitVec.ofNat 64 imm.toNat := signExtend12_of_lt imm.toNat hi
  rw [himm, ← BitVec.ofNat_add]

theorem ofNat_toNat64 (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt x.isLt)

theorem add_ofNat_small_w (x : BitVec 64) (b : Nat) (hb : b < 2048) :
    x + signExtend12 (BitVec.ofNat 12 b) = BitVec.ofNat 64 (x.toNat + b) := by
  calc x + signExtend12 (BitVec.ofNat 12 b)
      = BitVec.ofNat 64 x.toNat + signExtend12 (BitVec.ofNat 12 b) := by rw [ofNat_toNat64]
    _ = BitVec.ofNat 64 (x.toNat + b) := add_ofNat_small x.toNat b hb

theorem add_ofNat_lit (a b : Nat) (hb : b < 2048) :
    BitVec.ofNat 64 a + signExtend12 (OfNat.ofNat b : BitVec 12) = BitVec.ofNat 64 (a + b) :=
  add_ofNat_small a b hb

theorem add_ofNat_lit_w (x : BitVec 64) (b : Nat) (hb : b < 2048) :
    x + signExtend12 (OfNat.ofNat b : BitVec 12) = BitVec.ofNat 64 (x.toNat + b) :=
  add_ofNat_small_w x b hb

theorem word_xori1_lit (v : Nat) (hv : v < 2 ^ 64) :
    BitVec.ofNat 64 v ^^^ signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 (v ^^^ 1) :=
  word_xori1 v hv

theorem word_andi1_lit (v : Nat) (hv : v < 2 ^ 64) :
    BitVec.ofNat 64 v &&& signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 (v &&& 1) :=
  word_andi v 1 hv (by decide)

theorem word_srli_k (v k : Nat) (hv : v < 2 ^ 64) (hk : k < 64) :
    BitVec.ofNat 64 v >>> (OfNat.ofNat k : BitVec 6).toNat = BitVec.ofNat 64 (v / 2 ^ k) :=
  word_srli v k hv hk

theorem word_slli_k (v k : Nat) (hv : v < 2 ^ 64) (hk : k < 64) :
    BitVec.ofNat 64 v <<< (OfNat.ofNat k : BitVec 6).toNat = BitVec.ofNat 64 (v * 2 ^ k) :=
  word_slli v k hv hk

end Wave1B
