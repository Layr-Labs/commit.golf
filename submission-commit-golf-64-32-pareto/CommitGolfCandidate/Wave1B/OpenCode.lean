import CommitGolfCandidate.Wave1B.Step

/-! # Wave 1B opening machine code specification and verification

Verifies all 2006 words of `Artifact.submission.image .opening` against `openExpected`,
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

/-! ### Opening machine code table (2006 instructions) -/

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

/-- Pair-slot address of the sibling subtree at height `h` (8 words). -/
def lowAddrExpected (h j : Nat) : Instr :=
  match j with
  | 0 => .SRLI .x1 .x19 (BitVec.ofNat 6 h)
  | 1 => .XORI .x1 .x1 1
  | 2 => .SLLI .x2 .x1 (BitVec.ofNat 6 (h + 7))
  | 3 => .SLLI .x3 .x1 (BitVec.ofNat 6 (h + 6))
  | 4 => .ADD .x2 .x2 .x3
  | 5 => .SLLI .x3 .x1 (BitVec.ofNat 6 (h + 4))
  | 6 => .ADD .x2 .x2 .x3
  | _ => .ADD .x10 .x30 .x2

def hashSeqExpected (step10 j : Nat) : Instr :=
  match j % 3 with
  | 0 => .ADDI .x10 .x10 (BitVec.ofNat 12 step10)
  | 1 => .ADDI .x12 .x12 32
  | _ => .ECALL

/-- Height-1 node block over consecutive pair slots: scratch `[0, 32 n)`. -/
def l1Expected (j : Nat) : Instr :=
  if j = 0 then .ADDI .x12 .x0 0
  else if j = 1 then .ECALL
  else hashSeqExpected 416 (j - 2)

/-- One scratch reduction level `src → dst`. -/
def reduceExpected (src dst j : Nat) : Instr :=
  if j = 0 then .ADDI .x10 .x0 (BitVec.ofNat 12 src)
  else if j = 1 then .ADDI .x12 .x0 (BitVec.ofNat 12 dst)
  else if j = 2 then .ECALL
  else hashSeqExpected 64 (j - 3)

/-- Final root compression written straight into the record at `x15 + off`. -/
def finalExpected (src off j : Nat) : Instr :=
  if j = 0 then .ADDI .x10 .x0 (BitVec.ofNat 12 src)
  else if j = 1 then .ADDI .x12 .x15 (BitVec.ofNat 12 off)
  else .ECALL

def lowExpected (pc : Nat) : Instr :=
  if pc < 50 then lowAddrExpected 1 (pc - 42)
  else if pc = 50 then .ADDI .x12 .x15 48
  else if pc = 51 then .ECALL
  else if pc < 60 then lowAddrExpected 2 (pc - 52)
  else if pc < 65 then l1Expected (pc - 60)
  else if pc < 68 then finalExpected 0 80 (pc - 65)
  else if pc < 76 then lowAddrExpected 3 (pc - 68)
  else if pc < 87 then l1Expected (pc - 76)
  else if pc < 93 then reduceExpected 0 128 (pc - 87)
  else if pc < 96 then finalExpected 128 112 (pc - 93)
  else if pc < 104 then lowAddrExpected 4 (pc - 96)
  else if pc < 127 then l1Expected (pc - 104)
  else if pc < 139 then reduceExpected 0 256 (pc - 127)
  else if pc < 145 then reduceExpected 256 384 (pc - 139)
  else if pc < 148 then finalExpected 384 144 (pc - 145)
  else if pc < 156 then lowAddrExpected 5 (pc - 148)
  else if pc < 203 then l1Expected (pc - 156)
  else if pc < 227 then reduceExpected 0 512 (pc - 203)
  else if pc < 239 then reduceExpected 512 768 (pc - 227)
  else if pc < 245 then reduceExpected 768 896 (pc - 239)
  else finalExpected 896 176 (pc - 245)

def highSibExpected (h j : Nat) : Instr :=
  match j with
  | 0 => .SRLI .x1 .x20 (BitVec.ofNat 6 h)
  | 1 => .SLLI .x1 .x1 5
  | 2 => .XOR .x27 .x1 .x21
  | k => copy4Expected .x15 .x27 0 (16 + 32 * h) (k - 3)

def openHeadExpected (pc : Nat) : Instr :=
  match pc with
  | 0 => .ADDI .x9 .x12 0
  | 1 => .LUI .x28 131072
  | 2 => .ADD .x28 .x9 .x28
  | 3 => .ADDI .x18 .x13 0
  | 4 => .ADDI .x25 .x15 0
  | 5 => .LUI .x29 4096
  | 6 => .ADDI .x30 .x28 176
  | 7 => .ADDI .x21 .x9 32
  | 8 => .BEQ .x16 .x0 1556
  | 9 => .LD .x19 .x18 0
  | 10 => .SRLI .x1 .x19 1
  | 11 => .SLLI .x2 .x1 8
  | 12 => .SLLI .x3 .x1 7
  | 13 => .ADD .x2 .x2 .x3
  | 14 => .SLLI .x3 .x1 5
  | 15 => .ADD .x1 .x2 .x3
  | 16 => .ADD .x26 .x28 .x1
  | 17 => .ANDI .x1 .x19 1
  | 18 => .SUB .x3 .x0 .x1
  | 19 => .ANDI .x3 .x3 216
  | 20 => .ADD .x10 .x26 .x3
  | 21 => .ADDI .x11 .x0 200
  | 22 => .XORI .x12 .x3 16
  | 23 => .ADDI .x13 .x0 2
  | 24 => .ECALL
  | 25 => .XORI .x1 .x1 1
  | 26 => .SLLI .x1 .x1 5
  | 27 => .ADD .x27 .x26 .x1
  | 28 => .LD .x1 .x0 200
  | 29 => .SD .x15 .x1 0
  | 30 => .LD .x1 .x0 208
  | 31 => .SD .x15 .x1 8
  | 32 => .LD .x1 .x27 176
  | 33 => .SD .x15 .x1 16
  | 34 => .LD .x1 .x27 184
  | 35 => .SD .x15 .x1 24
  | 36 => .LD .x1 .x27 192
  | 37 => .SD .x15 .x1 32
  | 38 => .LD .x1 .x27 200
  | 39 => .SD .x15 .x1 40
  | 40 => .ADDI .x11 .x0 64
  | _ => .ADDI .x13 .x0 0

/-- `x27 := x9 + 2048` (heap node 64). -/
def layerBaseExpected (j : Nat) : Instr :=
  if j = 0 then .ADDI .x27 .x9 2047 else .ADDI .x27 .x27 1

/-- 256 doubleword copies `x1 := [x27 + 8w]; [x15 + 8w] := x1`. -/
def layerCopyExpected (j : Nat) : Instr :=
  if j % 2 = 0 then .LD .x1 .x27 (BitVec.ofNat 12 (8 * (j / 2)))
  else .SD .x15 .x1 (BitVec.ofNat 12 (8 * (j / 2)))

/-- c2 exit (`pc = 1953..2005`): for `k = 128` mark covered height-17 groups, list the slot-16
addresses of non-first records and write each uncovered layer node into the next listed slot;
otherwise rejoin the layer-copy exit at `398`. -/
def c2OpenExpected (k : Nat) : Instr :=
  match k with
  | 0 => .SUB .x3 .x15 .x25  -- w1953
  | 1 => .ADDI .x4 .x0 35  -- w1954
  | 2 => .SLLI .x4 .x4 11  -- w1955
  | 3 => .BNE .x3 .x4 192  -- w1956
  | 4 => .LUI .x7 32  -- w1957
  | 5 => .ADD .x7 .x7 .x25  -- w1958
  | 6 => .ADDI .x6 .x7 0  -- w1959
  | 7 => .ADDI .x8 .x7 1024  -- w1960
  | 8 => .SD .x6 .x0 0  -- w1961
  | 9 => .SD .x6 .x0 1024  -- w1962
  | 10 => .ADDI .x6 .x6 8  -- w1963
  | 11 => .BNE .x6 .x8 8180  -- w1964
  | 12 => .ADDI .x14 .x18 3072  -- w1965
  | 13 => .ADDI .x17 .x0 4095  -- w1966
  | 14 => .ADDI .x22 .x7 1024  -- w1967
  | 15 => .ADDI .x23 .x25 528  -- w1968
  | 16 => .ADDI .x24 .x14 1024  -- w1969
  | 17 => .ADDI .x31 .x0 1  -- w1970
  | 18 => .LD .x1 .x14 0  -- w1971
  | 19 => .SRLI .x1 .x1 17  -- w1972
  | 20 => .SLLI .x2 .x1 3  -- w1973
  | 21 => .ADD .x2 .x2 .x7  -- w1974
  | 22 => .SD .x2 .x31 0  -- w1975
  | 23 => .BNE .x1 .x17 12  -- w1976
  | 24 => .SD .x22 .x23 0  -- w1977
  | 25 => .ADDI .x22 .x22 8  -- w1978
  | 26 => .ADDI .x17 .x1 0  -- w1979
  | 27 => .ADDI .x23 .x23 560  -- w1980
  | 28 => .ADDI .x14 .x14 8  -- w1981
  | 29 => .BNE .x14 .x24 8148  -- w1982
  | 30 => .ADDI .x6 .x7 0  -- w1983
  | 31 => .ADDI .x22 .x7 1024  -- w1984
  | 32 => .ADDI .x24 .x9 2047  -- w1985
  | 33 => .ADDI .x24 .x24 2047  -- w1986
  | 34 => .ADDI .x24 .x24 2  -- w1987
  | 35 => .LD .x1 .x6 0  -- w1988
  | 36 => .BNE .x1 .x0 44  -- w1989
  | 37 => .LD .x2 .x22 0  -- w1990
  | 38 => .ADDI .x22 .x22 8  -- w1991
  | 39 => .LD .x1 .x24 0  -- w1992
  | 40 => .SD .x2 .x1 0  -- w1993
  | 41 => .LD .x1 .x24 8  -- w1994
  | 42 => .SD .x2 .x1 8  -- w1995
  | 43 => .LD .x1 .x24 16  -- w1996
  | 44 => .SD .x2 .x1 16  -- w1997
  | 45 => .LD .x1 .x24 24  -- w1998
  | 46 => .SD .x2 .x1 24  -- w1999
  | 47 => .ADDI .x6 .x6 8  -- w2000
  | 48 => .ADDI .x24 .x24 32  -- w2001
  | 49 => .BNE .x6 .x8 8136  -- w2002
  | 50 => .JAL .x0 2096936  -- w2003
  | 51 => .SUB .x3 .x15 .x25  -- w2004
  | _ => .JAL .x0 2090724  -- w2005

def openExpected (pc : Nat) : Instr :=
  if pc < 42 then openHeadExpected pc
  else if pc < 248 then lowExpected pc
  else if pc = 248 then .ADD .x20 .x29 .x19
  else if pc < 370 then
    highSibExpected (6 + (pc - 249) / 11) ((pc - 249) % 11)
  else if pc < 374 then
    match pc - 370 with
    | 0 => .ADDI .x15 .x15 560
    | 1 => .ADDI .x18 .x18 8
    | 2 => .ADDI .x16 .x16 (BitVec.ofNat 12 4095)
    | _ => .JAL .x0 (BitVec.ofNat 21 (2^21 - 1460))
  else if pc < 397 then .ADDI .x0 .x0 0
  else if pc < 401 then
    match pc - 397 with
    | 0 => .JAL .x0 6224
    | 1 => .ADDI .x27 .x9 2047
    | 2 => .ADDI .x27 .x27 2047
    | _ => .ADDI .x27 .x27 2
  else if pc < 913 then layerCopyExpected (pc - 401)
  else if pc < 917 then
    match pc - 913 with
    | 0 => .ADDI .x27 .x27 2047
    | 1 => .ADDI .x27 .x27 1
    | 2 => .ADDI .x15 .x15 2047
    | _ => .ADDI .x15 .x15 1
  else if pc < 1429 then layerCopyExpected (pc - 917)
  else if pc < 1435 then
    match pc - 1429 with
    | 0 => .ADDI .x15 .x15 2047
    | 1 => .ADDI .x15 .x15 1
    | 2 => .ADDI .x2 .x0 560
    | 3 => .BNE .x3 .x2 2068
    | 4 => .ADDI .x27 .x9 2047
    | _ => .ADDI .x27 .x27 1
  else if pc < 1947 then layerCopyExpected (pc - 1435)
  else if pc < 1953 then
    match pc - 1947 with
    | 0 => .ADDI .x15 .x15 2047
    | 1 => .ADDI .x15 .x15 1
    | 2 => .SUB .x11 .x15 .x25
    | 3 => .ADDI .x5 .x0 1
    | 4 => .ADDI .x10 .x0 0
    | _ => .ECALL
  else c2OpenExpected (pc - 1953)

private def openCheckRange (lo hi : Nat) : Bool :=
  (List.range' lo (hi - lo)).all fun pc =>
    decide (instrOfPacked Artifact.openingCode pc = some (openExpected pc))

private theorem open_ok_0 : openCheckRange 0 100 = true := by decide +kernel
private theorem open_ok_1 : openCheckRange 100 200 = true := by decide +kernel
private theorem open_ok_2 : openCheckRange 200 300 = true := by decide +kernel
private theorem open_ok_3 : openCheckRange 300 400 = true := by decide +kernel
private theorem open_ok_4 : openCheckRange 400 500 = true := by decide +kernel
private theorem open_ok_5 : openCheckRange 500 600 = true := by decide +kernel
private theorem open_ok_6 : openCheckRange 600 700 = true := by decide +kernel
private theorem open_ok_7 : openCheckRange 700 800 = true := by decide +kernel
private theorem open_ok_8 : openCheckRange 800 900 = true := by decide +kernel
private theorem open_ok_9 : openCheckRange 900 1000 = true := by decide +kernel
private theorem open_ok_10 : openCheckRange 1000 1100 = true := by decide +kernel
private theorem open_ok_11 : openCheckRange 1100 1200 = true := by decide +kernel
private theorem open_ok_12 : openCheckRange 1200 1300 = true := by decide +kernel
private theorem open_ok_13 : openCheckRange 1300 1400 = true := by decide +kernel
private theorem open_ok_14 : openCheckRange 1400 1500 = true := by decide +kernel
private theorem open_ok_15 : openCheckRange 1500 1600 = true := by decide +kernel
private theorem open_ok_16 : openCheckRange 1600 1700 = true := by decide +kernel
private theorem open_ok_17 : openCheckRange 1700 1800 = true := by decide +kernel
private theorem open_ok_18 : openCheckRange 1800 1900 = true := by decide +kernel
private theorem open_ok_19 : openCheckRange 1900 2006 = true := by decide +kernel

theorem open_code_eq (pc : Nat) (hlt : pc < 2006) :
    instrOfPacked Artifact.openingCode pc = some (openExpected pc) := by
  have hmem : ∀ lo hi, openCheckRange lo hi = true → lo ≤ pc → pc < hi →
      instrOfPacked Artifact.openingCode pc = some (openExpected pc) := by
    intro lo hi h hlo hhi
    exact of_decide_eq_true (List.all_eq_true.mp h pc (List.mem_range'.mpr ⟨pc - lo, by omega, by omega⟩))
  by_cases h0 : pc < 100
  · exact hmem 0 100 open_ok_0 (by omega) h0
  by_cases h1 : pc < 200
  · exact hmem 100 200 open_ok_1 (by omega) h1
  by_cases h2 : pc < 300
  · exact hmem 200 300 open_ok_2 (by omega) h2
  by_cases h3 : pc < 400
  · exact hmem 300 400 open_ok_3 (by omega) h3
  by_cases h4 : pc < 500
  · exact hmem 400 500 open_ok_4 (by omega) h4
  by_cases h5 : pc < 600
  · exact hmem 500 600 open_ok_5 (by omega) h5
  by_cases h6 : pc < 700
  · exact hmem 600 700 open_ok_6 (by omega) h6
  by_cases h7 : pc < 800
  · exact hmem 700 800 open_ok_7 (by omega) h7
  by_cases h8 : pc < 900
  · exact hmem 800 900 open_ok_8 (by omega) h8
  by_cases h9 : pc < 1000
  · exact hmem 900 1000 open_ok_9 (by omega) h9
  by_cases h10 : pc < 1100
  · exact hmem 1000 1100 open_ok_10 (by omega) h10
  by_cases h11 : pc < 1200
  · exact hmem 1100 1200 open_ok_11 (by omega) h11
  by_cases h12 : pc < 1300
  · exact hmem 1200 1300 open_ok_12 (by omega) h12
  by_cases h13 : pc < 1400
  · exact hmem 1300 1400 open_ok_13 (by omega) h13
  by_cases h14 : pc < 1500
  · exact hmem 1400 1500 open_ok_14 (by omega) h14
  by_cases h15 : pc < 1600
  · exact hmem 1500 1600 open_ok_15 (by omega) h15
  by_cases h16 : pc < 1700
  · exact hmem 1600 1700 open_ok_16 (by omega) h16
  by_cases h17 : pc < 1800
  · exact hmem 1700 1800 open_ok_17 (by omega) h17
  by_cases h18 : pc < 1900
  · exact hmem 1800 1900 open_ok_18 (by omega) h18
  exact hmem 1900 2006 open_ok_19 (by omega) hlt

theorem fetch_open {s : MachineState} {pc : Nat}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 2006) :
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

theorem openExpected_ge258 {p : Nat} (hlo : 249 ≤ p) (hhi : p < 370) :
    openExpected p = highSibExpected (6 + (p - 249) / 11) ((p - 249) % 11) := by
  unfold openExpected
  rw [if_neg (show ¬ p < 42 by omega), if_neg (show ¬ p < 248 by omega),
    if_neg (show ¬ p = 248 by omega), if_pos hhi]

theorem openExpected_low {p : Nat} (hlo : 42 ≤ p) (hhi : p < 248) :
    openExpected p = lowExpected p := by
  unfold openExpected
  rw [if_neg (show ¬ p < 42 by omega), if_pos hhi]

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

theorem xor1_cases (x : Nat) :
    (x % 2 = 0 ∧ x ^^^ 1 = x + 1) ∨ (x % 2 = 1 ∧ x ^^^ 1 = x - 1) := by
  rcases Nat.even_or_odd x with e | o
  · exact Or.inl ⟨Nat.even_iff.mp e, Nat.xor_one_of_even e⟩
  · exact Or.inr ⟨Nat.odd_iff.mp o, Nat.xor_one_of_odd o⟩

theorem xor1_le (x : Nat) : x ^^^ 1 ≤ x + 1 := by
  rcases xor1_cases x with ⟨_, hx⟩ | ⟨_, hx⟩ <;> omega

theorem low_sib_bound (idx h : Nat) (hidx : idx < 16777216) (h1 : 1 ≤ h) (h5 : h ≤ 5) :
    2 ^ (h - 1) * ((idx / 2 ^ h) ^^^ 1) < 8388608 := by
  rcases xor1_cases (idx / 2 ^ h) with ⟨he, hx⟩ | ⟨he, hx⟩ <;> rw [hx] <;>
    interval_cases h <;> (try simp only [Nat.reduceSub, Nat.reducePow] at he ⊢) <;> omega

theorem low_addr_sum (h v : Nat) (h1 : 1 ≤ h) :
    v * 2 ^ (h + 7) + v * 2 ^ (h + 6) + v * 2 ^ (h + 4) = 416 * (2 ^ (h - 1) * v) := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  rw [show k + 1 + 7 = k + 8 by omega, show k + 1 + 6 = k + 7 by omega,
    show k + 1 + 4 = k + 5 by omega, Nat.add_sub_cancel, pow_add, pow_add, pow_add]
  ring

/-! ### Lane 07 opener trim lemmas -/

/-- `SUB x3, x0, x1; ANDI x3, x3, 200` selects `200 * par` for a parity bit. -/
theorem sel200_word (par : Nat) (hp : par < 2) :
    ((0 : BitVec 64) - BitVec.ofNat 64 par) &&& signExtend12 (200 : BitVec 12) =
      BitVec.ofNat 64 (200 * par) := by
  interval_cases par <;> decide

/-- `SUB x3, x0, x1; ANDI x3, x3, 216` selects `216 * par` for a parity bit. -/
theorem sel216_word (par : Nat) (hp : par < 2) :
    ((0 : BitVec 64) - BitVec.ofNat 64 par) &&& signExtend12 (216 : BitVec 12) =
      BitVec.ofNat 64 (216 * par) := by
  interval_cases par <;> decide

/-- `XORI x12, x3, 16` on `x3 = 216 * par` gives the inverse-output buffer `16 + 184 * par`
(lane C pair-merged salt: the salt field lands at scratch `200` for both parities). -/
theorem selXor16_word (par : Nat) (hp : par < 2) :
    BitVec.ofNat 64 (216 * par) ^^^ signExtend12 (16 : BitVec 12) =
      BitVec.ofNat 64 (16 + 184 * par) := by
  interval_cases par <;> decide

/-- Flipping bit 5 and setting bit 33 by one `XOR` with `trapdoor + 32 = 2^33 + 32`. -/
theorem sib_xor_nat (q : Nat) (hq : q < 2 ^ 25) :
    (q * 2 ^ 5) ^^^ 8589934624 = 8589934592 + 32 * (q ^^^ 1) := by
  have h1 : (q ^^^ 1) <<< 5 = q <<< 5 ^^^ 1 <<< 5 := Nat.shiftLeft_xor_distrib
  simp only [Nat.shiftLeft_eq] at h1
  have hd : ((q * 2 ^ 5) ^^^ 8589934624) / 2 ^ 33 = 1 := by
    rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt (by omega)] <;> norm_num
  have hm : ((q * 2 ^ 5) ^^^ 8589934624) % 2 ^ 33 = (q * 2 ^ 5) ^^^ 32 := by
    rw [Nat.xor_mod_two_pow, Nat.mod_eq_of_lt (by omega)] <;> norm_num
  have h2 := Nat.div_add_mod ((q * 2 ^ 5) ^^^ 8589934624) (2 ^ 33)
  rw [hd, hm] at h2
  norm_num at h1 h2 ⊢ <;> omega

theorem sib_xor_word (q : Nat) (hq : q < 2 ^ 25) :
    BitVec.ofNat 64 (q * 2 ^ 5) ^^^ BitVec.ofNat 64 8589934624 =
      BitVec.ofNat 64 (8589934592 + 32 * (q ^^^ 1)) := by
  have hx : q ^^^ 1 < 2 ^ 25 := Nat.xor_lt_two_pow hq (by norm_num)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, word_toNat_of_lt _ (by omega), word_toNat_of_lt _ (by norm_num),
    sib_xor_nat q hq, word_toNat_of_lt _ (by omega)]

end Wave1B

