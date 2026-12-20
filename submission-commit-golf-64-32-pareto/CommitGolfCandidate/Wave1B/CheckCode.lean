import CommitGolfCandidate.Wave1B.OpenCode

/-! # Wave 1B checker machine code specification and verification

Verifies all 1,018 words of `Artifact.submission.image .check` against `checkExpected`
in 11 chunks via `decide +kernel`, and provides `fetch_check` plus path-loop periodicity
lemmas for `CheckExec`. -/

namespace Wave1B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open GradedParent GradedParent.C18Machine
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open GradedTwoPermutation.Sampling.Wave1B
open C19B C20A

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4800000

abbrev checkImg : Image := Artifact.submission.image .check

/-! ### Checker machine code table (1,018 instructions) -/

def checkHeadExpected (pc : Nat) : Instr :=
  match pc with
  | 0 => .SLLI .x1 .x16 9
  | 1 => .SLLI .x2 .x16 6
  | 2 => .ADD .x1 .x1 .x2
  | 3 => .SLLI .x2 .x16 4
  | 4 => .ADD .x1 .x1 .x2
  | 5 => .ADDI .x2 .x17 (BitVec.ofNat 12 2048)
  | 6 => .BNE .x2 .x1 4036
  | 7 => .ADDI .x20 .x13 0
  | 8 => .ADDI .x21 .x14 0
  | 9 => .ADDI .x22 .x15 0
  | 10 => .ADDI .x23 .x11 0
  | 11 => .LUI .x29 4096
  | 12 => .ADD .x24 .x15 .x1
  | 13 => .BEQ .x16 .x0 3180
  | 14 => .LD .x19 .x20 0
  | 15 => .BLTU .x19 .x29 8
  | 16 => .JAL .x0 3996
  | 17 => .ADDI .x10 .x21 0
  | 18 => .ADDI .x11 .x0 64
  | 19 => .ADDI .x12 .x0 248
  | 20 => .ADDI .x13 .x0 0
  | 21 => .ECALL
  | _ => .ECALL

def checkMidExpected (k : Nat) : Instr :=
  match k with
  | 0 => .ADDI .x10 .x21 192
  | 1 => .ADDI .x12 .x0 408
  | 2 => .ECALL
  | 3 => .SRLI .x1 .x19 12
  | 4 => .SH .x0 .x1 278
  | 5 => .SLLI .x1 .x19 52
  | 6 => .SRLI .x2 .x1 53
  | 7 => .SLLI .x3 .x2 8
  | 8 => .SLLI .x4 .x2 7
  | 9 => .ADD .x3 .x3 .x4
  | 10 => .SLLI .x4 .x2 5
  | 11 => .ADD .x2 .x3 .x4
  | 12 => .ANDI .x1 .x19 1
  | 13 => .SLLI .x3 .x1 7
  | 14 => .SLLI .x4 .x1 6
  | 15 => .ADD .x3 .x3 .x4
  | 16 => .SLLI .x4 .x1 3
  | 17 => .ADD .x3 .x3 .x4
  | 18 => .ADD .x2 .x2 .x3
  | 19 => .SH .x0 .x2 438
  | 20 => .LD .x1 .x22 0
  | 21 => .SD .x0 .x1 440
  | 22 => .LD .x1 .x22 8
  | 23 => .SD .x0 .x1 448
  | 24 => .ADDI .x22 .x22 16
  | 25 => .LD .x28 .x0 248
  | 26 => .ADDI .x10 .x0 256
  | 27 => .ADDI .x11 .x0 200
  | 28 => .ADDI .x12 .x0 512
  | 29 => .ADDI .x13 .x0 1
  | 30 => .ECALL
  | 31 => .ANDI .x1 .x19 1
  | 32 => .XORI .x1 .x1 1
  | 33 => .SLLI .x2 .x1 7
  | 34 => .SLLI .x3 .x1 5
  | 35 => .ADD .x2 .x2 .x3
  | 36 => .SLLI .x3 .x1 3
  | 37 => .ADD .x2 .x2 .x3
  | 38 => .ADDI .x2 .x2 512
  | 39 => .LD .x3 .x2 0
  | 40 => .XOR .x3 .x3 .x28
  | 41 => .SD .x0 .x3 64
  | 42 => .LD .x3 .x2 8
  | 43 => .SD .x0 .x3 72
  | 44 => .LD .x3 .x2 16
  | 45 => .SD .x0 .x3 80
  | 46 => .LD .x3 .x2 24
  | 47 => .SD .x0 .x3 88
  | 48 => .ADDI .x10 .x0 0
  | 49 => .ADDI .x11 .x0 64
  | 50 => .ADDI .x12 .x0 64
  | _ => .ADDI .x13 .x0 0

def checkPathTailExpected (j : Nat) : Instr :=
  if j = 0 then .BNE .x1 .x0 72
  else if j < 9 then copy4Expected .x0 .x0 64 0 (j - 1)
  else if j < 17 then copy4Expected .x0 .x22 0 32 (j - 9)
  else if j = 17 then .JAL .x0 68
  else if j < 26 then copy4Expected .x0 .x22 0 0 (j - 18)
  else if j < 34 then copy4Expected .x0 .x0 64 32 (j - 26)
  else if j = 34 then .ECALL
  else .ADDI .x22 .x22 32

def checkPathExpected (h j : Nat) : Instr :=
  if h = 0 then
    if j = 0 then .ANDI .x1 .x19 1
    else checkPathTailExpected (j - 1)
  else
    match j with
    | 0 => .SRLI .x1 .x19 (BitVec.ofNat 6 h)
    | 1 => .ANDI .x1 .x1 1
    | k => checkPathTailExpected (k - 2)

def checkTailExpected (k : Nat) : Instr :=
  if k < 3 then
    match k with
    | 0 => .SRLI .x3 .x19 18
    | 1 => .SLLI .x3 .x3 5
    | _ => .ADD .x3 .x3 .x24
  else if k < 15 then
    let q := (k - 3) / 3
    match (k - 3) % 3 with
    | 0 => .LD .x1 .x0 (BitVec.ofNat 12 (64 + 8 * q))
    | 1 => .LD .x2 .x3 (BitVec.ofNat 12 (8 * q))
    | _ => .BNE .x1 .x2 (BitVec.ofNat 13 (884 - 12 * q))
  else
    match k - 15 with
    | 0 => .ADDI .x20 .x20 8
    | 1 => .ADDI .x21 .x21 256
    | 2 => .ADDI .x16 .x16 (BitVec.ofNat 12 4095)
    | 3 => .JAL .x0 (BitVec.ofNat 21 (2^21 - 3176))
    | 4 => .BEQ .x24 .x15 816
    | 5 => .ADDI .x11 .x0 64
    | _ => .ADDI .x13 .x0 0

/-- Slot index of reduction instruction `j` (`0 ≤ j < 93`) within its stage. -/
def redSlot (j : Nat) : Nat :=
  if j < 48 then j / 3 else if j < 72 then (j - 48) / 3 else if j < 84 then (j - 72) / 3
  else if j < 90 then (j - 84) / 3 else (j - 90) / 3

def layerExpected (j : Nat) : Instr :=
  if j < 96 then
    match j % 3 with
    | 0 => .ADDI .x10 .x24 (BitVec.ofNat 12 (64 * (j / 3)))
    | 1 => .ADDI .x12 .x0 (BitVec.ofNat 12 (1024 + 32 * (j / 3)))
    | _ => .ECALL
  else
    match (j - 96) % 3 with
    | 0 => .ADDI .x10 .x0 (BitVec.ofNat 12 (1024 + 64 * redSlot (j - 96)))
    | 1 => .ADDI .x12 .x0 (BitVec.ofNat 12 (1024 + 32 * redSlot (j - 96)))
    | _ => .ECALL

def checkFinalExpected (k : Nat) : Instr :=
  if k < 12 then
    let q := k / 3
    match k % 3 with
    | 0 => .LD .x1 .x0 (BitVec.ofNat 12 (1024 + 8 * q))
    | 1 => .LD .x2 .x23 (BitVec.ofNat 12 (8 * q))
    | _ => .BNE .x1 .x2 (BitVec.ofNat 13 (52 - 12 * q))
  else
    match k - 12 with
    | 0 => .ADDI .x5 .x0 1
    | 1 => .ADDI .x10 .x0 0
    | 2 => .ECALL
    | 3 => .ADDI .x5 .x0 1
    | 4 => .ADDI .x10 .x0 1
    | _ => .ECALL

def checkExpected (pc : Nat) : Instr :=
  if pc < 22 then checkHeadExpected pc
  else if pc < 54 then
    let q := (pc - 22) / 2
    if (pc - 22) % 2 = 0 then .LD .x1 .x21 (BitVec.ofNat 12 (64 + 8 * q))
    else .SD .x0 .x1 (BitVec.ofNat 12 (280 + 8 * q))
  else if pc < 106 then checkMidExpected (pc - 54)
  else if pc < 143 then checkPathExpected 0 (pc - 106)
  else if pc < 789 then
    checkPathExpected (1 + (pc - 143) / 38) ((pc - 143) % 38)
  else if pc < 811 then checkTailExpected (pc - 789)
  else if pc < 1000 then layerExpected (pc - 811)
  else checkFinalExpected (pc - 1000)

private def checkRange (lo hi : Nat) : Bool :=
  (List.range' lo (hi - lo)).all fun pc =>
    decide (instrOfPacked Artifact.checkCode pc = some (checkExpected pc))

private theorem check_ok_0 : checkRange 0 100 = true := by decide +kernel
private theorem check_ok_1 : checkRange 100 200 = true := by decide +kernel
private theorem check_ok_2 : checkRange 200 300 = true := by decide +kernel
private theorem check_ok_3 : checkRange 300 400 = true := by decide +kernel
private theorem check_ok_4 : checkRange 400 500 = true := by decide +kernel
private theorem check_ok_5 : checkRange 500 600 = true := by decide +kernel
private theorem check_ok_6 : checkRange 600 700 = true := by decide +kernel
private theorem check_ok_7 : checkRange 700 800 = true := by decide +kernel
private theorem check_ok_8 : checkRange 800 900 = true := by decide +kernel
private theorem check_ok_9 : checkRange 900 1000 = true := by decide +kernel
private theorem check_ok_10 : checkRange 1000 1018 = true := by decide +kernel

theorem check_code_eq (pc : Nat) (hlt : pc < 1018) :
    instrOfPacked Artifact.checkCode pc = some (checkExpected pc) := by
  have hmem : ∀ lo hi, checkRange lo hi = true → lo ≤ pc → pc < hi →
      instrOfPacked Artifact.checkCode pc = some (checkExpected pc) := by
    intro lo hi h hlo hhi
    exact of_decide_eq_true (List.all_eq_true.mp h pc (List.mem_range'.mpr ⟨pc - lo, by omega, by omega⟩))
  by_cases h0 : pc < 100
  · exact hmem 0 100 check_ok_0 (by omega) h0
  · by_cases h1 : pc < 200
    · exact hmem 100 200 check_ok_1 (by omega) h1
    · by_cases h2 : pc < 300
      · exact hmem 200 300 check_ok_2 (by omega) h2
      · by_cases h3 : pc < 400
        · exact hmem 300 400 check_ok_3 (by omega) h3
        · by_cases h4 : pc < 500
          · exact hmem 400 500 check_ok_4 (by omega) h4
          · by_cases h5 : pc < 600
            · exact hmem 500 600 check_ok_5 (by omega) h5
            · by_cases h6 : pc < 700
              · exact hmem 600 700 check_ok_6 (by omega) h6
              · by_cases h7 : pc < 800
                · exact hmem 700 800 check_ok_7 (by omega) h7
                · by_cases h8 : pc < 900
                  · exact hmem 800 900 check_ok_8 (by omega) h8
                  · by_cases h9 : pc < 1000
                    · exact hmem 900 1000 check_ok_9 (by omega) h9
                    · exact hmem 1000 1018 check_ok_10 (by omega) hlt

theorem fetch_check {s : MachineState} {pc : Nat}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 1018) :
    fetch checkImg s = some (.base (checkExpected pc)) := by
  have heq := check_code_eq pc hlt
  unfold instrOfPacked at heq
  cases hd : decodeInstruction (packedWord Artifact.checkCode pc) with
  | none => simp [hd] at heq
  | some ins =>
    cases ins with
    | base b =>
      simp only [hd, Option.some.injEq] at heq
      subst b
      exact fetch_packed Artifact.checkCode rfl hpc hlt (by decide) hd
    | word _ _ _ _ => simp [hd] at heq
    | sraiw _ _ _ => simp [hd] at heq

theorem checkExpected_path_ge1 {p : Nat} (hlo : 143 ≤ p) (hhi : p < 789) :
    checkExpected p = checkPathExpected (1 + (p - 143) / 38) ((p - 143) % 38) := by
  unfold checkExpected
  split_ifs <;> first | rfl | omega

end Wave1B
