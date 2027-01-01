import CommitGolfCandidate.W64C7CommonCode
import CommitGolfCandidate.W64C7OpeningStream

/-! # Decoded `W64-C7+d14+d8` `check` patch (`ch[1224..1918]` + 8 patched base words) -/
namespace CommitGolfCandidate.W64C7.CheckCode
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open TwoPermutationPrototype.Grouped (wordPC)
open CommitGolfCandidate.W64C7.OpenStream (checkDec)

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
attribute [local irreducible] ArtifactEncoding.decode

abbrev cimg : Image := Artifact.submission.image .check

def cword (w : Nat) : BitVec 32 :=
  if h : w < 1919 then Artifact.checkCode.get 32 ⟨w, h⟩ else 0

theorem fetch_from_slice (start : Nat) (ops : List Instr)
    (hfit : start + ops.length ≤ 1919)
    (hdec : checkDec ((List.range ops.length).map (fun j => cword (start + j))) ops = true)
    (j : Nat) (hj : j < ops.length) (s : MachineState) (pc : s.pc = wordPC (start + j)) :
    fetch cimg s = some (.base (ops.getD j .EBREAK)) := by
  have hb : start + j < 1919 := by omega
  rw [W64C7.Code.fetched cimg Artifact.checkCode rfl s (start + j) hb (by omega) pc]
  have aux : ∀ (ws : List (BitVec 32)) (os : List Instr) (k : Nat),
      checkDec ws os = true → k < os.length →
      TwoPermutationPrototype.RV64.Manifest.decodeBase (ws.getD k 0) = some (os.getD k .EBREAK) := by
    intro ws os k h hk
    induction ws generalizing os k with
    | nil => cases os <;> simp [checkDec] at h hk
    | cons w ws ih =>
      cases os with
      | nil => simp [checkDec] at h
      | cons op os =>
        simp only [checkDec] at h
        cases hd : TwoPermutationPrototype.RV64.Manifest.decodeBase w with
        | none => simp [hd] at h
        | some op' =>
          simp only [hd, Bool.and_eq_true, decide_eq_true_eq] at h
          cases k with
          | zero => simpa [h.1] using hd
          | succ k => exact ih os k h.2 (by simpa using hk)
  have hlen : ((List.range ops.length).map (fun j => cword (start + j))).length = ops.length := by simp
  have hget := aux _ ops j hdec hj
  have hw : ((List.range ops.length).map (fun j => cword (start + j))).getD j 0 = cword (start + j) := by
    rw [List.getD_eq_getElem _ _ (by omega)]; simp [hj]
  rw [hw] at hget
  dsimp only [cword] at hget; rw [dif_pos hb] at hget
  unfold TwoPermutationPrototype.RV64.Manifest.decodeBase at hget
  cases eq : decodeInstruction (Artifact.checkCode.get 32 ⟨start + j, hb⟩) with
  | none => rw [eq] at hget; cases hget
  | some op => cases op <;> simp_all

def readBitsInstrs : List Instr := [
  .LUI .x30 (BitVec.ofNat 20 86), .LD .x28 .x30 (BitVec.ofNat 12 8), .LD .x29 .x30 (BitVec.ofNat 12 16), .ADD .x10 .x29 .x14,
  .SD .x30 .x10 (BitVec.ofNat 12 16), .ADDI .x12 .x10 (BitVec.ofNat 12 7), .SRLI .x12 .x12 (BitVec.ofNat 6 3), .ADD .x12 .x28 .x12,
  .ADD .x7 .x15 .x17, .BLTU .x7 .x12 (BitVec.ofNat 13 244), .SRLI .x10 .x29 (BitVec.ofNat 6 3), .ADD .x10 .x28 .x10,
  .ADDI .x31 .x0 (BitVec.ofNat 12 0), .ADDI .x28 .x10 (BitVec.ofNat 12 0), .BGEU .x28 .x7 (BitVec.ofNat 13 16), .LBU .x28 .x28 (BitVec.ofNat 12 0),
  .SLLI .x28 .x28 (BitVec.ofNat 6 0), .OR .x31 .x31 .x28, .ADDI .x28 .x10 (BitVec.ofNat 12 1), .BGEU .x28 .x7 (BitVec.ofNat 13 16),
  .LBU .x28 .x28 (BitVec.ofNat 12 0), .SLLI .x28 .x28 (BitVec.ofNat 6 8), .OR .x31 .x31 .x28, .ADDI .x28 .x10 (BitVec.ofNat 12 2),
  .BGEU .x28 .x7 (BitVec.ofNat 13 16), .LBU .x28 .x28 (BitVec.ofNat 12 0), .SLLI .x28 .x28 (BitVec.ofNat 6 16), .OR .x31 .x31 .x28,
  .ADDI .x28 .x10 (BitVec.ofNat 12 3), .BGEU .x28 .x7 (BitVec.ofNat 13 16), .LBU .x28 .x28 (BitVec.ofNat 12 0), .SLLI .x28 .x28 (BitVec.ofNat 6 24),
  .OR .x31 .x31 .x28, .ADDI .x28 .x10 (BitVec.ofNat 12 4), .BGEU .x28 .x7 (BitVec.ofNat 13 16), .LBU .x28 .x28 (BitVec.ofNat 12 0),
  .SLLI .x28 .x28 (BitVec.ofNat 6 32), .OR .x31 .x31 .x28, .ADDI .x28 .x10 (BitVec.ofNat 12 5), .BGEU .x28 .x7 (BitVec.ofNat 13 16),
  .LBU .x28 .x28 (BitVec.ofNat 12 0), .SLLI .x28 .x28 (BitVec.ofNat 6 40), .OR .x31 .x31 .x28, .ADDI .x28 .x10 (BitVec.ofNat 12 6),
  .BGEU .x28 .x7 (BitVec.ofNat 13 16), .LBU .x28 .x28 (BitVec.ofNat 12 0), .SLLI .x28 .x28 (BitVec.ofNat 6 48), .OR .x31 .x31 .x28,
  .ADDI .x28 .x10 (BitVec.ofNat 12 7), .BGEU .x28 .x7 (BitVec.ofNat 13 16), .LBU .x28 .x28 (BitVec.ofNat 12 0), .SLLI .x28 .x28 (BitVec.ofNat 6 56),
  .OR .x31 .x31 .x28, .ANDI .x28 .x29 (BitVec.ofNat 12 7), .SRL .x31 .x31 .x28, .ADD .x12 .x28 .x14,
  .ADDI .x29 .x0 (BitVec.ofNat 12 64), .BGEU .x29 .x12 (BitVec.ofNat 13 28), .ADDI .x12 .x10 (BitVec.ofNat 12 8), .BGEU .x12 .x7 (BitVec.ofNat 13 20),
  .LBU .x12 .x12 (BitVec.ofNat 12 0), .SUB .x28 .x29 .x28, .SLL .x12 .x12 .x28, .OR .x31 .x31 .x12,
  .ADDI .x29 .x0 (BitVec.ofNat 12 64), .BEQ .x14 .x29 (BitVec.ofNat 13 16), .SUB .x28 .x29 .x14, .SLL .x31 .x31 .x28,
  .SRL .x31 .x31 .x28, .JALR .x0 .x1 (BitVec.ofNat 12 0)
]
theorem readBitsInstrs_len : readBitsInstrs.length = 70 := rfl
theorem readBitsInstrs_dec : checkDec ((List.range 70).map (fun j => cword (1224 + j))) readBitsInstrs = true := by decide +kernel
theorem fetch_readBitsInstrs (j : Nat) (hj : j < 70) (s : MachineState) (pc : s.pc = wordPC (1224 + j)) :
    fetch cimg s = some (.base (readBitsInstrs.getD j .EBREAK)) :=
  fetch_from_slice 1224 readBitsInstrs (by simp [readBitsInstrs_len]) readBitsInstrs_dec j (by rw [readBitsInstrs_len]; exact hj) s pc

def rejectInstrs : List Instr := [
  .ADDI .x5 .x0 (BitVec.ofNat 12 1), .ADDI .x10 .x0 (BitVec.ofNat 12 1), .ECALL
]
theorem rejectInstrs_len : rejectInstrs.length = 3 := rfl
theorem rejectInstrs_dec : checkDec ((List.range 3).map (fun j => cword (1294 + j))) rejectInstrs = true := by decide +kernel
theorem fetch_rejectInstrs (j : Nat) (hj : j < 3) (s : MachineState) (pc : s.pc = wordPC (1294 + j)) :
    fetch cimg s = some (.base (rejectInstrs.getD j .EBREAK)) :=
  fetch_from_slice 1294 rejectInstrs (by simp [rejectInstrs_len]) rejectInstrs_dec j (by rw [rejectInstrs_len]; exact hj) s pc

def skipL2Instrs : List Instr := [
  .LUI .x30 (BitVec.ofNat 20 86), .SD .x30 .x15 (BitVec.ofNat 12 0), .ADDI .x7 .x0 (BitVec.ofNat 12 488), .MUL .x7 .x7 .x16,
  .ADD .x7 .x15 .x7, .SD .x30 .x7 (BitVec.ofNat 12 8), .SD .x30 .x0 (BitVec.ofNat 12 16), .ADDI .x6 .x0 (BitVec.ofNat 12 488),
  .JAL .x0 (BitVec.ofNat 21 2091936)
]
theorem skipL2Instrs_len : skipL2Instrs.length = 9 := rfl
theorem skipL2Instrs_dec : checkDec ((List.range 9).map (fun j => cword (1297 + j))) skipL2Instrs = true := by decide +kernel
theorem fetch_skipL2Instrs (j : Nat) (hj : j < 9) (s : MachineState) (pc : s.pc = wordPC (1297 + j)) :
    fetch cimg s = some (.base (skipL2Instrs.getD j .EBREAK)) :=
  fetch_from_slice 1297 skipL2Instrs (by simp [skipL2Instrs_len]) skipL2Instrs_dec j (by rw [skipL2Instrs_len]; exact hj) s pc

def unpackRecInstrs : List Instr := [
  .LUI .x30 (BitVec.ofNat 20 86), .SD .x30 .x1 (BitVec.ofNat 12 24), .LD .x28 .x30 (BitVec.ofNat 12 0), .ADDI .x29 .x28 (BitVec.ofNat 12 488),
  .SD .x30 .x29 (BitVec.ofNat 12 0), .LUI .x21 (BitVec.ofNat 20 80), .LD .x31 .x28 (BitVec.ofNat 12 0), .SD .x21 .x31 (BitVec.ofNat 12 0),
  .LD .x31 .x28 (BitVec.ofNat 12 8), .SD .x21 .x31 (BitVec.ofNat 12 8), .LD .x31 .x28 (BitVec.ofNat 12 16), .SD .x21 .x31 (BitVec.ofNat 12 144),
  .LD .x31 .x28 (BitVec.ofNat 12 24), .SD .x21 .x31 (BitVec.ofNat 12 152), .LD .x31 .x28 (BitVec.ofNat 12 32), .SD .x21 .x31 (BitVec.ofNat 12 160),
  .LD .x31 .x28 (BitVec.ofNat 12 40), .SD .x21 .x31 (BitVec.ofNat 12 168), .LD .x31 .x28 (BitVec.ofNat 12 48), .SD .x21 .x31 (BitVec.ofNat 12 176),
  .LD .x31 .x28 (BitVec.ofNat 12 56), .SD .x21 .x31 (BitVec.ofNat 12 184), .LD .x31 .x28 (BitVec.ofNat 12 64), .SD .x21 .x31 (BitVec.ofNat 12 192),
  .LD .x6 .x8 (BitVec.ofNat 12 0), .ANDI .x6 .x6 (BitVec.ofNat 12 3), .ADDI .x7 .x0 (BitVec.ofNat 12 0), .BNE .x6 .x7 (BitVec.ofNat 13 136),
  .LD .x31 .x28 (BitVec.ofNat 12 104), .SD .x21 .x31 (BitVec.ofNat 12 16), .LD .x31 .x28 (BitVec.ofNat 12 112), .SD .x21 .x31 (BitVec.ofNat 12 24),
  .LD .x31 .x28 (BitVec.ofNat 12 120), .SD .x21 .x31 (BitVec.ofNat 12 32), .LD .x31 .x28 (BitVec.ofNat 12 128), .SD .x21 .x31 (BitVec.ofNat 12 40),
  .LD .x31 .x28 (BitVec.ofNat 12 136), .SD .x21 .x31 (BitVec.ofNat 12 48), .LD .x31 .x28 (BitVec.ofNat 12 144), .SD .x21 .x31 (BitVec.ofNat 12 56),
  .LD .x31 .x28 (BitVec.ofNat 12 152), .SD .x21 .x31 (BitVec.ofNat 12 64), .LD .x31 .x28 (BitVec.ofNat 12 160), .SD .x21 .x31 (BitVec.ofNat 12 72),
  .LD .x31 .x28 (BitVec.ofNat 12 168), .SD .x21 .x31 (BitVec.ofNat 12 80), .LD .x31 .x28 (BitVec.ofNat 12 176), .SD .x21 .x31 (BitVec.ofNat 12 88),
  .LD .x31 .x28 (BitVec.ofNat 12 184), .SD .x21 .x31 (BitVec.ofNat 12 96), .LD .x31 .x28 (BitVec.ofNat 12 192), .SD .x21 .x31 (BitVec.ofNat 12 104),
  .LD .x31 .x28 (BitVec.ofNat 12 72), .SD .x21 .x31 (BitVec.ofNat 12 112), .LD .x31 .x28 (BitVec.ofNat 12 80), .SD .x21 .x31 (BitVec.ofNat 12 120),
  .LD .x31 .x28 (BitVec.ofNat 12 88), .SD .x21 .x31 (BitVec.ofNat 12 128), .LD .x31 .x28 (BitVec.ofNat 12 96), .SD .x21 .x31 (BitVec.ofNat 12 136),
  .JAL .x0 (BitVec.ofNat 21 424), .ADDI .x7 .x0 (BitVec.ofNat 12 1), .BNE .x6 .x7 (BitVec.ofNat 13 136), .LD .x31 .x28 (BitVec.ofNat 12 72),
  .SD .x21 .x31 (BitVec.ofNat 12 16), .LD .x31 .x28 (BitVec.ofNat 12 80), .SD .x21 .x31 (BitVec.ofNat 12 24), .LD .x31 .x28 (BitVec.ofNat 12 88),
  .SD .x21 .x31 (BitVec.ofNat 12 32), .LD .x31 .x28 (BitVec.ofNat 12 96), .SD .x21 .x31 (BitVec.ofNat 12 40), .LD .x31 .x28 (BitVec.ofNat 12 168),
  .SD .x21 .x31 (BitVec.ofNat 12 48), .LD .x31 .x28 (BitVec.ofNat 12 176), .SD .x21 .x31 (BitVec.ofNat 12 56), .LD .x31 .x28 (BitVec.ofNat 12 184),
  .SD .x21 .x31 (BitVec.ofNat 12 64), .LD .x31 .x28 (BitVec.ofNat 12 192), .SD .x21 .x31 (BitVec.ofNat 12 72), .LD .x31 .x28 (BitVec.ofNat 12 136),
  .SD .x21 .x31 (BitVec.ofNat 12 80), .LD .x31 .x28 (BitVec.ofNat 12 144), .SD .x21 .x31 (BitVec.ofNat 12 88), .LD .x31 .x28 (BitVec.ofNat 12 152),
  .SD .x21 .x31 (BitVec.ofNat 12 96), .LD .x31 .x28 (BitVec.ofNat 12 160), .SD .x21 .x31 (BitVec.ofNat 12 104), .LD .x31 .x28 (BitVec.ofNat 12 104),
  .SD .x21 .x31 (BitVec.ofNat 12 112), .LD .x31 .x28 (BitVec.ofNat 12 112), .SD .x21 .x31 (BitVec.ofNat 12 120), .LD .x31 .x28 (BitVec.ofNat 12 120),
  .SD .x21 .x31 (BitVec.ofNat 12 128), .LD .x31 .x28 (BitVec.ofNat 12 128), .SD .x21 .x31 (BitVec.ofNat 12 136), .JAL .x0 (BitVec.ofNat 21 284),
  .ADDI .x7 .x0 (BitVec.ofNat 12 2), .BNE .x6 .x7 (BitVec.ofNat 13 136), .LD .x31 .x28 (BitVec.ofNat 12 168), .SD .x21 .x31 (BitVec.ofNat 12 16),
  .LD .x31 .x28 (BitVec.ofNat 12 176), .SD .x21 .x31 (BitVec.ofNat 12 24), .LD .x31 .x28 (BitVec.ofNat 12 184), .SD .x21 .x31 (BitVec.ofNat 12 32),
  .LD .x31 .x28 (BitVec.ofNat 12 192), .SD .x21 .x31 (BitVec.ofNat 12 40), .LD .x31 .x28 (BitVec.ofNat 12 72), .SD .x21 .x31 (BitVec.ofNat 12 48),
  .LD .x31 .x28 (BitVec.ofNat 12 80), .SD .x21 .x31 (BitVec.ofNat 12 56), .LD .x31 .x28 (BitVec.ofNat 12 88), .SD .x21 .x31 (BitVec.ofNat 12 64),
  .LD .x31 .x28 (BitVec.ofNat 12 96), .SD .x21 .x31 (BitVec.ofNat 12 72), .LD .x31 .x28 (BitVec.ofNat 12 104), .SD .x21 .x31 (BitVec.ofNat 12 80),
  .LD .x31 .x28 (BitVec.ofNat 12 112), .SD .x21 .x31 (BitVec.ofNat 12 88), .LD .x31 .x28 (BitVec.ofNat 12 120), .SD .x21 .x31 (BitVec.ofNat 12 96),
  .LD .x31 .x28 (BitVec.ofNat 12 128), .SD .x21 .x31 (BitVec.ofNat 12 104), .LD .x31 .x28 (BitVec.ofNat 12 136), .SD .x21 .x31 (BitVec.ofNat 12 112),
  .LD .x31 .x28 (BitVec.ofNat 12 144), .SD .x21 .x31 (BitVec.ofNat 12 120), .LD .x31 .x28 (BitVec.ofNat 12 152), .SD .x21 .x31 (BitVec.ofNat 12 128),
  .LD .x31 .x28 (BitVec.ofNat 12 160), .SD .x21 .x31 (BitVec.ofNat 12 136), .JAL .x0 (BitVec.ofNat 21 144), .ADDI .x7 .x0 (BitVec.ofNat 12 3),
  .BNE .x6 .x7 (BitVec.ofNat 13 136), .LD .x31 .x28 (BitVec.ofNat 12 136), .SD .x21 .x31 (BitVec.ofNat 12 16), .LD .x31 .x28 (BitVec.ofNat 12 144),
  .SD .x21 .x31 (BitVec.ofNat 12 24), .LD .x31 .x28 (BitVec.ofNat 12 152), .SD .x21 .x31 (BitVec.ofNat 12 32), .LD .x31 .x28 (BitVec.ofNat 12 160),
  .SD .x21 .x31 (BitVec.ofNat 12 40), .LD .x31 .x28 (BitVec.ofNat 12 104), .SD .x21 .x31 (BitVec.ofNat 12 48), .LD .x31 .x28 (BitVec.ofNat 12 112),
  .SD .x21 .x31 (BitVec.ofNat 12 56), .LD .x31 .x28 (BitVec.ofNat 12 120), .SD .x21 .x31 (BitVec.ofNat 12 64), .LD .x31 .x28 (BitVec.ofNat 12 128),
  .SD .x21 .x31 (BitVec.ofNat 12 72), .LD .x31 .x28 (BitVec.ofNat 12 72), .SD .x21 .x31 (BitVec.ofNat 12 80), .LD .x31 .x28 (BitVec.ofNat 12 80),
  .SD .x21 .x31 (BitVec.ofNat 12 88), .LD .x31 .x28 (BitVec.ofNat 12 88), .SD .x21 .x31 (BitVec.ofNat 12 96), .LD .x31 .x28 (BitVec.ofNat 12 96),
  .SD .x21 .x31 (BitVec.ofNat 12 104), .LD .x31 .x28 (BitVec.ofNat 12 168), .SD .x21 .x31 (BitVec.ofNat 12 112), .LD .x31 .x28 (BitVec.ofNat 12 176),
  .SD .x21 .x31 (BitVec.ofNat 12 120), .LD .x31 .x28 (BitVec.ofNat 12 184), .SD .x21 .x31 (BitVec.ofNat 12 128), .LD .x31 .x28 (BitVec.ofNat 12 192),
  .SD .x21 .x31 (BitVec.ofNat 12 136), .JAL .x0 (BitVec.ofNat 21 4), .LD .x31 .x28 (BitVec.ofNat 12 200), .SD .x21 .x31 (BitVec.ofNat 12 208),
  .LD .x31 .x28 (BitVec.ofNat 12 208), .SD .x21 .x31 (BitVec.ofNat 12 216), .LD .x31 .x28 (BitVec.ofNat 12 216), .SD .x21 .x31 (BitVec.ofNat 12 224),
  .LD .x31 .x28 (BitVec.ofNat 12 224), .SD .x21 .x31 (BitVec.ofNat 12 240), .LD .x31 .x28 (BitVec.ofNat 12 232), .SD .x21 .x31 (BitVec.ofNat 12 248),
  .LD .x31 .x28 (BitVec.ofNat 12 240), .SD .x21 .x31 (BitVec.ofNat 12 256), .LD .x31 .x28 (BitVec.ofNat 12 248), .SD .x21 .x31 (BitVec.ofNat 12 272),
  .LD .x31 .x28 (BitVec.ofNat 12 256), .SD .x21 .x31 (BitVec.ofNat 12 280), .LD .x31 .x28 (BitVec.ofNat 12 264), .SD .x21 .x31 (BitVec.ofNat 12 288),
  .LD .x10 .x28 (BitVec.ofNat 12 272), .LD .x12 .x28 (BitVec.ofNat 12 280), .LD .x29 .x28 (BitVec.ofNat 12 288), .SLLI .x31 .x10 (BitVec.ofNat 6 16),
  .SRLI .x31 .x31 (BitVec.ofNat 6 16), .SD .x21 .x31 (BitVec.ofNat 12 200), .SRLI .x31 .x10 (BitVec.ofNat 6 48), .SLLI .x7 .x12 (BitVec.ofNat 6 16),
  .OR .x31 .x31 .x7, .SLLI .x31 .x31 (BitVec.ofNat 6 16), .SRLI .x31 .x31 (BitVec.ofNat 6 16), .SD .x21 .x31 (BitVec.ofNat 12 232),
  .SRLI .x31 .x12 (BitVec.ofNat 6 32), .SLLI .x7 .x29 (BitVec.ofNat 6 32), .OR .x31 .x31 .x7, .SLLI .x31 .x31 (BitVec.ofNat 6 16),
  .SRLI .x31 .x31 (BitVec.ofNat 6 16), .SD .x21 .x31 (BitVec.ofNat 12 264), .SRLI .x31 .x29 (BitVec.ofNat 6 16), .SD .x21 .x31 (BitVec.ofNat 12 296),
  .LD .x31 .x28 (BitVec.ofNat 12 296), .SD .x21 .x31 (BitVec.ofNat 12 304), .LD .x31 .x28 (BitVec.ofNat 12 304), .SD .x21 .x31 (BitVec.ofNat 12 312),
  .LD .x31 .x28 (BitVec.ofNat 12 312), .SD .x21 .x31 (BitVec.ofNat 12 320), .LD .x31 .x28 (BitVec.ofNat 12 320), .SD .x21 .x31 (BitVec.ofNat 12 336),
  .LD .x31 .x28 (BitVec.ofNat 12 328), .SD .x21 .x31 (BitVec.ofNat 12 344), .LD .x31 .x28 (BitVec.ofNat 12 336), .SD .x21 .x31 (BitVec.ofNat 12 352),
  .LD .x31 .x28 (BitVec.ofNat 12 344), .SD .x21 .x31 (BitVec.ofNat 12 368), .LD .x31 .x28 (BitVec.ofNat 12 352), .SD .x21 .x31 (BitVec.ofNat 12 376),
  .LD .x31 .x28 (BitVec.ofNat 12 360), .SD .x21 .x31 (BitVec.ofNat 12 384), .LD .x31 .x28 (BitVec.ofNat 12 368), .SD .x21 .x31 (BitVec.ofNat 12 400),
  .LD .x31 .x28 (BitVec.ofNat 12 376), .SD .x21 .x31 (BitVec.ofNat 12 408), .LD .x31 .x28 (BitVec.ofNat 12 384), .SD .x21 .x31 (BitVec.ofNat 12 416),
  .LD .x31 .x28 (BitVec.ofNat 12 392), .SD .x21 .x31 (BitVec.ofNat 12 432), .LD .x31 .x28 (BitVec.ofNat 12 400), .SD .x21 .x31 (BitVec.ofNat 12 440),
  .LD .x31 .x28 (BitVec.ofNat 12 408), .SD .x21 .x31 (BitVec.ofNat 12 448), .LD .x31 .x28 (BitVec.ofNat 12 416), .SD .x21 .x31 (BitVec.ofNat 12 464),
  .LD .x31 .x28 (BitVec.ofNat 12 424), .SD .x21 .x31 (BitVec.ofNat 12 472), .LD .x31 .x28 (BitVec.ofNat 12 432), .SD .x21 .x31 (BitVec.ofNat 12 480),
  .LD .x31 .x28 (BitVec.ofNat 12 440), .SD .x21 .x31 (BitVec.ofNat 12 496), .LD .x31 .x28 (BitVec.ofNat 12 448), .SD .x21 .x31 (BitVec.ofNat 12 504),
  .LD .x31 .x28 (BitVec.ofNat 12 456), .SD .x21 .x31 (BitVec.ofNat 12 512), .LD .x31 .x28 (BitVec.ofNat 12 464), .SD .x21 .x31 (BitVec.ofNat 12 528),
  .LD .x31 .x28 (BitVec.ofNat 12 472), .SD .x21 .x31 (BitVec.ofNat 12 536), .LD .x31 .x28 (BitVec.ofNat 12 480), .SD .x21 .x31 (BitVec.ofNat 12 544),
  .ADDI .x14 .x0 (BitVec.ofNat 12 46), .JAL .x1 (BitVec.ofNat 21 2095812), .SD .x21 .x31 (BitVec.ofNat 12 328), .ADDI .x14 .x0 (BitVec.ofNat 12 46),
  .JAL .x1 (BitVec.ofNat 21 2095800), .SD .x21 .x31 (BitVec.ofNat 12 360), .ADDI .x14 .x0 (BitVec.ofNat 12 43), .JAL .x1 (BitVec.ofNat 21 2095788),
  .SD .x21 .x31 (BitVec.ofNat 12 392), .ADDI .x14 .x0 (BitVec.ofNat 12 43), .JAL .x1 (BitVec.ofNat 21 2095776), .SD .x21 .x31 (BitVec.ofNat 12 424),
  .ADDI .x14 .x0 (BitVec.ofNat 12 41), .JAL .x1 (BitVec.ofNat 21 2095764), .SD .x21 .x31 (BitVec.ofNat 12 456), .ADDI .x14 .x0 (BitVec.ofNat 12 39),
  .JAL .x1 (BitVec.ofNat 21 2095752), .SD .x21 .x31 (BitVec.ofNat 12 488), .ADDI .x14 .x0 (BitVec.ofNat 12 38), .JAL .x1 (BitVec.ofNat 21 2095740),
  .SD .x21 .x31 (BitVec.ofNat 12 520), .ADDI .x14 .x0 (BitVec.ofNat 12 38), .JAL .x1 (BitVec.ofNat 21 2095728), .SD .x21 .x31 (BitVec.ofNat 12 552),
  .LUI .x30 (BitVec.ofNat 20 86), .LD .x1 .x30 (BitVec.ofNat 12 24), .JAL .x0 (BitVec.ofNat 21 2092792)
]
theorem unpackRecInstrs_len : unpackRecInstrs.length = 279 := rfl
theorem unpackRecInstrs_dec : checkDec ((List.range 279).map (fun j => cword (1306 + j))) unpackRecInstrs = true := by decide +kernel
theorem fetch_unpackRecInstrs (j : Nat) (hj : j < 279) (s : MachineState) (pc : s.pc = wordPC (1306 + j)) :
    fetch cimg s = some (.base (unpackRecInstrs.getD j .EBREAK)) :=
  fetch_from_slice 1306 unpackRecInstrs (by simp [unpackRecInstrs_len]) unpackRecInstrs_dec j (by rw [unpackRecInstrs_len]; exact hj) s pc

def hardDispatchInstrs : List Instr := [
  .ADDI .x7 .x0 (BitVec.ofNat 12 7), .BNE .x29 .x7 (BitVec.ofNat 13 132), .LHU .x31 .x28 (BitVec.ofNat 12 0), .SLLI .x31 .x31 (BitVec.ofNat 6 50),
  .SRLI .x31 .x31 (BitVec.ofNat 6 50), .SW .x28 .x31 (BitVec.ofNat 12 0), .ADDI .x31 .x0 (BitVec.ofNat 12 16), .SH .x24 .x31 (BitVec.ofNat 12 62),
  .ADDI .x10 .x24 (BitVec.ofNat 12 0), .ADDI .x12 .x23 (BitVec.ofNat 12 0), .ECALL, .SD .x24 .x0 (BitVec.ofNat 12 32),
  .SD .x24 .x0 (BitVec.ofNat 12 40), .SD .x24 .x0 (BitVec.ofNat 12 48), .SD .x24 .x0 (BitVec.ofNat 12 56), .ADDI .x31 .x0 (BitVec.ofNat 12 272),
  .SH .x24 .x31 (BitVec.ofNat 12 62), .ADDI .x7 .x0 (BitVec.ofNat 12 2), .LD .x31 .x23 (BitVec.ofNat 12 0), .SD .x24 .x31 (BitVec.ofNat 12 0),
  .LD .x31 .x23 (BitVec.ofNat 12 8), .SD .x24 .x31 (BitVec.ofNat 12 8), .LD .x31 .x23 (BitVec.ofNat 12 16), .SD .x24 .x31 (BitVec.ofNat 12 16),
  .LD .x31 .x23 (BitVec.ofNat 12 24), .SD .x24 .x31 (BitVec.ofNat 12 24), .ECALL, .ADDI .x7 .x7 (BitVec.ofNat 12 4095),
  .BNE .x7 .x0 (BitVec.ofNat 13 8152), .LHU .x31 .x23 (BitVec.ofNat 12 28), .SLLI .x31 .x31 (BitVec.ofNat 6 53), .SRLI .x31 .x31 (BitVec.ofNat 6 53),
  .SW .x23 .x31 (BitVec.ofNat 12 28), .JAL .x0 (BitVec.ofNat 21 2091624), .ADDI .x7 .x0 (BitVec.ofNat 12 6), .BNE .x29 .x7 (BitVec.ofNat 13 132),
  .LHU .x31 .x28 (BitVec.ofNat 12 0), .SLLI .x31 .x31 (BitVec.ofNat 6 53), .SRLI .x31 .x31 (BitVec.ofNat 6 53), .SW .x28 .x31 (BitVec.ofNat 12 0),
  .ADDI .x31 .x0 (BitVec.ofNat 12 15), .SH .x24 .x31 (BitVec.ofNat 12 62), .ADDI .x10 .x24 (BitVec.ofNat 12 0), .ADDI .x12 .x23 (BitVec.ofNat 12 0),
  .ECALL, .SD .x24 .x0 (BitVec.ofNat 12 32), .SD .x24 .x0 (BitVec.ofNat 12 40), .SD .x24 .x0 (BitVec.ofNat 12 48),
  .SD .x24 .x0 (BitVec.ofNat 12 56), .ADDI .x31 .x0 (BitVec.ofNat 12 271), .SH .x24 .x31 (BitVec.ofNat 12 62), .ADDI .x7 .x0 (BitVec.ofNat 12 2),
  .LD .x31 .x23 (BitVec.ofNat 12 0), .SD .x24 .x31 (BitVec.ofNat 12 0), .LD .x31 .x23 (BitVec.ofNat 12 8), .SD .x24 .x31 (BitVec.ofNat 12 8),
  .LD .x31 .x23 (BitVec.ofNat 12 16), .SD .x24 .x31 (BitVec.ofNat 12 16), .LD .x31 .x23 (BitVec.ofNat 12 24), .SD .x24 .x31 (BitVec.ofNat 12 24),
  .ECALL, .ADDI .x7 .x7 (BitVec.ofNat 12 4095), .BNE .x7 .x0 (BitVec.ofNat 13 8152), .LHU .x31 .x23 (BitVec.ofNat 12 28),
  .SLLI .x31 .x31 (BitVec.ofNat 6 53), .SRLI .x31 .x31 (BitVec.ofNat 6 53), .SW .x23 .x31 (BitVec.ofNat 12 28), .JAL .x0 (BitVec.ofNat 21 2091488),
  .ADDI .x7 .x0 (BitVec.ofNat 12 5), .BNE .x29 .x7 (BitVec.ofNat 13 132), .LHU .x31 .x28 (BitVec.ofNat 12 0), .SLLI .x31 .x31 (BitVec.ofNat 6 53),
  .SRLI .x31 .x31 (BitVec.ofNat 6 53), .SW .x28 .x31 (BitVec.ofNat 12 0), .ADDI .x31 .x0 (BitVec.ofNat 12 14), .SH .x24 .x31 (BitVec.ofNat 12 62),
  .ADDI .x10 .x24 (BitVec.ofNat 12 0), .ADDI .x12 .x23 (BitVec.ofNat 12 0), .ECALL, .SD .x24 .x0 (BitVec.ofNat 12 32),
  .SD .x24 .x0 (BitVec.ofNat 12 40), .SD .x24 .x0 (BitVec.ofNat 12 48), .SD .x24 .x0 (BitVec.ofNat 12 56), .ADDI .x31 .x0 (BitVec.ofNat 12 270),
  .SH .x24 .x31 (BitVec.ofNat 12 62), .ADDI .x7 .x0 (BitVec.ofNat 12 5), .LD .x31 .x23 (BitVec.ofNat 12 0), .SD .x24 .x31 (BitVec.ofNat 12 0),
  .LD .x31 .x23 (BitVec.ofNat 12 8), .SD .x24 .x31 (BitVec.ofNat 12 8), .LD .x31 .x23 (BitVec.ofNat 12 16), .SD .x24 .x31 (BitVec.ofNat 12 16),
  .LD .x31 .x23 (BitVec.ofNat 12 24), .SD .x24 .x31 (BitVec.ofNat 12 24), .ECALL, .ADDI .x7 .x7 (BitVec.ofNat 12 4095),
  .BNE .x7 .x0 (BitVec.ofNat 13 8152), .LHU .x31 .x23 (BitVec.ofNat 12 28), .SLLI .x31 .x31 (BitVec.ofNat 6 55), .SRLI .x31 .x31 (BitVec.ofNat 6 55),
  .SW .x23 .x31 (BitVec.ofNat 12 28), .JAL .x0 (BitVec.ofNat 21 2091352), .ADDI .x7 .x0 (BitVec.ofNat 12 4), .BNE .x29 .x7 (BitVec.ofNat 13 132),
  .LHU .x31 .x28 (BitVec.ofNat 12 0), .SLLI .x31 .x31 (BitVec.ofNat 6 55), .SRLI .x31 .x31 (BitVec.ofNat 6 55), .SW .x28 .x31 (BitVec.ofNat 12 0),
  .ADDI .x31 .x0 (BitVec.ofNat 12 13), .SH .x24 .x31 (BitVec.ofNat 12 62), .ADDI .x10 .x24 (BitVec.ofNat 12 0), .ADDI .x12 .x23 (BitVec.ofNat 12 0),
  .ECALL, .SD .x24 .x0 (BitVec.ofNat 12 32), .SD .x24 .x0 (BitVec.ofNat 12 40), .SD .x24 .x0 (BitVec.ofNat 12 48),
  .SD .x24 .x0 (BitVec.ofNat 12 56), .ADDI .x31 .x0 (BitVec.ofNat 12 269), .SH .x24 .x31 (BitVec.ofNat 12 62), .ADDI .x7 .x0 (BitVec.ofNat 12 11),
  .LD .x31 .x23 (BitVec.ofNat 12 0), .SD .x24 .x31 (BitVec.ofNat 12 0), .LD .x31 .x23 (BitVec.ofNat 12 8), .SD .x24 .x31 (BitVec.ofNat 12 8),
  .LD .x31 .x23 (BitVec.ofNat 12 16), .SD .x24 .x31 (BitVec.ofNat 12 16), .LD .x31 .x23 (BitVec.ofNat 12 24), .SD .x24 .x31 (BitVec.ofNat 12 24),
  .ECALL, .ADDI .x7 .x7 (BitVec.ofNat 12 4095), .BNE .x7 .x0 (BitVec.ofNat 13 8152), .LHU .x31 .x23 (BitVec.ofNat 12 28),
  .SLLI .x31 .x31 (BitVec.ofNat 6 57), .SRLI .x31 .x31 (BitVec.ofNat 6 57), .SW .x23 .x31 (BitVec.ofNat 12 28), .JAL .x0 (BitVec.ofNat 21 2091216),
  .ADDI .x7 .x0 (BitVec.ofNat 12 3), .BNE .x29 .x7 (BitVec.ofNat 13 132), .LHU .x31 .x28 (BitVec.ofNat 12 0), .SLLI .x31 .x31 (BitVec.ofNat 6 57),
  .SRLI .x31 .x31 (BitVec.ofNat 6 57), .SW .x28 .x31 (BitVec.ofNat 12 0), .ADDI .x31 .x0 (BitVec.ofNat 12 12), .SH .x24 .x31 (BitVec.ofNat 12 62),
  .ADDI .x10 .x24 (BitVec.ofNat 12 0), .ADDI .x12 .x23 (BitVec.ofNat 12 0), .ECALL, .SD .x24 .x0 (BitVec.ofNat 12 32),
  .SD .x24 .x0 (BitVec.ofNat 12 40), .SD .x24 .x0 (BitVec.ofNat 12 48), .SD .x24 .x0 (BitVec.ofNat 12 56), .ADDI .x31 .x0 (BitVec.ofNat 12 268),
  .SH .x24 .x31 (BitVec.ofNat 12 62), .ADDI .x7 .x0 (BitVec.ofNat 12 16), .LD .x31 .x23 (BitVec.ofNat 12 0), .SD .x24 .x31 (BitVec.ofNat 12 0),
  .LD .x31 .x23 (BitVec.ofNat 12 8), .SD .x24 .x31 (BitVec.ofNat 12 8), .LD .x31 .x23 (BitVec.ofNat 12 16), .SD .x24 .x31 (BitVec.ofNat 12 16),
  .LD .x31 .x23 (BitVec.ofNat 12 24), .SD .x24 .x31 (BitVec.ofNat 12 24), .ECALL, .ADDI .x7 .x7 (BitVec.ofNat 12 4095),
  .BNE .x7 .x0 (BitVec.ofNat 13 8152), .LHU .x31 .x23 (BitVec.ofNat 12 28), .SLLI .x31 .x31 (BitVec.ofNat 6 58), .SRLI .x31 .x31 (BitVec.ofNat 6 58),
  .SW .x23 .x31 (BitVec.ofNat 12 28), .JAL .x0 (BitVec.ofNat 21 2091080), .ADDI .x7 .x0 (BitVec.ofNat 12 2), .BNE .x29 .x7 (BitVec.ofNat 13 132),
  .LHU .x31 .x28 (BitVec.ofNat 12 0), .SLLI .x31 .x31 (BitVec.ofNat 6 58), .SRLI .x31 .x31 (BitVec.ofNat 6 58), .SW .x28 .x31 (BitVec.ofNat 12 0),
  .ADDI .x31 .x0 (BitVec.ofNat 12 11), .SH .x24 .x31 (BitVec.ofNat 12 62), .ADDI .x10 .x24 (BitVec.ofNat 12 0), .ADDI .x12 .x23 (BitVec.ofNat 12 0),
  .ECALL, .SD .x24 .x0 (BitVec.ofNat 12 32), .SD .x24 .x0 (BitVec.ofNat 12 40), .SD .x24 .x0 (BitVec.ofNat 12 48),
  .SD .x24 .x0 (BitVec.ofNat 12 56), .ADDI .x31 .x0 (BitVec.ofNat 12 267), .SH .x24 .x31 (BitVec.ofNat 12 62), .ADDI .x7 .x0 (BitVec.ofNat 12 16),
  .LD .x31 .x23 (BitVec.ofNat 12 0), .SD .x24 .x31 (BitVec.ofNat 12 0), .LD .x31 .x23 (BitVec.ofNat 12 8), .SD .x24 .x31 (BitVec.ofNat 12 8),
  .LD .x31 .x23 (BitVec.ofNat 12 16), .SD .x24 .x31 (BitVec.ofNat 12 16), .LD .x31 .x23 (BitVec.ofNat 12 24), .SD .x24 .x31 (BitVec.ofNat 12 24),
  .ECALL, .ADDI .x7 .x7 (BitVec.ofNat 12 4095), .BNE .x7 .x0 (BitVec.ofNat 13 8152), .LHU .x31 .x23 (BitVec.ofNat 12 28),
  .SLLI .x31 .x31 (BitVec.ofNat 6 58), .SRLI .x31 .x31 (BitVec.ofNat 6 58), .SW .x23 .x31 (BitVec.ofNat 12 28), .JAL .x0 (BitVec.ofNat 21 2090944),
  .ADDI .x7 .x0 (BitVec.ofNat 12 1), .BNE .x29 .x7 (BitVec.ofNat 13 132), .LHU .x31 .x28 (BitVec.ofNat 12 0), .SLLI .x31 .x31 (BitVec.ofNat 6 58),
  .SRLI .x31 .x31 (BitVec.ofNat 6 58), .SW .x28 .x31 (BitVec.ofNat 12 0), .ADDI .x31 .x0 (BitVec.ofNat 12 10), .SH .x24 .x31 (BitVec.ofNat 12 62),
  .ADDI .x10 .x24 (BitVec.ofNat 12 0), .ADDI .x12 .x23 (BitVec.ofNat 12 0), .ECALL, .SD .x24 .x0 (BitVec.ofNat 12 32),
  .SD .x24 .x0 (BitVec.ofNat 12 40), .SD .x24 .x0 (BitVec.ofNat 12 48), .SD .x24 .x0 (BitVec.ofNat 12 56), .ADDI .x31 .x0 (BitVec.ofNat 12 266),
  .SH .x24 .x31 (BitVec.ofNat 12 62), .ADDI .x7 .x0 (BitVec.ofNat 12 23), .LD .x31 .x23 (BitVec.ofNat 12 0), .SD .x24 .x31 (BitVec.ofNat 12 0),
  .LD .x31 .x23 (BitVec.ofNat 12 8), .SD .x24 .x31 (BitVec.ofNat 12 8), .LD .x31 .x23 (BitVec.ofNat 12 16), .SD .x24 .x31 (BitVec.ofNat 12 16),
  .LD .x31 .x23 (BitVec.ofNat 12 24), .SD .x24 .x31 (BitVec.ofNat 12 24), .ECALL, .ADDI .x7 .x7 (BitVec.ofNat 12 4095),
  .BNE .x7 .x0 (BitVec.ofNat 13 8152), .LHU .x31 .x23 (BitVec.ofNat 12 28), .SLLI .x31 .x31 (BitVec.ofNat 6 59), .SRLI .x31 .x31 (BitVec.ofNat 6 59),
  .SW .x23 .x31 (BitVec.ofNat 12 28), .JAL .x0 (BitVec.ofNat 21 2090808), .LHU .x31 .x28 (BitVec.ofNat 12 0), .SLLI .x31 .x31 (BitVec.ofNat 6 50),
  .SRLI .x31 .x31 (BitVec.ofNat 6 50), .SW .x28 .x31 (BitVec.ofNat 12 0), .JAL .x0 (BitVec.ofNat 21 2092328)
]
theorem hardDispatchInstrs_len : hardDispatchInstrs.length = 243 := rfl
theorem hardDispatchInstrs_dec : checkDec ((List.range 243).map (fun j => cword (1585 + j))) hardDispatchInstrs = true := by decide +kernel
theorem fetch_hardDispatchInstrs (j : Nat) (hj : j < 243) (s : MachineState) (pc : s.pc = wordPC (1585 + j)) :
    fetch cimg s = some (.base (hardDispatchInstrs.getD j .EBREAK)) :=
  fetch_from_slice 1585 hardDispatchInstrs (by simp [hardDispatchInstrs_len]) hardDispatchInstrs_dec j (by rw [hardDispatchInstrs_len]; exact hj) s pc

def unpackCapInstrs : List Instr := [
  .LUI .x30 (BitVec.ofNat 20 86), .SD .x30 .x1 (BitVec.ofNat 12 24), .ADDI .x6 .x0 (BitVec.ofNat 12 255), .SLLI .x7 .x6 (BitVec.ofNat 6 4),
  .ADD .x7 .x26 .x7, .LD .x28 .x7 (BitVec.ofNat 12 0), .LD .x29 .x7 (BitVec.ofNat 12 8), .OR .x28 .x28 .x29,
  .SLLI .x7 .x6 (BitVec.ofNat 6 3), .ADD .x7 .x26 .x7, .SD .x7 .x28 (BitVec.ofNat 12 0), .ADDI .x6 .x6 (BitVec.ofNat 12 4095),
  .BNE .x6 .x0 (BitVec.ofNat 13 8156), .ADDI .x6 .x0 (BitVec.ofNat 12 256), .ADDI .x18 .x0 (BitVec.ofNat 12 512), .SLLI .x7 .x6 (BitVec.ofNat 6 3),
  .ADD .x7 .x26 .x7, .LD .x28 .x7 (BitVec.ofNat 12 0), .BNE .x28 .x0 (BitVec.ofNat 13 80), .XORI .x7 .x6 (BitVec.ofNat 12 1),
  .SLLI .x7 .x7 (BitVec.ofNat 6 3), .ADD .x7 .x26 .x7, .LD .x28 .x7 (BitVec.ofNat 12 0), .BEQ .x28 .x0 (BitVec.ofNat 13 60),
  .SLLI .x20 .x6 (BitVec.ofNat 6 5), .ADD .x20 .x25 .x20, .ADDI .x14 .x0 (BitVec.ofNat 12 64), .JAL .x1 (BitVec.ofNat 21 2094628),
  .SD .x20 .x31 (BitVec.ofNat 12 0), .ADDI .x14 .x0 (BitVec.ofNat 12 64), .JAL .x1 (BitVec.ofNat 21 2094616), .SD .x20 .x31 (BitVec.ofNat 12 8),
  .ADDI .x14 .x0 (BitVec.ofNat 12 64), .JAL .x1 (BitVec.ofNat 21 2094604), .SD .x20 .x31 (BitVec.ofNat 12 16), .ADDI .x14 .x0 (BitVec.ofNat 12 37),
  .JAL .x1 (BitVec.ofNat 21 2094592), .SD .x20 .x31 (BitVec.ofNat 12 24), .ADDI .x6 .x6 (BitVec.ofNat 12 1), .BNE .x6 .x18 (BitVec.ofNat 13 8096),
  .ADDI .x6 .x0 (BitVec.ofNat 12 2), .ADDI .x18 .x0 (BitVec.ofNat 12 256), .SLLI .x7 .x6 (BitVec.ofNat 6 3), .ADD .x7 .x26 .x7,
  .LD .x28 .x7 (BitVec.ofNat 12 0), .BNE .x28 .x0 (BitVec.ofNat 13 80), .XORI .x7 .x6 (BitVec.ofNat 12 1), .SLLI .x7 .x7 (BitVec.ofNat 6 3),
  .ADD .x7 .x26 .x7, .LD .x28 .x7 (BitVec.ofNat 12 0), .BEQ .x28 .x0 (BitVec.ofNat 13 60), .SLLI .x20 .x6 (BitVec.ofNat 6 5),
  .ADD .x20 .x25 .x20, .ADDI .x14 .x0 (BitVec.ofNat 12 64), .JAL .x1 (BitVec.ofNat 21 2094520), .SD .x20 .x31 (BitVec.ofNat 12 0),
  .ADDI .x14 .x0 (BitVec.ofNat 12 64), .JAL .x1 (BitVec.ofNat 21 2094508), .SD .x20 .x31 (BitVec.ofNat 12 8), .ADDI .x14 .x0 (BitVec.ofNat 12 64),
  .JAL .x1 (BitVec.ofNat 21 2094496), .SD .x20 .x31 (BitVec.ofNat 12 16), .ADDI .x14 .x0 (BitVec.ofNat 12 46), .JAL .x1 (BitVec.ofNat 21 2094484),
  .SD .x20 .x31 (BitVec.ofNat 12 24), .ADDI .x6 .x6 (BitVec.ofNat 12 1), .BNE .x6 .x18 (BitVec.ofNat 13 8096), .LUI .x30 (BitVec.ofNat 20 86),
  .LD .x28 .x30 (BitVec.ofNat 12 8), .LD .x29 .x30 (BitVec.ofNat 12 16), .ADDI .x29 .x29 (BitVec.ofNat 12 7), .SRLI .x29 .x29 (BitVec.ofNat 6 3),
  .ADD .x28 .x28 .x29, .ADD .x29 .x15 .x17, .BNE .x28 .x29 (BitVec.ofNat 13 5760), .LD .x28 .x30 (BitVec.ofNat 12 16),
  .ANDI .x29 .x28 (BitVec.ofNat 12 7), .BEQ .x29 .x0 (BitVec.ofNat 13 28), .LD .x7 .x30 (BitVec.ofNat 12 8), .SRLI .x28 .x28 (BitVec.ofNat 6 3),
  .ADD .x7 .x7 .x28, .LBU .x7 .x7 (BitVec.ofNat 12 0), .SRL .x7 .x7 .x29, .BNE .x7 .x0 (BitVec.ofNat 13 5724),
  .LD .x1 .x30 (BitVec.ofNat 12 24), .ADDI .x5 .x0 (BitVec.ofNat 12 0), .ADDI .x11 .x0 (BitVec.ofNat 12 64), .ADDI .x13 .x0 (BitVec.ofNat 12 0),
  .ADD .x21 .x15 .x17, .ADD .x22 .x15 .x17, .JAL .x0 (BitVec.ofNat 21 2090620)
]
theorem unpackCapInstrs_len : unpackCapInstrs.length = 91 := rfl
theorem unpackCapInstrs_dec : checkDec ((List.range 91).map (fun j => cword (1828 + j))) unpackCapInstrs = true := by decide +kernel
theorem fetch_unpackCapInstrs (j : Nat) (hj : j < 91) (s : MachineState) (pc : s.pc = wordPC (1828 + j)) :
    fetch cimg s = some (.base (unpackCapInstrs.getD j .EBREAK)) :=
  fetch_from_slice 1828 unpackCapInstrs (by simp [unpackCapInstrs_len]) unpackCapInstrs_dec j (by rw [unpackCapInstrs_len]; exact hj) s pc

theorem fetch_base_0 (s : MachineState) (pc : s.pc = wordPC 0) :
    fetch cimg s = some (.base (.JAL .x0 (BitVec.ofNat 21 5188))) :=
  fetch_from_slice 0 [.JAL .x0 (BitVec.ofNat 21 5188)] (by decide) (by decide +kernel) 0 (by decide) s (by simpa using pc)

theorem fetch_base_22 (s : MachineState) (pc : s.pc = wordPC 22) :
    fetch cimg s = some (.base (.JAL .x0 (BitVec.ofNat 21 5136))) :=
  fetch_from_slice 22 [.JAL .x0 (BitVec.ofNat 21 5136)] (by decide) (by decide +kernel) 0 (by decide) s (by simpa using pc)

theorem fetch_base_65 (s : MachineState) (pc : s.pc = wordPC 65) :
    fetch cimg s = some (.base (.ADDI .x30 .x0 (BitVec.ofNat 12 32))) :=
  fetch_from_slice 65 [.ADDI .x30 .x0 (BitVec.ofNat 12 32)] (by decide) (by decide +kernel) 0 (by decide) s (by simpa using pc)

theorem fetch_base_273 (s : MachineState) (pc : s.pc = wordPC 273) :
    fetch cimg s = some (.base (.JAL .x0 (BitVec.ofNat 21 6220))) :=
  fetch_from_slice 273 [.JAL .x0 (BitVec.ofNat 21 6220)] (by decide) (by decide +kernel) 0 (by decide) s (by simpa using pc)

theorem fetch_base_294 (s : MachineState) (pc : s.pc = wordPC 294) :
    fetch cimg s = some (.base (.JAL .x0 (BitVec.ofNat 21 144))) :=
  fetch_from_slice 294 [.JAL .x0 (BitVec.ofNat 21 144)] (by decide) (by decide +kernel) 0 (by decide) s (by simpa using pc)

theorem fetch_base_587 (s : MachineState) (pc : s.pc = wordPC 587) :
    fetch cimg s = some (.base (.BEQ .x29 .x7 (BitVec.ofNat 13 4))) :=
  fetch_from_slice 587 [.BEQ .x29 .x7 (BitVec.ofNat 13 4)] (by decide) (by decide +kernel) 0 (by decide) s (by simpa using pc)

theorem fetch_base_588 (s : MachineState) (pc : s.pc = wordPC 588) :
    fetch cimg s = some (.base (.JAL .x0 (BitVec.ofNat 21 3988))) :=
  fetch_from_slice 588 [.JAL .x0 (BitVec.ofNat 21 3988)] (by decide) (by decide +kernel) 0 (by decide) s (by simpa using pc)

theorem fetch_base_620 (s : MachineState) (pc : s.pc = wordPC 620) :
    fetch cimg s = some (.base (.ADDI .x30 .x0 (BitVec.ofNat 12 32))) :=
  fetch_from_slice 620 [.ADDI .x30 .x0 (BitVec.ofNat 12 32)] (by decide) (by decide +kernel) 0 (by decide) s (by simpa using pc)

end CommitGolfCandidate.W64C7.CheckCode
