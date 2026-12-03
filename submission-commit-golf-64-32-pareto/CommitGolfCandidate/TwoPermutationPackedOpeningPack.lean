import CommitGolfCandidate.TwoPermutationPackedOpeningImage
import CommitGolfCandidate.TwoPermutationOpeningCapImage
import CommitGolfCandidate.WriteMemory
import CommitGolfCandidate.ProjectedHalfword
import RiscvZkvm.Rv64.Logic.ByteOps
import CommitGolfCandidate.ProofCodec
import CommitGolfCandidate.RegisterPreservation

/-! The opener's pack postpass: the common exit block jumps to code appended at word 1435
that rewrites the unpacked proof buffer in place into `ProofCodec.pack`. -/
namespace TwoPermutationPrototype.PackedOpening.Pack
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64 OracleComp
set_option maxRecDepth 65536
set_option Elab.async false

def packCode : List Instr := [
  .ADDI .x7 .x0 48, .MUL .x7 .x16 .x7, .SUB .x8 .x11 .x7, .ADDI .x9 .x0 30, .DIVU .x8 .x8 .x9, .ADDI .x18 .x0 1,
  .SLLI .x18 .x18 33, .ADD .x18 .x18 .x20, .ADDI .x19 .x8 3, .SRLI .x19 .x19 2, .SLLI .x19 .x19 2, .ADDI .x9 .x0 15,
  .MUL .x9 .x16 .x9, .ADDI .x22 .x0 0, .BEQ .x22 .x19 112, .ADDI .x23 .x0 0, .BGEU .x22 .x8 88, .BGEU .x22 .x9 48,
  .JAL .x0 1228, .DIVU .x25 .x22 .x24, .MUL .x26 .x25 .x24, .SUB .x26 .x22 .x26, .ADDI .x24 .x0 498, .MUL .x25 .x25 .x24,
  .ADDI .x25 .x25 48, .ADDI .x24 .x0 30, .MUL .x26 .x26 .x24, .ADD .x25 .x25 .x26, .JAL .x0 28, .SUB .x26 .x22 .x9,
  .ADDI .x24 .x0 30, .MUL .x26 .x26 .x24, .ADDI .x24 .x0 498, .MUL .x25 .x16 .x24, .ADD .x25 .x25 .x26, .ADD .x25 .x25 .x20,
  .LBU .x23 .x25 29, .ANDI .x23 .x23 63, .ADD .x24 .x18 .x22, .SB .x24 .x23 0, .ADDI .x22 .x22 1, .JAL .x0 2097044,
  .ADDI .x24 .x0 29, .MUL .x27 .x8 .x24, .ADD .x27 .x27 .x7, .ADDI .x29 .x0 483, .MUL .x29 .x16 .x29, .ADDI .x22 .x0 0,
  .ADD .x25 .x20 .x0, .ADD .x22 .x20 .x0, .ADD .x29 .x27 .x20, .ADDI .x30 .x16 0, .ADDI .x26 .x0 48, .ADDI .x28 .x0 15,
  .BNE .x30 .x0 12, .ADDI .x26 .x0 29, .ADDI .x28 .x0 4095, .BEQ .x22 .x29 124, .BEQ .x30 .x0 8, .JAL .x0 1276,
  .SUB .x28 .x29 .x22, .ADDI .x24 .x0 29, .DIVU .x28 .x28 .x24, .JAL .x0 796, .ADDI .x0 .x0 0, .ADDI .x0 .x0 0,
  .ADDI .x0 .x0 0, .ADDI .x0 .x0 0, .ADDI .x0 .x0 0, .ADDI .x0 .x0 0, .ADDI .x0 .x0 0, .ADDI .x0 .x0 0,
  .ADDI .x0 .x0 0, .ADDI .x0 .x0 0, .ADDI .x0 .x0 0, .ADDI .x0 .x0 0, .ADDI .x0 .x0 0, .ADDI .x0 .x0 0,
  .ADDI .x0 .x0 0, .ADDI .x0 .x0 0, .ADDI .x0 .x0 0, .ADDI .x0 .x0 0, .ADDI .x0 .x0 0, .ADDI .x0 .x0 0,
  .ADDI .x0 .x0 0, .ADDI .x0 .x0 0, .ADDI .x0 .x0 0, .ADDI .x0 .x0 0, .ADDI .x22 .x0 0, .ADD .x26 .x27 .x20,
  .BEQ .x22 .x19 80, .ADD .x25 .x18 .x22, .LBU .x23 .x25 0, .LBU .x24 .x25 1, .SLLI .x24 .x24 6, .OR .x23 .x23 .x24,
  .LBU .x24 .x25 2, .SLLI .x24 .x24 12, .OR .x23 .x23 .x24, .LBU .x24 .x25 3, .SLLI .x24 .x24 18, .OR .x23 .x23 .x24,
  .SB .x26 .x23 0, .SRLI .x23 .x23 8, .SB .x26 .x23 1, .SRLI .x23 .x23 8, .SB .x26 .x23 2, .ADDI .x26 .x26 3,
  .ADDI .x22 .x22 4, .JAL .x0 2097076, .SRLI .x24 .x19 2, .ADD .x23 .x24 .x24, .ADD .x24 .x23 .x24, .ADD .x11 .x27 .x24,
  .ECALL]

theorem pack_code_length : packCode.length = 115 := rfl

/-- The unrolled copy appended after the counter-salt prefix, at image words 1597..1759
(packer indices 162..377): an unreachable 48-byte head copy, the 29-byte segment copy of a footer digest and the
unrolled record gather. -/
def appCode : List Instr := [
  .LBU .x23 .x25 0, .SB .x22 .x23 0, .LBU .x23 .x25 1, .SB .x22 .x23 1, .LBU .x23 .x25 2, .SB .x22 .x23 2,
  .LBU .x23 .x25 3, .SB .x22 .x23 3, .LBU .x23 .x25 4, .SB .x22 .x23 4, .LBU .x23 .x25 5, .SB .x22 .x23 5,
  .LBU .x23 .x25 6, .SB .x22 .x23 6, .LBU .x23 .x25 7, .SB .x22 .x23 7, .LBU .x23 .x25 8, .SB .x22 .x23 8,
  .LBU .x23 .x25 9, .SB .x22 .x23 9, .LBU .x23 .x25 10, .SB .x22 .x23 10, .LBU .x23 .x25 11, .SB .x22 .x23 11,
  .LBU .x23 .x25 12, .SB .x22 .x23 12, .LBU .x23 .x25 13, .SB .x22 .x23 13, .LBU .x23 .x25 14, .SB .x22 .x23 14,
  .LBU .x23 .x25 15, .SB .x22 .x23 15, .LBU .x23 .x25 16, .SB .x22 .x23 16, .LBU .x23 .x25 17, .SB .x22 .x23 17,
  .LBU .x23 .x25 18, .SB .x22 .x23 18, .LBU .x23 .x25 19, .SB .x22 .x23 19, .LBU .x23 .x25 20, .SB .x22 .x23 20,
  .LBU .x23 .x25 21, .SB .x22 .x23 21, .LBU .x23 .x25 22, .SB .x22 .x23 22, .LBU .x23 .x25 23, .SB .x22 .x23 23,
  .LBU .x23 .x25 24, .SB .x22 .x23 24, .LBU .x23 .x25 25, .SB .x22 .x23 25, .LBU .x23 .x25 26, .SB .x22 .x23 26,
  .LBU .x23 .x25 27, .SB .x22 .x23 27, .LBU .x23 .x25 28, .SB .x22 .x23 28, .LBU .x23 .x25 29, .SB .x22 .x23 29,
  .LBU .x23 .x25 30, .SB .x22 .x23 30, .LBU .x23 .x25 31, .SB .x22 .x23 31, .LBU .x23 .x25 32, .SB .x22 .x23 32,
  .LBU .x23 .x25 33, .SB .x22 .x23 33, .LBU .x23 .x25 34, .SB .x22 .x23 34, .LBU .x23 .x25 35, .SB .x22 .x23 35,
  .LBU .x23 .x25 36, .SB .x22 .x23 36, .LBU .x23 .x25 37, .SB .x22 .x23 37, .LBU .x23 .x25 38, .SB .x22 .x23 38,
  .LBU .x23 .x25 39, .SB .x22 .x23 39, .LBU .x23 .x25 40, .SB .x22 .x23 40, .LBU .x23 .x25 41, .SB .x22 .x23 41,
  .LBU .x23 .x25 42, .SB .x22 .x23 42, .LBU .x23 .x25 43, .SB .x22 .x23 43, .LBU .x23 .x25 44, .SB .x22 .x23 44,
  .LBU .x23 .x25 45, .SB .x22 .x23 45, .LBU .x23 .x25 46, .SB .x22 .x23 46, .LBU .x23 .x25 47, .SB .x22 .x23 47,
  .ADDI .x25 .x25 48, .ADDI .x22 .x22 48, .ADDI .x30 .x30 4095, .ADDI .x28 .x0 15, .LBU .x23 .x25 0, .SB .x22 .x23 0,
  .LBU .x23 .x25 1, .SB .x22 .x23 1, .LBU .x23 .x25 2, .SB .x22 .x23 2, .LBU .x23 .x25 3, .SB .x22 .x23 3,
  .LBU .x23 .x25 4, .SB .x22 .x23 4, .LBU .x23 .x25 5, .SB .x22 .x23 5, .LBU .x23 .x25 6, .SB .x22 .x23 6,
  .LBU .x23 .x25 7, .SB .x22 .x23 7, .LBU .x23 .x25 8, .SB .x22 .x23 8, .LBU .x23 .x25 9, .SB .x22 .x23 9,
  .LBU .x23 .x25 10, .SB .x22 .x23 10, .LBU .x23 .x25 11, .SB .x22 .x23 11, .LBU .x23 .x25 12, .SB .x22 .x23 12,
  .LBU .x23 .x25 13, .SB .x22 .x23 13, .LBU .x23 .x25 14, .SB .x22 .x23 14, .LBU .x23 .x25 15, .SB .x22 .x23 15,
  .LBU .x23 .x25 16, .SB .x22 .x23 16, .LBU .x23 .x25 17, .SB .x22 .x23 17, .LBU .x23 .x25 18, .SB .x22 .x23 18,
  .LBU .x23 .x25 19, .SB .x22 .x23 19, .LBU .x23 .x25 20, .SB .x22 .x23 20, .LBU .x23 .x25 21, .SB .x22 .x23 21,
  .LBU .x23 .x25 22, .SB .x22 .x23 22, .LBU .x23 .x25 23, .SB .x22 .x23 23, .LBU .x23 .x25 24, .SB .x22 .x23 24,
  .LBU .x23 .x25 25, .SB .x22 .x23 25, .LBU .x23 .x25 26, .SB .x22 .x23 26, .LBU .x23 .x25 27, .SB .x22 .x23 27,
  .LBU .x23 .x25 28, .SB .x22 .x23 28, .ADDI .x25 .x25 30, .ADDI .x22 .x22 29, .ADDI .x28 .x28 4095, .BNE .x28 .x0 7948,
  .JAL .x0 2096084, .ADD .x25 .x20 .x0, .ADD .x24 .x18 .x0, .LBU .x23 .x25 77, .ANDI .x23 .x23 63, .SB .x24 .x23 0,
  .LBU .x23 .x25 107, .ANDI .x23 .x23 63, .SB .x24 .x23 1, .LBU .x23 .x25 137, .ANDI .x23 .x23 63, .SB .x24 .x23 2,
  .LBU .x23 .x25 167, .ANDI .x23 .x23 63, .SB .x24 .x23 3, .LBU .x23 .x25 197, .ANDI .x23 .x23 63, .SB .x24 .x23 4,
  .LBU .x23 .x25 227, .ANDI .x23 .x23 63, .SB .x24 .x23 5, .LBU .x23 .x25 257, .ANDI .x23 .x23 63, .SB .x24 .x23 6,
  .LBU .x23 .x25 287, .ANDI .x23 .x23 63, .SB .x24 .x23 7, .LBU .x23 .x25 317, .ANDI .x23 .x23 63, .SB .x24 .x23 8,
  .LBU .x23 .x25 347, .ANDI .x23 .x23 63, .SB .x24 .x23 9, .LBU .x23 .x25 377, .ANDI .x23 .x23 63, .SB .x24 .x23 10,
  .LBU .x23 .x25 407, .ANDI .x23 .x23 63, .SB .x24 .x23 11, .LBU .x23 .x25 437, .ANDI .x23 .x23 63, .SB .x24 .x23 12,
  .LBU .x23 .x25 467, .ANDI .x23 .x23 63, .SB .x24 .x23 13, .LBU .x23 .x25 497, .ANDI .x23 .x23 63, .SB .x24 .x23 14,
  .ADDI .x25 .x25 498, .ADDI .x24 .x24 15, .ADDI .x22 .x22 15, .BLTU .x22 .x9 8000, .JAL .x0 2095704, .ADDI .x0 .x0 0]

theorem app_code_length : appCode.length = 216 := rfl

inductive BD where
  | z
  | j
  | s (x : Nat)
  deriving DecidableEq

inductive Op where
  | ld (rd : Reg) (m : Nat)
  | srli (rd rs : Reg) (a : Nat)
  | slli (rd rs : Reg) (a : Nat)
  | or (rd r1 r2 : Reg)
  | sd (rs : Reg) (o : Nat)
  | sh (rs : Reg) (o : Nat)
  | sb (rs : Reg) (o : Nat)

/-- `ld rd m` loads from `x25 + m - 8`. -/
def opInstr : Op → Instr
  | .ld rd m => .LD rd .x25 (BitVec.ofNat 12 ((m + 4088) % 4096))
  | .srli rd rs a => .SRLI rd rs (BitVec.ofNat 6 (8*a))
  | .slli rd rs a => .SLLI rd rs (BitVec.ofNat 6 (8*a))
  | .or rd r1 r2 => .OR rd r1 r2
  | .sd rs o => .SD .x22 rs (BitVec.ofNat 12 o)
  | .sh rs o => .SH .x22 rs (BitVec.ofNat 12 o)
  | .sb rs o => .SB .x22 rs (BitVec.ofNat 12 o)

def scratchReg : Reg → Bool
  | .x6 | .x7 | .x8 | .x23 | .x24 => true
  | _ => false


def opsV0 : List Op := [
  .ld .x6 8, .sd .x6 0, .ld .x7 16, .sd .x7 8, .ld .x8 24, .sd .x8 16, .ld .x6 32,
  .sd .x6 24, .ld .x7 40, .sd .x7 32, .ld .x8 48, .sd .x8 40, .ld .x6 56, .sd .x6 48,
  .ld .x7 64, .sd .x7 56, .ld .x8 72, .sd .x8 64, .ld .x6 80, .ld .x7 88, .slli .x23 .x6 3,
  .srli .x23 .x23 3, .srli .x24 .x6 6, .slli .x24 .x24 5, .or .x23 .x23 .x24, .slli .x24 .x7 7, .or .x23 .x23 .x24, .sd .x23 72,
  .ld .x8 96, .srli .x23 .x7 1, .slli .x24 .x8 7, .or .x23 .x23 .x24, .sd .x23 80, .ld .x6 104, .srli .x23 .x8 1,
  .slli .x24 .x6 7, .or .x23 .x23 .x24, .sd .x23 88, .ld .x7 112, .srli .x23 .x6 1, .slli .x24 .x7 7, .or .x23 .x23 .x24,
  .sd .x23 96, .ld .x8 120, .slli .x23 .x7 5, .srli .x23 .x23 6, .srli .x24 .x7 4, .slli .x24 .x24 2, .or .x23 .x23 .x24,
  .slli .x24 .x8 6, .or .x23 .x23 .x24, .sd .x23 104, .ld .x6 128, .srli .x23 .x8 2, .slli .x24 .x6 6, .or .x23 .x23 .x24,
  .sd .x23 112, .ld .x7 136, .srli .x23 .x6 2, .slli .x24 .x7 6, .or .x23 .x23 .x24, .sd .x23 120, .ld .x8 144,
  .srli .x23 .x7 2, .slli .x24 .x8 7, .srli .x24 .x24 1, .or .x23 .x23 .x24, .srli .x24 .x8 2, .slli .x24 .x24 7, .or .x23 .x23 .x24,
  .sd .x23 128, .ld .x6 152, .srli .x23 .x8 3, .slli .x24 .x6 5, .or .x23 .x23 .x24, .sd .x23 136, .ld .x7 160,
  .srli .x23 .x6 3, .slli .x24 .x7 5, .or .x23 .x23 .x24, .sd .x23 144, .ld .x8 168, .srli .x23 .x7 3, .slli .x24 .x8 5,
  .or .x23 .x23 .x24, .sd .x23 152, .ld .x6 176, .slli .x23 .x8 1, .srli .x23 .x23 4, .slli .x24 .x6 4, .or .x23 .x23 .x24,
  .sd .x23 160, .ld .x7 184, .srli .x23 .x6 4, .slli .x24 .x7 4, .or .x23 .x23 .x24, .sd .x23 168, .ld .x8 192,
  .srli .x23 .x7 4, .slli .x24 .x8 4, .or .x23 .x23 .x24, .sd .x23 176, .ld .x6 200, .srli .x23 .x8 4, .slli .x24 .x6 4,
  .or .x23 .x23 .x24, .sd .x23 184, .ld .x7 208, .slli .x23 .x6 3, .srli .x23 .x23 7, .srli .x24 .x6 6, .slli .x24 .x24 1,
  .or .x23 .x23 .x24, .slli .x24 .x7 3, .or .x23 .x23 .x24, .sd .x23 192, .ld .x8 216, .srli .x23 .x7 5, .slli .x24 .x8 3,
  .or .x23 .x23 .x24, .sd .x23 200, .ld .x6 224, .srli .x23 .x8 5, .slli .x24 .x6 3, .or .x23 .x23 .x24, .sd .x23 208,
  .ld .x7 232, .srli .x23 .x6 5, .slli .x24 .x7 5, .srli .x24 .x24 2, .or .x23 .x23 .x24, .srli .x24 .x7 4, .slli .x24 .x24 6,
  .or .x23 .x23 .x24, .sd .x23 216, .ld .x8 240, .srli .x23 .x7 6, .slli .x24 .x8 2, .or .x23 .x23 .x24, .sd .x23 224,
  .ld .x6 248, .srli .x23 .x8 6, .slli .x24 .x6 2, .or .x23 .x23 .x24, .sd .x23 232, .ld .x7 256, .srli .x23 .x6 6,
  .slli .x24 .x7 2, .or .x23 .x23 .x24, .sd .x23 240, .ld .x8 264, .srli .x23 .x7 6, .slli .x24 .x8 7, .srli .x24 .x24 5,
  .or .x23 .x23 .x24, .srli .x24 .x8 2, .slli .x24 .x24 3, .or .x23 .x23 .x24, .sd .x23 248, .ld .x6 272, .srli .x23 .x8 7,
  .slli .x24 .x6 1, .or .x23 .x23 .x24, .sd .x23 256, .ld .x7 280, .srli .x23 .x6 7, .slli .x24 .x7 1, .or .x23 .x23 .x24,
  .sd .x23 264, .ld .x8 288, .srli .x23 .x7 7, .slli .x24 .x8 1, .or .x23 .x23 .x24, .sd .x23 272, .ld .x6 296,
  .sd .x6 280, .ld .x7 304, .sd .x7 288, .ld .x8 312, .sd .x8 296, .ld .x6 320, .ld .x7 328,
  .slli .x23 .x6 3, .srli .x23 .x23 3, .srli .x24 .x6 6, .slli .x24 .x24 5, .or .x23 .x23 .x24, .slli .x24 .x7 7, .or .x23 .x23 .x24,
  .sd .x23 304, .ld .x8 336, .srli .x23 .x7 1, .slli .x24 .x8 7, .or .x23 .x23 .x24, .sd .x23 312, .ld .x6 344,
  .srli .x23 .x8 1, .slli .x24 .x6 7, .or .x23 .x23 .x24, .sd .x23 320, .ld .x7 352, .srli .x23 .x6 1, .slli .x24 .x7 7,
  .or .x23 .x23 .x24, .sd .x23 328, .ld .x8 360, .slli .x23 .x7 5, .srli .x23 .x23 6, .srli .x24 .x7 4, .slli .x24 .x24 2,
  .or .x23 .x23 .x24, .slli .x24 .x8 6, .or .x23 .x23 .x24, .sd .x23 336, .ld .x6 368, .srli .x23 .x8 2, .slli .x24 .x6 6,
  .or .x23 .x23 .x24, .sd .x23 344, .ld .x7 376, .srli .x23 .x6 2, .slli .x24 .x7 6, .or .x23 .x23 .x24, .sd .x23 352,
  .ld .x8 384, .srli .x23 .x7 2, .slli .x24 .x8 7, .srli .x24 .x24 1, .or .x23 .x23 .x24, .srli .x24 .x8 2, .slli .x24 .x24 7,
  .or .x23 .x23 .x24, .sd .x23 360, .ld .x6 392, .srli .x23 .x8 3, .slli .x24 .x6 5, .or .x23 .x23 .x24, .sd .x23 368,
  .ld .x7 400, .srli .x23 .x6 3, .slli .x24 .x7 5, .or .x23 .x23 .x24, .sd .x23 376, .ld .x8 408, .srli .x23 .x7 3,
  .slli .x24 .x8 5, .or .x23 .x23 .x24, .sd .x23 384, .ld .x6 416, .slli .x23 .x8 1, .srli .x23 .x23 4, .slli .x24 .x6 4,
  .or .x23 .x23 .x24, .sd .x23 392, .ld .x7 424, .srli .x23 .x6 4, .slli .x24 .x7 4, .or .x23 .x23 .x24, .sd .x23 400,
  .ld .x8 432, .srli .x23 .x7 4, .slli .x24 .x8 4, .or .x23 .x23 .x24, .sd .x23 408, .ld .x6 440, .srli .x23 .x8 4,
  .slli .x24 .x6 4, .or .x23 .x23 .x24, .sd .x23 416, .ld .x7 448, .slli .x23 .x6 3, .srli .x23 .x23 7, .srli .x24 .x6 6,
  .slli .x24 .x24 1, .or .x23 .x23 .x24, .slli .x24 .x7 3, .or .x23 .x23 .x24, .sd .x23 424, .ld .x8 456, .srli .x23 .x7 5,
  .slli .x24 .x8 3, .or .x23 .x23 .x24, .sd .x23 432, .ld .x6 464, .srli .x23 .x8 5, .slli .x24 .x6 3, .or .x23 .x23 .x24,
  .sd .x23 440, .ld .x7 472, .srli .x23 .x6 5, .slli .x24 .x7 5, .srli .x24 .x24 2, .or .x23 .x23 .x24, .srli .x24 .x7 4,
  .slli .x24 .x24 6, .or .x23 .x23 .x24, .sd .x23 448, .ld .x8 480, .srli .x23 .x7 6, .slli .x24 .x8 2, .or .x23 .x23 .x24,
  .sd .x23 456, .ld .x6 488, .srli .x23 .x8 6, .slli .x24 .x6 2, .or .x23 .x23 .x24, .sd .x23 464, .ld .x7 496,
  .srli .x23 .x6 6, .slli .x24 .x7 2, .or .x23 .x23 .x24, .sd .x23 472, .srli .x23 .x7 6, .sh .x23 480, .ld .x8 504,
  .sb .x8 482]

def tailV0 : List Instr := [.ADDI .x25 .x25 498, .ADDI .x22 .x22 483, .ADDI .x30 .x30 4095, .BEQ .x30 .x0 8, .JAL .x0 2744, .JAL .x0 2094584]

def opsV1 : List Op := [
  .ld .x6 2, .srli .x23 .x6 6, .sb .x23 0, .srli .x23 .x6 7, .sb .x23 1, .ld .x7 10, .sb .x7 2,
  .srli .x23 .x7 1, .sh .x23 3, .srli .x23 .x7 3, .sh .x23 5, .ld .x8 18, .srli .x23 .x7 5, .slli .x24 .x8 3,
  .or .x23 .x23 .x24, .sd .x23 7, .ld .x6 26, .srli .x23 .x8 5, .slli .x24 .x6 3, .or .x23 .x23 .x24, .sd .x23 15,
  .ld .x7 34, .srli .x23 .x6 5, .slli .x24 .x7 3, .or .x23 .x23 .x24, .sd .x23 23, .ld .x8 42, .srli .x23 .x7 5,
  .slli .x24 .x8 3, .or .x23 .x23 .x24, .sd .x23 31, .ld .x6 50, .srli .x23 .x8 5, .slli .x24 .x6 3, .or .x23 .x23 .x24,
  .sd .x23 39, .ld .x7 58, .srli .x23 .x6 5, .slli .x24 .x7 3, .or .x23 .x23 .x24, .sd .x23 47, .ld .x8 66,
  .srli .x23 .x7 5, .slli .x24 .x8 3, .or .x23 .x23 .x24, .sd .x23 55, .ld .x6 74, .srli .x23 .x8 5, .slli .x24 .x6 3,
  .or .x23 .x23 .x24, .sd .x23 63, .ld .x7 82, .srli .x23 .x6 5, .slli .x24 .x7 5, .srli .x24 .x24 2, .or .x23 .x23 .x24,
  .srli .x24 .x7 4, .slli .x24 .x24 6, .or .x23 .x23 .x24, .sd .x23 71, .ld .x8 90, .srli .x23 .x7 6, .slli .x24 .x8 2,
  .or .x23 .x23 .x24, .sd .x23 79, .ld .x6 98, .srli .x23 .x8 6, .slli .x24 .x6 2, .or .x23 .x23 .x24, .sd .x23 87,
  .ld .x7 106, .srli .x23 .x6 6, .slli .x24 .x7 2, .or .x23 .x23 .x24, .sd .x23 95, .ld .x8 114, .srli .x23 .x7 6,
  .slli .x24 .x8 7, .srli .x24 .x24 5, .or .x23 .x23 .x24, .srli .x24 .x8 2, .slli .x24 .x24 3, .or .x23 .x23 .x24, .sd .x23 103,
  .ld .x6 122, .srli .x23 .x8 7, .slli .x24 .x6 1, .or .x23 .x23 .x24, .sd .x23 111, .ld .x7 130, .srli .x23 .x6 7,
  .slli .x24 .x7 1, .or .x23 .x23 .x24, .sd .x23 119, .ld .x8 138, .srli .x23 .x7 7, .slli .x24 .x8 1, .or .x23 .x23 .x24,
  .sd .x23 127, .ld .x6 146, .sd .x6 135, .ld .x7 154, .sd .x7 143, .ld .x8 162, .sd .x8 151,
  .ld .x6 170, .ld .x7 178, .slli .x23 .x6 3, .srli .x23 .x23 3, .srli .x24 .x6 6, .slli .x24 .x24 5, .or .x23 .x23 .x24,
  .slli .x24 .x7 7, .or .x23 .x23 .x24, .sd .x23 159, .ld .x8 186, .srli .x23 .x7 1, .slli .x24 .x8 7, .or .x23 .x23 .x24,
  .sd .x23 167, .ld .x6 194, .srli .x23 .x8 1, .slli .x24 .x6 7, .or .x23 .x23 .x24, .sd .x23 175, .ld .x7 202,
  .srli .x23 .x6 1, .slli .x24 .x7 7, .or .x23 .x23 .x24, .sd .x23 183, .ld .x8 210, .slli .x23 .x7 5, .srli .x23 .x23 6,
  .srli .x24 .x7 4, .slli .x24 .x24 2, .or .x23 .x23 .x24, .slli .x24 .x8 6, .or .x23 .x23 .x24, .sd .x23 191, .ld .x6 218,
  .srli .x23 .x8 2, .slli .x24 .x6 6, .or .x23 .x23 .x24, .sd .x23 199, .ld .x7 226, .srli .x23 .x6 2, .slli .x24 .x7 6,
  .or .x23 .x23 .x24, .sd .x23 207, .ld .x8 234, .srli .x23 .x7 2, .slli .x24 .x8 7, .srli .x24 .x24 1, .or .x23 .x23 .x24,
  .srli .x24 .x8 2, .slli .x24 .x24 7, .or .x23 .x23 .x24, .sd .x23 215, .ld .x6 242, .srli .x23 .x8 3, .slli .x24 .x6 5,
  .or .x23 .x23 .x24, .sd .x23 223, .ld .x7 250, .srli .x23 .x6 3, .slli .x24 .x7 5, .or .x23 .x23 .x24, .sd .x23 231,
  .ld .x8 258, .srli .x23 .x7 3, .slli .x24 .x8 5, .or .x23 .x23 .x24, .sd .x23 239, .ld .x6 266, .slli .x23 .x8 1,
  .srli .x23 .x23 4, .slli .x24 .x6 4, .or .x23 .x23 .x24, .sd .x23 247, .ld .x7 274, .srli .x23 .x6 4, .slli .x24 .x7 4,
  .or .x23 .x23 .x24, .sd .x23 255, .ld .x8 282, .srli .x23 .x7 4, .slli .x24 .x8 4, .or .x23 .x23 .x24, .sd .x23 263,
  .ld .x6 290, .srli .x23 .x8 4, .slli .x24 .x6 4, .or .x23 .x23 .x24, .sd .x23 271, .ld .x7 298, .slli .x23 .x6 3,
  .srli .x23 .x23 7, .srli .x24 .x6 6, .slli .x24 .x24 1, .or .x23 .x23 .x24, .slli .x24 .x7 3, .or .x23 .x23 .x24, .sd .x23 279,
  .ld .x8 306, .srli .x23 .x7 5, .slli .x24 .x8 3, .or .x23 .x23 .x24, .sd .x23 287, .ld .x6 314, .srli .x23 .x8 5,
  .slli .x24 .x6 3, .or .x23 .x23 .x24, .sd .x23 295, .ld .x7 322, .srli .x23 .x6 5, .slli .x24 .x7 5, .srli .x24 .x24 2,
  .or .x23 .x23 .x24, .srli .x24 .x7 4, .slli .x24 .x24 6, .or .x23 .x23 .x24, .sd .x23 303, .ld .x8 330, .srli .x23 .x7 6,
  .slli .x24 .x8 2, .or .x23 .x23 .x24, .sd .x23 311, .ld .x6 338, .srli .x23 .x8 6, .slli .x24 .x6 2, .or .x23 .x23 .x24,
  .sd .x23 319, .ld .x7 346, .srli .x23 .x6 6, .slli .x24 .x7 2, .or .x23 .x23 .x24, .sd .x23 327, .ld .x8 354,
  .srli .x23 .x7 6, .slli .x24 .x8 7, .srli .x24 .x24 5, .or .x23 .x23 .x24, .srli .x24 .x8 2, .slli .x24 .x24 3, .or .x23 .x23 .x24,
  .sd .x23 335, .ld .x6 362, .srli .x23 .x8 7, .slli .x24 .x6 1, .or .x23 .x23 .x24, .sd .x23 343, .ld .x7 370,
  .srli .x23 .x6 7, .slli .x24 .x7 1, .or .x23 .x23 .x24, .sd .x23 351, .ld .x8 378, .srli .x23 .x7 7, .slli .x24 .x8 1,
  .or .x23 .x23 .x24, .sd .x23 359, .ld .x6 386, .sd .x6 367, .ld .x7 394, .sd .x7 375, .ld .x8 402,
  .sd .x8 383, .ld .x6 410, .ld .x7 418, .slli .x23 .x6 3, .srli .x23 .x23 3, .srli .x24 .x6 6, .slli .x24 .x24 5,
  .or .x23 .x23 .x24, .slli .x24 .x7 7, .or .x23 .x23 .x24, .sd .x23 391, .ld .x8 426, .srli .x23 .x7 1, .slli .x24 .x8 7,
  .or .x23 .x23 .x24, .sd .x23 399, .ld .x6 434, .srli .x23 .x8 1, .slli .x24 .x6 7, .or .x23 .x23 .x24, .sd .x23 407,
  .ld .x7 442, .srli .x23 .x6 1, .slli .x24 .x7 7, .or .x23 .x23 .x24, .sd .x23 415, .ld .x8 450, .slli .x23 .x7 5,
  .srli .x23 .x23 6, .srli .x24 .x7 4, .slli .x24 .x24 2, .or .x23 .x23 .x24, .slli .x24 .x8 6, .or .x23 .x23 .x24, .sd .x23 423,
  .ld .x6 458, .srli .x23 .x8 2, .slli .x24 .x6 6, .or .x23 .x23 .x24, .sd .x23 431, .ld .x7 466, .srli .x23 .x6 2,
  .slli .x24 .x7 6, .or .x23 .x23 .x24, .sd .x23 439, .ld .x8 474, .srli .x23 .x7 2, .slli .x24 .x8 7, .srli .x24 .x24 1,
  .or .x23 .x23 .x24, .srli .x24 .x8 2, .slli .x24 .x24 7, .or .x23 .x23 .x24, .sd .x23 447, .ld .x6 482, .srli .x23 .x8 3,
  .slli .x24 .x6 5, .or .x23 .x23 .x24, .sd .x23 455, .ld .x7 490, .srli .x23 .x6 3, .slli .x24 .x7 5, .or .x23 .x23 .x24,
  .sd .x23 463, .ld .x8 498, .srli .x23 .x7 3, .slli .x24 .x8 5, .or .x23 .x23 .x24, .sd .x23 471, .srli .x23 .x8 3,
  .sh .x23 479, .srli .x23 .x8 5, .sh .x23 481]

def tailV1 : List Instr := [.ADDI .x25 .x25 498, .ADDI .x22 .x22 483, .ADDI .x30 .x30 4095, .BEQ .x30 .x0 8, .JAL .x0 2732, .JAL .x0 2093204]

def opsV2 : List Op := [
  .ld .x6 4, .srli .x23 .x6 4, .sh .x23 0, .srli .x23 .x6 6, .sh .x23 2, .ld .x7 12, .sh .x7 4,
  .ld .x8 20, .srli .x23 .x7 2, .slli .x24 .x8 6, .or .x23 .x23 .x24, .sd .x23 6, .ld .x6 28, .srli .x23 .x8 2,
  .slli .x24 .x6 6, .or .x23 .x23 .x24, .sd .x23 14, .ld .x7 36, .srli .x23 .x6 2, .slli .x24 .x7 6, .or .x23 .x23 .x24,
  .sd .x23 22, .ld .x8 44, .srli .x23 .x7 2, .slli .x24 .x8 6, .or .x23 .x23 .x24, .sd .x23 30, .ld .x6 52,
  .srli .x23 .x8 2, .slli .x24 .x6 6, .or .x23 .x23 .x24, .sd .x23 38, .ld .x7 60, .srli .x23 .x6 2, .slli .x24 .x7 6,
  .or .x23 .x23 .x24, .sd .x23 46, .ld .x8 68, .srli .x23 .x7 2, .slli .x24 .x8 6, .or .x23 .x23 .x24, .sd .x23 54,
  .ld .x6 76, .srli .x23 .x8 2, .slli .x24 .x6 6, .or .x23 .x23 .x24, .sd .x23 62, .ld .x7 84, .srli .x23 .x6 2,
  .slli .x24 .x7 7, .srli .x24 .x24 1, .or .x23 .x23 .x24, .srli .x24 .x7 2, .slli .x24 .x24 7, .or .x23 .x23 .x24, .sd .x23 70,
  .ld .x8 92, .srli .x23 .x7 3, .slli .x24 .x8 5, .or .x23 .x23 .x24, .sd .x23 78, .ld .x6 100, .srli .x23 .x8 3,
  .slli .x24 .x6 5, .or .x23 .x23 .x24, .sd .x23 86, .ld .x7 108, .srli .x23 .x6 3, .slli .x24 .x7 5, .or .x23 .x23 .x24,
  .sd .x23 94, .ld .x8 116, .slli .x23 .x7 1, .srli .x23 .x23 4, .slli .x24 .x8 4, .or .x23 .x23 .x24, .sd .x23 102,
  .ld .x6 124, .srli .x23 .x8 4, .slli .x24 .x6 4, .or .x23 .x23 .x24, .sd .x23 110, .ld .x7 132, .srli .x23 .x6 4,
  .slli .x24 .x7 4, .or .x23 .x23 .x24, .sd .x23 118, .ld .x8 140, .srli .x23 .x7 4, .slli .x24 .x8 4, .or .x23 .x23 .x24,
  .sd .x23 126, .ld .x6 148, .slli .x23 .x8 3, .srli .x23 .x23 7, .srli .x24 .x8 6, .slli .x24 .x24 1, .or .x23 .x23 .x24,
  .slli .x24 .x6 3, .or .x23 .x23 .x24, .sd .x23 134, .ld .x7 156, .srli .x23 .x6 5, .slli .x24 .x7 3, .or .x23 .x23 .x24,
  .sd .x23 142, .ld .x8 164, .srli .x23 .x7 5, .slli .x24 .x8 3, .or .x23 .x23 .x24, .sd .x23 150, .ld .x6 172,
  .srli .x23 .x8 5, .slli .x24 .x6 5, .srli .x24 .x24 2, .or .x23 .x23 .x24, .srli .x24 .x6 4, .slli .x24 .x24 6, .or .x23 .x23 .x24,
  .sd .x23 158, .ld .x7 180, .srli .x23 .x6 6, .slli .x24 .x7 2, .or .x23 .x23 .x24, .sd .x23 166, .ld .x8 188,
  .srli .x23 .x7 6, .slli .x24 .x8 2, .or .x23 .x23 .x24, .sd .x23 174, .ld .x6 196, .srli .x23 .x8 6, .slli .x24 .x6 2,
  .or .x23 .x23 .x24, .sd .x23 182, .ld .x7 204, .srli .x23 .x6 6, .slli .x24 .x7 7, .srli .x24 .x24 5, .or .x23 .x23 .x24,
  .srli .x24 .x7 2, .slli .x24 .x24 3, .or .x23 .x23 .x24, .sd .x23 190, .ld .x8 212, .srli .x23 .x7 7, .slli .x24 .x8 1,
  .or .x23 .x23 .x24, .sd .x23 198, .ld .x6 220, .srli .x23 .x8 7, .slli .x24 .x6 1, .or .x23 .x23 .x24, .sd .x23 206,
  .ld .x7 228, .srli .x23 .x6 7, .slli .x24 .x7 1, .or .x23 .x23 .x24, .sd .x23 214, .ld .x8 236, .sd .x8 222,
  .ld .x6 244, .sd .x6 230, .ld .x7 252, .sd .x7 238, .ld .x8 260, .ld .x6 268, .slli .x23 .x8 3,
  .srli .x23 .x23 3, .srli .x24 .x8 6, .slli .x24 .x24 5, .or .x23 .x23 .x24, .slli .x24 .x6 7, .or .x23 .x23 .x24, .sd .x23 246,
  .ld .x7 276, .srli .x23 .x6 1, .slli .x24 .x7 7, .or .x23 .x23 .x24, .sd .x23 254, .ld .x8 284, .srli .x23 .x7 1,
  .slli .x24 .x8 7, .or .x23 .x23 .x24, .sd .x23 262, .ld .x6 292, .srli .x23 .x8 1, .slli .x24 .x6 7, .or .x23 .x23 .x24,
  .sd .x23 270, .ld .x7 300, .slli .x23 .x6 5, .srli .x23 .x23 6, .srli .x24 .x6 4, .slli .x24 .x24 2, .or .x23 .x23 .x24,
  .slli .x24 .x7 6, .or .x23 .x23 .x24, .sd .x23 278, .ld .x8 308, .srli .x23 .x7 2, .slli .x24 .x8 6, .or .x23 .x23 .x24,
  .sd .x23 286, .ld .x6 316, .srli .x23 .x8 2, .slli .x24 .x6 6, .or .x23 .x23 .x24, .sd .x23 294, .ld .x7 324,
  .srli .x23 .x6 2, .slli .x24 .x7 7, .srli .x24 .x24 1, .or .x23 .x23 .x24, .srli .x24 .x7 2, .slli .x24 .x24 7, .or .x23 .x23 .x24,
  .sd .x23 302, .ld .x8 332, .srli .x23 .x7 3, .slli .x24 .x8 5, .or .x23 .x23 .x24, .sd .x23 310, .ld .x6 340,
  .srli .x23 .x8 3, .slli .x24 .x6 5, .or .x23 .x23 .x24, .sd .x23 318, .ld .x7 348, .srli .x23 .x6 3, .slli .x24 .x7 5,
  .or .x23 .x23 .x24, .sd .x23 326, .ld .x8 356, .slli .x23 .x7 1, .srli .x23 .x23 4, .slli .x24 .x8 4, .or .x23 .x23 .x24,
  .sd .x23 334, .ld .x6 364, .srli .x23 .x8 4, .slli .x24 .x6 4, .or .x23 .x23 .x24, .sd .x23 342, .ld .x7 372,
  .srli .x23 .x6 4, .slli .x24 .x7 4, .or .x23 .x23 .x24, .sd .x23 350, .ld .x8 380, .srli .x23 .x7 4, .slli .x24 .x8 4,
  .or .x23 .x23 .x24, .sd .x23 358, .ld .x6 388, .slli .x23 .x8 3, .srli .x23 .x23 7, .srli .x24 .x8 6, .slli .x24 .x24 1,
  .or .x23 .x23 .x24, .slli .x24 .x6 3, .or .x23 .x23 .x24, .sd .x23 366, .ld .x7 396, .srli .x23 .x6 5, .slli .x24 .x7 3,
  .or .x23 .x23 .x24, .sd .x23 374, .ld .x8 404, .srli .x23 .x7 5, .slli .x24 .x8 3, .or .x23 .x23 .x24, .sd .x23 382,
  .ld .x6 412, .srli .x23 .x8 5, .slli .x24 .x6 5, .srli .x24 .x24 2, .or .x23 .x23 .x24, .srli .x24 .x6 4, .slli .x24 .x24 6,
  .or .x23 .x23 .x24, .sd .x23 390, .ld .x7 420, .srli .x23 .x6 6, .slli .x24 .x7 2, .or .x23 .x23 .x24, .sd .x23 398,
  .ld .x8 428, .srli .x23 .x7 6, .slli .x24 .x8 2, .or .x23 .x23 .x24, .sd .x23 406, .ld .x6 436, .srli .x23 .x8 6,
  .slli .x24 .x6 2, .or .x23 .x23 .x24, .sd .x23 414, .ld .x7 444, .srli .x23 .x6 6, .slli .x24 .x7 7, .srli .x24 .x24 5,
  .or .x23 .x23 .x24, .srli .x24 .x7 2, .slli .x24 .x24 3, .or .x23 .x23 .x24, .sd .x23 422, .ld .x8 452, .srli .x23 .x7 7,
  .slli .x24 .x8 1, .or .x23 .x23 .x24, .sd .x23 430, .ld .x6 460, .srli .x23 .x8 7, .slli .x24 .x6 1, .or .x23 .x23 .x24,
  .sd .x23 438, .ld .x7 468, .srli .x23 .x6 7, .slli .x24 .x7 1, .or .x23 .x23 .x24, .sd .x23 446, .ld .x8 476,
  .sd .x8 454, .ld .x6 484, .sd .x6 462, .ld .x7 492, .sd .x7 470, .ld .x8 500, .sh .x8 478,
  .srli .x23 .x8 2, .sh .x23 480, .srli .x23 .x8 4, .sb .x23 482]

def tailV2 : List Instr := [.ADDI .x25 .x25 498, .ADDI .x22 .x22 483, .ADDI .x30 .x30 4095, .BEQ .x30 .x0 8, .JAL .x0 2744, .JAL .x0 2091848]

def opsV3 : List Op := [
  .ld .x6 6, .srli .x23 .x6 2, .sb .x23 0, .srli .x23 .x6 3, .sh .x23 1, .srli .x23 .x6 5, .sh .x23 3,
  .ld .x7 14, .srli .x23 .x6 7, .slli .x24 .x7 1, .or .x23 .x23 .x24, .sd .x23 5, .ld .x8 22, .srli .x23 .x7 7,
  .slli .x24 .x8 1, .or .x23 .x23 .x24, .sd .x23 13, .ld .x6 30, .srli .x23 .x8 7, .slli .x24 .x6 1, .or .x23 .x23 .x24,
  .sd .x23 21, .ld .x7 38, .srli .x23 .x6 7, .slli .x24 .x7 1, .or .x23 .x23 .x24, .sd .x23 29, .ld .x8 46,
  .srli .x23 .x7 7, .slli .x24 .x8 1, .or .x23 .x23 .x24, .sd .x23 37, .ld .x6 54, .srli .x23 .x8 7, .slli .x24 .x6 1,
  .or .x23 .x23 .x24, .sd .x23 45, .ld .x7 62, .srli .x23 .x6 7, .slli .x24 .x7 1, .or .x23 .x23 .x24, .sd .x23 53,
  .ld .x8 70, .srli .x23 .x7 7, .slli .x24 .x8 1, .or .x23 .x23 .x24, .sd .x23 61, .ld .x6 78, .srli .x23 .x8 7,
  .slli .x24 .x6 1, .or .x23 .x23 .x24, .sd .x23 69, .ld .x7 86, .sd .x7 77, .ld .x8 94, .sd .x8 85,
  .ld .x6 102, .sd .x6 93, .ld .x7 110, .ld .x8 118, .slli .x23 .x7 3, .srli .x23 .x23 3, .srli .x24 .x7 6,
  .slli .x24 .x24 5, .or .x23 .x23 .x24, .slli .x24 .x8 7, .or .x23 .x23 .x24, .sd .x23 101, .ld .x6 126, .srli .x23 .x8 1,
  .slli .x24 .x6 7, .or .x23 .x23 .x24, .sd .x23 109, .ld .x7 134, .srli .x23 .x6 1, .slli .x24 .x7 7, .or .x23 .x23 .x24,
  .sd .x23 117, .ld .x8 142, .srli .x23 .x7 1, .slli .x24 .x8 7, .or .x23 .x23 .x24, .sd .x23 125, .ld .x6 150,
  .slli .x23 .x8 5, .srli .x23 .x23 6, .srli .x24 .x8 4, .slli .x24 .x24 2, .or .x23 .x23 .x24, .slli .x24 .x6 6, .or .x23 .x23 .x24,
  .sd .x23 133, .ld .x7 158, .srli .x23 .x6 2, .slli .x24 .x7 6, .or .x23 .x23 .x24, .sd .x23 141, .ld .x8 166,
  .srli .x23 .x7 2, .slli .x24 .x8 6, .or .x23 .x23 .x24, .sd .x23 149, .ld .x6 174, .srli .x23 .x8 2, .slli .x24 .x6 7,
  .srli .x24 .x24 1, .or .x23 .x23 .x24, .srli .x24 .x6 2, .slli .x24 .x24 7, .or .x23 .x23 .x24, .sd .x23 157, .ld .x7 182,
  .srli .x23 .x6 3, .slli .x24 .x7 5, .or .x23 .x23 .x24, .sd .x23 165, .ld .x8 190, .srli .x23 .x7 3, .slli .x24 .x8 5,
  .or .x23 .x23 .x24, .sd .x23 173, .ld .x6 198, .srli .x23 .x8 3, .slli .x24 .x6 5, .or .x23 .x23 .x24, .sd .x23 181,
  .ld .x7 206, .slli .x23 .x6 1, .srli .x23 .x23 4, .slli .x24 .x7 4, .or .x23 .x23 .x24, .sd .x23 189, .ld .x8 214,
  .srli .x23 .x7 4, .slli .x24 .x8 4, .or .x23 .x23 .x24, .sd .x23 197, .ld .x6 222, .srli .x23 .x8 4, .slli .x24 .x6 4,
  .or .x23 .x23 .x24, .sd .x23 205, .ld .x7 230, .srli .x23 .x6 4, .slli .x24 .x7 4, .or .x23 .x23 .x24, .sd .x23 213,
  .ld .x8 238, .slli .x23 .x7 3, .srli .x23 .x23 7, .srli .x24 .x7 6, .slli .x24 .x24 1, .or .x23 .x23 .x24, .slli .x24 .x8 3,
  .or .x23 .x23 .x24, .sd .x23 221, .ld .x6 246, .srli .x23 .x8 5, .slli .x24 .x6 3, .or .x23 .x23 .x24, .sd .x23 229,
  .ld .x7 254, .srli .x23 .x6 5, .slli .x24 .x7 3, .or .x23 .x23 .x24, .sd .x23 237, .ld .x8 262, .srli .x23 .x7 5,
  .slli .x24 .x8 5, .srli .x24 .x24 2, .or .x23 .x23 .x24, .srli .x24 .x8 4, .slli .x24 .x24 6, .or .x23 .x23 .x24, .sd .x23 245,
  .ld .x6 270, .srli .x23 .x8 6, .slli .x24 .x6 2, .or .x23 .x23 .x24, .sd .x23 253, .ld .x7 278, .srli .x23 .x6 6,
  .slli .x24 .x7 2, .or .x23 .x23 .x24, .sd .x23 261, .ld .x8 286, .srli .x23 .x7 6, .slli .x24 .x8 2, .or .x23 .x23 .x24,
  .sd .x23 269, .ld .x6 294, .srli .x23 .x8 6, .slli .x24 .x6 7, .srli .x24 .x24 5, .or .x23 .x23 .x24, .srli .x24 .x6 2,
  .slli .x24 .x24 3, .or .x23 .x23 .x24, .sd .x23 277, .ld .x7 302, .srli .x23 .x6 7, .slli .x24 .x7 1, .or .x23 .x23 .x24,
  .sd .x23 285, .ld .x8 310, .srli .x23 .x7 7, .slli .x24 .x8 1, .or .x23 .x23 .x24, .sd .x23 293, .ld .x6 318,
  .srli .x23 .x8 7, .slli .x24 .x6 1, .or .x23 .x23 .x24, .sd .x23 301, .ld .x7 326, .sd .x7 309, .ld .x8 334,
  .sd .x8 317, .ld .x6 342, .sd .x6 325, .ld .x7 350, .ld .x8 358, .slli .x23 .x7 3, .srli .x23 .x23 3,
  .srli .x24 .x7 6, .slli .x24 .x24 5, .or .x23 .x23 .x24, .slli .x24 .x8 7, .or .x23 .x23 .x24, .sd .x23 333, .ld .x6 366,
  .srli .x23 .x8 1, .slli .x24 .x6 7, .or .x23 .x23 .x24, .sd .x23 341, .ld .x7 374, .srli .x23 .x6 1, .slli .x24 .x7 7,
  .or .x23 .x23 .x24, .sd .x23 349, .ld .x8 382, .srli .x23 .x7 1, .slli .x24 .x8 7, .or .x23 .x23 .x24, .sd .x23 357,
  .ld .x6 390, .slli .x23 .x8 5, .srli .x23 .x23 6, .srli .x24 .x8 4, .slli .x24 .x24 2, .or .x23 .x23 .x24, .slli .x24 .x6 6,
  .or .x23 .x23 .x24, .sd .x23 365, .ld .x7 398, .srli .x23 .x6 2, .slli .x24 .x7 6, .or .x23 .x23 .x24, .sd .x23 373,
  .ld .x8 406, .srli .x23 .x7 2, .slli .x24 .x8 6, .or .x23 .x23 .x24, .sd .x23 381, .ld .x6 414, .srli .x23 .x8 2,
  .slli .x24 .x6 7, .srli .x24 .x24 1, .or .x23 .x23 .x24, .srli .x24 .x6 2, .slli .x24 .x24 7, .or .x23 .x23 .x24, .sd .x23 389,
  .ld .x7 422, .srli .x23 .x6 3, .slli .x24 .x7 5, .or .x23 .x23 .x24, .sd .x23 397, .ld .x8 430, .srli .x23 .x7 3,
  .slli .x24 .x8 5, .or .x23 .x23 .x24, .sd .x23 405, .ld .x6 438, .srli .x23 .x8 3, .slli .x24 .x6 5, .or .x23 .x23 .x24,
  .sd .x23 413, .ld .x7 446, .slli .x23 .x6 1, .srli .x23 .x23 4, .slli .x24 .x7 4, .or .x23 .x23 .x24, .sd .x23 421,
  .ld .x8 454, .srli .x23 .x7 4, .slli .x24 .x8 4, .or .x23 .x23 .x24, .sd .x23 429, .ld .x6 462, .srli .x23 .x8 4,
  .slli .x24 .x6 4, .or .x23 .x23 .x24, .sd .x23 437, .ld .x7 470, .srli .x23 .x6 4, .slli .x24 .x7 4, .or .x23 .x23 .x24,
  .sd .x23 445, .ld .x8 478, .slli .x23 .x7 3, .srli .x23 .x23 7, .srli .x24 .x7 6, .slli .x24 .x24 1, .or .x23 .x23 .x24,
  .slli .x24 .x8 3, .or .x23 .x23 .x24, .sd .x23 453, .ld .x6 486, .srli .x23 .x8 5, .slli .x24 .x6 3, .or .x23 .x23 .x24,
  .sd .x23 461, .ld .x7 494, .srli .x23 .x6 5, .slli .x24 .x7 3, .or .x23 .x23 .x24, .sd .x23 469, .srli .x23 .x7 5,
  .sh .x23 477, .srli .x23 .x7 7, .sb .x23 479, .ld .x8 502, .sb .x8 480, .srli .x23 .x8 1, .sh .x23 481]

def tailV3 : List Instr := [.ADDI .x25 .x25 498, .ADDI .x22 .x22 483, .ADDI .x30 .x30 4095, .BEQ .x30 .x0 8, .JAL .x0 2780, .JAL .x0 2090480]

def opsV4 : List Op := [
  .ld .x6 8, .sh .x6 0, .srli .x23 .x6 2, .sh .x23 2, .ld .x7 16, .srli .x23 .x6 4, .slli .x24 .x7 4,
  .or .x23 .x23 .x24, .sd .x23 4, .ld .x8 24, .srli .x23 .x7 4, .slli .x24 .x8 4, .or .x23 .x23 .x24, .sd .x23 12,
  .ld .x6 32, .srli .x23 .x8 4, .slli .x24 .x6 4, .or .x23 .x23 .x24, .sd .x23 20, .ld .x7 40, .srli .x23 .x6 4,
  .slli .x24 .x7 4, .or .x23 .x23 .x24, .sd .x23 28, .ld .x8 48, .srli .x23 .x7 4, .slli .x24 .x8 4, .or .x23 .x23 .x24,
  .sd .x23 36, .ld .x6 56, .srli .x23 .x8 4, .slli .x24 .x6 4, .or .x23 .x23 .x24, .sd .x23 44, .ld .x7 64,
  .srli .x23 .x6 4, .slli .x24 .x7 4, .or .x23 .x23 .x24, .sd .x23 52, .ld .x8 72, .srli .x23 .x7 4, .slli .x24 .x8 4,
  .or .x23 .x23 .x24, .sd .x23 60, .ld .x6 80, .srli .x23 .x8 4, .slli .x24 .x6 4, .or .x23 .x23 .x24, .sd .x23 68,
  .ld .x7 88, .slli .x23 .x6 3, .srli .x23 .x23 7, .srli .x24 .x6 6, .slli .x24 .x24 1, .or .x23 .x23 .x24, .slli .x24 .x7 3,
  .or .x23 .x23 .x24, .sd .x23 76, .ld .x8 96, .srli .x23 .x7 5, .slli .x24 .x8 3, .or .x23 .x23 .x24, .sd .x23 84,
  .ld .x6 104, .srli .x23 .x8 5, .slli .x24 .x6 3, .or .x23 .x23 .x24, .sd .x23 92, .ld .x7 112, .srli .x23 .x6 5,
  .slli .x24 .x7 5, .srli .x24 .x24 2, .or .x23 .x23 .x24, .srli .x24 .x7 4, .slli .x24 .x24 6, .or .x23 .x23 .x24, .sd .x23 100,
  .ld .x8 120, .srli .x23 .x7 6, .slli .x24 .x8 2, .or .x23 .x23 .x24, .sd .x23 108, .ld .x6 128, .srli .x23 .x8 6,
  .slli .x24 .x6 2, .or .x23 .x23 .x24, .sd .x23 116, .ld .x7 136, .srli .x23 .x6 6, .slli .x24 .x7 2, .or .x23 .x23 .x24,
  .sd .x23 124, .ld .x8 144, .srli .x23 .x7 6, .slli .x24 .x8 7, .srli .x24 .x24 5, .or .x23 .x23 .x24, .srli .x24 .x8 2,
  .slli .x24 .x24 3, .or .x23 .x23 .x24, .sd .x23 132, .ld .x6 152, .srli .x23 .x8 7, .slli .x24 .x6 1, .or .x23 .x23 .x24,
  .sd .x23 140, .ld .x7 160, .srli .x23 .x6 7, .slli .x24 .x7 1, .or .x23 .x23 .x24, .sd .x23 148, .ld .x8 168,
  .srli .x23 .x7 7, .slli .x24 .x8 1, .or .x23 .x23 .x24, .sd .x23 156, .ld .x6 176, .sd .x6 164, .ld .x7 184,
  .sd .x7 172, .ld .x8 192, .sd .x8 180, .ld .x6 200, .ld .x7 208, .slli .x23 .x6 3, .srli .x23 .x23 3,
  .srli .x24 .x6 6, .slli .x24 .x24 5, .or .x23 .x23 .x24, .slli .x24 .x7 7, .or .x23 .x23 .x24, .sd .x23 188, .ld .x8 216,
  .srli .x23 .x7 1, .slli .x24 .x8 7, .or .x23 .x23 .x24, .sd .x23 196, .ld .x6 224, .srli .x23 .x8 1, .slli .x24 .x6 7,
  .or .x23 .x23 .x24, .sd .x23 204, .ld .x7 232, .srli .x23 .x6 1, .slli .x24 .x7 7, .or .x23 .x23 .x24, .sd .x23 212,
  .ld .x8 240, .slli .x23 .x7 5, .srli .x23 .x23 6, .srli .x24 .x7 4, .slli .x24 .x24 2, .or .x23 .x23 .x24, .slli .x24 .x8 6,
  .or .x23 .x23 .x24, .sd .x23 220, .ld .x6 248, .srli .x23 .x8 2, .slli .x24 .x6 6, .or .x23 .x23 .x24, .sd .x23 228,
  .ld .x7 256, .srli .x23 .x6 2, .slli .x24 .x7 6, .or .x23 .x23 .x24, .sd .x23 236, .ld .x8 264, .srli .x23 .x7 2,
  .slli .x24 .x8 7, .srli .x24 .x24 1, .or .x23 .x23 .x24, .srli .x24 .x8 2, .slli .x24 .x24 7, .or .x23 .x23 .x24, .sd .x23 244,
  .ld .x6 272, .srli .x23 .x8 3, .slli .x24 .x6 5, .or .x23 .x23 .x24, .sd .x23 252, .ld .x7 280, .srli .x23 .x6 3,
  .slli .x24 .x7 5, .or .x23 .x23 .x24, .sd .x23 260, .ld .x8 288, .srli .x23 .x7 3, .slli .x24 .x8 5, .or .x23 .x23 .x24,
  .sd .x23 268, .ld .x6 296, .slli .x23 .x8 1, .srli .x23 .x23 4, .slli .x24 .x6 4, .or .x23 .x23 .x24, .sd .x23 276,
  .ld .x7 304, .srli .x23 .x6 4, .slli .x24 .x7 4, .or .x23 .x23 .x24, .sd .x23 284, .ld .x8 312, .srli .x23 .x7 4,
  .slli .x24 .x8 4, .or .x23 .x23 .x24, .sd .x23 292, .ld .x6 320, .srli .x23 .x8 4, .slli .x24 .x6 4, .or .x23 .x23 .x24,
  .sd .x23 300, .ld .x7 328, .slli .x23 .x6 3, .srli .x23 .x23 7, .srli .x24 .x6 6, .slli .x24 .x24 1, .or .x23 .x23 .x24,
  .slli .x24 .x7 3, .or .x23 .x23 .x24, .sd .x23 308, .ld .x8 336, .srli .x23 .x7 5, .slli .x24 .x8 3, .or .x23 .x23 .x24,
  .sd .x23 316, .ld .x6 344, .srli .x23 .x8 5, .slli .x24 .x6 3, .or .x23 .x23 .x24, .sd .x23 324, .ld .x7 352,
  .srli .x23 .x6 5, .slli .x24 .x7 5, .srli .x24 .x24 2, .or .x23 .x23 .x24, .srli .x24 .x7 4, .slli .x24 .x24 6, .or .x23 .x23 .x24,
  .sd .x23 332, .ld .x8 360, .srli .x23 .x7 6, .slli .x24 .x8 2, .or .x23 .x23 .x24, .sd .x23 340, .ld .x6 368,
  .srli .x23 .x8 6, .slli .x24 .x6 2, .or .x23 .x23 .x24, .sd .x23 348, .ld .x7 376, .srli .x23 .x6 6, .slli .x24 .x7 2,
  .or .x23 .x23 .x24, .sd .x23 356, .ld .x8 384, .srli .x23 .x7 6, .slli .x24 .x8 7, .srli .x24 .x24 5, .or .x23 .x23 .x24,
  .srli .x24 .x8 2, .slli .x24 .x24 3, .or .x23 .x23 .x24, .sd .x23 364, .ld .x6 392, .srli .x23 .x8 7, .slli .x24 .x6 1,
  .or .x23 .x23 .x24, .sd .x23 372, .ld .x7 400, .srli .x23 .x6 7, .slli .x24 .x7 1, .or .x23 .x23 .x24, .sd .x23 380,
  .ld .x8 408, .srli .x23 .x7 7, .slli .x24 .x8 1, .or .x23 .x23 .x24, .sd .x23 388, .ld .x6 416, .sd .x6 396,
  .ld .x7 424, .sd .x7 404, .ld .x8 432, .sd .x8 412, .ld .x6 440, .ld .x7 448, .slli .x23 .x6 3,
  .srli .x23 .x23 3, .srli .x24 .x6 6, .slli .x24 .x24 5, .or .x23 .x23 .x24, .slli .x24 .x7 7, .or .x23 .x23 .x24, .sd .x23 420,
  .ld .x8 456, .srli .x23 .x7 1, .slli .x24 .x8 7, .or .x23 .x23 .x24, .sd .x23 428, .ld .x6 464, .srli .x23 .x8 1,
  .slli .x24 .x6 7, .or .x23 .x23 .x24, .sd .x23 436, .ld .x7 472, .srli .x23 .x6 1, .slli .x24 .x7 7, .or .x23 .x23 .x24,
  .sd .x23 444, .ld .x8 480, .slli .x23 .x7 5, .srli .x23 .x23 6, .srli .x24 .x7 4, .slli .x24 .x24 2, .or .x23 .x23 .x24,
  .slli .x24 .x8 6, .or .x23 .x23 .x24, .sd .x23 452, .ld .x6 488, .srli .x23 .x8 2, .slli .x24 .x6 6, .or .x23 .x23 .x24,
  .sd .x23 460, .ld .x7 496, .srli .x23 .x6 2, .slli .x24 .x7 6, .or .x23 .x23 .x24, .sd .x23 468, .srli .x23 .x7 2,
  .sh .x23 476, .srli .x23 .x7 4, .sh .x23 478, .srli .x23 .x7 6, .sh .x23 480, .ld .x8 504, .sb .x8 482]

def tailV4 : List Instr := [.ADDI .x25 .x25 498, .ADDI .x22 .x22 483, .ADDI .x30 .x30 4095, .BEQ .x30 .x0 8, .JAL .x0 2760, .JAL .x0 2089112]

def opsV5 : List Op := [
  .ld .x6 2, .srli .x23 .x6 6, .sb .x23 0, .srli .x23 .x6 7, .sb .x23 1, .ld .x7 10, .sb .x7 2,
  .ld .x8 18, .srli .x23 .x7 1, .slli .x24 .x8 7, .or .x23 .x23 .x24, .sd .x23 3, .ld .x6 26, .srli .x23 .x8 1,
  .slli .x24 .x6 7, .or .x23 .x23 .x24, .sd .x23 11, .ld .x7 34, .srli .x23 .x6 1, .slli .x24 .x7 7, .or .x23 .x23 .x24,
  .sd .x23 19, .ld .x8 42, .srli .x23 .x7 1, .slli .x24 .x8 7, .or .x23 .x23 .x24, .sd .x23 27, .ld .x6 50,
  .srli .x23 .x8 1, .slli .x24 .x6 7, .or .x23 .x23 .x24, .sd .x23 35, .ld .x7 58, .srli .x23 .x6 1, .slli .x24 .x7 7,
  .or .x23 .x23 .x24, .sd .x23 43, .ld .x8 66, .srli .x23 .x7 1, .slli .x24 .x8 7, .or .x23 .x23 .x24, .sd .x23 51,
  .ld .x6 74, .srli .x23 .x8 1, .slli .x24 .x6 7, .or .x23 .x23 .x24, .sd .x23 59, .ld .x7 82, .srli .x23 .x6 1,
  .slli .x24 .x7 7, .or .x23 .x23 .x24, .sd .x23 67, .ld .x8 90, .slli .x23 .x7 5, .srli .x23 .x23 6, .srli .x24 .x7 4,
  .slli .x24 .x24 2, .or .x23 .x23 .x24, .slli .x24 .x8 6, .or .x23 .x23 .x24, .sd .x23 75, .ld .x6 98, .srli .x23 .x8 2,
  .slli .x24 .x6 6, .or .x23 .x23 .x24, .sd .x23 83, .ld .x7 106, .srli .x23 .x6 2, .slli .x24 .x7 6, .or .x23 .x23 .x24,
  .sd .x23 91, .ld .x8 114, .srli .x23 .x7 2, .slli .x24 .x8 7, .srli .x24 .x24 1, .or .x23 .x23 .x24, .srli .x24 .x8 2,
  .slli .x24 .x24 7, .or .x23 .x23 .x24, .sd .x23 99, .ld .x6 122, .srli .x23 .x8 3, .slli .x24 .x6 5, .or .x23 .x23 .x24,
  .sd .x23 107, .ld .x7 130, .srli .x23 .x6 3, .slli .x24 .x7 5, .or .x23 .x23 .x24, .sd .x23 115, .ld .x8 138,
  .srli .x23 .x7 3, .slli .x24 .x8 5, .or .x23 .x23 .x24, .sd .x23 123, .ld .x6 146, .slli .x23 .x8 1, .srli .x23 .x23 4,
  .slli .x24 .x6 4, .or .x23 .x23 .x24, .sd .x23 131, .ld .x7 154, .srli .x23 .x6 4, .slli .x24 .x7 4, .or .x23 .x23 .x24,
  .sd .x23 139, .ld .x8 162, .srli .x23 .x7 4, .slli .x24 .x8 4, .or .x23 .x23 .x24, .sd .x23 147, .ld .x6 170,
  .srli .x23 .x8 4, .slli .x24 .x6 4, .or .x23 .x23 .x24, .sd .x23 155, .ld .x7 178, .slli .x23 .x6 3, .srli .x23 .x23 7,
  .srli .x24 .x6 6, .slli .x24 .x24 1, .or .x23 .x23 .x24, .slli .x24 .x7 3, .or .x23 .x23 .x24, .sd .x23 163, .ld .x8 186,
  .srli .x23 .x7 5, .slli .x24 .x8 3, .or .x23 .x23 .x24, .sd .x23 171, .ld .x6 194, .srli .x23 .x8 5, .slli .x24 .x6 3,
  .or .x23 .x23 .x24, .sd .x23 179, .ld .x7 202, .srli .x23 .x6 5, .slli .x24 .x7 5, .srli .x24 .x24 2, .or .x23 .x23 .x24,
  .srli .x24 .x7 4, .slli .x24 .x24 6, .or .x23 .x23 .x24, .sd .x23 187, .ld .x8 210, .srli .x23 .x7 6, .slli .x24 .x8 2,
  .or .x23 .x23 .x24, .sd .x23 195, .ld .x6 218, .srli .x23 .x8 6, .slli .x24 .x6 2, .or .x23 .x23 .x24, .sd .x23 203,
  .ld .x7 226, .srli .x23 .x6 6, .slli .x24 .x7 2, .or .x23 .x23 .x24, .sd .x23 211, .ld .x8 234, .srli .x23 .x7 6,
  .slli .x24 .x8 7, .srli .x24 .x24 5, .or .x23 .x23 .x24, .srli .x24 .x8 2, .slli .x24 .x24 3, .or .x23 .x23 .x24, .sd .x23 219,
  .ld .x6 242, .srli .x23 .x8 7, .slli .x24 .x6 1, .or .x23 .x23 .x24, .sd .x23 227, .ld .x7 250, .srli .x23 .x6 7,
  .slli .x24 .x7 1, .or .x23 .x23 .x24, .sd .x23 235, .ld .x8 258, .srli .x23 .x7 7, .slli .x24 .x8 1, .or .x23 .x23 .x24,
  .sd .x23 243, .ld .x6 266, .sd .x6 251, .ld .x7 274, .sd .x7 259, .ld .x8 282, .sd .x8 267,
  .ld .x6 290, .ld .x7 298, .slli .x23 .x6 3, .srli .x23 .x23 3, .srli .x24 .x6 6, .slli .x24 .x24 5, .or .x23 .x23 .x24,
  .slli .x24 .x7 7, .or .x23 .x23 .x24, .sd .x23 275, .ld .x8 306, .srli .x23 .x7 1, .slli .x24 .x8 7, .or .x23 .x23 .x24,
  .sd .x23 283, .ld .x6 314, .srli .x23 .x8 1, .slli .x24 .x6 7, .or .x23 .x23 .x24, .sd .x23 291, .ld .x7 322,
  .srli .x23 .x6 1, .slli .x24 .x7 7, .or .x23 .x23 .x24, .sd .x23 299, .ld .x8 330, .slli .x23 .x7 5, .srli .x23 .x23 6,
  .srli .x24 .x7 4, .slli .x24 .x24 2, .or .x23 .x23 .x24, .slli .x24 .x8 6, .or .x23 .x23 .x24, .sd .x23 307, .ld .x6 338,
  .srli .x23 .x8 2, .slli .x24 .x6 6, .or .x23 .x23 .x24, .sd .x23 315, .ld .x7 346, .srli .x23 .x6 2, .slli .x24 .x7 6,
  .or .x23 .x23 .x24, .sd .x23 323, .ld .x8 354, .srli .x23 .x7 2, .slli .x24 .x8 7, .srli .x24 .x24 1, .or .x23 .x23 .x24,
  .srli .x24 .x8 2, .slli .x24 .x24 7, .or .x23 .x23 .x24, .sd .x23 331, .ld .x6 362, .srli .x23 .x8 3, .slli .x24 .x6 5,
  .or .x23 .x23 .x24, .sd .x23 339, .ld .x7 370, .srli .x23 .x6 3, .slli .x24 .x7 5, .or .x23 .x23 .x24, .sd .x23 347,
  .ld .x8 378, .srli .x23 .x7 3, .slli .x24 .x8 5, .or .x23 .x23 .x24, .sd .x23 355, .ld .x6 386, .slli .x23 .x8 1,
  .srli .x23 .x23 4, .slli .x24 .x6 4, .or .x23 .x23 .x24, .sd .x23 363, .ld .x7 394, .srli .x23 .x6 4, .slli .x24 .x7 4,
  .or .x23 .x23 .x24, .sd .x23 371, .ld .x8 402, .srli .x23 .x7 4, .slli .x24 .x8 4, .or .x23 .x23 .x24, .sd .x23 379,
  .ld .x6 410, .srli .x23 .x8 4, .slli .x24 .x6 4, .or .x23 .x23 .x24, .sd .x23 387, .ld .x7 418, .slli .x23 .x6 3,
  .srli .x23 .x23 7, .srli .x24 .x6 6, .slli .x24 .x24 1, .or .x23 .x23 .x24, .slli .x24 .x7 3, .or .x23 .x23 .x24, .sd .x23 395,
  .ld .x8 426, .srli .x23 .x7 5, .slli .x24 .x8 3, .or .x23 .x23 .x24, .sd .x23 403, .ld .x6 434, .srli .x23 .x8 5,
  .slli .x24 .x6 3, .or .x23 .x23 .x24, .sd .x23 411, .ld .x7 442, .srli .x23 .x6 5, .slli .x24 .x7 5, .srli .x24 .x24 2,
  .or .x23 .x23 .x24, .srli .x24 .x7 4, .slli .x24 .x24 6, .or .x23 .x23 .x24, .sd .x23 419, .ld .x8 450, .srli .x23 .x7 6,
  .slli .x24 .x8 2, .or .x23 .x23 .x24, .sd .x23 427, .ld .x6 458, .srli .x23 .x8 6, .slli .x24 .x6 2, .or .x23 .x23 .x24,
  .sd .x23 435, .ld .x7 466, .srli .x23 .x6 6, .slli .x24 .x7 2, .or .x23 .x23 .x24, .sd .x23 443, .ld .x8 474,
  .srli .x23 .x7 6, .slli .x24 .x8 7, .srli .x24 .x24 5, .or .x23 .x23 .x24, .srli .x24 .x8 2, .slli .x24 .x24 3, .or .x23 .x23 .x24,
  .sd .x23 451, .ld .x6 482, .srli .x23 .x8 7, .slli .x24 .x6 1, .or .x23 .x23 .x24, .sd .x23 459, .ld .x7 490,
  .srli .x23 .x6 7, .slli .x24 .x7 1, .or .x23 .x23 .x24, .sd .x23 467, .ld .x8 498, .srli .x23 .x7 7, .slli .x24 .x8 1,
  .or .x23 .x23 .x24, .sd .x23 475]

def tailV5 : List Instr := [.ADDI .x25 .x25 498, .ADDI .x22 .x22 483, .ADDI .x30 .x30 4095, .BEQ .x30 .x0 8, .JAL .x0 2088996, .JAL .x0 2087708]

def opsV6 : List Op := [
  .ld .x6 4, .srli .x23 .x6 4, .sh .x23 0, .ld .x7 12, .srli .x23 .x6 6, .slli .x24 .x7 2, .or .x23 .x23 .x24,
  .sd .x23 2, .ld .x8 20, .srli .x23 .x7 6, .slli .x24 .x8 2, .or .x23 .x23 .x24, .sd .x23 10, .ld .x6 28,
  .srli .x23 .x8 6, .slli .x24 .x6 2, .or .x23 .x23 .x24, .sd .x23 18, .ld .x7 36, .srli .x23 .x6 6, .slli .x24 .x7 2,
  .or .x23 .x23 .x24, .sd .x23 26, .ld .x8 44, .srli .x23 .x7 6, .slli .x24 .x8 2, .or .x23 .x23 .x24, .sd .x23 34,
  .ld .x6 52, .srli .x23 .x8 6, .slli .x24 .x6 2, .or .x23 .x23 .x24, .sd .x23 42, .ld .x7 60, .srli .x23 .x6 6,
  .slli .x24 .x7 2, .or .x23 .x23 .x24, .sd .x23 50, .ld .x8 68, .srli .x23 .x7 6, .slli .x24 .x8 2, .or .x23 .x23 .x24,
  .sd .x23 58, .ld .x6 76, .srli .x23 .x8 6, .slli .x24 .x6 2, .or .x23 .x23 .x24, .sd .x23 66, .ld .x7 84,
  .srli .x23 .x6 6, .slli .x24 .x7 7, .srli .x24 .x24 5, .or .x23 .x23 .x24, .srli .x24 .x7 2, .slli .x24 .x24 3, .or .x23 .x23 .x24,
  .sd .x23 74, .ld .x8 92, .srli .x23 .x7 7, .slli .x24 .x8 1, .or .x23 .x23 .x24, .sd .x23 82, .ld .x6 100,
  .srli .x23 .x8 7, .slli .x24 .x6 1, .or .x23 .x23 .x24, .sd .x23 90, .ld .x7 108, .srli .x23 .x6 7, .slli .x24 .x7 1,
  .or .x23 .x23 .x24, .sd .x23 98, .ld .x8 116, .sd .x8 106, .ld .x6 124, .sd .x6 114, .ld .x7 132,
  .sd .x7 122, .ld .x8 140, .ld .x6 148, .slli .x23 .x8 3, .srli .x23 .x23 3, .srli .x24 .x8 6, .slli .x24 .x24 5,
  .or .x23 .x23 .x24, .slli .x24 .x6 7, .or .x23 .x23 .x24, .sd .x23 130, .ld .x7 156, .srli .x23 .x6 1, .slli .x24 .x7 7,
  .or .x23 .x23 .x24, .sd .x23 138, .ld .x8 164, .srli .x23 .x7 1, .slli .x24 .x8 7, .or .x23 .x23 .x24, .sd .x23 146,
  .ld .x6 172, .srli .x23 .x8 1, .slli .x24 .x6 7, .or .x23 .x23 .x24, .sd .x23 154, .ld .x7 180, .slli .x23 .x6 5,
  .srli .x23 .x23 6, .srli .x24 .x6 4, .slli .x24 .x24 2, .or .x23 .x23 .x24, .slli .x24 .x7 6, .or .x23 .x23 .x24, .sd .x23 162,
  .ld .x8 188, .srli .x23 .x7 2, .slli .x24 .x8 6, .or .x23 .x23 .x24, .sd .x23 170, .ld .x6 196, .srli .x23 .x8 2,
  .slli .x24 .x6 6, .or .x23 .x23 .x24, .sd .x23 178, .ld .x7 204, .srli .x23 .x6 2, .slli .x24 .x7 7, .srli .x24 .x24 1,
  .or .x23 .x23 .x24, .srli .x24 .x7 2, .slli .x24 .x24 7, .or .x23 .x23 .x24, .sd .x23 186, .ld .x8 212, .srli .x23 .x7 3,
  .slli .x24 .x8 5, .or .x23 .x23 .x24, .sd .x23 194, .ld .x6 220, .srli .x23 .x8 3, .slli .x24 .x6 5, .or .x23 .x23 .x24,
  .sd .x23 202, .ld .x7 228, .srli .x23 .x6 3, .slli .x24 .x7 5, .or .x23 .x23 .x24, .sd .x23 210, .ld .x8 236,
  .slli .x23 .x7 1, .srli .x23 .x23 4, .slli .x24 .x8 4, .or .x23 .x23 .x24, .sd .x23 218, .ld .x6 244, .srli .x23 .x8 4,
  .slli .x24 .x6 4, .or .x23 .x23 .x24, .sd .x23 226, .ld .x7 252, .srli .x23 .x6 4, .slli .x24 .x7 4, .or .x23 .x23 .x24,
  .sd .x23 234, .ld .x8 260, .srli .x23 .x7 4, .slli .x24 .x8 4, .or .x23 .x23 .x24, .sd .x23 242, .ld .x6 268,
  .slli .x23 .x8 3, .srli .x23 .x23 7, .srli .x24 .x8 6, .slli .x24 .x24 1, .or .x23 .x23 .x24, .slli .x24 .x6 3, .or .x23 .x23 .x24,
  .sd .x23 250, .ld .x7 276, .srli .x23 .x6 5, .slli .x24 .x7 3, .or .x23 .x23 .x24, .sd .x23 258, .ld .x8 284,
  .srli .x23 .x7 5, .slli .x24 .x8 3, .or .x23 .x23 .x24, .sd .x23 266, .ld .x6 292, .srli .x23 .x8 5, .slli .x24 .x6 5,
  .srli .x24 .x24 2, .or .x23 .x23 .x24, .srli .x24 .x6 4, .slli .x24 .x24 6, .or .x23 .x23 .x24, .sd .x23 274, .ld .x7 300,
  .srli .x23 .x6 6, .slli .x24 .x7 2, .or .x23 .x23 .x24, .sd .x23 282, .ld .x8 308, .srli .x23 .x7 6, .slli .x24 .x8 2,
  .or .x23 .x23 .x24, .sd .x23 290, .ld .x6 316, .srli .x23 .x8 6, .slli .x24 .x6 2, .or .x23 .x23 .x24, .sd .x23 298,
  .ld .x7 324, .srli .x23 .x6 6, .slli .x24 .x7 7, .srli .x24 .x24 5, .or .x23 .x23 .x24, .srli .x24 .x7 2, .slli .x24 .x24 3,
  .or .x23 .x23 .x24, .sd .x23 306, .ld .x8 332, .srli .x23 .x7 7, .slli .x24 .x8 1, .or .x23 .x23 .x24, .sd .x23 314,
  .ld .x6 340, .srli .x23 .x8 7, .slli .x24 .x6 1, .or .x23 .x23 .x24, .sd .x23 322, .ld .x7 348, .srli .x23 .x6 7,
  .slli .x24 .x7 1, .or .x23 .x23 .x24, .sd .x23 330, .ld .x8 356, .sd .x8 338, .ld .x6 364, .sd .x6 346,
  .ld .x7 372, .sd .x7 354, .ld .x8 380, .ld .x6 388, .slli .x23 .x8 3, .srli .x23 .x23 3, .srli .x24 .x8 6,
  .slli .x24 .x24 5, .or .x23 .x23 .x24, .slli .x24 .x6 7, .or .x23 .x23 .x24, .sd .x23 362, .ld .x7 396, .srli .x23 .x6 1,
  .slli .x24 .x7 7, .or .x23 .x23 .x24, .sd .x23 370, .ld .x8 404, .srli .x23 .x7 1, .slli .x24 .x8 7, .or .x23 .x23 .x24,
  .sd .x23 378, .ld .x6 412, .srli .x23 .x8 1, .slli .x24 .x6 7, .or .x23 .x23 .x24, .sd .x23 386, .ld .x7 420,
  .slli .x23 .x6 5, .srli .x23 .x23 6, .srli .x24 .x6 4, .slli .x24 .x24 2, .or .x23 .x23 .x24, .slli .x24 .x7 6, .or .x23 .x23 .x24,
  .sd .x23 394, .ld .x8 428, .srli .x23 .x7 2, .slli .x24 .x8 6, .or .x23 .x23 .x24, .sd .x23 402, .ld .x6 436,
  .srli .x23 .x8 2, .slli .x24 .x6 6, .or .x23 .x23 .x24, .sd .x23 410, .ld .x7 444, .srli .x23 .x6 2, .slli .x24 .x7 7,
  .srli .x24 .x24 1, .or .x23 .x23 .x24, .srli .x24 .x7 2, .slli .x24 .x24 7, .or .x23 .x23 .x24, .sd .x23 418, .ld .x8 452,
  .srli .x23 .x7 3, .slli .x24 .x8 5, .or .x23 .x23 .x24, .sd .x23 426, .ld .x6 460, .srli .x23 .x8 3, .slli .x24 .x6 5,
  .or .x23 .x23 .x24, .sd .x23 434, .ld .x7 468, .srli .x23 .x6 3, .slli .x24 .x7 5, .or .x23 .x23 .x24, .sd .x23 442,
  .ld .x8 476, .slli .x23 .x7 1, .srli .x23 .x23 4, .slli .x24 .x8 4, .or .x23 .x23 .x24, .sd .x23 450, .ld .x6 484,
  .srli .x23 .x8 4, .slli .x24 .x6 4, .or .x23 .x23 .x24, .sd .x23 458, .ld .x7 492, .srli .x23 .x6 4, .slli .x24 .x7 4,
  .or .x23 .x23 .x24, .sd .x23 466, .ld .x8 500, .srli .x23 .x7 4, .slli .x24 .x8 4, .or .x23 .x23 .x24, .sd .x23 474,
  .srli .x23 .x8 4, .sb .x23 482]

def tailV6 : List Instr := [.ADDI .x25 .x25 498, .ADDI .x22 .x22 483, .ADDI .x30 .x30 4095, .BEQ .x30 .x0 8, .JAL .x0 2088936, .JAL .x0 2086360]

def opsV7 : List Op := [
  .ld .x6 6, .srli .x23 .x6 2, .sb .x23 0, .ld .x7 14, .srli .x23 .x6 3, .slli .x24 .x7 5, .or .x23 .x23 .x24,
  .sd .x23 1, .ld .x8 22, .srli .x23 .x7 3, .slli .x24 .x8 5, .or .x23 .x23 .x24, .sd .x23 9, .ld .x6 30,
  .srli .x23 .x8 3, .slli .x24 .x6 5, .or .x23 .x23 .x24, .sd .x23 17, .ld .x7 38, .srli .x23 .x6 3, .slli .x24 .x7 5,
  .or .x23 .x23 .x24, .sd .x23 25, .ld .x8 46, .srli .x23 .x7 3, .slli .x24 .x8 5, .or .x23 .x23 .x24, .sd .x23 33,
  .ld .x6 54, .srli .x23 .x8 3, .slli .x24 .x6 5, .or .x23 .x23 .x24, .sd .x23 41, .ld .x7 62, .srli .x23 .x6 3,
  .slli .x24 .x7 5, .or .x23 .x23 .x24, .sd .x23 49, .ld .x8 70, .srli .x23 .x7 3, .slli .x24 .x8 5, .or .x23 .x23 .x24,
  .sd .x23 57, .ld .x6 78, .srli .x23 .x8 3, .slli .x24 .x6 5, .or .x23 .x23 .x24, .sd .x23 65, .ld .x7 86,
  .slli .x23 .x6 1, .srli .x23 .x23 4, .slli .x24 .x7 4, .or .x23 .x23 .x24, .sd .x23 73, .ld .x8 94, .srli .x23 .x7 4,
  .slli .x24 .x8 4, .or .x23 .x23 .x24, .sd .x23 81, .ld .x6 102, .srli .x23 .x8 4, .slli .x24 .x6 4, .or .x23 .x23 .x24,
  .sd .x23 89, .ld .x7 110, .srli .x23 .x6 4, .slli .x24 .x7 4, .or .x23 .x23 .x24, .sd .x23 97, .ld .x8 118,
  .slli .x23 .x7 3, .srli .x23 .x23 7, .srli .x24 .x7 6, .slli .x24 .x24 1, .or .x23 .x23 .x24, .slli .x24 .x8 3, .or .x23 .x23 .x24,
  .sd .x23 105, .ld .x6 126, .srli .x23 .x8 5, .slli .x24 .x6 3, .or .x23 .x23 .x24, .sd .x23 113, .ld .x7 134,
  .srli .x23 .x6 5, .slli .x24 .x7 3, .or .x23 .x23 .x24, .sd .x23 121, .ld .x8 142, .srli .x23 .x7 5, .slli .x24 .x8 5,
  .srli .x24 .x24 2, .or .x23 .x23 .x24, .srli .x24 .x8 4, .slli .x24 .x24 6, .or .x23 .x23 .x24, .sd .x23 129, .ld .x6 150,
  .srli .x23 .x8 6, .slli .x24 .x6 2, .or .x23 .x23 .x24, .sd .x23 137, .ld .x7 158, .srli .x23 .x6 6, .slli .x24 .x7 2,
  .or .x23 .x23 .x24, .sd .x23 145, .ld .x8 166, .srli .x23 .x7 6, .slli .x24 .x8 2, .or .x23 .x23 .x24, .sd .x23 153,
  .ld .x6 174, .srli .x23 .x8 6, .slli .x24 .x6 7, .srli .x24 .x24 5, .or .x23 .x23 .x24, .srli .x24 .x6 2, .slli .x24 .x24 3,
  .or .x23 .x23 .x24, .sd .x23 161, .ld .x7 182, .srli .x23 .x6 7, .slli .x24 .x7 1, .or .x23 .x23 .x24, .sd .x23 169,
  .ld .x8 190, .srli .x23 .x7 7, .slli .x24 .x8 1, .or .x23 .x23 .x24, .sd .x23 177, .ld .x6 198, .srli .x23 .x8 7,
  .slli .x24 .x6 1, .or .x23 .x23 .x24, .sd .x23 185, .ld .x7 206, .sd .x7 193, .ld .x8 214, .sd .x8 201,
  .ld .x6 222, .sd .x6 209, .ld .x7 230, .ld .x8 238, .slli .x23 .x7 3, .srli .x23 .x23 3, .srli .x24 .x7 6,
  .slli .x24 .x24 5, .or .x23 .x23 .x24, .slli .x24 .x8 7, .or .x23 .x23 .x24, .sd .x23 217, .ld .x6 246, .srli .x23 .x8 1,
  .slli .x24 .x6 7, .or .x23 .x23 .x24, .sd .x23 225, .ld .x7 254, .srli .x23 .x6 1, .slli .x24 .x7 7, .or .x23 .x23 .x24,
  .sd .x23 233, .ld .x8 262, .srli .x23 .x7 1, .slli .x24 .x8 7, .or .x23 .x23 .x24, .sd .x23 241, .ld .x6 270,
  .slli .x23 .x8 5, .srli .x23 .x23 6, .srli .x24 .x8 4, .slli .x24 .x24 2, .or .x23 .x23 .x24, .slli .x24 .x6 6, .or .x23 .x23 .x24,
  .sd .x23 249, .ld .x7 278, .srli .x23 .x6 2, .slli .x24 .x7 6, .or .x23 .x23 .x24, .sd .x23 257, .ld .x8 286,
  .srli .x23 .x7 2, .slli .x24 .x8 6, .or .x23 .x23 .x24, .sd .x23 265, .ld .x6 294, .srli .x23 .x8 2, .slli .x24 .x6 7,
  .srli .x24 .x24 1, .or .x23 .x23 .x24, .srli .x24 .x6 2, .slli .x24 .x24 7, .or .x23 .x23 .x24, .sd .x23 273, .ld .x7 302,
  .srli .x23 .x6 3, .slli .x24 .x7 5, .or .x23 .x23 .x24, .sd .x23 281, .ld .x8 310, .srli .x23 .x7 3, .slli .x24 .x8 5,
  .or .x23 .x23 .x24, .sd .x23 289, .ld .x6 318, .srli .x23 .x8 3, .slli .x24 .x6 5, .or .x23 .x23 .x24, .sd .x23 297,
  .ld .x7 326, .slli .x23 .x6 1, .srli .x23 .x23 4, .slli .x24 .x7 4, .or .x23 .x23 .x24, .sd .x23 305, .ld .x8 334,
  .srli .x23 .x7 4, .slli .x24 .x8 4, .or .x23 .x23 .x24, .sd .x23 313, .ld .x6 342, .srli .x23 .x8 4, .slli .x24 .x6 4,
  .or .x23 .x23 .x24, .sd .x23 321, .ld .x7 350, .srli .x23 .x6 4, .slli .x24 .x7 4, .or .x23 .x23 .x24, .sd .x23 329,
  .ld .x8 358, .slli .x23 .x7 3, .srli .x23 .x23 7, .srli .x24 .x7 6, .slli .x24 .x24 1, .or .x23 .x23 .x24, .slli .x24 .x8 3,
  .or .x23 .x23 .x24, .sd .x23 337, .ld .x6 366, .srli .x23 .x8 5, .slli .x24 .x6 3, .or .x23 .x23 .x24, .sd .x23 345,
  .ld .x7 374, .srli .x23 .x6 5, .slli .x24 .x7 3, .or .x23 .x23 .x24, .sd .x23 353, .ld .x8 382, .srli .x23 .x7 5,
  .slli .x24 .x8 5, .srli .x24 .x24 2, .or .x23 .x23 .x24, .srli .x24 .x8 4, .slli .x24 .x24 6, .or .x23 .x23 .x24, .sd .x23 361,
  .ld .x6 390, .srli .x23 .x8 6, .slli .x24 .x6 2, .or .x23 .x23 .x24, .sd .x23 369, .ld .x7 398, .srli .x23 .x6 6,
  .slli .x24 .x7 2, .or .x23 .x23 .x24, .sd .x23 377, .ld .x8 406, .srli .x23 .x7 6, .slli .x24 .x8 2, .or .x23 .x23 .x24,
  .sd .x23 385, .ld .x6 414, .srli .x23 .x8 6, .slli .x24 .x6 7, .srli .x24 .x24 5, .or .x23 .x23 .x24, .srli .x24 .x6 2,
  .slli .x24 .x24 3, .or .x23 .x23 .x24, .sd .x23 393, .ld .x7 422, .srli .x23 .x6 7, .slli .x24 .x7 1, .or .x23 .x23 .x24,
  .sd .x23 401, .ld .x8 430, .srli .x23 .x7 7, .slli .x24 .x8 1, .or .x23 .x23 .x24, .sd .x23 409, .ld .x6 438,
  .srli .x23 .x8 7, .slli .x24 .x6 1, .or .x23 .x23 .x24, .sd .x23 417, .ld .x7 446, .sd .x7 425, .ld .x8 454,
  .sd .x8 433, .ld .x6 462, .sd .x6 441, .ld .x7 470, .ld .x8 478, .slli .x23 .x7 3, .srli .x23 .x23 3,
  .srli .x24 .x7 6, .slli .x24 .x24 5, .or .x23 .x23 .x24, .slli .x24 .x8 7, .or .x23 .x23 .x24, .sd .x23 449, .ld .x6 486,
  .srli .x23 .x8 1, .slli .x24 .x6 7, .or .x23 .x23 .x24, .sd .x23 457, .ld .x7 494, .srli .x23 .x6 1, .slli .x24 .x7 7,
  .or .x23 .x23 .x24, .sd .x23 465, .ld .x8 502, .srli .x23 .x7 1, .slli .x24 .x8 7, .or .x23 .x23 .x24, .sd .x23 473,
  .srli .x23 .x8 1, .sh .x23 481]

def tailV7 : List Instr := [.ADDI .x25 .x25 498, .ADDI .x22 .x22 483, .ADDI .x30 .x30 4095, .BEQ .x30 .x0 8, .JAL .x0 2088968, .JAL .x0 2085012]

def recCode : List Instr := opsV0.map opInstr ++ (tailV0 ++ (opsV1.map opInstr ++ (tailV1 ++ (opsV2.map opInstr ++ (tailV2 ++ (opsV3.map opInstr ++ (tailV3 ++ (opsV4.map opInstr ++ (tailV4 ++ (opsV5.map opInstr ++ (tailV5 ++ (opsV6.map opInstr ++ (tailV6 ++ (opsV7.map opInstr ++ (tailV7)))))))))))))))

theorem rec_code_length : recCode.length = 2715 := by decide

def recTbl : List Nat := [321, 344, 338, 341, 341, 350, 336, 336]
def recCost (r : Nat) : Nat := recTbl.getD ((483*r) % 8) 0

def cycSum : Nat → Nat
  | 0 => 0
  | n + 1 => cycSum n + recCost n


private theorem table :
    ((openingImage.code.drop 1435).take 115).map Opening.decodeBase = packCode.map some := by decide

private theorem table2 :
    ((openingImage.code.drop 1597).take 216).map Opening.decodeBase = appCode.map some := by decide

private theorem table3 :
    ((openingImage.code.drop 1813).take 2715).map Opening.decodeBase = recCode.map some := by decide

/-- Program counter of packer word `t`. -/
def pcOf (t : Nat) : Word := BitVec.ofNat 64 (4096 + 4 * (1435 + t))

def instrAt (t : Nat) : Instr := if t < 115 then packCode.getD t .NOP
  else if t < 378 then appCode.getD (t - 162) .NOP else recCode.getD (t - 378) .NOP

private theorem fetch_table (code : List Instr) (start n : Nat)
    (tbl : ((openingImage.code.drop start).take n).map Opening.decodeBase = code.map some)
    (len : code.length = n) (s : MachineState) (j : Nat) (hj : j < n) (hb : start + j < 4528)
    (pc : s.pc = BitVec.ofNat 64 (4096 + 4 * (start + j))) :
    fetch openingImage s = some (.base (code.getD j .NOP)) := by
  have atWord := congrArg (fun xs : List (Option Instr) => xs[j]?) tbl
  simp only [List.getElem?_map, List.getElem?_take, List.getElem?_drop, if_pos hj] at atWord
  have hp : code[j]? = some (code.getD j .NOP) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [len]; exact hj)]
    rfl
  rw [hp] at atWord
  apply packed_fetch_raw s (start + j) _ hb pc
  cases hw : openingImage.code[start + j]? with
  | none => simp [hw] at atWord
  | some w =>
    simp only [hw, Option.map_some, Option.some.injEq] at atWord
    cases hi : decodeInstruction w with
    | none => simp [Opening.decodeBase, hi] at atWord
    | some op =>
      cases op <;> simp [Opening.decodeBase, hi] at atWord <;> simp [hi, atWord]

theorem fetch_pack (s : MachineState) (t : Nat) (ht : t < 115 ∨ (162 ≤ t ∧ t < 3093)) (pc : s.pc = pcOf t) :
    fetch openingImage s = some (.base (instrAt t)) := by
  rcases ht with ht | ⟨h1, h2⟩
  · rw [show instrAt t = packCode.getD t .NOP from if_pos ht]
    exact fetch_table packCode 1435 115 table pack_code_length s t ht (by omega) pc
  · by_cases h3 : t < 378
    · rw [show instrAt t = appCode.getD (t - 162) .NOP by unfold instrAt; rw [if_neg (by omega), if_pos h3]]
      exact fetch_table appCode 1597 216 table2 app_code_length s (t - 162) (by omega) (by omega)
        (by rw [pc]; unfold pcOf; congr 2; omega)
    · rw [show instrAt t = recCode.getD (t - 378) .NOP by unfold instrAt; rw [if_neg (by omega), if_neg h3]]
      exact fetch_table recCode 1813 2715 table3 rec_code_length s (t - 378) (by omega) (by omega)
        (by rw [pc]; unfold pcOf; congr 2; omega)

/-- Fuel `steps`, cost `cycles`, no oracle calls. -/
def Runs (a b : MachineState) (steps cycles : Nat) : Prop :=
  ∀ fuel coins, execute openingImage (steps + fuel) a coins =
    (do let result ← execute openingImage fuel b coins
        return result.charge cycles 0)

theorem Runs.refl (s : MachineState) : Runs s s 0 0 := by
  intro fuel coins
  simp [Execution.charge]

theorem Runs.trans {a b c : MachineState} {s1 c1 s2 c2 : Nat}
    (first : Runs a b s1 c1) (second : Runs b c s2 c2) : Runs a c (s1 + s2) (c1 + c2) := by
  intro fuel coins
  rw [Nat.add_assoc, first (s2 + fuel) coins, second fuel coins]
  simp [Execution.charge, ← Nat.add_assoc, Nat.add_comm c1 c2]

theorem Runs.cast {a b : MachineState} {s1 c1 s2 c2 : Nat} (run : Runs a b s1 c1)
    (hs : s1 = s2) (hc : c1 = c2) : Runs a b s2 c2 := hs ▸ hc ▸ run

def ordinaryInstr : Instr → Bool
  | .ECALL | .EBREAK | .CSRS _ _ | .LI _ _ | .MV _ _ | .NOP => false
  | _ => true

theorem ordinary_step_eq (s : MachineState) (i : Instr) (ord : ordinaryInstr i = true)
    (valid : memoryArgumentsValid s i = true) :
    ordinaryStep s (.base i) = some (execInstrBr s i) := by
  cases i <;> simp_all [ordinaryStep, ordinaryInstr]


@[simp] theorem instrAt_0 : instrAt 0 = .ADDI .x7 .x0 48 := rfl
@[simp] theorem instrAt_1 : instrAt 1 = .MUL .x7 .x16 .x7 := rfl
@[simp] theorem instrAt_2 : instrAt 2 = .SUB .x8 .x11 .x7 := rfl
@[simp] theorem instrAt_3 : instrAt 3 = .ADDI .x9 .x0 30 := rfl
@[simp] theorem instrAt_4 : instrAt 4 = .DIVU .x8 .x8 .x9 := rfl
@[simp] theorem instrAt_5 : instrAt 5 = .ADDI .x18 .x0 1 := rfl
@[simp] theorem instrAt_6 : instrAt 6 = .SLLI .x18 .x18 33 := rfl
@[simp] theorem instrAt_7 : instrAt 7 = .ADD .x18 .x18 .x20 := rfl
@[simp] theorem instrAt_8 : instrAt 8 = .ADDI .x19 .x8 3 := rfl
@[simp] theorem instrAt_9 : instrAt 9 = .SRLI .x19 .x19 2 := rfl
@[simp] theorem instrAt_10 : instrAt 10 = .SLLI .x19 .x19 2 := rfl
@[simp] theorem instrAt_11 : instrAt 11 = .ADDI .x9 .x0 15 := rfl
@[simp] theorem instrAt_12 : instrAt 12 = .MUL .x9 .x16 .x9 := rfl
@[simp] theorem instrAt_13 : instrAt 13 = .ADDI .x22 .x0 0 := rfl
@[simp] theorem instrAt_14 : instrAt 14 = .BEQ .x22 .x19 112 := rfl
@[simp] theorem instrAt_15 : instrAt 15 = .ADDI .x23 .x0 0 := rfl
@[simp] theorem instrAt_16 : instrAt 16 = .BGEU .x22 .x8 88 := rfl
@[simp] theorem instrAt_17 : instrAt 17 = .BGEU .x22 .x9 48 := rfl
@[simp] theorem instrAt_18 : instrAt 18 = .JAL .x0 1228 := rfl
@[simp] theorem instrAt_19 : instrAt 19 = .DIVU .x25 .x22 .x24 := rfl
@[simp] theorem instrAt_20 : instrAt 20 = .MUL .x26 .x25 .x24 := rfl
@[simp] theorem instrAt_21 : instrAt 21 = .SUB .x26 .x22 .x26 := rfl
@[simp] theorem instrAt_22 : instrAt 22 = .ADDI .x24 .x0 498 := rfl
@[simp] theorem instrAt_23 : instrAt 23 = .MUL .x25 .x25 .x24 := rfl
@[simp] theorem instrAt_24 : instrAt 24 = .ADDI .x25 .x25 48 := rfl
@[simp] theorem instrAt_25 : instrAt 25 = .ADDI .x24 .x0 30 := rfl
@[simp] theorem instrAt_26 : instrAt 26 = .MUL .x26 .x26 .x24 := rfl
@[simp] theorem instrAt_27 : instrAt 27 = .ADD .x25 .x25 .x26 := rfl
@[simp] theorem instrAt_28 : instrAt 28 = .JAL .x0 28 := rfl
@[simp] theorem instrAt_29 : instrAt 29 = .SUB .x26 .x22 .x9 := rfl
@[simp] theorem instrAt_30 : instrAt 30 = .ADDI .x24 .x0 30 := rfl
@[simp] theorem instrAt_31 : instrAt 31 = .MUL .x26 .x26 .x24 := rfl
@[simp] theorem instrAt_32 : instrAt 32 = .ADDI .x24 .x0 498 := rfl
@[simp] theorem instrAt_33 : instrAt 33 = .MUL .x25 .x16 .x24 := rfl
@[simp] theorem instrAt_34 : instrAt 34 = .ADD .x25 .x25 .x26 := rfl
@[simp] theorem instrAt_35 : instrAt 35 = .ADD .x25 .x25 .x20 := rfl
@[simp] theorem instrAt_36 : instrAt 36 = .LBU .x23 .x25 29 := rfl
@[simp] theorem instrAt_37 : instrAt 37 = .ANDI .x23 .x23 63 := rfl
@[simp] theorem instrAt_38 : instrAt 38 = .ADD .x24 .x18 .x22 := rfl
@[simp] theorem instrAt_39 : instrAt 39 = .SB .x24 .x23 0 := rfl
@[simp] theorem instrAt_40 : instrAt 40 = .ADDI .x22 .x22 1 := rfl
@[simp] theorem instrAt_41 : instrAt 41 = .JAL .x0 2097044 := rfl
@[simp] theorem instrAt_42 : instrAt 42 = .ADDI .x24 .x0 29 := rfl
@[simp] theorem instrAt_43 : instrAt 43 = .MUL .x27 .x8 .x24 := rfl
@[simp] theorem instrAt_44 : instrAt 44 = .ADD .x27 .x27 .x7 := rfl
@[simp] theorem instrAt_45 : instrAt 45 = .ADDI .x29 .x0 483 := rfl
@[simp] theorem instrAt_46 : instrAt 46 = .MUL .x29 .x16 .x29 := rfl
@[simp] theorem instrAt_47 : instrAt 47 = .ADDI .x22 .x0 0 := rfl
@[simp] theorem instrAt_48 : instrAt 48 = .ADD .x25 .x20 .x0 := rfl
@[simp] theorem instrAt_49 : instrAt 49 = .ADD .x22 .x20 .x0 := rfl
@[simp] theorem instrAt_50 : instrAt 50 = .ADD .x29 .x27 .x20 := rfl
@[simp] theorem instrAt_51 : instrAt 51 = .ADDI .x30 .x16 0 := rfl
@[simp] theorem instrAt_52 : instrAt 52 = .ADDI .x26 .x0 48 := rfl
@[simp] theorem instrAt_53 : instrAt 53 = .ADDI .x28 .x0 15 := rfl
@[simp] theorem instrAt_54 : instrAt 54 = .BNE .x30 .x0 12 := rfl
@[simp] theorem instrAt_55 : instrAt 55 = .ADDI .x26 .x0 29 := rfl
@[simp] theorem instrAt_56 : instrAt 56 = .ADDI .x28 .x0 4095 := rfl
@[simp] theorem instrAt_57 : instrAt 57 = .BEQ .x22 .x29 124 := rfl
@[simp] theorem instrAt_58 : instrAt 58 = .BEQ .x30 .x0 8 := rfl
@[simp] theorem instrAt_59 : instrAt 59 = .JAL .x0 1276 := rfl
@[simp] theorem instrAt_60 : instrAt 60 = .SUB .x28 .x29 .x22 := rfl
@[simp] theorem instrAt_61 : instrAt 61 = .ADDI .x24 .x0 29 := rfl
@[simp] theorem instrAt_62 : instrAt 62 = .DIVU .x28 .x28 .x24 := rfl
@[simp] theorem instrAt_63 : instrAt 63 = .JAL .x0 796 := rfl
@[simp] theorem instrAt_64 : instrAt 64 = .ADDI .x0 .x0 0 := rfl
@[simp] theorem instrAt_65 : instrAt 65 = .ADDI .x0 .x0 0 := rfl
@[simp] theorem instrAt_66 : instrAt 66 = .ADDI .x0 .x0 0 := rfl
@[simp] theorem instrAt_67 : instrAt 67 = .ADDI .x0 .x0 0 := rfl
@[simp] theorem instrAt_68 : instrAt 68 = .ADDI .x0 .x0 0 := rfl
@[simp] theorem instrAt_69 : instrAt 69 = .ADDI .x0 .x0 0 := rfl
@[simp] theorem instrAt_70 : instrAt 70 = .ADDI .x0 .x0 0 := rfl
@[simp] theorem instrAt_71 : instrAt 71 = .ADDI .x0 .x0 0 := rfl
@[simp] theorem instrAt_72 : instrAt 72 = .ADDI .x0 .x0 0 := rfl
@[simp] theorem instrAt_73 : instrAt 73 = .ADDI .x0 .x0 0 := rfl
@[simp] theorem instrAt_74 : instrAt 74 = .ADDI .x0 .x0 0 := rfl
@[simp] theorem instrAt_75 : instrAt 75 = .ADDI .x0 .x0 0 := rfl
@[simp] theorem instrAt_76 : instrAt 76 = .ADDI .x0 .x0 0 := rfl
@[simp] theorem instrAt_77 : instrAt 77 = .ADDI .x0 .x0 0 := rfl
@[simp] theorem instrAt_78 : instrAt 78 = .ADDI .x0 .x0 0 := rfl
@[simp] theorem instrAt_79 : instrAt 79 = .ADDI .x0 .x0 0 := rfl
@[simp] theorem instrAt_80 : instrAt 80 = .ADDI .x0 .x0 0 := rfl
@[simp] theorem instrAt_81 : instrAt 81 = .ADDI .x0 .x0 0 := rfl
@[simp] theorem instrAt_82 : instrAt 82 = .ADDI .x0 .x0 0 := rfl
@[simp] theorem instrAt_83 : instrAt 83 = .ADDI .x0 .x0 0 := rfl
@[simp] theorem instrAt_84 : instrAt 84 = .ADDI .x0 .x0 0 := rfl
@[simp] theorem instrAt_85 : instrAt 85 = .ADDI .x0 .x0 0 := rfl
@[simp] theorem instrAt_86 : instrAt 86 = .ADDI .x0 .x0 0 := rfl
@[simp] theorem instrAt_87 : instrAt 87 = .ADDI .x0 .x0 0 := rfl
@[simp] theorem instrAt_88 : instrAt 88 = .ADDI .x22 .x0 0 := rfl
@[simp] theorem instrAt_89 : instrAt 89 = .ADD .x26 .x27 .x20 := rfl
@[simp] theorem instrAt_90 : instrAt 90 = .BEQ .x22 .x19 80 := rfl
@[simp] theorem instrAt_91 : instrAt 91 = .ADD .x25 .x18 .x22 := rfl
@[simp] theorem instrAt_92 : instrAt 92 = .LBU .x23 .x25 0 := rfl
@[simp] theorem instrAt_93 : instrAt 93 = .LBU .x24 .x25 1 := rfl
@[simp] theorem instrAt_94 : instrAt 94 = .SLLI .x24 .x24 6 := rfl
@[simp] theorem instrAt_95 : instrAt 95 = .OR .x23 .x23 .x24 := rfl
@[simp] theorem instrAt_96 : instrAt 96 = .LBU .x24 .x25 2 := rfl
@[simp] theorem instrAt_97 : instrAt 97 = .SLLI .x24 .x24 12 := rfl
@[simp] theorem instrAt_98 : instrAt 98 = .OR .x23 .x23 .x24 := rfl
@[simp] theorem instrAt_99 : instrAt 99 = .LBU .x24 .x25 3 := rfl
@[simp] theorem instrAt_100 : instrAt 100 = .SLLI .x24 .x24 18 := rfl
@[simp] theorem instrAt_101 : instrAt 101 = .OR .x23 .x23 .x24 := rfl
@[simp] theorem instrAt_102 : instrAt 102 = .SB .x26 .x23 0 := rfl
@[simp] theorem instrAt_103 : instrAt 103 = .SRLI .x23 .x23 8 := rfl
@[simp] theorem instrAt_104 : instrAt 104 = .SB .x26 .x23 1 := rfl
@[simp] theorem instrAt_105 : instrAt 105 = .SRLI .x23 .x23 8 := rfl
@[simp] theorem instrAt_106 : instrAt 106 = .SB .x26 .x23 2 := rfl
@[simp] theorem instrAt_107 : instrAt 107 = .ADDI .x26 .x26 3 := rfl
@[simp] theorem instrAt_108 : instrAt 108 = .ADDI .x22 .x22 4 := rfl
@[simp] theorem instrAt_109 : instrAt 109 = .JAL .x0 2097076 := rfl
@[simp] theorem instrAt_110 : instrAt 110 = .SRLI .x24 .x19 2 := rfl
@[simp] theorem instrAt_111 : instrAt 111 = .ADD .x23 .x24 .x24 := rfl
@[simp] theorem instrAt_112 : instrAt 112 = .ADD .x24 .x23 .x24 := rfl
@[simp] theorem instrAt_113 : instrAt 113 = .ADD .x11 .x27 .x24 := rfl
@[simp] theorem instrAt_114 : instrAt 114 = .ECALL := rfl

def cost (t : Nat) : Nat := instructionCycles (.base (instrAt t))

theorem runs_step (s : MachineState) (t : Nat) (ht : t < 115 ∨ (162 ≤ t ∧ t < 3093)) (pc : s.pc = pcOf t)
    (ord : ordinaryInstr (instrAt t) = true) (valid : memoryArgumentsValid s (instrAt t) = true) :
    Runs s (execInstrBr s (instrAt t)) 1 (cost t) := by
  intro fuel coins
  rw [Nat.add_comm 1 fuel]
  exact execute_ordinary_step _ _ _ _ _ _ (fetch_pack s t ht pc) (ordinary_step_eq s _ ord valid)

/-- Run packer words `ts` in order. -/
def run (s : MachineState) (ts : List Nat) : MachineState :=
  ts.foldl (fun state t => execInstrBr state (instrAt t)) s

def PathOK : MachineState → List Nat → Prop
  | _, [] => True
  | s, t :: ts => (t < 115 ∨ (162 ≤ t ∧ t < 3093)) ∧ s.pc = pcOf t ∧ ordinaryInstr (instrAt t) = true ∧
      memoryArgumentsValid s (instrAt t) = true ∧ PathOK (execInstrBr s (instrAt t)) ts

def pathCycles (ts : List Nat) : Nat := (ts.map cost).sum

theorem runs_path : ∀ (ts : List Nat) (s : MachineState), PathOK s ts →
    Runs s (run s ts) ts.length (pathCycles ts)
  | [], s, _ => by simpa [run, pathCycles] using Runs.refl s
  | t :: ts, s, ⟨ht, pc, ord, valid, rest⟩ => by
    have tail := runs_path ts _ rest
    have both := (runs_step s t ht pc ord valid).trans tail
    simpa [run, pathCycles, Nat.add_comm] using both

/-! Word arithmetic in `toNat` form. -/

theorem divu_toNat (a b : Word) :
    (rv64_divu a b).toNat = if b.toNat = 0 then 2^64 - 1 else a.toNat / b.toNat := by
  unfold rv64_divu
  by_cases h : b = 0#64
  · subst h; simp
  · have : b.toNat ≠ 0 := by
      intro z; apply h; exact BitVec.eq_of_toNat_eq (by simpa using z)
    simp [h, this, BitVec.toNat_udiv]

@[simp] theorem se12_0 : signExtend12 0#12 = 0#64 := by decide
@[simp] theorem se12_1 : signExtend12 1#12 = 1#64 := by decide
@[simp] theorem se12_2 : signExtend12 2#12 = 2#64 := by decide
@[simp] theorem se12_3 : signExtend12 3#12 = 3#64 := by decide
@[simp] theorem se12_4 : signExtend12 4#12 = 4#64 := by decide
@[simp] theorem se12_15 : signExtend12 15#12 = 15#64 := by decide
@[simp] theorem se12_29 : signExtend12 29#12 = 29#64 := by decide
@[simp] theorem se12_30 : signExtend12 30#12 = 30#64 := by decide
@[simp] theorem se12_48 : signExtend12 48#12 = 48#64 := by decide
@[simp] theorem se12_63 : signExtend12 63#12 = 63#64 := by decide
@[simp] theorem se12_483 : signExtend12 483#12 = 483#64 := by decide
@[simp] theorem se12_498 : signExtend12 498#12 = 498#64 := by decide
@[simp] theorem se12_16 : signExtend12 16#12 = 16#64 := by decide
@[simp] theorem se12_m1 : signExtend12 4095#12 = BitVec.ofNat 64 18446744073709551615 := by decide


/-! Program counter arithmetic. -/

@[simp] theorem pcOf_succ (t : Nat) : pcOf t + 4#64 = pcOf (t + 1) := by
  unfold pcOf
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  simp
  omega

@[simp] theorem br_14 : pcOf 14 + signExtend13 112#13 = pcOf 42 := by decide
@[simp] theorem br_16 : pcOf 16 + signExtend13 88#13 = pcOf 38 := by decide
@[simp] theorem br_17 : pcOf 17 + signExtend13 48#13 = pcOf 29 := by decide
@[simp] theorem jal_28 : pcOf 28 + signExtend21 28#21 = pcOf 35 := by decide
@[simp] theorem jal_41 : pcOf 41 + signExtend21 2097044#21 = pcOf 14 := by decide
@[simp] theorem br_54 : pcOf 54 + signExtend13 12#13 = pcOf 57 := by decide
@[simp] theorem br_57 : pcOf 57 + signExtend13 124#13 = pcOf 88 := by decide
@[simp] theorem br_63 : pcOf 63 + signExtend13 8168#13 = pcOf 57 := by decide
@[simp] theorem br_67 : pcOf 67 + signExtend13 8152#13 = pcOf 57 := by decide
@[simp] theorem br_69 : pcOf 69 + signExtend13 8144#13 = pcOf 57 := by decide
@[simp] theorem br_73 : pcOf 73 + signExtend13 8128#13 = pcOf 57 := by decide
@[simp] theorem jal_76 : pcOf 76 + signExtend21 2097076#21 = pcOf 57 := by decide
@[simp] theorem br_90 : pcOf 90 + signExtend13 80#13 = pcOf 110 := by decide
@[simp] theorem jal_109 : pcOf 109 + signExtend21 2097076#21 = pcOf 90 := by decide

/-! Machine-state bookkeeping. -/

@[simp] theorem getReg_x0 (s : MachineState) : s.getReg .x0 = 0 := rfl
/-- Not an `rfl` lemma on purpose: a definitional use would make the kernel compare
symbolic program counters. -/
@[simp] theorem getByte_setPC (s : MachineState) (p a : Word) : (s.setPC p).getByte a = s.getByte a := by
  cases s; exact Eq.refl _
@[simp] theorem getByte_setReg (s : MachineState) (r : Reg) (v a : Word) :
    (s.setReg r v).getByte a = s.getByte a := by cases r <;> rfl
@[simp] theorem pc_setPC' (s : MachineState) (p : Word) : (s.setPC p).pc = p := rfl

attribute [local simp] Opening.getReg_setReg set_byte_read

@[simp] theorem getReg_setByte (s : MachineState) (a : Word) (v : Byte) (r : Reg) :
    (s.setByte a v).getReg r = s.getReg r := by
  simp [MachineState.setByte, Opening.getReg_setMem]

theorem truncate_w (v : Nat) : (BitVec.ofNat 64 v).setWidth 8 = BitVec.ofNat 8 v := by
  apply BitVec.eq_of_toNat_eq; simp

@[simp] theorem run_nil' (s : MachineState) : run s [] = s := rfl

theorem run_append (s : MachineState) (a b : List Nat) : run s (a ++ b) = run (run s a) b := by
  simp [run, List.foldl_append]

theorem path_append (s : MachineState) : ∀ (a b : List Nat),
    PathOK s (a ++ b) ↔ PathOK s a ∧ PathOK (run s a) b
  | [], b => by simp [PathOK, run]
  | t :: a, b => by
    simp only [List.cons_append, PathOK]
    rw [path_append _ a b]
    simp [run, and_assoc]

/-! Registers and memory a path does not touch. -/

theorem exec_keeps (s : MachineState) (i : Instr) (r : Reg) (h : writesReg (.base i) r = false) :
    (execInstrBr s i).getReg r = s.getReg r := by
  cases i <;> simp only [writesReg, beq_eq_false_iff_ne, ne_eq, Bool.false_eq_true] at h <;>
    simp only [execInstrBr] <;> (try split) <;>
    simp [Opening.getReg_setReg, Opening.getReg_setMem, h, MachineState.setByte, MachineState.setHalfword,
      MachineState.setWord32]

def writesAny (ts : List Nat) (r : Reg) : Bool := ts.any fun t => writesReg (.base (instrAt t)) r

theorem run_keeps (r : Reg) : ∀ (ts : List Nat) (s : MachineState), writesAny ts r = false →
    (run s ts).getReg r = s.getReg r
  | [], s, _ => rfl
  | t :: ts, s, h => by
    simp only [writesAny, List.any_cons, Bool.or_eq_false_iff] at h
    simp only [run, List.foldl_cons]
    exact (run_keeps r ts _ h.2).trans (exec_keeps s _ r h.1)

/-- No store. -/
def loadsOnly : Instr → Bool
  | .SD .. | .SW .. | .SH .. | .SB .. | .CSRS .. => false
  | _ => true

theorem mem_setReg' (s : MachineState) (r : Reg) (v : Word) : (s.setReg r v).mem = s.mem := by
  cases r <;> rfl

theorem exec_mem (s : MachineState) (i : Instr) (h : loadsOnly i = true) :
    (execInstrBr s i).mem = s.mem := by
  cases i <;> simp only [loadsOnly] at h <;> simp only [execInstrBr] <;> (try split) <;>
    simp [mem_setReg', MachineState.setPC] at *

theorem run_mem : ∀ (ts : List Nat) (s : MachineState), (ts.all fun t => loadsOnly (instrAt t)) = true →
    (run s ts).mem = s.mem
  | [], s, _ => rfl
  | t :: ts, s, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [run, List.foldl_cons]
    exact (run_mem ts _ h.2).trans (exec_mem s _ h.1)

theorem getByte_of_mem {s t : MachineState} (h : s.mem = t.mem) (a : Word) : s.getByte a = t.getByte a := by
  simp only [MachineState.getByte, MachineState.getMem, h]

/-! Word arithmetic on `BitVec.ofNat` values. -/

theorem accessValid_of (a : Word) (h : a.toNat + 1 ≤ 68719476736) : accessValid a 1 = true := by
  simp [accessValid, rangeValid, MEMORY_BYTES, Nat.mod_one]
  omega

theorem w_add (a c : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 c = BitVec.ofNat 64 (a + c) := by
  apply BitVec.eq_of_toNat_eq; simp
theorem w_mul (a c : Nat) : BitVec.ofNat 64 a * BitVec.ofNat 64 c = BitVec.ofNat 64 (a * c) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mul_mod]
theorem w_sub (a c : Nat) (h : c ≤ a) (ha : a < 2^64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 c = BitVec.ofNat 64 (a - c) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
theorem w_divu (a c : Nat) (hc : 0 < c) (ha : a < 2^64) (hc' : c < 2^64) :
    rv64_divu (BitVec.ofNat 64 a) (BitVec.ofNat 64 c) = BitVec.ofNat 64 (a / c) := by
  apply BitVec.eq_of_toNat_eq
  rw [divu_toNat]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc']
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self a c) ha)]
theorem w_shl (a c : Nat) : BitVec.ofNat 64 a <<< c = BitVec.ofNat 64 (a * 2^c) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq, Nat.mul_mod]
theorem w_shr (a c : Nat) (ha : a < 2^64) : BitVec.ofNat 64 a >>> c = BitVec.ofNat 64 (a / 2^c) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : a % 18446744073709551616 = a := Nat.mod_eq_of_lt ha
  have h2 : a / 2 ^ c % 18446744073709551616 = a / 2 ^ c :=
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) ha)
  simp [Nat.shiftRight_eq_div_pow, h1, h2]
theorem toNat_w (a : Nat) (ha : a < 2^64) : (BitVec.ofNat 64 a).toNat = a := by
  simp; omega
theorem w_inj (a c : Nat) (ha : a < 2^64) (hc : c < 2^64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 c ↔ a = c := by
  constructor
  · intro e; have := congrArg BitVec.toNat e; rwa [toNat_w a ha, toNat_w c hc] at this
  · intro e; rw [e]

theorem ult_ofNat (a c : Nat) (ha : a < 2^64) (hc : c < 2^64) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 c) = decide (a < c) := by
  rw [BitVec.ult_eq_decide]
  simp
  omega

/-! Extending a written byte region by one byte. -/

theorem extend_region (s' s : MachineState) (lo i : Nat) (f : Nat → Byte) (old : Word → Byte)
    (v : Byte) (fit : lo + i < 2^64)
    (hs : ∀ a, s.getByte a = if lo ≤ a.toNat ∧ a.toNat < lo + i then f (a.toNat - lo) else old a)
    (hs' : ∀ a, s'.getByte a = if a = BitVec.ofNat 64 (lo + i) then v else s.getByte a)
    (hv : v = f i) :
    ∀ a, s'.getByte a = if lo ≤ a.toNat ∧ a.toNat < lo + (i + 1) then f (a.toNat - lo) else old a := by
  intro a
  rw [hs', hs]
  by_cases e : a = BitVec.ofNat 64 (lo + i)
  · have : a.toNat = lo + i := by rw [e, toNat_w _ fit]
    rw [if_pos e, if_pos (by omega), hv, show a.toNat - lo = i by omega]
  · have : a.toNat ≠ lo + i := by
      intro h; apply e; apply BitVec.eq_of_toNat_eq; rw [h, toNat_w _ fit]
    rw [if_neg e]
    by_cases r : lo ≤ a.toNat ∧ a.toNat < lo + i
    · rw [if_pos r, if_pos (by omega)]
    · rw [if_neg r, if_neg (by omega)]

/-! The proof buffer and the scratch area. -/

def scratch (base : Nat) : Nat := base + 8589934592
/-- Unpacked proof capacity: 498 * 2^24 + 30 * 256. -/
def capacityBytes : Nat := 8355061248
def count (k b : Nat) : Nat := 15*k + b
def rounded (k b : Nat) : Nat := 4 * ((count k b + 3) / 4)

/-- Scratch byte `i` after the gather loop. -/
def gathered (P : List Byte) (k b i : Nat) : Byte :=
  if i < count k b then BitVec.ofNat 8 (ProofCodec.remainderBits P k i) else 0

/-- The unpacked proof bytes. -/
def Source (k b base : Nat) (P : List Byte) (s0 : MachineState) : Prop :=
  ∀ a : Word, base ≤ a.toNat → a.toNat < base + (498*k + 30*b) → s0.getByte a = P.getD (a.toNat - base) 0

structure Common (k base : Nat) (s : MachineState) : Prop where
  x5 : s.getReg .x5 = 1
  x10 : s.getReg .x10 = 0
  x16 : s.getReg .x16 = BitVec.ofNat 64 k
  x20 : s.getReg .x20 = BitVec.ofNat 64 base

structure GatherRegs (k b base : Nat) (s : MachineState) : Prop extends Common k base s where
  x7 : s.getReg .x7 = BitVec.ofNat 64 (48*k)
  x8 : s.getReg .x8 = BitVec.ofNat 64 (count k b)
  x9 : s.getReg .x9 = BitVec.ofNat 64 (15*k)
  x18 : s.getReg .x18 = BitVec.ofNat 64 (scratch base)
  x19 : s.getReg .x19 = BitVec.ofNat 64 (rounded k b)

theorem GatherRegs.keep {k b base : Nat} {s : MachineState} (regs : GatherRegs k b base s)
    (ts : List Nat) (h : ([.x5, .x10, .x16, .x20, .x7, .x8, .x9, .x18, .x19] : List Reg).all
      (fun r => !writesAny ts r) = true) : GatherRegs k b base (run s ts) := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h5, h10, h16, h20, h7, h8, h9, h18, h19⟩ := h
  exact ⟨⟨(run_keeps _ ts s h5).trans regs.x5, (run_keeps _ ts s h10).trans regs.x10,
    (run_keeps _ ts s h16).trans regs.x16, (run_keeps _ ts s h20).trans regs.x20⟩,
    (run_keeps _ ts s h7).trans regs.x7, (run_keeps _ ts s h8).trans regs.x8,
    (run_keeps _ ts s h9).trans regs.x9, (run_keeps _ ts s h18).trans regs.x18,
    (run_keeps _ ts s h19).trans regs.x19⟩

structure Gather (k b base : Nat) (P : List Byte) (s0 : MachineState) (j : Nat) (s : MachineState) : Prop where
  regs : GatherRegs k b base s
  pc : s.pc = pcOf 14
  x22 : s.getReg .x22 = BitVec.ofNat 64 j
  bound : j ≤ rounded k b
  mem : ∀ a : Word, s.getByte a =
    if scratch base ≤ a.toNat ∧ a.toNat < scratch base + j then gathered P k b (a.toNat - scratch base)
    else s0.getByte a

/-! ### Gather loop: the six stored bits of each digest go to the scratch area. -/


set_option maxHeartbeats 400000 in
theorem gather_store (k b base : Nat) (P : List Byte) (s0 u : MachineState) (j v : Nat)
    (regs : GatherRegs k b base u) (pc : u.pc = pcOf 38) (x22 : u.getReg .x22 = BitVec.ofNat 64 j)
    (x23 : u.getReg .x23 = BitVec.ofNat 64 v) (hj : j < rounded k b)
    (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36)
    (mem : ∀ a : Word, u.getByte a =
      if scratch base ≤ a.toNat ∧ a.toNat < scratch base + j then gathered P k b (a.toNat - scratch base)
      else s0.getByte a)
    (hv : gathered P k b j = BitVec.ofNat 8 v) :
    PathOK u [38, 39, 40, 41] ∧ Gather k b base P s0 (j + 1) (run u [38, 39, 40, 41]) := by
  have hj' := hj
  simp only [rounded, count, capacityBytes] at hj' fits
  have addr : u.getReg .x18 + u.getReg .x22 = BitVec.ofNat 64 (scratch base + j) := by
    rw [regs.x18, x22, w_add]
  have fit : scratch base + j < 2^64 := by unfold scratch; omega
  constructor
  · simp [PathOK, execInstrBr, pc, ordinaryInstr, memoryArgumentsValid, memAccess, addr]
    apply accessValid_of
    rw [toNat_w _ fit]
    unfold scratch; omega
  · refine ⟨regs.keep _ (by decide), ?_, ?_, by omega, ?_⟩
    · simp [run, execInstrBr, pc]
    · simp [run, execInstrBr, x22, w_add]
    · apply extend_region _ u _ _ _ _ (BitVec.ofNat 8 v) fit mem _ hv.symm
      intro a
      simp [run, execInstrBr, addr, x23, truncate_w]

theorem byte_and63 (x : Byte) : x.setWidth 64 &&& 63#64 = BitVec.ofNat 64 (x.toNat % 64) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_and]
  have := x.isLt
  have h : (63 : Nat) = 2^6 - 1 := rfl
  rw [h, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem Gather.read {k b base : Nat} {P : List Byte} {s0 s : MachineState} {j : Nat}
    (inv : Gather k b base P s0 j s) (src : Source k b base P s0)
    (fits : 498*k + 30*b ≤ capacityBytes) (a : Word) (lo : base ≤ a.toNat)
    (hi : a.toNat < base + (498*k + 30*b)) : s.getByte a = P.getD (a.toNat - base) 0 := by
  rw [inv.mem, if_neg (by unfold scratch capacityBytes at *; omega), src a lo hi]

def pathB : List Nat := [14,15,16,17,29,30,31,32,33,34,35,36,37]

set_option maxHeartbeats 800000 in
theorem gather_footer (k b base : Nat) (P : List Byte) (s0 s : MachineState) (j : Nat)
    (inv : Gather k b base P s0 j s) (src : Source k b base P s0) (hj : j < count k b) (hd : 15*k ≤ j)
    (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36) :
    PathOK s pathB ∧ (run s pathB).pc = pcOf 38 ∧
      (run s pathB).getReg .x23 = BitVec.ofNat 64 (ProofCodec.remainderBits P k j) := by
  have hj' := hj
  have fits' := fits
  simp only [count, capacityBytes] at hj' fits'
  have c2 := ult_ofNat j (count k b) (by omega) (by unfold count; omega)
  have c3 := ult_ofNat j (15*k) (by omega) (by omega)
  have regs := inv.regs
  have ne1 : BitVec.ofNat 64 j ≠ BitVec.ofNat 64 (rounded k b) := by
    rw [Ne, w_inj _ _ (by omega) (by unfold rounded count; omega)]; unfold rounded count; omega
  have nlt : ¬ j < 15*k := by omega
  refine ⟨?_, ?_, ?_⟩
  · simp (disch := omega) [PathOK, pathB, execInstrBr, inv.pc, inv.x22, regs.x19, regs.x8, regs.x9,
      regs.x20, regs.x16, c2, c3, ne1, ordinaryInstr, memoryArgumentsValid, memAccess,
      show j < count k b by unfold count; omega, nlt, w_add, w_mul, w_sub, w_divu]
    apply accessValid_of
    rw [toNat_w _ (by omega)]
    omega
  · simp [run, pathB, execInstrBr, inv.pc, inv.x22, regs.x19, regs.x8, regs.x9, c2, c3, ne1, nlt, hj]
  · simp (disch := omega) [run, pathB, execInstrBr, inv.pc, inv.x22, regs.x19, regs.x8, regs.x9,
      regs.x20, regs.x16, c2, c3, ne1, nlt, hj, w_add, w_mul, w_sub, w_divu]
    have e1 : k * 498 + (j - 15*k) * 30 + base + 29 < 2^64 := by omega
    rw [inv.read src fits _ (by rw [toNat_w _ e1]; omega) (by rw [toNat_w _ e1]; omega), byte_and63,
      toNat_w _ e1]
    unfold ProofCodec.remainderBits ProofCodec.unpackedDigest
    rw [if_neg nlt, show k * 498 + (j - 15*k) * 30 + base + 29 - base = 498 * k + 30 * (j - 15*k) + 29 by omega]

def pathC : List Nat := [14,15,16]

set_option maxHeartbeats 800000 in
theorem gather_pad (k b base : Nat) (P : List Byte) (s0 s : MachineState) (j : Nat)
    (inv : Gather k b base P s0 j s) (hj : j < rounded k b) (hd : count k b ≤ j)
    (fits : 498*k + 30*b ≤ capacityBytes) :
    PathOK s pathC ∧ (run s pathC).pc = pcOf 38 ∧ (run s pathC).getReg .x23 = BitVec.ofNat 64 0 := by
  have hj' := hj
  have fits' := fits
  simp only [rounded, count, capacityBytes] at hj' fits' hd
  have c2 := ult_ofNat j (count k b) (by omega) (by unfold count; omega)
  have regs := inv.regs
  have ne1 : BitVec.ofNat 64 j ≠ BitVec.ofNat 64 (rounded k b) := by
    rw [Ne, w_inj _ _ (by omega) (by unfold rounded count; omega)]; unfold rounded count; omega
  have nlt : ¬ j < count k b := by unfold count; omega
  refine ⟨?_, ?_, ?_⟩
  · simp [PathOK, pathC, execInstrBr, inv.pc, inv.x22, regs.x19, regs.x8, c2, ne1, nlt, ordinaryInstr,
      memoryArgumentsValid, memAccess]
  · simp [run, pathC, execInstrBr, inv.pc, inv.x22, regs.x19, regs.x8, c2, ne1, nlt]
  · simp [run, pathC, execInstrBr, inv.pc, inv.x22, regs.x19, regs.x8, c2, ne1, nlt]


theorem runs_loop (Inv : Nat → MachineState → Prop) (N : Nat) (st cy : Nat → Nat)
    (body : ∀ j < N, ∀ s, Inv j s → ∃ s', Inv (j + 1) s' ∧ Runs s s' (st j) (cy j)) (d : Nat) :
    ∀ j s, j + d = N → Inv j s →
      ∃ s', Inv N s' ∧ Runs s s' (∑ i ∈ Finset.Ico j N, st i) (∑ i ∈ Finset.Ico j N, cy i) := by
  induction d with
  | zero =>
    intro j s h inv
    subst h
    exact ⟨s, inv, by simpa using Runs.refl s⟩
  | succ d ih =>
    intro j s h inv
    obtain ⟨s1, inv1, run1⟩ := body j (by omega) s inv
    obtain ⟨s2, inv2, run2⟩ := ih (j + 1) s1 (by omega) inv1
    refine ⟨s2, inv2, ?_⟩
    have hlt : j < N := by omega
    rw [Finset.sum_eq_sum_Ico_succ_bot hlt st, Finset.sum_eq_sum_Ico_succ_bot hlt cy]
    exact run1.trans run2

/-! ### Pack loop: body bytes move forward in place. -/

def bodyLen (k b : Nat) : Nat := 48*k + 29*count k b

theorem packed_source_bounds (k b i : Nat) (hi : i < bodyLen k b) :
    i ≤ ProofCodec.packedSource k i ∧ ProofCodec.packedSource k i < 498*k + 30*b := by
  unfold bodyLen count at hi
  unfold ProofCodec.packedSource
  split_ifs with h1 h2
  · omega
  · omega
  · omega

/-- What the body loop reads: the unpacked proof bytes, still in place. -/
def Unpacked (k b base : Nat) (P : List Byte) (s1 : MachineState) : Prop :=
  ∀ a : Word, base ≤ a.toNat → a.toNat < base + (498*k + 30*b) → s1.getByte a = P.getD (a.toNat - base) 0

structure PackRegs (k b base : Nat) (s : MachineState) : Prop extends Common k base s where
  x18 : s.getReg .x18 = BitVec.ofNat 64 (scratch base)
  x19 : s.getReg .x19 = BitVec.ofNat 64 (rounded k b)
  x27 : s.getReg .x27 = BitVec.ofNat 64 (bodyLen k b)

theorem PackRegs.keep {k b base : Nat} {s : MachineState} (regs : PackRegs k b base s)
    (ts : List Nat) (h : ([.x5, .x10, .x16, .x20, .x18, .x19, .x27] : List Reg).all
      (fun r => !writesAny ts r) = true) : PackRegs k b base (run s ts) := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h5, h10, h16, h20, h18, h19, h27⟩ := h
  exact ⟨⟨(run_keeps _ ts s h5).trans regs.x5, (run_keeps _ ts s h10).trans regs.x10,
    (run_keeps _ ts s h16).trans regs.x16, (run_keeps _ ts s h20).trans regs.x20⟩,
    (run_keeps _ ts s h18).trans regs.x18, (run_keeps _ ts s h19).trans regs.x19,
    (run_keeps _ ts s h27).trans regs.x27⟩

structure PackBody (k b base : Nat) (P : List Byte) (s1 : MachineState) (i : Nat) (s : MachineState) : Prop where
  regs : PackRegs k b base s
  x29 : s.getReg .x29 = BitVec.ofNat 64 (483*k)
  pc : s.pc = pcOf 48
  x22 : s.getReg .x22 = BitVec.ofNat 64 i
  bound : i ≤ bodyLen k b
  mem : ∀ a : Word, s.getByte a =
    if base ≤ a.toNat ∧ a.toNat < base + i then P.getD (ProofCodec.packedSource k (a.toNat - base)) 0
    else s1.getByte a

/-! The division-free body loop. `x22` is the destination pointer `base + i`, `x25` the source
pointer `base + packedSource k i`, `x26` the bytes left in the current segment (a 48-byte record
head or a 29-byte digest), `x28` a digest counter (16 in a head, `15 - d` in digest `d`, and
`2^64 - 1 - d` in footer digest `d`) and `x30` the records still to finish. -/

def segLeft (k i : Nat) : Nat :=
  if i < 483*k then (if i % 483 < 48 then 48 - i % 483 else 29 - (i % 483 - 48) % 29)
  else 29 - (i - 483*k) % 29

def dctr (k i : Nat) : Nat :=
  if i < 483*k then (if i % 483 < 48 then 16 else 15 - (i % 483 - 48) / 29)
  else 18446744073709551615 - (i - 483*k) / 29

def recs (k i : Nat) : Nat := if i < 483*k then k - i / 483 else 0

structure Body (k b base : Nat) (P : List Byte) (s1 : MachineState) (i : Nat) (s : MachineState) : Prop where
  regs : PackRegs k b base s
  pc : s.pc = pcOf 57
  x22 : s.getReg .x22 = BitVec.ofNat 64 (base + i)
  x29 : s.getReg .x29 = BitVec.ofNat 64 (base + bodyLen k b)
  bound : i ≤ bodyLen k b
  live : i < bodyLen k b →
    s.getReg .x25 = BitVec.ofNat 64 (base + ProofCodec.packedSource k i) ∧
    s.getReg .x26 = BitVec.ofNat 64 (segLeft k i) ∧
    s.getReg .x28 = BitVec.ofNat 64 (dctr k i) ∧
    s.getReg .x30 = BitVec.ofNat 64 (recs k i)
  mem : ∀ a : Word, s.getByte a =
    if base ≤ a.toNat ∧ a.toNat < base + i then P.getD (ProofCodec.packedSource k (a.toNat - base)) 0
    else s1.getByte a

theorem w_pred (a : Nat) (h : 1 ≤ a) (ha : a < 2^64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 18446744073709551615 = BitVec.ofNat 64 (a - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have e : a + 18446744073709551615 = (a - 1) + 2^64 := by omega
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by norm_num : 18446744073709551615 < 2^64), e,
    Nat.add_mod_right]

/-! Pure arithmetic of the segment bookkeeping. -/

/-! NEWLOOP -/
/-! ### Unrolled copy. Word 57 tests for the end and word 58 for the footer. A record jumps to the
appended head copy (packer indices 162..261) and fifteen 29-byte segments (262..323); a footer digest sets a
segment count of one and jumps to the segment copy. Every iteration returns to word 57 through index 324. -/

def packLoopCost (k b : Nat) : Nat := (if 0 < k then 10 + cycSum k else 9) + (if 0 < b then 10 + 62*b else 0)
def packLoopSteps (k b : Nat) : Nat := (if 0 < k then 10 + cycSum k else 9) + (if 0 < b then 7 + 62*b else 0)

structure Top (k b base : Nat) (P : List Byte) (s1 : MachineState) (i : Nat) (s : MachineState) : Prop where
  regs : PackRegs k b base s
  pc : s.pc = pcOf 57
  x22 : s.getReg .x22 = BitVec.ofNat 64 (base + i)
  x29 : s.getReg .x29 = BitVec.ofNat 64 (base + bodyLen k b)
  bound : i ≤ bodyLen k b
  x25 : i < bodyLen k b → s.getReg .x25 = BitVec.ofNat 64 (base + ProofCodec.packedSource k i)
  x30 : i < bodyLen k b → s.getReg .x30 = BitVec.ofNat 64 (recs k i)
  mem : ∀ a : Word, s.getByte a =
    if base ≤ a.toNat ∧ a.toNat < base + i then P.getD (ProofCodec.packedSource k (a.toNat - base)) 0
    else s1.getByte a

/-- `n` bytes of the run starting at packed offset `i` are in place; the pointers still name offset `i`. -/
structure Copying (k b base : Nat) (P : List Byte) (s1 : MachineState) (i n : Nat) (s : MachineState) : Prop where
  x22 : s.getReg .x22 = BitVec.ofNat 64 (base + i)
  x25 : s.getReg .x25 = BitVec.ofNat 64 (base + ProofCodec.packedSource k i)
  mem : ∀ a : Word, s.getByte a =
    if base ≤ a.toNat ∧ a.toNat < base + (i + n) then P.getD (ProofCodec.packedSource k (a.toNat - base)) 0
    else s1.getByte a

def pairs (p : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => pairs p n ++ [p + 2*n, p + 2*n + 1]

theorem sext_small : ∀ u : Fin 48, signExtend12 (BitVec.ofNat 12 u.val) = BitVec.ofNat 64 u.val := by decide

theorem pcOf_add4 (n : Nat) : pcOf n + 4 = pcOf (n + 1) := by
  unfold pcOf; rw [show (4 : Word) = BitVec.ofNat 64 4 from rfl, w_add]; congr 1

theorem byte_roundtrip (v : Byte) : ((v.zeroExtend 64).truncate 8) = v := by
  apply BitVec.eq_of_toNat_eq; simp

set_option maxHeartbeats 1600000 in
theorem copy_pair (k b base : Nat) (P : List Byte) (s1 t : MachineState) (p i u : Nat)
    (ld : instrAt (p + 2*u) = .LBU .x23 .x25 (BitVec.ofNat 12 u))
    (st : instrAt (p + 2*u + 1) = .SB .x22 .x23 (BitVec.ofNat 12 u))
    (v0 : p + 2*u < 115 ∨ (162 ≤ p + 2*u ∧ p + 2*u < 3093))
    (v1 : p + 2*u + 1 < 115 ∨ (162 ≤ p + 2*u + 1 ∧ p + 2*u + 1 < 3093))
    (hu : u < 48) (hs : ProofCodec.packedSource k (i + u) = ProofCodec.packedSource k i + u)
    (hi : i + u < bodyLen k b)
    (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36) (src : Unpacked k b base P s1)
    (pc : t.pc = pcOf (p + 2*u)) (c : Copying k b base P s1 i u t) :
    PathOK t [p + 2*u, p + 2*u + 1] ∧ (run t [p + 2*u, p + 2*u + 1]).pc = pcOf (p + 2*(u+1)) ∧
      Copying k b base P s1 i (u + 1) (run t [p + 2*u, p + 2*u + 1]) ∧
      (∀ r, r ≠ .x23 → (run t [p + 2*u, p + 2*u + 1]).getReg r = t.getReg r) := by
  have ⟨lo, hi'⟩ := packed_source_bounds k b (i+u) hi
  have fits' := fits
  unfold capacityBytes at fits'
  have hb := hi
  unfold bodyLen count at hb
  have e1 : base + ProofCodec.packedSource k (i+u) < 2^64 := by omega
  have e2 : base + (i+u) < 2^64 := by omega
  have sx : signExtend12 (BitVec.ofNat 12 u) = BitVec.ofNat 64 u := sext_small ⟨u, hu⟩
  have a1 : t.getReg .x25 + signExtend12 (BitVec.ofNat 12 u) =
      BitVec.ofNat 64 (base + ProofCodec.packedSource k (i+u)) := by
    rw [c.x25, sx, w_add, hs, Nat.add_assoc]
  have a2 : t.getReg .x22 + signExtend12 (BitVec.ofNat 12 u) = BitVec.ofNat 64 (base + (i+u)) := by
    rw [c.x22, sx, w_add, Nat.add_assoc]
  have rd : t.getByte (BitVec.ofNat 64 (base + ProofCodec.packedSource k (i+u))) =
      P.getD (ProofCodec.packedSource k (i+u)) 0 := by
    rw [c.mem, toNat_w _ e1, if_neg (by omega), src _ (by rw [toNat_w _ e1]; omega)
      (by rw [toNat_w _ e1]; omega), toNat_w _ e1, Nat.add_sub_cancel_left]
  let t1 := execInstrBr t (.LBU .x23 .x25 (BitVec.ofNat 12 u))
  have t1def : t1 = (t.setReg .x23 ((t.getByte (BitVec.ofNat 64 (base + ProofCodec.packedSource k (i+u)))).zeroExtend 64)).setPC (t.pc + 4) := by
    simp only [t1, execInstrBr, a1]
  have t1r : ∀ r, r ≠ .x23 → t1.getReg r = t.getReg r := by
    intro r hr; rw [t1def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have t1_23 : t1.getReg .x23 = (P.getD (ProofCodec.packedSource k (i+u)) 0).zeroExtend 64 := by
    rw [t1def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), rd]
  have t1m : t1.mem = t.mem := by rw [t1def]; rfl
  have t1pc : t1.pc = t.pc + 4 := by rw [t1def]; rfl
  have b2 : t1.getReg .x22 + signExtend12 (BitVec.ofNat 12 u) = BitVec.ofNat 64 (base + (i+u)) := by
    rw [t1r _ (by decide), a2]
  let t2 := execInstrBr t1 (.SB .x22 .x23 (BitVec.ofNat 12 u))
  have t2def : t2 = (t1.setByte (BitVec.ofNat 64 (base + (i+u))) (P.getD (ProofCodec.packedSource k (i+u)) 0)).setPC (t1.pc + 4) := by
    simp only [t2, execInstrBr, b2, t1_23, byte_roundtrip]
  have runEq : run t [p + 2*u, p + 2*u + 1] = t2 := by
    simp only [run, List.foldl_cons, List.foldl_nil, ld, st]; rfl
  have va : accessValid (BitVec.ofNat 64 (base + ProofCodec.packedSource k (i+u))) 1 = true := by
    apply accessValid_of; rw [toNat_w _ e1]; omega
  have vb : accessValid (BitVec.ofNat 64 (base + (i+u))) 1 = true := by
    apply accessValid_of; rw [toNat_w _ e2]; omega
  refine ⟨⟨v0, pc, by rw [ld]; rfl, ?_, v1, ?_, by rw [st]; rfl, ?_, trivial⟩, ?_, ?_, ?_⟩
  · rw [ld]; simp only [memoryArgumentsValid, memAccess, a1, va]
  · rw [ld]; change t1.pc = _; rw [t1pc, pc, pcOf_add4]
  · rw [ld, st]; change memoryArgumentsValid t1 _ = true
    simp only [memoryArgumentsValid, memAccess, b2, vb]
  · rw [runEq, t2def]; change t1.pc + 4 = _; rw [t1pc, pc, pcOf_add4, pcOf_add4]; congr 1
  · refine ⟨?_, ?_, ?_⟩
    · rw [runEq, t2def, MachineState.getReg_setPC, getReg_setByte, t1r _ (by decide)]; exact c.x22
    · rw [runEq, t2def, MachineState.getReg_setPC, getReg_setByte, t1r _ (by decide)]; exact c.x25
    · have st' := extend_region t2 t base (i+u) (fun q => P.getD (ProofCodec.packedSource k q) 0)
        s1.getByte (P.getD (ProofCodec.packedSource k (i+u)) 0) e2 c.mem ?_ rfl
      · intro a; rw [runEq, st' a, Nat.add_assoc]
      · intro a
        rw [t2def]
        change (t1.setByte _ _).getByte a = _
        rw [set_byte_read, getByte_of_mem t1m]
  · intro r hr; rw [runEq, t2def, MachineState.getReg_setPC, getReg_setByte, t1r r hr]

theorem pairs_succ (p n : Nat) : pairs p (n+1) = pairs p n ++ [p + 2*n, p + 2*n + 1] := rfl

theorem copy_run (k b base : Nat) (P : List Byte) (s1 : MachineState) (p i L : Nat)
    (code : ∀ u < L, instrAt (p + 2*u) = .LBU .x23 .x25 (BitVec.ofNat 12 u) ∧
      instrAt (p + 2*u + 1) = .SB .x22 .x23 (BitVec.ofNat 12 u))
    (lo : 162 ≤ p) (hiP : p + 2*L ≤ 325) (hL : L ≤ 48)
    (hs : ∀ u < L, ProofCodec.packedSource k (i + u) = ProofCodec.packedSource k i + u)
    (hi : i + L ≤ bodyLen k b)
    (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36) (src : Unpacked k b base P s1)
    (s : MachineState) (pc : s.pc = pcOf p) (c : Copying k b base P s1 i 0 s) :
    ∀ n ≤ L, PathOK s (pairs p n) ∧ (run s (pairs p n)).pc = pcOf (p + 2*n) ∧
      Copying k b base P s1 i n (run s (pairs p n)) ∧
      (∀ r, r ≠ .x23 → (run s (pairs p n)).getReg r = s.getReg r) := by
  intro n
  induction n with
  | zero => intro _; exact ⟨trivial, pc, c, fun _ _ => rfl⟩
  | succ n ih =>
    intro hn
    obtain ⟨ok, npc, nc, nk⟩ := ih (by omega)
    obtain ⟨ld, st⟩ := code n (by omega)
    obtain ⟨ok2, pc2, c2, k2⟩ := copy_pair k b base P s1 (run s (pairs p n)) p i n ld st
      (Or.inr ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩) (by omega) (hs n (by omega)) (by omega)
      fits room src npc nc
    rw [pairs_succ, path_append, run_append]
    exact ⟨⟨ok, ok2⟩, pc2, c2, fun r hr => (k2 r hr).trans (nk r hr)⟩

@[simp] theorem instrAt_258 : instrAt 258 = .ADDI .x25 .x25 48 := rfl
@[simp] theorem instrAt_259 : instrAt 259 = .ADDI .x22 .x22 48 := rfl
@[simp] theorem instrAt_260 : instrAt 260 = .ADDI .x30 .x30 4095 := rfl
@[simp] theorem instrAt_261 : instrAt 261 = .ADDI .x28 .x0 15 := rfl
@[simp] theorem instrAt_320 : instrAt 320 = .ADDI .x25 .x25 30 := rfl
@[simp] theorem instrAt_321 : instrAt 321 = .ADDI .x22 .x22 29 := rfl
@[simp] theorem instrAt_322 : instrAt 322 = .ADDI .x28 .x28 4095 := rfl
@[simp] theorem instrAt_323 : instrAt 323 = .BNE .x28 .x0 7948 := rfl
@[simp] theorem instrAt_324 : instrAt 324 = .JAL .x0 2096084 := rfl

theorem seg_code : ∀ u < 29, instrAt (262 + 2*u) = .LBU .x23 .x25 (BitVec.ofNat 12 u) ∧
    instrAt (262 + 2*u + 1) = .SB .x22 .x23 (BitVec.ofNat 12 u) := by decide

def segTail : List Nat := [320, 321, 322, 323]
theorem seg_cycles : pathCycles (pairs 262 29 ++ segTail) = 62 := by decide
theorem seg_len : (pairs 262 29 ++ segTail).length = 62 := by decide

/-- At the segment copy (index 262): offset `j`, source pointer `q`, `c` segments left, `R` records left. -/
structure SegAt (k b base : Nat) (P : List Byte) (s1 : MachineState) (j q c R : Nat) (s : MachineState) : Prop where
  regs : PackRegs k b base s
  x22 : s.getReg .x22 = BitVec.ofNat 64 (base + j)
  x25 : s.getReg .x25 = BitVec.ofNat 64 (base + q)
  x28 : s.getReg .x28 = BitVec.ofNat 64 c
  x29 : s.getReg .x29 = BitVec.ofNat 64 (base + bodyLen k b)
  x30 : s.getReg .x30 = BitVec.ofNat 64 R
  mem : ∀ a : Word, s.getByte a =
    if base ≤ a.toNat ∧ a.toNat < base + j then P.getD (ProofCodec.packedSource k (a.toNat - base)) 0
    else s1.getByte a

theorem PackRegs.of_keep {k b base : Nat} {s u : MachineState} (regs : PackRegs k b base s)
    (h : ∀ r, r ≠ .x23 → u.getReg r = s.getReg r) : PackRegs k b base u :=
  ⟨⟨(h _ (by decide)).trans regs.x5, (h _ (by decide)).trans regs.x10, (h _ (by decide)).trans regs.x16,
    (h _ (by decide)).trans regs.x20⟩, (h _ (by decide)).trans regs.x18, (h _ (by decide)).trans regs.x19,
    (h _ (by decide)).trans regs.x27⟩

set_option maxHeartbeats 1600000 in
theorem seg_step (k b base : Nat) (P : List Byte) (s1 s : MachineState) (j c R : Nat)
    (pc : s.pc = pcOf 262) (seg : SegAt k b base P s1 j (ProofCodec.packedSource k j) c R s)
    (hc : 1 ≤ c) (hc' : c < 2^40) (hR : R < 2^40) (hj : j + 29 ≤ bodyLen k b)
    (hs : ∀ u < 29, ProofCodec.packedSource k (j + u) = ProofCodec.packedSource k j + u)
    (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36) (src : Unpacked k b base P s1) :
    PathOK s (pairs 262 29 ++ segTail) ∧
    (run s (pairs 262 29 ++ segTail)).pc = (if c = 1 then pcOf 324 else pcOf 262) ∧
    SegAt k b base P s1 (j + 29) (ProofCodec.packedSource k j + 30) (c - 1) R
      (run s (pairs 262 29 ++ segTail)) := by
  have fits' := fits
  unfold capacityBytes at fits'
  have hb := hj
  unfold bodyLen count at hb
  have ⟨lo, hi'⟩ := packed_source_bounds k b j (by omega)
  obtain ⟨ok, upc, uc, uk⟩ := copy_run k b base P s1 262 j 29 seg_code (by omega) (by omega) (by omega) hs hj
    fits room src s pc ⟨seg.x22, seg.x25, by simpa using seg.mem⟩ 29 le_rfl
  rw [path_append, run_append]
  generalize run s (pairs 262 29) = u at ok upc uc uk
  have upc' : u.pc = pcOf 320 := upc
  have u22 := uc.x22
  have u25 := uc.x25
  have u28 : u.getReg .x28 = BitVec.ofNat 64 c := (uk _ (by decide)).trans seg.x28
  have u29 : u.getReg .x29 = BitVec.ofNat 64 (base + bodyLen k b) := (uk _ (by decide)).trans seg.x29
  have u30 : u.getReg .x30 = BitVec.ofNat 64 R := (uk _ (by decide)).trans seg.x30
  have uregs := seg.regs.of_keep uk
  have cdec : BitVec.ofNat 64 c + BitVec.ofNat 64 18446744073709551615 = BitVec.ofNat 64 (c - 1) :=
    w_pred c hc (by omega)
  have a25 : BitVec.ofNat 64 (base + ProofCodec.packedSource k j) + BitVec.ofNat 64 30 =
      BitVec.ofNat 64 (base + (ProofCodec.packedSource k j + 30)) := by rw [w_add, Nat.add_assoc]
  have a22 : BitVec.ofNat 64 (base + j) + BitVec.ofNat 64 29 = BitVec.ofNat 64 (base + (j + 29)) := by
    rw [w_add, Nat.add_assoc]
  by_cases h1 : c = 1
  · subst h1
    refine ⟨⟨ok, ?_⟩, ?_, ?_⟩
    · simp [PathOK, segTail, execInstrBr, upc', u28, ordinaryInstr, memoryArgumentsValid, memAccess]
    · simp [run, segTail, execInstrBr, upc', u28]
    · refine ⟨uregs.keep _ (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [run, segTail, execInstrBr, upc', u28, u22, a22]
      · simp [run, segTail, execInstrBr, upc', u28, u25, a25]
      · simp [run, segTail, execInstrBr, upc', u28]
      · rw [run_keeps _ _ _ (by decide)]; exact u29
      · rw [run_keeps _ _ _ (by decide)]; exact u30
      · intro a; rw [getByte_of_mem (run_mem segTail u (by decide)), uc.mem]
  · have ne : BitVec.ofNat 64 (c - 1) ≠ 0#64 := by
      intro e; have := congrArg BitVec.toNat e; simp at this; omega
    refine ⟨⟨ok, ?_⟩, ?_, ?_⟩
    · simp [PathOK, segTail, execInstrBr, upc', u28, cdec, ne, ordinaryInstr, memoryArgumentsValid, memAccess]
    · simp [run, segTail, execInstrBr, upc', u28, cdec, ne, h1]
      decide
    · refine ⟨uregs.keep _ (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [run, segTail, execInstrBr, upc', u28, u22, a22, cdec, ne]
      · simp [run, segTail, execInstrBr, upc', u28, u25, a25, cdec, ne]
      · simp [run, segTail, execInstrBr, upc', u28, cdec, ne]
      · rw [run_keeps _ _ _ (by decide)]; exact u29
      · rw [run_keeps _ _ _ (by decide)]; exact u30
      · intro a; rw [getByte_of_mem (run_mem segTail u (by decide)), uc.mem]

/-! Source offsets at the copy runs. -/

theorem src_at (k r : Nat) (hr : r ≤ k) : ProofCodec.packedSource k (483*r) = 498*r := by
  unfold ProofCodec.packedSource; split_ifs <;> omega
theorem src_front (k f u : Nat) (hu : u < 29) :
    ProofCodec.packedSource k (483*k+29*f+u) = 498*k+30*f+u := by
  unfold ProofCodec.packedSource; split_ifs <;> omega
theorem recs_at (k r : Nat) (hr : r ≤ k) : recs k (483*r) = k - r := by
  unfold recs; split_ifs <;> omega
theorem recs_front (k x : Nat) : recs k (483*k + x) = 0 := by
  unfold recs; split_ifs <;> omega

theorem keeps_all (s : MachineState) (ts : List Nat) (h : ∀ r : Reg, r ≠ .x0 → writesAny ts r = false)
    (r : Reg) : (run s ts).getReg r = s.getReg r := by
  by_cases hr : r = .x0
  · subst hr; rfl
  · exact run_keeps r ts s (h r hr)

/-! ### Record copy by shift-merged doublewords. Word 59 jumps to packer index 378, a dispatch on the
destination alignment `(base + 483 r) % 8` selects one of the straight-line variants. A variant is a list of `Op`s:
aligned `ld`s from `x25 = base + 498 r`, byte shifts and `or`s in scratch registers, and `sd`/`sh`/`sb` stores at
`x22 = base + 483 r`. `symRun` tracks, for each scratch register, which source byte (or zero, or junk) each of its
eight bytes holds, and checks that every store writes the next packed bytes. `ops_run` proves that a checked
list behaves as `symRun` says on the machine. -/


@[simp] theorem getReg_setHalfword (s : MachineState) (a : Word) (v : BitVec 16) (r : Reg) :
    (s.setHalfword a v).getReg r = s.getReg r := by
  simp [MachineState.setHalfword, Opening.getReg_setMem]

theorem sext512 : ∀ u : Fin 512, signExtend12 (BitVec.ofNat 12 u.val) = BitVec.ofNat 64 u.val := by decide

structure RecCopy (k b base : Nat) (P : List Byte) (s1 : MachineState) (r n : Nat) (s : MachineState) : Prop where
  x22 : s.getReg .x22 = BitVec.ofNat 64 (base + 483*r)
  x25 : s.getReg .x25 = BitVec.ofNat 64 (base + 498*r)
  mem : ∀ a : Word, s.getByte a =
    if base ≤ a.toNat ∧ a.toNat < base + (483*r + n) then P.getD (ProofCodec.packedSource k (a.toNat - base)) 0
    else s1.getByte a

theorem nat_and_low (a m : Nat) (hm : m < 8) : a &&& m = a % 8 &&& m := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and]
  by_cases hi : i < 3
  · rw [show a % 8 = a % 2^3 by rfl, Nat.testBit_mod_two_pow]; simp [hi]
  · rw [Nat.testBit_lt_two_pow (show m < 2^i from lt_of_lt_of_le hm (by
      calc (8:Nat) = 2^3 := rfl
        _ ≤ 2^i := Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp

theorem andm (a m : Nat) (ha : a < 2^64) (hm : m < 8) :
    BitVec.ofNat 64 a &&& BitVec.ofNat 64 m = BitVec.ofNat 64 (a % 8 &&& m) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (show m < 2^64 by omega), nat_and_low a m hm,
    Nat.mod_eq_of_lt (lt_of_le_of_lt Nat.and_le_right (show m < 2^64 by omega))]

theorem and1' (a : Nat) (ha : a < 2^64) :
    BitVec.ofNat 64 a &&& 1#64 = BitVec.ofNat 64 (a % 8 &&& 1) := andm a 1 ha (by decide)
theorem and2' (a : Nat) (ha : a < 2^64) :
    BitVec.ofNat 64 a &&& 2#64 = BitVec.ofNat 64 (a % 8 &&& 2) := andm a 2 ha (by decide)
theorem and4' (a : Nat) (ha : a < 2^64) :
    BitVec.ofNat 64 a &&& 4#64 = BitVec.ofNat 64 (a % 8 &&& 4) := andm a 4 ha (by decide)

/-- Source offset of packed record byte `n`. -/
def srcOff (n : Nat) : Nat := if n < 48 then n else 48 + 30*((n - 48)/29) + (n - 48)%29

theorem src_rec (k r n : Nat) (hr : r < k) (hn : n < 483) :
    ProofCodec.packedSource k (483*r + n) = 498*r + srcOff n := by
  have h1 : (483*r+n)/483 = r := by omega
  have h2 : (483*r+n)%483 = n := by omega
  unfold ProofCodec.packedSource srcOff
  rw [if_pos (by omega), h1, h2]
  split_ifs <;> omega

structure Sym where
  n : Nat
  regs : List (Reg × List BD)

def look (regs : List (Reg × List BD)) (r : Reg) : Option (List BD) := (regs.find? (·.1 == r)).map (·.2)

def setR (regs : List (Reg × List BD)) (r : Reg) (d : List BD) : List (Reg × List BD) :=
  (r, d) :: regs.filter (·.1 != r)

def orBD : BD → BD → BD
  | .z, y => y
  | y, .z => y
  | _, _ => .j

def ldDesc (n m : Nat) : List BD :=
  (List.range 8).map fun i => if 8 ≤ m + i ∧ n + 8 ≤ m + i ∧ m + i < 506 then .s (m + i - 8) else .j

def stOK (d : List BD) (o w : Nat) : Bool :=
  (List.range w).all fun i => d.getD i .j == .s (srcOff (o + i))

/-- `d0`/`s0`: destination and source start modulo 8. -/
def symStep (d0 s0 : Nat) (st : Sym) : Op → Option Sym
  | .ld rd m =>
      if scratchReg rd ∧ (s0 + m) % 8 = 0 ∧ 8 ≤ s0 + m ∧ m < 520 then some ⟨st.n, setR st.regs rd (ldDesc st.n m)⟩
      else none
  | .srli rd rs a =>
      match look st.regs rs with
      | some d => if scratchReg rd ∧ a < 8 then
          some ⟨st.n, setR st.regs rd ((List.range 8).map fun i => if i + a < 8 then d.getD (i + a) .j else .z)⟩
          else none
      | none => none
  | .slli rd rs a =>
      match look st.regs rs with
      | some d => if scratchReg rd ∧ a < 8 then
          some ⟨st.n, setR st.regs rd ((List.range 8).map fun i => if a ≤ i then d.getD (i - a) .j else .z)⟩
          else none
      | none => none
  | .or rd r1 r2 =>
      match look st.regs r1, look st.regs r2 with
      | some d1, some d2 => if scratchReg rd then
          some ⟨st.n, setR st.regs rd ((List.range 8).map fun i => orBD (d1.getD i .j) (d2.getD i .j))⟩
          else none
      | _, _ => none
  | .sd rs o =>
      match look st.regs rs with
      | some d => if o = st.n ∧ (d0 + o) % 8 = 0 ∧ o + 8 ≤ 483 ∧ stOK d o 8 then some ⟨o + 8, st.regs⟩ else none
      | none => none
  | .sh rs o =>
      match look st.regs rs with
      | some d => if o = st.n ∧ (d0 + o) % 2 = 0 ∧ o + 2 ≤ 483 ∧ stOK d o 2 then some ⟨o + 2, st.regs⟩ else none
      | none => none
  | .sb rs o =>
      match look st.regs rs with
      | some d => if o = st.n ∧ o + 1 ≤ 483 ∧ stOK d o 1 then some ⟨o + 1, st.regs⟩ else none
      | none => none

def symRun (d0 s0 : Nat) : List Op → Sym → Option Sym
  | [], st => some st
  | op :: ops, st => (symStep d0 s0 st op).bind (symRun d0 s0 ops)

/-! Byte-level facts. -/

theorem eb_srl (v : Word) (a i : Nat) :
    extractByte (v >>> (8*a)) i = if i + a < 8 then extractByte v (i + a) else 0 := by
  unfold extractByte
  split_ifs with h
  · apply BitVec.eq_of_getLsbD_eq; intro t ht
    simp [BitVec.getLsbD_ushiftRight, ht]
    congr 1; ring
  · apply BitVec.eq_of_getLsbD_eq; intro t ht
    simp [BitVec.getLsbD_ushiftRight, ht]
    apply BitVec.getLsbD_of_ge; omega

theorem eb_sll (v : Word) (a i : Nat) (hi : i < 8) :
    extractByte (v <<< (8*a)) i = if a ≤ i then extractByte v (i - a) else 0 := by
  unfold extractByte
  split_ifs with h
  · apply BitVec.eq_of_getLsbD_eq; intro t ht
    simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, ht]
    rw [show i * 8 + t - 8 * a = (i - a) * 8 + t by omega]
    simp; omega
  · apply BitVec.eq_of_getLsbD_eq; intro t ht
    simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, ht]
    omega

theorem eb_or (v w : Word) (i : Nat) : extractByte (v ||| w) i = extractByte v i ||| extractByte w i := by
  unfold extractByte
  apply BitVec.eq_of_getLsbD_eq; intro t ht
  simp [ht]

theorem eb_trunc8 (v : Word) : v.truncate 8 = extractByte v 0 := by
  unfold extractByte; simp

theorem eb_trunc16 (v : Word) (j : Nat) (hj : j < 2) :
    ((v.truncate 16) >>> (j * 8)).truncate 8 = extractByte v j := by
  unfold extractByte
  apply BitVec.eq_of_getLsbD_eq; intro t ht
  simp [BitVec.getLsbD_ushiftRight, ht]
  intro _; omega

theorem byteOffset_aligned' (word i : Nat) (small : i < 8) :
    byteOffset (BitVec.ofNat 64 (8*word+i)) = i := by
  unfold byteOffset
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  change ((8*word+i)%2^64) &&& (2^3-1) = i
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem align_word' (word i : Nat) (small : i < 8) :
    alignToDword (BitVec.ofNat 64 (8*word+i)) = BitVec.ofNat 64 (8*word) := by
  have split := alignToDword_add_byteOffset (BitVec.ofNat 64 (8*word+i))
  rw [byteOffset_aligned' word i small] at split
  have joined : BitVec.ofNat 64 (8*word) + BitVec.ofNat 64 i = BitVec.ofNat 64 (8*word+i) := by
    rw [← BitVec.ofNat_add]
  have eq := congrArg (fun v : Word => v-BitVec.ofNat 64 i) (split.trans joined.symm)
  simpa only [BitVec.add_sub_cancel] using eq

theorem word_parts (a : Word) : a = BitVec.ofNat 64 (8*(a.toNat/8) + a.toNat%8) := by
  apply BitVec.eq_of_toNat_eq; rw [toNat_w _ (by omega)]; omega

theorem align_eq (a : Word) : alignToDword a = BitVec.ofNat 64 (8*(a.toNat/8)) := by
  conv_lhs => rw [word_parts a]
  exact align_word' _ _ (by omega)

theorem off_eq (a : Word) : byteOffset a = a.toNat % 8 := by
  conv_lhs => rw [word_parts a]
  exact byteOffset_aligned' _ _ (by omega)

theorem load_dword_byte (s : MachineState) (A i : Nat) (hA : A % 8 = 0) (hi : i < 8) (hA' : A + 8 < 2^64) :
    s.getByte (BitVec.ofNat 64 (A + i)) = extractByte (s.getMem (BitVec.ofNat 64 A)) i := by
  unfold MachineState.getByte
  rw [align_eq, off_eq, toNat_w _ (by omega)]
  congr 2
  · congr 1; omega
  · omega

theorem store_dword_byte (s : MachineState) (A : Nat) (v : Word) (hA : A % 8 = 0) (hA' : A < 2^64) (a : Word) :
    (s.setMem (BitVec.ofNat 64 A) v).getByte a =
      if A ≤ a.toNat ∧ a.toNat < A + 8 then extractByte v (a.toNat - A) else s.getByte a := by
  have ha := a.isLt
  unfold MachineState.getByte
  rw [align_eq, off_eq]
  simp only [MachineState.getMem, MachineState.setMem, beq_iff_eq]
  by_cases h : 8*(a.toNat/8) = A
  · rw [if_pos (by rw [h]), if_pos (by omega)]
    congr 1; omega
  · rw [if_neg (by rw [w_inj _ _ (by omega) hA']; exact h), if_neg (by omega)]

theorem store_half_byte (s : MachineState) (A : Nat) (h : BitVec 16) (hA : A % 2 = 0) (hA' : A + 2 < 2^64)
    (a : Word) :
    (s.setHalfword (BitVec.ofNat 64 A) h).getByte a =
      if A ≤ a.toNat ∧ a.toNat < A + 2 then (h >>> ((a.toNat - A) * 8)).truncate 8 else s.getByte a := by
  have ha := a.isLt
  rw [ProjectedHalfword.store_byte, align_eq a, align_eq (BitVec.ofNat 64 A), off_eq a, off_eq (BitVec.ofNat 64 A),
    toNat_w _ (by omega : A < 2^64)]
  by_cases g : A ≤ a.toNat ∧ a.toNat < A + 2
  · rw [if_pos ⟨by congr 1; omega, by omega⟩, if_pos g]
    congr 2; omega
  · rw [if_neg, if_neg g]
    rintro ⟨h1, h2⟩
    rw [w_inj _ _ (by omega) (by omega)] at h1
    omega

theorem store_byte_byte (s : MachineState) (A : Nat) (v : Byte) (hA' : A < 2^64) (a : Word) :
    (s.setByte (BitVec.ofNat 64 A) v).getByte a =
      if A ≤ a.toNat ∧ a.toNat < A + 1 then v else s.getByte a := by
  rw [set_byte_read]
  by_cases h : a = BitVec.ofNat 64 A
  · rw [if_pos h, if_pos (by rw [h, toNat_w _ hA']; omega)]
  · rw [if_neg h, if_neg]
    intro g; apply h; apply BitVec.eq_of_toNat_eq; rw [toNat_w _ hA']; omega

theorem getByte_setPC' (s : MachineState) (p a : Word) : (s.setPC p).getByte a = s.getByte a := rfl

theorem extend_region_w (s' s : MachineState) (lo i w : Nat) (f : Nat → Byte) (old : Word → Byte)
    (hs : ∀ a, s.getByte a = if lo ≤ a.toNat ∧ a.toNat < lo + i then f (a.toNat - lo) else old a)
    (hs' : ∀ a, s'.getByte a = if lo + i ≤ a.toNat ∧ a.toNat < lo + i + w then f (a.toNat - lo) else s.getByte a) :
    ∀ a, s'.getByte a = if lo ≤ a.toNat ∧ a.toNat < lo + (i + w) then f (a.toNat - lo) else old a := by
  intro a
  rw [hs', hs]
  by_cases g1 : lo + i ≤ a.toNat ∧ a.toNat < lo + i + w
  · rw [if_pos g1, if_pos (by omega)]
  · rw [if_neg g1]
    by_cases g2 : lo ≤ a.toNat ∧ a.toNat < lo + i
    · rw [if_pos g2, if_pos (by omega)]
    · rw [if_neg g2, if_neg (by omega)]

theorem sext_ld : ∀ m : Fin 520, signExtend12 (BitVec.ofNat 12 ((m.val + 4088) % 4096)) =
    BitVec.ofNat 64 (m.val + 18446744073709551608) := by decide

theorem shamt8 : ∀ a : Fin 8, (BitVec.ofNat 6 (8*a.val)).toNat = 8*a.val := by decide

/-! The invariant. -/

def bdOK (P : List Byte) (r : Nat) (v : Byte) : BD → Prop
  | .z => v = 0
  | .j => True
  | .s x => v = P.getD (498*r + x) 0

def RegOK (P : List Byte) (r : Nat) (v : Word) (d : List BD) : Prop :=
  ∀ i < 8, bdOK P r (extractByte v i) (d.getD i .j)

structure DW (k b base : Nat) (P : List Byte) (s1 : MachineState) (r : Nat) (st : Sym) (s : MachineState) :
    Prop where
  rc : RecCopy k b base P s1 r st.n s
  regs : ∀ rg d, look st.regs rg = some d → RegOK P r (s.getReg rg) d

theorem find_filter_ne (regs : List (Reg × List BD)) (r q : Reg) (h : q ≠ r) :
    (regs.filter (·.1 != r)).find? (·.1 == q) = regs.find? (·.1 == q) := by
  induction regs with
  | nil => rfl
  | cons p rest ih =>
    by_cases hp : p.1 = r
    · have hq : (r == q) = false := beq_false_of_ne (Ne.symm h)
      simp [List.filter_cons, hp, List.find?_cons, hq, ih]
    · simp [List.filter_cons, hp, List.find?_cons, ih]

theorem look_setR (regs : List (Reg × List BD)) (r q : Reg) (d : List BD) :
    look (setR regs r d) q = if q = r then some d else look regs q := by
  unfold look setR
  by_cases h : q = r
  · subst h; simp
  · rw [if_neg h, List.find?_cons]
    have hb : ((r, d).1 == q) = false := beq_false_of_ne (Ne.symm h)
    rw [hb]
    simp only
    rw [find_filter_ne regs r q h]

theorem regs_setR {P : List Byte} {r : Nat} {s s' : MachineState} {regs : List (Reg × List BD)} {rd : Reg}
    {d : List BD} (old : ∀ rg d, look regs rg = some d → RegOK P r (s.getReg rg) d)
    (keep : ∀ q, q ≠ rd → s'.getReg q = s.getReg q) (new : RegOK P r (s'.getReg rd) d) :
    ∀ rg d', look (setR regs rd d) rg = some d' → RegOK P r (s'.getReg rg) d' := by
  intro rg d' h
  rw [look_setR] at h
  by_cases e : rg = rd
  · rw [if_pos e] at h; cases h; subst e; exact new
  · rw [if_neg e] at h; rw [keep rg e]; exact old rg d' h

theorem getD_map_range (f : Nat → BD) (i : Nat) (hi : i < 8) :
    ((List.range 8).map f).getD i .j = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem stOK_get {d : List BD} {o w : Nat} (h : stOK d o w = true) (i : Nat) (hi : i < w) :
    d.getD i .j = .s (srcOff (o + i)) := by
  unfold stOK at h
  rw [List.all_eq_true] at h
  have := h i (List.mem_range.mpr hi)
  simpa using this

theorem scratch_ne (rd : Reg) (h : scratchReg rd = true) : rd ≠ .x22 ∧ rd ≠ .x25 ∧ rd ≠ .x0 := by
  cases rd <;> simp [scratchReg] at h ⊢

theorem mem_setReg_setPC (s : MachineState) (r : Reg) (v p : Word) : ((s.setReg r v).setPC p).mem = s.mem :=
  mem_setReg' s r v

/-- Common hypotheses of one record. -/
structure RecEnv (k b base : Nat) (P : List Byte) (s1 : MachineState) (r d0 s0 : Nat) : Prop where
  hr : r < k
  b8 : base % 8 = 0
  hd : (base + 483*r) % 8 = d0
  hs : (base + 498*r) % 8 = s0
  fits : 498*k + 30*b ≤ capacityBytes
  room : base + 2^34 ≤ 2^36
  src : Unpacked k b base P s1

theorem getReg_setMem' (s : MachineState) (a v : Word) (r : Reg) : (s.setMem a v).getReg r = s.getReg r := by
  simp [Opening.getReg_setMem]

set_option maxHeartbeats 3200000 in
theorem op_step (k b base : Nat) (P : List Byte) (s1 : MachineState) (r d0 s0 : Nat)
    (E : RecEnv k b base P s1 r d0 s0) (op : Op) (st st' : Sym) (hst : symStep d0 s0 st op = some st')
    (s : MachineState) (inv : DW k b base P s1 r st s) :
    memoryArgumentsValid s (opInstr op) = true ∧ ordinaryInstr (opInstr op) = true ∧
      DW k b base P s1 r st' (execInstrBr s (opInstr op)) ∧
      (execInstrBr s (opInstr op)).pc = s.pc + 4 ∧
      (∀ q, scratchReg q = false → (execInstrBr s (opInstr op)).getReg q = s.getReg q) ∧
      instructionCycles (.base (opInstr op)) = 1 := by
  have fits' := E.fits
  unfold capacityBytes at fits'
  have hr := E.hr
  have hs8 := E.hs
  have hd8 := E.hd
  have hb8 := E.b8
  have room := E.room
  have c := inv.rc
  cases op with
  | ld rd m =>
    simp only [symStep] at hst
    split_ifs at hst with g
    cases hst
    obtain ⟨sr, al, lo8, hm⟩ := g
    have addr : s.getReg .x25 + signExtend12 (BitVec.ofNat 12 ((m + 4088) % 4096)) =
        BitVec.ofNat 64 (base + 498*r + m - 8) := by
      rw [c.x25, sext_ld ⟨m, hm⟩, w_add]
      apply BitVec.eq_of_toNat_eq; simp; omega
    have A8 : (base + 498*r + m - 8) % 8 = 0 := by have := E.hs; omega
    refine ⟨?_, rfl, ⟨?_, ?_⟩, rfl, ?_, rfl⟩
    · simp only [opInstr, memoryArgumentsValid, memAccess, addr]
      simp [accessValid, rangeValid, MEMORY_BYTES, toNat_w _ (show base + 498*r + m - 8 < 2^64 by omega)]
      omega
    · have c' := c
      exact ⟨by simp only [opInstr, execInstrBr, addr]; rw [MachineState.getReg_setPC,
          MachineState.getReg_setReg_ne _ _ _ _ (scratch_ne rd sr).1]; exact c.x22,
        by simp only [opInstr, execInstrBr, addr]; rw [MachineState.getReg_setPC,
          MachineState.getReg_setReg_ne _ _ _ _ (scratch_ne rd sr).2.1]; exact c.x25,
        fun a => by simp only [opInstr, execInstrBr, addr]; rw [getByte_of_mem (mem_setReg_setPC _ _ _ _)]; exact c.mem a⟩
    · apply regs_setR inv.regs
      · intro q hq; simp only [opInstr, execInstrBr, addr]
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hq)]
      · intro i hi
        simp only [opInstr, execInstrBr, addr]
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (scratch_ne rd sr).2.2]
        rw [ldDesc, getD_map_range _ _ hi]
        split_ifs with g2
        · show _ = _
          rw [← load_dword_byte s _ i A8 hi (by omega)]
          rw [c.mem, toNat_w _ (by omega), if_neg (by omega),
            E.src _ (by rw [toNat_w _ (by omega)]; omega) (by rw [toNat_w _ (by omega)]; omega),
            toNat_w _ (by omega)]
          congr 1; omega
        · trivial
    · intro q hq; simp only [opInstr, execInstrBr, addr]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne]
      intro e; subst e; rw [sr] at hq; exact absurd hq (by decide)
  | srli rd rs a =>
    simp only [symStep] at hst
    split at hst
    · rename_i d hd
      split_ifs at hst with g
      cases hst
      obtain ⟨sr, ha⟩ := g
      have sh := shamt8 ⟨a, ha⟩
      refine ⟨rfl, rfl, ⟨?_, ?_⟩, rfl, ?_, rfl⟩
      · exact ⟨by simp only [opInstr, execInstrBr]; rw [MachineState.getReg_setPC,
            MachineState.getReg_setReg_ne _ _ _ _ (scratch_ne rd sr).1]; exact c.x22,
          by simp only [opInstr, execInstrBr]; rw [MachineState.getReg_setPC,
            MachineState.getReg_setReg_ne _ _ _ _ (scratch_ne rd sr).2.1]; exact c.x25,
          fun a => by simp only [opInstr, execInstrBr]; rw [getByte_of_mem (mem_setReg_setPC _ _ _ _)]; exact c.mem a⟩
      · apply regs_setR inv.regs
        · intro q hq; simp only [opInstr, execInstrBr]
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hq)]
        · intro i hi
          simp only [opInstr, execInstrBr]
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (scratch_ne rd sr).2.2, sh,
            eb_srl, getD_map_range _ _ hi]
          split_ifs with g2
          · exact inv.regs rs d hd (i + a) g2
          · rfl
      · intro q hq; simp only [opInstr, execInstrBr]
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne]
        intro e; subst e; rw [sr] at hq; exact absurd hq (by decide)
    · cases hst
  | slli rd rs a =>
    simp only [symStep] at hst
    split at hst
    · rename_i d hd
      split_ifs at hst with g
      cases hst
      obtain ⟨sr, ha⟩ := g
      have sh := shamt8 ⟨a, ha⟩
      refine ⟨rfl, rfl, ⟨?_, ?_⟩, rfl, ?_, rfl⟩
      · exact ⟨by simp only [opInstr, execInstrBr]; rw [MachineState.getReg_setPC,
            MachineState.getReg_setReg_ne _ _ _ _ (scratch_ne rd sr).1]; exact c.x22,
          by simp only [opInstr, execInstrBr]; rw [MachineState.getReg_setPC,
            MachineState.getReg_setReg_ne _ _ _ _ (scratch_ne rd sr).2.1]; exact c.x25,
          fun a => by simp only [opInstr, execInstrBr]; rw [getByte_of_mem (mem_setReg_setPC _ _ _ _)]; exact c.mem a⟩
      · apply regs_setR inv.regs
        · intro q hq; simp only [opInstr, execInstrBr]
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hq)]
        · intro i hi
          simp only [opInstr, execInstrBr]
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (scratch_ne rd sr).2.2, sh,
            eb_sll _ _ _ hi, getD_map_range _ _ hi]
          split_ifs with g2
          · exact inv.regs rs d hd (i - a) (by omega)
          · rfl
      · intro q hq; simp only [opInstr, execInstrBr]
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne]
        intro e; subst e; rw [sr] at hq; exact absurd hq (by decide)
    · cases hst
  | or rd r1 r2 =>
    simp only [symStep] at hst
    split at hst
    · rename_i d1 d2 h1 h2
      split_ifs at hst with sr
      cases hst
      refine ⟨rfl, rfl, ⟨?_, ?_⟩, rfl, ?_, rfl⟩
      · exact ⟨by simp only [opInstr, execInstrBr]; rw [MachineState.getReg_setPC,
            MachineState.getReg_setReg_ne _ _ _ _ (scratch_ne rd sr).1]; exact c.x22,
          by simp only [opInstr, execInstrBr]; rw [MachineState.getReg_setPC,
            MachineState.getReg_setReg_ne _ _ _ _ (scratch_ne rd sr).2.1]; exact c.x25,
          fun a => by simp only [opInstr, execInstrBr]; rw [getByte_of_mem (mem_setReg_setPC _ _ _ _)]; exact c.mem a⟩
      · apply regs_setR inv.regs
        · intro q hq; simp only [opInstr, execInstrBr]
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hq)]
        · intro i hi
          simp only [opInstr, execInstrBr]
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (scratch_ne rd sr).2.2, eb_or,
            getD_map_range _ _ hi]
          have o1 := inv.regs r1 d1 h1 i hi
          have o2 := inv.regs r2 d2 h2 i hi
          revert o1 o2
          generalize d1.getD i .j = x1
          generalize d2.getD i .j = x2
          intro o1 o2
          cases x1 <;> cases x2 <;> simp only [orBD, bdOK] at o1 o2 ⊢ <;> simp [o1, o2]
      · intro q hq; simp only [opInstr, execInstrBr]
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne]
        intro e; subst e; rw [sr] at hq; exact absurd hq (by decide)
    · cases hst
  | sd rs o =>
    simp only [symStep] at hst
    split at hst
    · rename_i d hd
      split_ifs at hst with g
      cases hst
      obtain ⟨on, al, oH, ok⟩ := g
      subst on
      have addr : s.getReg .x22 + signExtend12 (BitVec.ofNat 12 st.n) = BitVec.ofNat 64 (base + 483*r + st.n) := by
        rw [c.x22, sext512 ⟨st.n, by omega⟩, w_add]
      have A8 : (base + 483*r + st.n) % 8 = 0 := by have := E.hd; omega
      refine ⟨?_, rfl, ⟨⟨?_, ?_, ?_⟩, ?_⟩, rfl, ?_, rfl⟩
      · simp only [opInstr, memoryArgumentsValid, memAccess, addr]
        simp [accessValid, rangeValid, MEMORY_BYTES, toNat_w _ (show base + 483*r + st.n < 2^64 by omega)]
        omega
      · simp only [opInstr, execInstrBr, addr]; rw [MachineState.getReg_setPC, getReg_setMem']; exact c.x22
      · simp only [opInstr, execInstrBr, addr]; rw [MachineState.getReg_setPC, getReg_setMem']; exact c.x25
      · have hw : ∀ a : Word, (execInstrBr s (opInstr (.sd rs st.n))).getByte a =
            if base + (483*r + st.n) ≤ a.toNat ∧ a.toNat < base + (483*r + st.n) + 8 then
              P.getD (ProofCodec.packedSource k (a.toNat - base)) 0 else s.getByte a := by
          intro a
          simp only [opInstr, execInstrBr, addr]
          rw [getByte_setPC',
            store_dword_byte s _ _ A8 (by omega)]
          rw [show base + 483*r + st.n = base + (483*r + st.n) by ring]
          split_ifs with g2
          · have hi : a.toNat - (base + (483*r + st.n)) < 8 := by omega
            have := inv.regs rs d hd _ hi
            rw [stOK_get ok _ hi] at this
            simp only [bdOK] at this
            rw [this, ← src_rec k r _ hr (by omega)]
            congr 2; omega
          · rfl
        intro a
        rw [extend_region_w _ s base (483*r + st.n) 8 (fun i => P.getD (ProofCodec.packedSource k i) 0)
          s1.getByte c.mem hw a]
        simp only [Nat.add_assoc]
      · intro rg d' h'; simp only [opInstr, execInstrBr, addr]
        rw [MachineState.getReg_setPC, getReg_setMem']; exact inv.regs rg d' h'
      · intro q hq; simp only [opInstr, execInstrBr, addr]; rw [MachineState.getReg_setPC, getReg_setMem']
    · cases hst
  | sh rs o =>
    simp only [symStep] at hst
    split at hst
    · rename_i d hd
      split_ifs at hst with g
      cases hst
      obtain ⟨on, al, oH, ok⟩ := g
      subst on
      have addr : s.getReg .x22 + signExtend12 (BitVec.ofNat 12 st.n) = BitVec.ofNat 64 (base + 483*r + st.n) := by
        rw [c.x22, sext512 ⟨st.n, by omega⟩, w_add]
      have A2 : (base + 483*r + st.n) % 2 = 0 := by have := E.hd; omega
      refine ⟨?_, rfl, ⟨⟨?_, ?_, ?_⟩, ?_⟩, rfl, ?_, rfl⟩
      · simp only [opInstr, memoryArgumentsValid, memAccess, addr]
        simp [accessValid, rangeValid, MEMORY_BYTES, toNat_w _ (show base + 483*r + st.n < 2^64 by omega)]
        omega
      · simp only [opInstr, execInstrBr, addr]; rw [MachineState.getReg_setPC, getReg_setHalfword]; exact c.x22
      · simp only [opInstr, execInstrBr, addr]; rw [MachineState.getReg_setPC, getReg_setHalfword]; exact c.x25
      · have hw : ∀ a : Word, (execInstrBr s (opInstr (.sh rs st.n))).getByte a =
            if base + (483*r + st.n) ≤ a.toNat ∧ a.toNat < base + (483*r + st.n) + 2 then
              P.getD (ProofCodec.packedSource k (a.toNat - base)) 0 else s.getByte a := by
          intro a
          simp only [opInstr, execInstrBr, addr]
          rw [getByte_setPC',
            store_half_byte s _ _ A2 (by omega)]
          rw [show base + 483*r + st.n = base + (483*r + st.n) by ring]
          split_ifs with g2
          · have hi : a.toNat - (base + (483*r + st.n)) < 2 := by omega
            rw [eb_trunc16 _ _ hi]
            have := inv.regs rs d hd (a.toNat - (base + (483*r + st.n))) (by omega)
            rw [stOK_get ok _ hi] at this
            simp only [bdOK] at this
            rw [this, ← src_rec k r _ hr (by omega)]
            congr 2; omega
          · rfl
        intro a
        rw [extend_region_w _ s base (483*r + st.n) 2 (fun i => P.getD (ProofCodec.packedSource k i) 0)
          s1.getByte c.mem hw a]
        simp only [Nat.add_assoc]
      · intro rg d' h'; simp only [opInstr, execInstrBr, addr]
        rw [MachineState.getReg_setPC, getReg_setHalfword]; exact inv.regs rg d' h'
      · intro q hq; simp only [opInstr, execInstrBr, addr]; rw [MachineState.getReg_setPC, getReg_setHalfword]
    · cases hst
  | sb rs o =>
    simp only [symStep] at hst
    split at hst
    · rename_i d hd
      split_ifs at hst with g
      cases hst
      obtain ⟨on, oH, ok⟩ := g
      subst on
      have addr : s.getReg .x22 + signExtend12 (BitVec.ofNat 12 st.n) = BitVec.ofNat 64 (base + 483*r + st.n) := by
        rw [c.x22, sext512 ⟨st.n, by omega⟩, w_add]
      refine ⟨?_, rfl, ⟨⟨?_, ?_, ?_⟩, ?_⟩, rfl, ?_, rfl⟩
      · simp only [opInstr, memoryArgumentsValid, memAccess, addr]
        apply accessValid_of; rw [toNat_w _ (by omega)]; omega
      · simp only [opInstr, execInstrBr, addr]; rw [MachineState.getReg_setPC, getReg_setByte]; exact c.x22
      · simp only [opInstr, execInstrBr, addr]; rw [MachineState.getReg_setPC, getReg_setByte]; exact c.x25
      · have hw : ∀ a : Word, (execInstrBr s (opInstr (.sb rs st.n))).getByte a =
            if base + (483*r + st.n) ≤ a.toNat ∧ a.toNat < base + (483*r + st.n) + 1 then
              P.getD (ProofCodec.packedSource k (a.toNat - base)) 0 else s.getByte a := by
          intro a
          simp only [opInstr, execInstrBr, addr]
          rw [getByte_setPC',
            store_byte_byte s _ _ (by omega)]
          rw [show base + 483*r + st.n = base + (483*r + st.n) by ring]
          split_ifs with g2
          · rw [eb_trunc8]
            have := inv.regs rs d hd 0 (by omega)
            rw [stOK_get ok 0 (by omega)] at this
            simp only [bdOK] at this
            rw [this, ← src_rec k r _ hr (by omega)]
            congr 2; omega
          · rfl
        intro a
        rw [extend_region_w _ s base (483*r + st.n) 1 (fun i => P.getD (ProofCodec.packedSource k i) 0)
          s1.getByte c.mem hw a]
        simp only [Nat.add_assoc]
      · intro rg d' h'; simp only [opInstr, execInstrBr, addr]
        rw [MachineState.getReg_setPC, getReg_setByte]; exact inv.regs rg d' h'
      · intro q hq; simp only [opInstr, execInstrBr, addr]; rw [MachineState.getReg_setPC, getReg_setByte]
    · cases hst

def seqPath (t : Nat) : Nat → List Nat
  | 0 => []
  | m + 1 => t :: seqPath (t + 1) m

theorem seqPath_length : ∀ (t m : Nat), (seqPath t m).length = m
  | _, 0 => rfl
  | t, m+1 => by simp [seqPath, seqPath_length (t+1) m]

theorem ops_run (k b base : Nat) (P : List Byte) (s1 : MachineState) (r d0 s0 : Nat)
    (E : RecEnv k b base P s1 r d0 s0) :
    ∀ (L : List Op) (x : Nat) (st st' : Sym) (s : MachineState),
      (∀ j (hj : j < L.length), instrAt (x + j) = opInstr L[j]) →
      symRun d0 s0 L st = some st' → 162 ≤ x → x + L.length ≤ 3093 →
      s.pc = pcOf x → DW k b base P s1 r st s →
      PathOK s (seqPath x L.length) ∧ (run s (seqPath x L.length)).pc = pcOf (x + L.length) ∧
        DW k b base P s1 r st' (run s (seqPath x L.length)) ∧
        (∀ q, scratchReg q = false → (run s (seqPath x L.length)).getReg q = s.getReg q) ∧
        pathCycles (seqPath x L.length) = L.length
  | [], x, st, st', s, _, h, _, _, pc, inv => by
      simp only [symRun, Option.some.injEq] at h
      subst h
      exact ⟨trivial, pc, inv, fun _ _ => rfl, rfl⟩
  | op :: L, x, st, st', s, code, h, lo, hi, pc, inv => by
      simp only [symRun] at h
      cases h1 : symStep d0 s0 st op with
      | none => rw [h1] at h; cases h
      | some sm =>
        rw [h1, Option.bind_some] at h
        have c0 := code 0 (by simp)
        simp only [List.getElem_cons_zero, Nat.add_zero] at c0
        obtain ⟨val, ord, inv1, pc1, keep1, cy1⟩ := op_step k b base P s1 r d0 s0 E op st sm h1 s inv
        have code' : ∀ j (hj : j < L.length), instrAt (x + 1 + j) = opInstr L[j] := by
          intro j hj
          have := code (j+1) (by simp; omega)
          simp only [List.getElem_cons_succ] at this
          rw [show x + 1 + j = x + (j+1) by ring]; exact this
        simp only [List.length_cons] at hi ⊢
        have pc1' : (execInstrBr s (instrAt x)).pc = pcOf (x + 1) := by rw [c0, pc1, pc, pcOf_add4]
        obtain ⟨ok2, pc2, inv2, keep2, cy2⟩ := ops_run k b base P s1 r d0 s0 E L (x+1) sm st'
          (execInstrBr s (instrAt x)) code' h (by omega) (by omega) pc1' (by rw [c0]; exact inv1)
        refine ⟨⟨Or.inr ⟨lo, by omega⟩, pc, by rw [c0]; exact ord, by rw [c0]; exact val, ok2⟩,
          ?_, ?_, ?_, ?_⟩
        · simp only [seqPath, run, List.foldl_cons] at pc2 ⊢
          rw [pc2]; congr 1; ring
        · simp only [seqPath, run, List.foldl_cons]; exact inv2
        · intro q hq; simp only [seqPath, run, List.foldl_cons]
          rw [show List.foldl _ _ _ = run (execInstrBr s (instrAt x)) (seqPath (x+1) L.length) from rfl,
            keep2 q hq, c0, keep1 q hq]
        · have e : pathCycles (seqPath x (L.length + 1)) = cost x + pathCycles (seqPath (x+1) L.length) := by
            simp [seqPath, pathCycles]
          rw [e, cy2]; simp only [cost, c0, cy1]; ring

theorem PackRegs.of_keepS {k b base : Nat} {s u : MachineState} (regs : PackRegs k b base s)
    (h : ∀ r, scratchReg r = false → u.getReg r = s.getReg r) : PackRegs k b base u :=
  ⟨⟨(h _ rfl).trans regs.x5, (h _ rfl).trans regs.x10, (h _ rfl).trans regs.x16,
    (h _ rfl).trans regs.x20⟩, (h _ rfl).trans regs.x18, (h _ rfl).trans regs.x19,
    (h _ rfl).trans regs.x27⟩

theorem slice_get (code : List Instr) (start : Nat) (L : List Op)
    (h : (code.drop start).take L.length = L.map opInstr) (j : Nat) (hj : j < L.length) :
    code.getD (start + j) .NOP = opInstr L[j] := by
  have e := congrArg (fun l => l.getD j .NOP) h
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj, List.getElem?_drop] at e
  rw [List.getD_eq_getElem?_getD, e]
  simp [List.getD_eq_getElem?_getD, hj]

def vstart (d : Nat) : Nat := [378, 700, 1045, 1384, 1726, 2068, 2419, 2756].getD d 0

/-- Record `r` is next: the pc is at the copy variant of `(483 r) % 8` and nothing of record `r` is written. -/
structure RecAt (k b base : Nat) (P : List Byte) (s1 : MachineState) (r : Nat) (s : MachineState) : Prop where
  regs : PackRegs k b base s
  pc : s.pc = pcOf (vstart ((483*r) % 8))
  x29 : s.getReg .x29 = BitVec.ofNat 64 (base + bodyLen k b)
  x30 : s.getReg .x30 = BitVec.ofNat 64 (k - r)
  c : RecCopy k b base P s1 r 0 s

theorem v0_sym : (symRun 0 0 opsV0 ⟨0, []⟩).map Sym.n = some 483 := by decide

theorem v0_slice : (recCode.drop 0).take opsV0.length = opsV0.map opInstr := by decide

theorem v0_code : ∀ j (hj : j < opsV0.length), instrAt (378 + j) = opInstr opsV0[j] := by
  intro j hj
  have hl : opsV0.length = 316 := rfl
  unfold instrAt
  rw [if_neg (by omega), if_neg (by omega), show 378 + j - 378 = 0 + j by omega]
  exact slice_get recCode 0 opsV0 v0_slice j hj

def v0Next : List Nat := [694, 695, 696, 697, 698]
def v0Last : List Nat := [694, 695, 696, 697, 699]
@[simp] theorem instrAt_694 : instrAt 694 = .ADDI .x25 .x25 498 := rfl
@[simp] theorem instrAt_695 : instrAt 695 = .ADDI .x22 .x22 483 := rfl
@[simp] theorem instrAt_696 : instrAt 696 = .ADDI .x30 .x30 4095 := rfl
@[simp] theorem instrAt_697 : instrAt 697 = .BEQ .x30 .x0 8 := rfl
@[simp] theorem br_697 : pcOf 697 + signExtend13 8#13 = pcOf 699 := by decide
@[simp] theorem instrAt_698 : instrAt 698 = .JAL .x0 2744 := rfl
@[simp] theorem jal_698 : pcOf 698 + signExtend21 2744#21 = pcOf 1384 := by decide
@[simp] theorem instrAt_699 : instrAt 699 = .JAL .x0 2094584 := rfl
@[simp] theorem jal_699 : pcOf 699 + signExtend21 2094584#21 = pcOf 57 := by decide
theorem vstart_3_eq : vstart 3 = 1384 := rfl

set_option maxHeartbeats 4000000 in
theorem rec_v0 (k b base : Nat) (P : List Byte) (s1 s : MachineState) (r : Nat)
    (E : RecEnv k b base P s1 r 0 0) (pc : s.pc = pcOf 378) (regs : PackRegs k b base s)
    (x29 : s.getReg .x29 = BitVec.ofNat 64 (base + bodyLen k b)) (x30 : s.getReg .x30 = BitVec.ofNat 64 (k - r))
    (c : RecCopy k b base P s1 r 0 s) :
    ∃ s', ((r + 1 < k ∧ RecAt k b base P s1 (r+1) s') ∨ (r + 1 = k ∧ Top k b base P s1 (483*k) s')) ∧
      Runs s s' 321 321 := by
  have fits' := E.fits
  unfold capacityBytes at fits'
  have hr := E.hr
  cases hs : symRun 0 0 opsV0 ⟨0, []⟩ with
  | none => have := v0_sym; rw [hs] at this; cases this
  | some st' =>
  have hn : st'.n = 483 := by have := v0_sym; rw [hs] at this; simpa using this
  obtain ⟨ok, pcI, dI, kI, cyI⟩ := ops_run k b base P s1 r 0 0 E opsV0 378 ⟨0, []⟩ st' s v0_code hs
    (by norm_num) (by decide) pc ⟨c, fun rg d h => by simp [look] at h⟩
  have rI := (runs_path _ s ok).cast (seqPath_length _ _) cyI
  have cI : RecCopy k b base P s1 r 483 (run s (seqPath 378 opsV0.length)) := hn ▸ dI.rc
  generalize run s (seqPath 378 opsV0.length) = u at ok pcI cI kI rI
  have pcU : u.pc = pcOf 694 := by rw [pcI]; rfl
  have u30 : u.getReg .x30 = BitVec.ofNat 64 (k - r) := (kI _ rfl).trans x30
  have u29 : u.getReg .x29 = BitVec.ofNat 64 (base + bodyLen k b) := (kI _ rfl).trans x29
  have rdec : BitVec.ofNat 64 (k - r) + BitVec.ofNat 64 18446744073709551615 = BitVec.ofNat 64 (k - r - 1) :=
    w_pred _ (by omega) (by omega)
  by_cases hlast : r + 1 = k
  · have z : BitVec.ofNat 64 (k - r - 1) = 0#64 := by rw [show k - r - 1 = 0 by omega]
    have okT : PathOK u v0Last := by
      simp [PathOK, v0Last, execInstrBr, pcU, u30, rdec, z, ordinaryInstr, memoryArgumentsValid, memAccess]
      all_goals decide
    have rT := (runs_path _ u okT).cast (s2 := 5) (c2 := 5) rfl (by decide)
    refine ⟨run u v0Last, Or.inr ⟨hlast, ?_⟩, (rI.trans rT).cast rfl rfl⟩
    rw [show 483*k = 483*(r+1) by rw [hlast]]
    refine ⟨(regs.of_keepS kI).keep _ (by decide), ?_, ?_, ?_, by unfold bodyLen count; omega,
      fun _ => ?_, fun _ => ?_, ?_⟩
    · simp [run, v0Last, execInstrBr, pcU, u30, rdec, z]
      all_goals decide
    · rw [show base + 483*(r+1) = base + 483*r + 483 by ring]
      simp [run, v0Last, execInstrBr, pcU, u30, rdec, z, cI.x22, w_add,
        (show signExtend12 (483#12) = BitVec.ofNat 64 483 by decide)]
    · rw [run_keeps .x29 v0Last u (by decide)]; exact u29
    · rw [src_at k (r+1) (by omega), show base + 498*(r+1) = base + 498*r + 498 by ring]
      simp [run, v0Last, execInstrBr, pcU, u30, rdec, z, cI.x25, w_add]
    · rw [recs_at k (r+1) (by omega), show k - (r+1) = k - r - 1 by omega]
      simp [run, v0Last, execInstrBr, pcU, u30, rdec, z]
    · intro a; rw [getByte_of_mem (run_mem v0Last u (by decide)), cI.mem]
      rw [show 483*r + 483 = 483*(r+1) by ring]
  · have nz : BitVec.ofNat 64 (k - r - 1) ≠ 0#64 := by
      intro e; have := congrArg BitVec.toNat e; simp at this; omega
    have okT : PathOK u v0Next := by
      simp [PathOK, v0Next, execInstrBr, pcU, u30, rdec, nz, ordinaryInstr, memoryArgumentsValid, memAccess]
      all_goals decide
    have rT := (runs_path _ u okT).cast (s2 := 5) (c2 := 5) rfl (by decide)
    have hnext : (483*(r+1)) % 8 = 3 := by have := E.hd; have := E.b8; omega
    refine ⟨run u v0Next, Or.inl ⟨by omega, ?_⟩, (rI.trans rT).cast rfl rfl⟩
    refine ⟨(regs.of_keepS kI).keep _ (by decide), ?_, ?_, ?_, ⟨?_, ?_, ?_⟩⟩
    · rw [hnext, vstart_3_eq]
      simp [run, v0Next, execInstrBr, pcU, u30, rdec, nz]
      all_goals decide
    · rw [run_keeps .x29 v0Next u (by decide)]; exact u29
    · rw [show k - (r+1) = k - r - 1 by omega]
      simp [run, v0Next, execInstrBr, pcU, u30, rdec, nz]
    · rw [show base + 483*(r+1) = base + 483*r + 483 by ring]
      simp [run, v0Next, execInstrBr, pcU, u30, rdec, nz, cI.x22, w_add,
        (show signExtend12 (483#12) = BitVec.ofNat 64 483 by decide)]
    · rw [show base + 498*(r+1) = base + 498*r + 498 by ring]
      simp [run, v0Next, execInstrBr, pcU, u30, rdec, nz, cI.x25, w_add]
    · intro a; rw [getByte_of_mem (run_mem v0Next u (by decide)), cI.mem]
      rw [show 483*r + 483 = 483*(r+1) + 0 by ring]

theorem v1_sym : (symRun 1 6 opsV1 ⟨0, []⟩).map Sym.n = some 483 := by decide

theorem v1_slice : (recCode.drop 322).take opsV1.length = opsV1.map opInstr := by decide

theorem v1_code : ∀ j (hj : j < opsV1.length), instrAt (700 + j) = opInstr opsV1[j] := by
  intro j hj
  have hl : opsV1.length = 339 := rfl
  unfold instrAt
  rw [if_neg (by omega), if_neg (by omega), show 700 + j - 378 = 322 + j by omega]
  exact slice_get recCode 322 opsV1 v1_slice j hj

def v1Next : List Nat := [1039, 1040, 1041, 1042, 1043]
def v1Last : List Nat := [1039, 1040, 1041, 1042, 1044]
@[simp] theorem instrAt_1039 : instrAt 1039 = .ADDI .x25 .x25 498 := rfl
@[simp] theorem instrAt_1040 : instrAt 1040 = .ADDI .x22 .x22 483 := rfl
@[simp] theorem instrAt_1041 : instrAt 1041 = .ADDI .x30 .x30 4095 := rfl
@[simp] theorem instrAt_1042 : instrAt 1042 = .BEQ .x30 .x0 8 := rfl
@[simp] theorem br_1042 : pcOf 1042 + signExtend13 8#13 = pcOf 1044 := by decide
@[simp] theorem instrAt_1043 : instrAt 1043 = .JAL .x0 2732 := rfl
@[simp] theorem jal_1043 : pcOf 1043 + signExtend21 2732#21 = pcOf 1726 := by decide
@[simp] theorem instrAt_1044 : instrAt 1044 = .JAL .x0 2093204 := rfl
@[simp] theorem jal_1044 : pcOf 1044 + signExtend21 2093204#21 = pcOf 57 := by decide
theorem vstart_4_eq : vstart 4 = 1726 := rfl

set_option maxHeartbeats 4000000 in
theorem rec_v1 (k b base : Nat) (P : List Byte) (s1 s : MachineState) (r : Nat)
    (E : RecEnv k b base P s1 r 1 6) (pc : s.pc = pcOf 700) (regs : PackRegs k b base s)
    (x29 : s.getReg .x29 = BitVec.ofNat 64 (base + bodyLen k b)) (x30 : s.getReg .x30 = BitVec.ofNat 64 (k - r))
    (c : RecCopy k b base P s1 r 0 s) :
    ∃ s', ((r + 1 < k ∧ RecAt k b base P s1 (r+1) s') ∨ (r + 1 = k ∧ Top k b base P s1 (483*k) s')) ∧
      Runs s s' 344 344 := by
  have fits' := E.fits
  unfold capacityBytes at fits'
  have hr := E.hr
  cases hs : symRun 1 6 opsV1 ⟨0, []⟩ with
  | none => have := v1_sym; rw [hs] at this; cases this
  | some st' =>
  have hn : st'.n = 483 := by have := v1_sym; rw [hs] at this; simpa using this
  obtain ⟨ok, pcI, dI, kI, cyI⟩ := ops_run k b base P s1 r 1 6 E opsV1 700 ⟨0, []⟩ st' s v1_code hs
    (by norm_num) (by decide) pc ⟨c, fun rg d h => by simp [look] at h⟩
  have rI := (runs_path _ s ok).cast (seqPath_length _ _) cyI
  have cI : RecCopy k b base P s1 r 483 (run s (seqPath 700 opsV1.length)) := hn ▸ dI.rc
  generalize run s (seqPath 700 opsV1.length) = u at ok pcI cI kI rI
  have pcU : u.pc = pcOf 1039 := by rw [pcI]; rfl
  have u30 : u.getReg .x30 = BitVec.ofNat 64 (k - r) := (kI _ rfl).trans x30
  have u29 : u.getReg .x29 = BitVec.ofNat 64 (base + bodyLen k b) := (kI _ rfl).trans x29
  have rdec : BitVec.ofNat 64 (k - r) + BitVec.ofNat 64 18446744073709551615 = BitVec.ofNat 64 (k - r - 1) :=
    w_pred _ (by omega) (by omega)
  by_cases hlast : r + 1 = k
  · have z : BitVec.ofNat 64 (k - r - 1) = 0#64 := by rw [show k - r - 1 = 0 by omega]
    have okT : PathOK u v1Last := by
      simp [PathOK, v1Last, execInstrBr, pcU, u30, rdec, z, ordinaryInstr, memoryArgumentsValid, memAccess]
      all_goals decide
    have rT := (runs_path _ u okT).cast (s2 := 5) (c2 := 5) rfl (by decide)
    refine ⟨run u v1Last, Or.inr ⟨hlast, ?_⟩, (rI.trans rT).cast rfl rfl⟩
    rw [show 483*k = 483*(r+1) by rw [hlast]]
    refine ⟨(regs.of_keepS kI).keep _ (by decide), ?_, ?_, ?_, by unfold bodyLen count; omega,
      fun _ => ?_, fun _ => ?_, ?_⟩
    · simp [run, v1Last, execInstrBr, pcU, u30, rdec, z]
      all_goals decide
    · rw [show base + 483*(r+1) = base + 483*r + 483 by ring]
      simp [run, v1Last, execInstrBr, pcU, u30, rdec, z, cI.x22, w_add,
        (show signExtend12 (483#12) = BitVec.ofNat 64 483 by decide)]
    · rw [run_keeps .x29 v1Last u (by decide)]; exact u29
    · rw [src_at k (r+1) (by omega), show base + 498*(r+1) = base + 498*r + 498 by ring]
      simp [run, v1Last, execInstrBr, pcU, u30, rdec, z, cI.x25, w_add]
    · rw [recs_at k (r+1) (by omega), show k - (r+1) = k - r - 1 by omega]
      simp [run, v1Last, execInstrBr, pcU, u30, rdec, z]
    · intro a; rw [getByte_of_mem (run_mem v1Last u (by decide)), cI.mem]
      rw [show 483*r + 483 = 483*(r+1) by ring]
  · have nz : BitVec.ofNat 64 (k - r - 1) ≠ 0#64 := by
      intro e; have := congrArg BitVec.toNat e; simp at this; omega
    have okT : PathOK u v1Next := by
      simp [PathOK, v1Next, execInstrBr, pcU, u30, rdec, nz, ordinaryInstr, memoryArgumentsValid, memAccess]
      all_goals decide
    have rT := (runs_path _ u okT).cast (s2 := 5) (c2 := 5) rfl (by decide)
    have hnext : (483*(r+1)) % 8 = 4 := by have := E.hd; have := E.b8; omega
    refine ⟨run u v1Next, Or.inl ⟨by omega, ?_⟩, (rI.trans rT).cast rfl rfl⟩
    refine ⟨(regs.of_keepS kI).keep _ (by decide), ?_, ?_, ?_, ⟨?_, ?_, ?_⟩⟩
    · rw [hnext, vstart_4_eq]
      simp [run, v1Next, execInstrBr, pcU, u30, rdec, nz]
      all_goals decide
    · rw [run_keeps .x29 v1Next u (by decide)]; exact u29
    · rw [show k - (r+1) = k - r - 1 by omega]
      simp [run, v1Next, execInstrBr, pcU, u30, rdec, nz]
    · rw [show base + 483*(r+1) = base + 483*r + 483 by ring]
      simp [run, v1Next, execInstrBr, pcU, u30, rdec, nz, cI.x22, w_add,
        (show signExtend12 (483#12) = BitVec.ofNat 64 483 by decide)]
    · rw [show base + 498*(r+1) = base + 498*r + 498 by ring]
      simp [run, v1Next, execInstrBr, pcU, u30, rdec, nz, cI.x25, w_add]
    · intro a; rw [getByte_of_mem (run_mem v1Next u (by decide)), cI.mem]
      rw [show 483*r + 483 = 483*(r+1) + 0 by ring]

theorem v2_sym : (symRun 2 4 opsV2 ⟨0, []⟩).map Sym.n = some 483 := by decide

theorem v2_slice : (recCode.drop 667).take opsV2.length = opsV2.map opInstr := by decide

theorem v2_code : ∀ j (hj : j < opsV2.length), instrAt (1045 + j) = opInstr opsV2[j] := by
  intro j hj
  have hl : opsV2.length = 333 := rfl
  unfold instrAt
  rw [if_neg (by omega), if_neg (by omega), show 1045 + j - 378 = 667 + j by omega]
  exact slice_get recCode 667 opsV2 v2_slice j hj

def v2Next : List Nat := [1378, 1379, 1380, 1381, 1382]
def v2Last : List Nat := [1378, 1379, 1380, 1381, 1383]
@[simp] theorem instrAt_1378 : instrAt 1378 = .ADDI .x25 .x25 498 := rfl
@[simp] theorem instrAt_1379 : instrAt 1379 = .ADDI .x22 .x22 483 := rfl
@[simp] theorem instrAt_1380 : instrAt 1380 = .ADDI .x30 .x30 4095 := rfl
@[simp] theorem instrAt_1381 : instrAt 1381 = .BEQ .x30 .x0 8 := rfl
@[simp] theorem br_1381 : pcOf 1381 + signExtend13 8#13 = pcOf 1383 := by decide
@[simp] theorem instrAt_1382 : instrAt 1382 = .JAL .x0 2744 := rfl
@[simp] theorem jal_1382 : pcOf 1382 + signExtend21 2744#21 = pcOf 2068 := by decide
@[simp] theorem instrAt_1383 : instrAt 1383 = .JAL .x0 2091848 := rfl
@[simp] theorem jal_1383 : pcOf 1383 + signExtend21 2091848#21 = pcOf 57 := by decide
theorem vstart_5_eq : vstart 5 = 2068 := rfl

set_option maxHeartbeats 4000000 in
theorem rec_v2 (k b base : Nat) (P : List Byte) (s1 s : MachineState) (r : Nat)
    (E : RecEnv k b base P s1 r 2 4) (pc : s.pc = pcOf 1045) (regs : PackRegs k b base s)
    (x29 : s.getReg .x29 = BitVec.ofNat 64 (base + bodyLen k b)) (x30 : s.getReg .x30 = BitVec.ofNat 64 (k - r))
    (c : RecCopy k b base P s1 r 0 s) :
    ∃ s', ((r + 1 < k ∧ RecAt k b base P s1 (r+1) s') ∨ (r + 1 = k ∧ Top k b base P s1 (483*k) s')) ∧
      Runs s s' 338 338 := by
  have fits' := E.fits
  unfold capacityBytes at fits'
  have hr := E.hr
  cases hs : symRun 2 4 opsV2 ⟨0, []⟩ with
  | none => have := v2_sym; rw [hs] at this; cases this
  | some st' =>
  have hn : st'.n = 483 := by have := v2_sym; rw [hs] at this; simpa using this
  obtain ⟨ok, pcI, dI, kI, cyI⟩ := ops_run k b base P s1 r 2 4 E opsV2 1045 ⟨0, []⟩ st' s v2_code hs
    (by norm_num) (by decide) pc ⟨c, fun rg d h => by simp [look] at h⟩
  have rI := (runs_path _ s ok).cast (seqPath_length _ _) cyI
  have cI : RecCopy k b base P s1 r 483 (run s (seqPath 1045 opsV2.length)) := hn ▸ dI.rc
  generalize run s (seqPath 1045 opsV2.length) = u at ok pcI cI kI rI
  have pcU : u.pc = pcOf 1378 := by rw [pcI]; rfl
  have u30 : u.getReg .x30 = BitVec.ofNat 64 (k - r) := (kI _ rfl).trans x30
  have u29 : u.getReg .x29 = BitVec.ofNat 64 (base + bodyLen k b) := (kI _ rfl).trans x29
  have rdec : BitVec.ofNat 64 (k - r) + BitVec.ofNat 64 18446744073709551615 = BitVec.ofNat 64 (k - r - 1) :=
    w_pred _ (by omega) (by omega)
  by_cases hlast : r + 1 = k
  · have z : BitVec.ofNat 64 (k - r - 1) = 0#64 := by rw [show k - r - 1 = 0 by omega]
    have okT : PathOK u v2Last := by
      simp [PathOK, v2Last, execInstrBr, pcU, u30, rdec, z, ordinaryInstr, memoryArgumentsValid, memAccess]
      all_goals decide
    have rT := (runs_path _ u okT).cast (s2 := 5) (c2 := 5) rfl (by decide)
    refine ⟨run u v2Last, Or.inr ⟨hlast, ?_⟩, (rI.trans rT).cast rfl rfl⟩
    rw [show 483*k = 483*(r+1) by rw [hlast]]
    refine ⟨(regs.of_keepS kI).keep _ (by decide), ?_, ?_, ?_, by unfold bodyLen count; omega,
      fun _ => ?_, fun _ => ?_, ?_⟩
    · simp [run, v2Last, execInstrBr, pcU, u30, rdec, z]
      all_goals decide
    · rw [show base + 483*(r+1) = base + 483*r + 483 by ring]
      simp [run, v2Last, execInstrBr, pcU, u30, rdec, z, cI.x22, w_add,
        (show signExtend12 (483#12) = BitVec.ofNat 64 483 by decide)]
    · rw [run_keeps .x29 v2Last u (by decide)]; exact u29
    · rw [src_at k (r+1) (by omega), show base + 498*(r+1) = base + 498*r + 498 by ring]
      simp [run, v2Last, execInstrBr, pcU, u30, rdec, z, cI.x25, w_add]
    · rw [recs_at k (r+1) (by omega), show k - (r+1) = k - r - 1 by omega]
      simp [run, v2Last, execInstrBr, pcU, u30, rdec, z]
    · intro a; rw [getByte_of_mem (run_mem v2Last u (by decide)), cI.mem]
      rw [show 483*r + 483 = 483*(r+1) by ring]
  · have nz : BitVec.ofNat 64 (k - r - 1) ≠ 0#64 := by
      intro e; have := congrArg BitVec.toNat e; simp at this; omega
    have okT : PathOK u v2Next := by
      simp [PathOK, v2Next, execInstrBr, pcU, u30, rdec, nz, ordinaryInstr, memoryArgumentsValid, memAccess]
      all_goals decide
    have rT := (runs_path _ u okT).cast (s2 := 5) (c2 := 5) rfl (by decide)
    have hnext : (483*(r+1)) % 8 = 5 := by have := E.hd; have := E.b8; omega
    refine ⟨run u v2Next, Or.inl ⟨by omega, ?_⟩, (rI.trans rT).cast rfl rfl⟩
    refine ⟨(regs.of_keepS kI).keep _ (by decide), ?_, ?_, ?_, ⟨?_, ?_, ?_⟩⟩
    · rw [hnext, vstart_5_eq]
      simp [run, v2Next, execInstrBr, pcU, u30, rdec, nz]
      all_goals decide
    · rw [run_keeps .x29 v2Next u (by decide)]; exact u29
    · rw [show k - (r+1) = k - r - 1 by omega]
      simp [run, v2Next, execInstrBr, pcU, u30, rdec, nz]
    · rw [show base + 483*(r+1) = base + 483*r + 483 by ring]
      simp [run, v2Next, execInstrBr, pcU, u30, rdec, nz, cI.x22, w_add,
        (show signExtend12 (483#12) = BitVec.ofNat 64 483 by decide)]
    · rw [show base + 498*(r+1) = base + 498*r + 498 by ring]
      simp [run, v2Next, execInstrBr, pcU, u30, rdec, nz, cI.x25, w_add]
    · intro a; rw [getByte_of_mem (run_mem v2Next u (by decide)), cI.mem]
      rw [show 483*r + 483 = 483*(r+1) + 0 by ring]

theorem v3_sym : (symRun 3 2 opsV3 ⟨0, []⟩).map Sym.n = some 483 := by decide

theorem v3_slice : (recCode.drop 1006).take opsV3.length = opsV3.map opInstr := by decide

theorem v3_code : ∀ j (hj : j < opsV3.length), instrAt (1384 + j) = opInstr opsV3[j] := by
  intro j hj
  have hl : opsV3.length = 336 := rfl
  unfold instrAt
  rw [if_neg (by omega), if_neg (by omega), show 1384 + j - 378 = 1006 + j by omega]
  exact slice_get recCode 1006 opsV3 v3_slice j hj

def v3Next : List Nat := [1720, 1721, 1722, 1723, 1724]
def v3Last : List Nat := [1720, 1721, 1722, 1723, 1725]
@[simp] theorem instrAt_1720 : instrAt 1720 = .ADDI .x25 .x25 498 := rfl
@[simp] theorem instrAt_1721 : instrAt 1721 = .ADDI .x22 .x22 483 := rfl
@[simp] theorem instrAt_1722 : instrAt 1722 = .ADDI .x30 .x30 4095 := rfl
@[simp] theorem instrAt_1723 : instrAt 1723 = .BEQ .x30 .x0 8 := rfl
@[simp] theorem br_1723 : pcOf 1723 + signExtend13 8#13 = pcOf 1725 := by decide
@[simp] theorem instrAt_1724 : instrAt 1724 = .JAL .x0 2780 := rfl
@[simp] theorem jal_1724 : pcOf 1724 + signExtend21 2780#21 = pcOf 2419 := by decide
@[simp] theorem instrAt_1725 : instrAt 1725 = .JAL .x0 2090480 := rfl
@[simp] theorem jal_1725 : pcOf 1725 + signExtend21 2090480#21 = pcOf 57 := by decide
theorem vstart_6_eq : vstart 6 = 2419 := rfl

set_option maxHeartbeats 4000000 in
theorem rec_v3 (k b base : Nat) (P : List Byte) (s1 s : MachineState) (r : Nat)
    (E : RecEnv k b base P s1 r 3 2) (pc : s.pc = pcOf 1384) (regs : PackRegs k b base s)
    (x29 : s.getReg .x29 = BitVec.ofNat 64 (base + bodyLen k b)) (x30 : s.getReg .x30 = BitVec.ofNat 64 (k - r))
    (c : RecCopy k b base P s1 r 0 s) :
    ∃ s', ((r + 1 < k ∧ RecAt k b base P s1 (r+1) s') ∨ (r + 1 = k ∧ Top k b base P s1 (483*k) s')) ∧
      Runs s s' 341 341 := by
  have fits' := E.fits
  unfold capacityBytes at fits'
  have hr := E.hr
  cases hs : symRun 3 2 opsV3 ⟨0, []⟩ with
  | none => have := v3_sym; rw [hs] at this; cases this
  | some st' =>
  have hn : st'.n = 483 := by have := v3_sym; rw [hs] at this; simpa using this
  obtain ⟨ok, pcI, dI, kI, cyI⟩ := ops_run k b base P s1 r 3 2 E opsV3 1384 ⟨0, []⟩ st' s v3_code hs
    (by norm_num) (by decide) pc ⟨c, fun rg d h => by simp [look] at h⟩
  have rI := (runs_path _ s ok).cast (seqPath_length _ _) cyI
  have cI : RecCopy k b base P s1 r 483 (run s (seqPath 1384 opsV3.length)) := hn ▸ dI.rc
  generalize run s (seqPath 1384 opsV3.length) = u at ok pcI cI kI rI
  have pcU : u.pc = pcOf 1720 := by rw [pcI]; rfl
  have u30 : u.getReg .x30 = BitVec.ofNat 64 (k - r) := (kI _ rfl).trans x30
  have u29 : u.getReg .x29 = BitVec.ofNat 64 (base + bodyLen k b) := (kI _ rfl).trans x29
  have rdec : BitVec.ofNat 64 (k - r) + BitVec.ofNat 64 18446744073709551615 = BitVec.ofNat 64 (k - r - 1) :=
    w_pred _ (by omega) (by omega)
  by_cases hlast : r + 1 = k
  · have z : BitVec.ofNat 64 (k - r - 1) = 0#64 := by rw [show k - r - 1 = 0 by omega]
    have okT : PathOK u v3Last := by
      simp [PathOK, v3Last, execInstrBr, pcU, u30, rdec, z, ordinaryInstr, memoryArgumentsValid, memAccess]
      all_goals decide
    have rT := (runs_path _ u okT).cast (s2 := 5) (c2 := 5) rfl (by decide)
    refine ⟨run u v3Last, Or.inr ⟨hlast, ?_⟩, (rI.trans rT).cast rfl rfl⟩
    rw [show 483*k = 483*(r+1) by rw [hlast]]
    refine ⟨(regs.of_keepS kI).keep _ (by decide), ?_, ?_, ?_, by unfold bodyLen count; omega,
      fun _ => ?_, fun _ => ?_, ?_⟩
    · simp [run, v3Last, execInstrBr, pcU, u30, rdec, z]
      all_goals decide
    · rw [show base + 483*(r+1) = base + 483*r + 483 by ring]
      simp [run, v3Last, execInstrBr, pcU, u30, rdec, z, cI.x22, w_add,
        (show signExtend12 (483#12) = BitVec.ofNat 64 483 by decide)]
    · rw [run_keeps .x29 v3Last u (by decide)]; exact u29
    · rw [src_at k (r+1) (by omega), show base + 498*(r+1) = base + 498*r + 498 by ring]
      simp [run, v3Last, execInstrBr, pcU, u30, rdec, z, cI.x25, w_add]
    · rw [recs_at k (r+1) (by omega), show k - (r+1) = k - r - 1 by omega]
      simp [run, v3Last, execInstrBr, pcU, u30, rdec, z]
    · intro a; rw [getByte_of_mem (run_mem v3Last u (by decide)), cI.mem]
      rw [show 483*r + 483 = 483*(r+1) by ring]
  · have nz : BitVec.ofNat 64 (k - r - 1) ≠ 0#64 := by
      intro e; have := congrArg BitVec.toNat e; simp at this; omega
    have okT : PathOK u v3Next := by
      simp [PathOK, v3Next, execInstrBr, pcU, u30, rdec, nz, ordinaryInstr, memoryArgumentsValid, memAccess]
      all_goals decide
    have rT := (runs_path _ u okT).cast (s2 := 5) (c2 := 5) rfl (by decide)
    have hnext : (483*(r+1)) % 8 = 6 := by have := E.hd; have := E.b8; omega
    refine ⟨run u v3Next, Or.inl ⟨by omega, ?_⟩, (rI.trans rT).cast rfl rfl⟩
    refine ⟨(regs.of_keepS kI).keep _ (by decide), ?_, ?_, ?_, ⟨?_, ?_, ?_⟩⟩
    · rw [hnext, vstart_6_eq]
      simp [run, v3Next, execInstrBr, pcU, u30, rdec, nz]
      all_goals decide
    · rw [run_keeps .x29 v3Next u (by decide)]; exact u29
    · rw [show k - (r+1) = k - r - 1 by omega]
      simp [run, v3Next, execInstrBr, pcU, u30, rdec, nz]
    · rw [show base + 483*(r+1) = base + 483*r + 483 by ring]
      simp [run, v3Next, execInstrBr, pcU, u30, rdec, nz, cI.x22, w_add,
        (show signExtend12 (483#12) = BitVec.ofNat 64 483 by decide)]
    · rw [show base + 498*(r+1) = base + 498*r + 498 by ring]
      simp [run, v3Next, execInstrBr, pcU, u30, rdec, nz, cI.x25, w_add]
    · intro a; rw [getByte_of_mem (run_mem v3Next u (by decide)), cI.mem]
      rw [show 483*r + 483 = 483*(r+1) + 0 by ring]

theorem v4_sym : (symRun 4 0 opsV4 ⟨0, []⟩).map Sym.n = some 483 := by decide

theorem v4_slice : (recCode.drop 1348).take opsV4.length = opsV4.map opInstr := by decide

theorem v4_code : ∀ j (hj : j < opsV4.length), instrAt (1726 + j) = opInstr opsV4[j] := by
  intro j hj
  have hl : opsV4.length = 336 := rfl
  unfold instrAt
  rw [if_neg (by omega), if_neg (by omega), show 1726 + j - 378 = 1348 + j by omega]
  exact slice_get recCode 1348 opsV4 v4_slice j hj

def v4Next : List Nat := [2062, 2063, 2064, 2065, 2066]
def v4Last : List Nat := [2062, 2063, 2064, 2065, 2067]
@[simp] theorem instrAt_2062 : instrAt 2062 = .ADDI .x25 .x25 498 := rfl
@[simp] theorem instrAt_2063 : instrAt 2063 = .ADDI .x22 .x22 483 := rfl
@[simp] theorem instrAt_2064 : instrAt 2064 = .ADDI .x30 .x30 4095 := rfl
@[simp] theorem instrAt_2065 : instrAt 2065 = .BEQ .x30 .x0 8 := rfl
@[simp] theorem br_2065 : pcOf 2065 + signExtend13 8#13 = pcOf 2067 := by decide
@[simp] theorem instrAt_2066 : instrAt 2066 = .JAL .x0 2760 := rfl
@[simp] theorem jal_2066 : pcOf 2066 + signExtend21 2760#21 = pcOf 2756 := by decide
@[simp] theorem instrAt_2067 : instrAt 2067 = .JAL .x0 2089112 := rfl
@[simp] theorem jal_2067 : pcOf 2067 + signExtend21 2089112#21 = pcOf 57 := by decide
theorem vstart_7_eq : vstart 7 = 2756 := rfl

set_option maxHeartbeats 4000000 in
theorem rec_v4 (k b base : Nat) (P : List Byte) (s1 s : MachineState) (r : Nat)
    (E : RecEnv k b base P s1 r 4 0) (pc : s.pc = pcOf 1726) (regs : PackRegs k b base s)
    (x29 : s.getReg .x29 = BitVec.ofNat 64 (base + bodyLen k b)) (x30 : s.getReg .x30 = BitVec.ofNat 64 (k - r))
    (c : RecCopy k b base P s1 r 0 s) :
    ∃ s', ((r + 1 < k ∧ RecAt k b base P s1 (r+1) s') ∨ (r + 1 = k ∧ Top k b base P s1 (483*k) s')) ∧
      Runs s s' 341 341 := by
  have fits' := E.fits
  unfold capacityBytes at fits'
  have hr := E.hr
  cases hs : symRun 4 0 opsV4 ⟨0, []⟩ with
  | none => have := v4_sym; rw [hs] at this; cases this
  | some st' =>
  have hn : st'.n = 483 := by have := v4_sym; rw [hs] at this; simpa using this
  obtain ⟨ok, pcI, dI, kI, cyI⟩ := ops_run k b base P s1 r 4 0 E opsV4 1726 ⟨0, []⟩ st' s v4_code hs
    (by norm_num) (by decide) pc ⟨c, fun rg d h => by simp [look] at h⟩
  have rI := (runs_path _ s ok).cast (seqPath_length _ _) cyI
  have cI : RecCopy k b base P s1 r 483 (run s (seqPath 1726 opsV4.length)) := hn ▸ dI.rc
  generalize run s (seqPath 1726 opsV4.length) = u at ok pcI cI kI rI
  have pcU : u.pc = pcOf 2062 := by rw [pcI]; rfl
  have u30 : u.getReg .x30 = BitVec.ofNat 64 (k - r) := (kI _ rfl).trans x30
  have u29 : u.getReg .x29 = BitVec.ofNat 64 (base + bodyLen k b) := (kI _ rfl).trans x29
  have rdec : BitVec.ofNat 64 (k - r) + BitVec.ofNat 64 18446744073709551615 = BitVec.ofNat 64 (k - r - 1) :=
    w_pred _ (by omega) (by omega)
  by_cases hlast : r + 1 = k
  · have z : BitVec.ofNat 64 (k - r - 1) = 0#64 := by rw [show k - r - 1 = 0 by omega]
    have okT : PathOK u v4Last := by
      simp [PathOK, v4Last, execInstrBr, pcU, u30, rdec, z, ordinaryInstr, memoryArgumentsValid, memAccess]
      all_goals decide
    have rT := (runs_path _ u okT).cast (s2 := 5) (c2 := 5) rfl (by decide)
    refine ⟨run u v4Last, Or.inr ⟨hlast, ?_⟩, (rI.trans rT).cast rfl rfl⟩
    rw [show 483*k = 483*(r+1) by rw [hlast]]
    refine ⟨(regs.of_keepS kI).keep _ (by decide), ?_, ?_, ?_, by unfold bodyLen count; omega,
      fun _ => ?_, fun _ => ?_, ?_⟩
    · simp [run, v4Last, execInstrBr, pcU, u30, rdec, z]
      all_goals decide
    · rw [show base + 483*(r+1) = base + 483*r + 483 by ring]
      simp [run, v4Last, execInstrBr, pcU, u30, rdec, z, cI.x22, w_add,
        (show signExtend12 (483#12) = BitVec.ofNat 64 483 by decide)]
    · rw [run_keeps .x29 v4Last u (by decide)]; exact u29
    · rw [src_at k (r+1) (by omega), show base + 498*(r+1) = base + 498*r + 498 by ring]
      simp [run, v4Last, execInstrBr, pcU, u30, rdec, z, cI.x25, w_add]
    · rw [recs_at k (r+1) (by omega), show k - (r+1) = k - r - 1 by omega]
      simp [run, v4Last, execInstrBr, pcU, u30, rdec, z]
    · intro a; rw [getByte_of_mem (run_mem v4Last u (by decide)), cI.mem]
      rw [show 483*r + 483 = 483*(r+1) by ring]
  · have nz : BitVec.ofNat 64 (k - r - 1) ≠ 0#64 := by
      intro e; have := congrArg BitVec.toNat e; simp at this; omega
    have okT : PathOK u v4Next := by
      simp [PathOK, v4Next, execInstrBr, pcU, u30, rdec, nz, ordinaryInstr, memoryArgumentsValid, memAccess]
      all_goals decide
    have rT := (runs_path _ u okT).cast (s2 := 5) (c2 := 5) rfl (by decide)
    have hnext : (483*(r+1)) % 8 = 7 := by have := E.hd; have := E.b8; omega
    refine ⟨run u v4Next, Or.inl ⟨by omega, ?_⟩, (rI.trans rT).cast rfl rfl⟩
    refine ⟨(regs.of_keepS kI).keep _ (by decide), ?_, ?_, ?_, ⟨?_, ?_, ?_⟩⟩
    · rw [hnext, vstart_7_eq]
      simp [run, v4Next, execInstrBr, pcU, u30, rdec, nz]
      all_goals decide
    · rw [run_keeps .x29 v4Next u (by decide)]; exact u29
    · rw [show k - (r+1) = k - r - 1 by omega]
      simp [run, v4Next, execInstrBr, pcU, u30, rdec, nz]
    · rw [show base + 483*(r+1) = base + 483*r + 483 by ring]
      simp [run, v4Next, execInstrBr, pcU, u30, rdec, nz, cI.x22, w_add,
        (show signExtend12 (483#12) = BitVec.ofNat 64 483 by decide)]
    · rw [show base + 498*(r+1) = base + 498*r + 498 by ring]
      simp [run, v4Next, execInstrBr, pcU, u30, rdec, nz, cI.x25, w_add]
    · intro a; rw [getByte_of_mem (run_mem v4Next u (by decide)), cI.mem]
      rw [show 483*r + 483 = 483*(r+1) + 0 by ring]

theorem v5_sym : (symRun 5 6 opsV5 ⟨0, []⟩).map Sym.n = some 483 := by decide

theorem v5_slice : (recCode.drop 1690).take opsV5.length = opsV5.map opInstr := by decide

theorem v5_code : ∀ j (hj : j < opsV5.length), instrAt (2068 + j) = opInstr opsV5[j] := by
  intro j hj
  have hl : opsV5.length = 345 := rfl
  unfold instrAt
  rw [if_neg (by omega), if_neg (by omega), show 2068 + j - 378 = 1690 + j by omega]
  exact slice_get recCode 1690 opsV5 v5_slice j hj

def v5Next : List Nat := [2413, 2414, 2415, 2416, 2417]
def v5Last : List Nat := [2413, 2414, 2415, 2416, 2418]
@[simp] theorem instrAt_2413 : instrAt 2413 = .ADDI .x25 .x25 498 := rfl
@[simp] theorem instrAt_2414 : instrAt 2414 = .ADDI .x22 .x22 483 := rfl
@[simp] theorem instrAt_2415 : instrAt 2415 = .ADDI .x30 .x30 4095 := rfl
@[simp] theorem instrAt_2416 : instrAt 2416 = .BEQ .x30 .x0 8 := rfl
@[simp] theorem br_2416 : pcOf 2416 + signExtend13 8#13 = pcOf 2418 := by decide
@[simp] theorem instrAt_2417 : instrAt 2417 = .JAL .x0 2088996 := rfl
@[simp] theorem jal_2417 : pcOf 2417 + signExtend21 2088996#21 = pcOf 378 := by decide
@[simp] theorem instrAt_2418 : instrAt 2418 = .JAL .x0 2087708 := rfl
@[simp] theorem jal_2418 : pcOf 2418 + signExtend21 2087708#21 = pcOf 57 := by decide
theorem vstart_0_eq : vstart 0 = 378 := rfl

set_option maxHeartbeats 4000000 in
theorem rec_v5 (k b base : Nat) (P : List Byte) (s1 s : MachineState) (r : Nat)
    (E : RecEnv k b base P s1 r 5 6) (pc : s.pc = pcOf 2068) (regs : PackRegs k b base s)
    (x29 : s.getReg .x29 = BitVec.ofNat 64 (base + bodyLen k b)) (x30 : s.getReg .x30 = BitVec.ofNat 64 (k - r))
    (c : RecCopy k b base P s1 r 0 s) :
    ∃ s', ((r + 1 < k ∧ RecAt k b base P s1 (r+1) s') ∨ (r + 1 = k ∧ Top k b base P s1 (483*k) s')) ∧
      Runs s s' 350 350 := by
  have fits' := E.fits
  unfold capacityBytes at fits'
  have hr := E.hr
  cases hs : symRun 5 6 opsV5 ⟨0, []⟩ with
  | none => have := v5_sym; rw [hs] at this; cases this
  | some st' =>
  have hn : st'.n = 483 := by have := v5_sym; rw [hs] at this; simpa using this
  obtain ⟨ok, pcI, dI, kI, cyI⟩ := ops_run k b base P s1 r 5 6 E opsV5 2068 ⟨0, []⟩ st' s v5_code hs
    (by norm_num) (by decide) pc ⟨c, fun rg d h => by simp [look] at h⟩
  have rI := (runs_path _ s ok).cast (seqPath_length _ _) cyI
  have cI : RecCopy k b base P s1 r 483 (run s (seqPath 2068 opsV5.length)) := hn ▸ dI.rc
  generalize run s (seqPath 2068 opsV5.length) = u at ok pcI cI kI rI
  have pcU : u.pc = pcOf 2413 := by rw [pcI]; rfl
  have u30 : u.getReg .x30 = BitVec.ofNat 64 (k - r) := (kI _ rfl).trans x30
  have u29 : u.getReg .x29 = BitVec.ofNat 64 (base + bodyLen k b) := (kI _ rfl).trans x29
  have rdec : BitVec.ofNat 64 (k - r) + BitVec.ofNat 64 18446744073709551615 = BitVec.ofNat 64 (k - r - 1) :=
    w_pred _ (by omega) (by omega)
  by_cases hlast : r + 1 = k
  · have z : BitVec.ofNat 64 (k - r - 1) = 0#64 := by rw [show k - r - 1 = 0 by omega]
    have okT : PathOK u v5Last := by
      simp [PathOK, v5Last, execInstrBr, pcU, u30, rdec, z, ordinaryInstr, memoryArgumentsValid, memAccess]
      all_goals decide
    have rT := (runs_path _ u okT).cast (s2 := 5) (c2 := 5) rfl (by decide)
    refine ⟨run u v5Last, Or.inr ⟨hlast, ?_⟩, (rI.trans rT).cast rfl rfl⟩
    rw [show 483*k = 483*(r+1) by rw [hlast]]
    refine ⟨(regs.of_keepS kI).keep _ (by decide), ?_, ?_, ?_, by unfold bodyLen count; omega,
      fun _ => ?_, fun _ => ?_, ?_⟩
    · simp [run, v5Last, execInstrBr, pcU, u30, rdec, z]
      all_goals decide
    · rw [show base + 483*(r+1) = base + 483*r + 483 by ring]
      simp [run, v5Last, execInstrBr, pcU, u30, rdec, z, cI.x22, w_add,
        (show signExtend12 (483#12) = BitVec.ofNat 64 483 by decide)]
    · rw [run_keeps .x29 v5Last u (by decide)]; exact u29
    · rw [src_at k (r+1) (by omega), show base + 498*(r+1) = base + 498*r + 498 by ring]
      simp [run, v5Last, execInstrBr, pcU, u30, rdec, z, cI.x25, w_add]
    · rw [recs_at k (r+1) (by omega), show k - (r+1) = k - r - 1 by omega]
      simp [run, v5Last, execInstrBr, pcU, u30, rdec, z]
    · intro a; rw [getByte_of_mem (run_mem v5Last u (by decide)), cI.mem]
      rw [show 483*r + 483 = 483*(r+1) by ring]
  · have nz : BitVec.ofNat 64 (k - r - 1) ≠ 0#64 := by
      intro e; have := congrArg BitVec.toNat e; simp at this; omega
    have okT : PathOK u v5Next := by
      simp [PathOK, v5Next, execInstrBr, pcU, u30, rdec, nz, ordinaryInstr, memoryArgumentsValid, memAccess]
      all_goals decide
    have rT := (runs_path _ u okT).cast (s2 := 5) (c2 := 5) rfl (by decide)
    have hnext : (483*(r+1)) % 8 = 0 := by have := E.hd; have := E.b8; omega
    refine ⟨run u v5Next, Or.inl ⟨by omega, ?_⟩, (rI.trans rT).cast rfl rfl⟩
    refine ⟨(regs.of_keepS kI).keep _ (by decide), ?_, ?_, ?_, ⟨?_, ?_, ?_⟩⟩
    · rw [hnext, vstart_0_eq]
      simp [run, v5Next, execInstrBr, pcU, u30, rdec, nz]
      all_goals decide
    · rw [run_keeps .x29 v5Next u (by decide)]; exact u29
    · rw [show k - (r+1) = k - r - 1 by omega]
      simp [run, v5Next, execInstrBr, pcU, u30, rdec, nz]
    · rw [show base + 483*(r+1) = base + 483*r + 483 by ring]
      simp [run, v5Next, execInstrBr, pcU, u30, rdec, nz, cI.x22, w_add,
        (show signExtend12 (483#12) = BitVec.ofNat 64 483 by decide)]
    · rw [show base + 498*(r+1) = base + 498*r + 498 by ring]
      simp [run, v5Next, execInstrBr, pcU, u30, rdec, nz, cI.x25, w_add]
    · intro a; rw [getByte_of_mem (run_mem v5Next u (by decide)), cI.mem]
      rw [show 483*r + 483 = 483*(r+1) + 0 by ring]

theorem v6_sym : (symRun 6 4 opsV6 ⟨0, []⟩).map Sym.n = some 483 := by decide

theorem v6_slice : (recCode.drop 2041).take opsV6.length = opsV6.map opInstr := by decide

theorem v6_code : ∀ j (hj : j < opsV6.length), instrAt (2419 + j) = opInstr opsV6[j] := by
  intro j hj
  have hl : opsV6.length = 331 := rfl
  unfold instrAt
  rw [if_neg (by omega), if_neg (by omega), show 2419 + j - 378 = 2041 + j by omega]
  exact slice_get recCode 2041 opsV6 v6_slice j hj

def v6Next : List Nat := [2750, 2751, 2752, 2753, 2754]
def v6Last : List Nat := [2750, 2751, 2752, 2753, 2755]
@[simp] theorem instrAt_2750 : instrAt 2750 = .ADDI .x25 .x25 498 := rfl
@[simp] theorem instrAt_2751 : instrAt 2751 = .ADDI .x22 .x22 483 := rfl
@[simp] theorem instrAt_2752 : instrAt 2752 = .ADDI .x30 .x30 4095 := rfl
@[simp] theorem instrAt_2753 : instrAt 2753 = .BEQ .x30 .x0 8 := rfl
@[simp] theorem br_2753 : pcOf 2753 + signExtend13 8#13 = pcOf 2755 := by decide
@[simp] theorem instrAt_2754 : instrAt 2754 = .JAL .x0 2088936 := rfl
@[simp] theorem jal_2754 : pcOf 2754 + signExtend21 2088936#21 = pcOf 700 := by decide
@[simp] theorem instrAt_2755 : instrAt 2755 = .JAL .x0 2086360 := rfl
@[simp] theorem jal_2755 : pcOf 2755 + signExtend21 2086360#21 = pcOf 57 := by decide
theorem vstart_1_eq : vstart 1 = 700 := rfl

set_option maxHeartbeats 4000000 in
theorem rec_v6 (k b base : Nat) (P : List Byte) (s1 s : MachineState) (r : Nat)
    (E : RecEnv k b base P s1 r 6 4) (pc : s.pc = pcOf 2419) (regs : PackRegs k b base s)
    (x29 : s.getReg .x29 = BitVec.ofNat 64 (base + bodyLen k b)) (x30 : s.getReg .x30 = BitVec.ofNat 64 (k - r))
    (c : RecCopy k b base P s1 r 0 s) :
    ∃ s', ((r + 1 < k ∧ RecAt k b base P s1 (r+1) s') ∨ (r + 1 = k ∧ Top k b base P s1 (483*k) s')) ∧
      Runs s s' 336 336 := by
  have fits' := E.fits
  unfold capacityBytes at fits'
  have hr := E.hr
  cases hs : symRun 6 4 opsV6 ⟨0, []⟩ with
  | none => have := v6_sym; rw [hs] at this; cases this
  | some st' =>
  have hn : st'.n = 483 := by have := v6_sym; rw [hs] at this; simpa using this
  obtain ⟨ok, pcI, dI, kI, cyI⟩ := ops_run k b base P s1 r 6 4 E opsV6 2419 ⟨0, []⟩ st' s v6_code hs
    (by norm_num) (by decide) pc ⟨c, fun rg d h => by simp [look] at h⟩
  have rI := (runs_path _ s ok).cast (seqPath_length _ _) cyI
  have cI : RecCopy k b base P s1 r 483 (run s (seqPath 2419 opsV6.length)) := hn ▸ dI.rc
  generalize run s (seqPath 2419 opsV6.length) = u at ok pcI cI kI rI
  have pcU : u.pc = pcOf 2750 := by rw [pcI]; rfl
  have u30 : u.getReg .x30 = BitVec.ofNat 64 (k - r) := (kI _ rfl).trans x30
  have u29 : u.getReg .x29 = BitVec.ofNat 64 (base + bodyLen k b) := (kI _ rfl).trans x29
  have rdec : BitVec.ofNat 64 (k - r) + BitVec.ofNat 64 18446744073709551615 = BitVec.ofNat 64 (k - r - 1) :=
    w_pred _ (by omega) (by omega)
  by_cases hlast : r + 1 = k
  · have z : BitVec.ofNat 64 (k - r - 1) = 0#64 := by rw [show k - r - 1 = 0 by omega]
    have okT : PathOK u v6Last := by
      simp [PathOK, v6Last, execInstrBr, pcU, u30, rdec, z, ordinaryInstr, memoryArgumentsValid, memAccess]
      all_goals decide
    have rT := (runs_path _ u okT).cast (s2 := 5) (c2 := 5) rfl (by decide)
    refine ⟨run u v6Last, Or.inr ⟨hlast, ?_⟩, (rI.trans rT).cast rfl rfl⟩
    rw [show 483*k = 483*(r+1) by rw [hlast]]
    refine ⟨(regs.of_keepS kI).keep _ (by decide), ?_, ?_, ?_, by unfold bodyLen count; omega,
      fun _ => ?_, fun _ => ?_, ?_⟩
    · simp [run, v6Last, execInstrBr, pcU, u30, rdec, z]
      all_goals decide
    · rw [show base + 483*(r+1) = base + 483*r + 483 by ring]
      simp [run, v6Last, execInstrBr, pcU, u30, rdec, z, cI.x22, w_add,
        (show signExtend12 (483#12) = BitVec.ofNat 64 483 by decide)]
    · rw [run_keeps .x29 v6Last u (by decide)]; exact u29
    · rw [src_at k (r+1) (by omega), show base + 498*(r+1) = base + 498*r + 498 by ring]
      simp [run, v6Last, execInstrBr, pcU, u30, rdec, z, cI.x25, w_add]
    · rw [recs_at k (r+1) (by omega), show k - (r+1) = k - r - 1 by omega]
      simp [run, v6Last, execInstrBr, pcU, u30, rdec, z]
    · intro a; rw [getByte_of_mem (run_mem v6Last u (by decide)), cI.mem]
      rw [show 483*r + 483 = 483*(r+1) by ring]
  · have nz : BitVec.ofNat 64 (k - r - 1) ≠ 0#64 := by
      intro e; have := congrArg BitVec.toNat e; simp at this; omega
    have okT : PathOK u v6Next := by
      simp [PathOK, v6Next, execInstrBr, pcU, u30, rdec, nz, ordinaryInstr, memoryArgumentsValid, memAccess]
      all_goals decide
    have rT := (runs_path _ u okT).cast (s2 := 5) (c2 := 5) rfl (by decide)
    have hnext : (483*(r+1)) % 8 = 1 := by have := E.hd; have := E.b8; omega
    refine ⟨run u v6Next, Or.inl ⟨by omega, ?_⟩, (rI.trans rT).cast rfl rfl⟩
    refine ⟨(regs.of_keepS kI).keep _ (by decide), ?_, ?_, ?_, ⟨?_, ?_, ?_⟩⟩
    · rw [hnext, vstart_1_eq]
      simp [run, v6Next, execInstrBr, pcU, u30, rdec, nz]
      all_goals decide
    · rw [run_keeps .x29 v6Next u (by decide)]; exact u29
    · rw [show k - (r+1) = k - r - 1 by omega]
      simp [run, v6Next, execInstrBr, pcU, u30, rdec, nz]
    · rw [show base + 483*(r+1) = base + 483*r + 483 by ring]
      simp [run, v6Next, execInstrBr, pcU, u30, rdec, nz, cI.x22, w_add,
        (show signExtend12 (483#12) = BitVec.ofNat 64 483 by decide)]
    · rw [show base + 498*(r+1) = base + 498*r + 498 by ring]
      simp [run, v6Next, execInstrBr, pcU, u30, rdec, nz, cI.x25, w_add]
    · intro a; rw [getByte_of_mem (run_mem v6Next u (by decide)), cI.mem]
      rw [show 483*r + 483 = 483*(r+1) + 0 by ring]

theorem v7_sym : (symRun 7 2 opsV7 ⟨0, []⟩).map Sym.n = some 483 := by decide

theorem v7_slice : (recCode.drop 2378).take opsV7.length = opsV7.map opInstr := by decide

theorem v7_code : ∀ j (hj : j < opsV7.length), instrAt (2756 + j) = opInstr opsV7[j] := by
  intro j hj
  have hl : opsV7.length = 331 := rfl
  unfold instrAt
  rw [if_neg (by omega), if_neg (by omega), show 2756 + j - 378 = 2378 + j by omega]
  exact slice_get recCode 2378 opsV7 v7_slice j hj

def v7Next : List Nat := [3087, 3088, 3089, 3090, 3091]
def v7Last : List Nat := [3087, 3088, 3089, 3090, 3092]
@[simp] theorem instrAt_3087 : instrAt 3087 = .ADDI .x25 .x25 498 := rfl
@[simp] theorem instrAt_3088 : instrAt 3088 = .ADDI .x22 .x22 483 := rfl
@[simp] theorem instrAt_3089 : instrAt 3089 = .ADDI .x30 .x30 4095 := rfl
@[simp] theorem instrAt_3090 : instrAt 3090 = .BEQ .x30 .x0 8 := rfl
@[simp] theorem br_3090 : pcOf 3090 + signExtend13 8#13 = pcOf 3092 := by decide
@[simp] theorem instrAt_3091 : instrAt 3091 = .JAL .x0 2088968 := rfl
@[simp] theorem jal_3091 : pcOf 3091 + signExtend21 2088968#21 = pcOf 1045 := by decide
@[simp] theorem instrAt_3092 : instrAt 3092 = .JAL .x0 2085012 := rfl
@[simp] theorem jal_3092 : pcOf 3092 + signExtend21 2085012#21 = pcOf 57 := by decide
theorem vstart_2_eq : vstart 2 = 1045 := rfl

set_option maxHeartbeats 4000000 in
theorem rec_v7 (k b base : Nat) (P : List Byte) (s1 s : MachineState) (r : Nat)
    (E : RecEnv k b base P s1 r 7 2) (pc : s.pc = pcOf 2756) (regs : PackRegs k b base s)
    (x29 : s.getReg .x29 = BitVec.ofNat 64 (base + bodyLen k b)) (x30 : s.getReg .x30 = BitVec.ofNat 64 (k - r))
    (c : RecCopy k b base P s1 r 0 s) :
    ∃ s', ((r + 1 < k ∧ RecAt k b base P s1 (r+1) s') ∨ (r + 1 = k ∧ Top k b base P s1 (483*k) s')) ∧
      Runs s s' 336 336 := by
  have fits' := E.fits
  unfold capacityBytes at fits'
  have hr := E.hr
  cases hs : symRun 7 2 opsV7 ⟨0, []⟩ with
  | none => have := v7_sym; rw [hs] at this; cases this
  | some st' =>
  have hn : st'.n = 483 := by have := v7_sym; rw [hs] at this; simpa using this
  obtain ⟨ok, pcI, dI, kI, cyI⟩ := ops_run k b base P s1 r 7 2 E opsV7 2756 ⟨0, []⟩ st' s v7_code hs
    (by norm_num) (by decide) pc ⟨c, fun rg d h => by simp [look] at h⟩
  have rI := (runs_path _ s ok).cast (seqPath_length _ _) cyI
  have cI : RecCopy k b base P s1 r 483 (run s (seqPath 2756 opsV7.length)) := hn ▸ dI.rc
  generalize run s (seqPath 2756 opsV7.length) = u at ok pcI cI kI rI
  have pcU : u.pc = pcOf 3087 := by rw [pcI]; rfl
  have u30 : u.getReg .x30 = BitVec.ofNat 64 (k - r) := (kI _ rfl).trans x30
  have u29 : u.getReg .x29 = BitVec.ofNat 64 (base + bodyLen k b) := (kI _ rfl).trans x29
  have rdec : BitVec.ofNat 64 (k - r) + BitVec.ofNat 64 18446744073709551615 = BitVec.ofNat 64 (k - r - 1) :=
    w_pred _ (by omega) (by omega)
  by_cases hlast : r + 1 = k
  · have z : BitVec.ofNat 64 (k - r - 1) = 0#64 := by rw [show k - r - 1 = 0 by omega]
    have okT : PathOK u v7Last := by
      simp [PathOK, v7Last, execInstrBr, pcU, u30, rdec, z, ordinaryInstr, memoryArgumentsValid, memAccess]
      all_goals decide
    have rT := (runs_path _ u okT).cast (s2 := 5) (c2 := 5) rfl (by decide)
    refine ⟨run u v7Last, Or.inr ⟨hlast, ?_⟩, (rI.trans rT).cast rfl rfl⟩
    rw [show 483*k = 483*(r+1) by rw [hlast]]
    refine ⟨(regs.of_keepS kI).keep _ (by decide), ?_, ?_, ?_, by unfold bodyLen count; omega,
      fun _ => ?_, fun _ => ?_, ?_⟩
    · simp [run, v7Last, execInstrBr, pcU, u30, rdec, z]
      all_goals decide
    · rw [show base + 483*(r+1) = base + 483*r + 483 by ring]
      simp [run, v7Last, execInstrBr, pcU, u30, rdec, z, cI.x22, w_add,
        (show signExtend12 (483#12) = BitVec.ofNat 64 483 by decide)]
    · rw [run_keeps .x29 v7Last u (by decide)]; exact u29
    · rw [src_at k (r+1) (by omega), show base + 498*(r+1) = base + 498*r + 498 by ring]
      simp [run, v7Last, execInstrBr, pcU, u30, rdec, z, cI.x25, w_add]
    · rw [recs_at k (r+1) (by omega), show k - (r+1) = k - r - 1 by omega]
      simp [run, v7Last, execInstrBr, pcU, u30, rdec, z]
    · intro a; rw [getByte_of_mem (run_mem v7Last u (by decide)), cI.mem]
      rw [show 483*r + 483 = 483*(r+1) by ring]
  · have nz : BitVec.ofNat 64 (k - r - 1) ≠ 0#64 := by
      intro e; have := congrArg BitVec.toNat e; simp at this; omega
    have okT : PathOK u v7Next := by
      simp [PathOK, v7Next, execInstrBr, pcU, u30, rdec, nz, ordinaryInstr, memoryArgumentsValid, memAccess]
      all_goals decide
    have rT := (runs_path _ u okT).cast (s2 := 5) (c2 := 5) rfl (by decide)
    have hnext : (483*(r+1)) % 8 = 2 := by have := E.hd; have := E.b8; omega
    refine ⟨run u v7Next, Or.inl ⟨by omega, ?_⟩, (rI.trans rT).cast rfl rfl⟩
    refine ⟨(regs.of_keepS kI).keep _ (by decide), ?_, ?_, ?_, ⟨?_, ?_, ?_⟩⟩
    · rw [hnext, vstart_2_eq]
      simp [run, v7Next, execInstrBr, pcU, u30, rdec, nz]
      all_goals decide
    · rw [run_keeps .x29 v7Next u (by decide)]; exact u29
    · rw [show k - (r+1) = k - r - 1 by omega]
      simp [run, v7Next, execInstrBr, pcU, u30, rdec, nz]
    · rw [show base + 483*(r+1) = base + 483*r + 483 by ring]
      simp [run, v7Next, execInstrBr, pcU, u30, rdec, nz, cI.x22, w_add,
        (show signExtend12 (483#12) = BitVec.ofNat 64 483 by decide)]
    · rw [show base + 498*(r+1) = base + 498*r + 498 by ring]
      simp [run, v7Next, execInstrBr, pcU, u30, rdec, nz, cI.x25, w_add]
    · intro a; rw [getByte_of_mem (run_mem v7Next u (by decide)), cI.mem]
      rw [show 483*r + 483 = 483*(r+1) + 0 by ring]

theorem recCost_le (r : Nat) : recCost r ≤ 350 := by
  unfold recCost
  have : (483*r) % 8 < 8 := Nat.mod_lt _ (by norm_num)
  generalize (483*r) % 8 = q at this
  interval_cases q <;> decide


theorem cyc_mono (a c : Nat) (h : a ≤ c) : cycSum a ≤ cycSum c := by
  induction c with
  | zero => rw [Nat.le_zero.mp h]
  | succ c ih =>
    rcases Nat.lt_or_ge a (c+1) with h' | h'
    · have := ih (by omega); simp only [cycSum]; omega
    · rw [show a = c + 1 by omega]

theorem recCost_ge (r : Nat) : 321 ≤ recCost r := by
  unfold recCost
  have : (483*r) % 8 < 8 := Nat.mod_lt _ (by norm_num)
  generalize (483*r) % 8 = q at this
  interval_cases q <;> decide

theorem cyc_gap (a c : Nat) (h : a ≤ c) : cycSum a + 321 * (c - a) ≤ cycSum c := by
  induction c with
  | zero => rw [Nat.le_zero.mp h]; simp
  | succ c ih =>
    rcases Nat.lt_or_ge a (c+1) with h' | h'
    · have := ih (by omega); have := recCost_ge c; simp only [cycSum]
      rw [show c + 1 - a = (c - a) + 1 by omega]; nlinarith
    · rw [show a = c + 1 by omega]; simp

theorem cyc_lin (a : Nat) : cycSum a ≤ 350 * a := by
  induction a with
  | zero => simp [cycSum]
  | succ a ih => simp only [cycSum]; have := recCost_le a; omega

theorem cyc128 : cycSum 128 = 43312 := by decide

set_option maxHeartbeats 4000000 in
theorem rec_step (k b base : Nat) (P : List Byte) (s1 s : MachineState) (r : Nat)
    (inv : RecAt k b base P s1 r s) (hr : r < k) (b8 : base % 8 = 0)
    (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36) (src : Unpacked k b base P s1) :
    ∃ s', ((r + 1 < k ∧ RecAt k b base P s1 (r+1) s') ∨ (r + 1 = k ∧ Top k b base P s1 (483*k) s')) ∧
      Runs s s' (recCost r) (recCost r) := by
  obtain h8 | h8 | h8 | h8 | h8 | h8 | h8 | h8 : (483*r) % 8 = 0 ∨ (483*r) % 8 = 1 ∨ (483*r) % 8 = 2 ∨ (483*r) % 8 = 3 ∨ (483*r) % 8 = 4 ∨ (483*r) % 8 = 5 ∨ (483*r) % 8 = 6 ∨ (483*r) % 8 = 7 := by omega
  · have pc : s.pc = pcOf 378 := by rw [inv.pc, h8]; rfl
    obtain ⟨s', h, run⟩ := rec_v0 k b base P s1 s r ⟨hr, b8, by omega, by omega, fits, room, src⟩ pc
      inv.regs inv.x29 inv.x30 inv.c
    exact ⟨s', h, run.cast (by simp [recCost, recTbl, h8]) (by simp [recCost, recTbl, h8])⟩
  · have pc : s.pc = pcOf 700 := by rw [inv.pc, h8]; rfl
    obtain ⟨s', h, run⟩ := rec_v1 k b base P s1 s r ⟨hr, b8, by omega, by omega, fits, room, src⟩ pc
      inv.regs inv.x29 inv.x30 inv.c
    exact ⟨s', h, run.cast (by simp [recCost, recTbl, h8]) (by simp [recCost, recTbl, h8])⟩
  · have pc : s.pc = pcOf 1045 := by rw [inv.pc, h8]; rfl
    obtain ⟨s', h, run⟩ := rec_v2 k b base P s1 s r ⟨hr, b8, by omega, by omega, fits, room, src⟩ pc
      inv.regs inv.x29 inv.x30 inv.c
    exact ⟨s', h, run.cast (by simp [recCost, recTbl, h8]) (by simp [recCost, recTbl, h8])⟩
  · have pc : s.pc = pcOf 1384 := by rw [inv.pc, h8]; rfl
    obtain ⟨s', h, run⟩ := rec_v3 k b base P s1 s r ⟨hr, b8, by omega, by omega, fits, room, src⟩ pc
      inv.regs inv.x29 inv.x30 inv.c
    exact ⟨s', h, run.cast (by simp [recCost, recTbl, h8]) (by simp [recCost, recTbl, h8])⟩
  · have pc : s.pc = pcOf 1726 := by rw [inv.pc, h8]; rfl
    obtain ⟨s', h, run⟩ := rec_v4 k b base P s1 s r ⟨hr, b8, by omega, by omega, fits, room, src⟩ pc
      inv.regs inv.x29 inv.x30 inv.c
    exact ⟨s', h, run.cast (by simp [recCost, recTbl, h8]) (by simp [recCost, recTbl, h8])⟩
  · have pc : s.pc = pcOf 2068 := by rw [inv.pc, h8]; rfl
    obtain ⟨s', h, run⟩ := rec_v5 k b base P s1 s r ⟨hr, b8, by omega, by omega, fits, room, src⟩ pc
      inv.regs inv.x29 inv.x30 inv.c
    exact ⟨s', h, run.cast (by simp [recCost, recTbl, h8]) (by simp [recCost, recTbl, h8])⟩
  · have pc : s.pc = pcOf 2419 := by rw [inv.pc, h8]; rfl
    obtain ⟨s', h, run⟩ := rec_v6 k b base P s1 s r ⟨hr, b8, by omega, by omega, fits, room, src⟩ pc
      inv.regs inv.x29 inv.x30 inv.c
    exact ⟨s', h, run.cast (by simp [recCost, recTbl, h8]) (by simp [recCost, recTbl, h8])⟩
  · have pc : s.pc = pcOf 2756 := by rw [inv.pc, h8]; rfl
    obtain ⟨s', h, run⟩ := rec_v7 k b base P s1 s r ⟨hr, b8, by omega, by omega, fits, room, src⟩ pc
      inv.regs inv.x29 inv.x30 inv.c
    exact ⟨s', h, run.cast (by simp [recCost, recTbl, h8]) (by simp [recCost, recTbl, h8])⟩

theorem cyc_range (k : Nat) : ∑ i ∈ Finset.range k, recCost i = cycSum k := by
  induction k with
  | zero => simp [cycSum]
  | succ k ih => rw [Finset.sum_range_succ, ih, cycSum]

theorem rec_loop (k b base : Nat) (P : List Byte) (s1 s : MachineState) (hk : 0 < k) (b8 : base % 8 = 0)
    (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36) (src : Unpacked k b base P s1)
    (inv : RecAt k b base P s1 0 s) :
    ∃ s', Top k b base P s1 (483*k) s' ∧ Runs s s' (cycSum k) (cycSum k) := by
  obtain ⟨s', inv', run⟩ := runs_loop
    (fun j s => (j < k ∧ RecAt k b base P s1 j s) ∨ (j = k ∧ Top k b base P s1 (483*k) s)) k
    recCost recCost
    (fun j hj s h => by
      rcases h with ⟨_, h⟩ | ⟨e, _⟩
      · exact rec_step k b base P s1 s j h hj b8 fits room src
      · omega)
    k 0 s (by omega) (Or.inl ⟨hk, inv⟩)
  rcases inv' with ⟨h, _⟩ | ⟨_, top⟩
  · omega
  · refine ⟨s', top, run.cast ?_ ?_⟩ <;> rw [← Finset.range_eq_Ico, cyc_range]

@[simp] theorem jal_59 : pcOf 59 + signExtend21 1276#21 = pcOf 378 := by decide

set_option maxHeartbeats 1600000 in
theorem rec_entry (k b base : Nat) (P : List Byte) (s1 s : MachineState) (hk : 0 < k)
    (inv : Top k b base P s1 0 s) (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36) :
    ∃ s', RecAt k b base P s1 0 s' ∧ Runs s s' 3 3 := by
  have fits' := fits
  unfold capacityBytes at fits'
  have hb : 0 < bodyLen k b := by unfold bodyLen count; omega
  have s0 : ProofCodec.packedSource k 0 = 0 := by unfold ProofCodec.packedSource; split_ifs <;> omega
  have q0 : recs k 0 = k := by unfold recs; split_ifs <;> omega
  have x25 : s.getReg .x25 = BitVec.ofNat 64 base := by simpa [s0] using inv.x25 hb
  have x30 : s.getReg .x30 = BitVec.ofNat 64 k := by simpa [q0] using inv.x30 hb
  have x22 : s.getReg .x22 = BitVec.ofNat 64 base := by simpa using inv.x22
  have ne1 : BitVec.ofNat 64 base ≠ BitVec.ofNat 64 (base + bodyLen k b) := by
    rw [Ne, w_inj _ _ (by omega) (by unfold bodyLen count; omega)]; omega
  have ne2 : BitVec.ofNat 64 k ≠ 0#64 := by
    intro e; have := congrArg BitVec.toNat e; simp at this; omega
  have okA : PathOK s [57, 58, 59] := by
    simp [PathOK, execInstrBr, inv.pc, x22, inv.x29, ne1, x30, ne2, ordinaryInstr, memoryArgumentsValid,
      memAccess]
  have rA := (runs_path _ s okA).cast (s2 := 3) (c2 := 3) rfl (by decide)
  refine ⟨run s [57, 58, 59], ⟨inv.regs.keep _ (by decide), ?_, ?_, ?_, ⟨?_, ?_, ?_⟩⟩, rA⟩
  · simp [run, execInstrBr, inv.pc, x22, inv.x29, ne1, x30, ne2, vstart]
  · rw [run_keeps _ _ _ (by decide)]; exact inv.x29
  · rw [run_keeps _ _ _ (by decide)]; simpa using x30
  · rw [run_keeps _ _ _ (by decide)]; simpa using x22
  · rw [run_keeps _ _ _ (by decide)]; simpa using x25
  · intro a; rw [getByte_of_mem (run_mem [57, 58, 59] s (by decide)), inv.mem]

theorem front_seg (k b base : Nat) (P : List Byte) (s1 : MachineState)
    (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36) (src : Unpacked k b base P s1) :
    ∀ c, ∀ s, 1 ≤ c → c ≤ b → s.pc = pcOf 262 →
      SegAt k b base P s1 (483*k + 29*(b - c)) (498*k + 30*(b - c)) c 0 s →
      ∃ s', s'.pc = pcOf 324 ∧ SegAt k b base P s1 (483*k + 29*b) (498*k + 30*b) 0 0 s' ∧
        Runs s s' (62*c) (62*c) := by
  intro c
  induction c with
  | zero => intro s h; omega
  | succ c ih =>
    intro s h1 h2 pc seg
    have fits' := fits
    unfold capacityBytes at fits'
    have e : ProofCodec.packedSource k (483*k + 29*(b - (c+1))) = 498*k + 30*(b - (c+1)) := by
      have := src_front k (b - (c+1)) 0 (by omega); simpa using this
    obtain ⟨ok, pc', seg'⟩ := seg_step k b base P s1 s (483*k + 29*(b - (c+1))) (c+1) 0 pc (by rw [e]; exact seg)
      (by omega) (by omega) (by norm_num) (by unfold bodyLen count; omega)
      (fun u hu => by rw [src_front k (b - (c+1)) u hu, e]) fits room src
    have r1 := (runs_path _ s ok).cast seg_len seg_cycles
    rw [e] at seg'
    generalize run s (pairs 262 29 ++ segTail) = t at pc' seg' r1
    by_cases hc : c = 0
    · subst hc
      have e1 : 483*k + 29*(b - (0+1)) + 29 = 483*k + 29*b := by omega
      have e2 : 498*k + 30*(b - (0+1)) + 30 = 498*k + 30*b := by omega
      rw [e1, e2] at seg'
      exact ⟨t, by simpa using pc', by simpa using seg', r1.cast rfl rfl⟩
    · rw [if_neg (by omega)] at pc'
      have e1 : 483*k + 29*(b - (c+1)) + 29 = 483*k + 29*(b - c) := by omega
      have e2 : 498*k + 30*(b - (c+1)) + 30 = 498*k + 30*(b - c) := by omega
      rw [e1, e2] at seg'
      obtain ⟨s', pc'', seg'', r2⟩ := ih t (by omega) (by omega) pc' (by simpa using seg')
      exact ⟨s', pc'', seg'', (r1.trans r2).cast (by ring) (by ring)⟩

@[simp] theorem br_58 : pcOf 58 + signExtend13 8#13 = pcOf 60 := by decide
@[simp] theorem jal_63 : pcOf 63 + signExtend21 796#21 = pcOf 262 := by decide
def fPath : List Nat := [57, 58, 60, 61, 62, 63]

set_option maxHeartbeats 4000000 in
theorem front_all (k b base : Nat) (P : List Byte) (s1 s : MachineState)
    (inv : Top k b base P s1 (483*k) s) (hb : 0 < b)
    (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36) (src : Unpacked k b base P s1) :
    ∃ s', Top k b base P s1 (bodyLen k b) s' ∧ Runs s s' (7 + 62*b) (10 + 62*b) := by
  have fits' := fits
  unfold capacityBytes at fits'
  have hB : bodyLen k b = 483*k + 29*b := by unfold bodyLen count; ring
  have hl : 483*k < bodyLen k b := by omega
  have s0 : ProofCodec.packedSource k (483*k) = 498*k := by
    have := src_front k 0 0 (by omega); simpa using this
  have q0 : recs k (483*k) = 0 := by unfold recs; split_ifs <;> omega
  have x25 : s.getReg .x25 = BitVec.ofNat 64 (base + 498*k) := by rw [inv.x25 hl, s0]
  have x30 : s.getReg .x30 = 0#64 := by rw [inv.x30 hl, q0]
  have ne1 : BitVec.ofNat 64 (base + 483*k) ≠ BitVec.ofNat 64 (base + bodyLen k b) := by
    rw [Ne, w_inj _ _ (by omega) (by omega)]; omega
  have d29 : (base + bodyLen k b - (base + 483*k)) / 29 = b := by rw [hB]; omega
  have okA : PathOK s fPath := by
    simp (disch := omega) [PathOK, fPath, execInstrBr, inv.pc, inv.x22, inv.x29, ne1, x30, ordinaryInstr,
      memoryArgumentsValid, memAccess]
    all_goals decide
  have rA := (runs_path _ s okA).cast (s2 := 6) (c2 := 9) rfl (by decide)
  have segA : SegAt k b base P s1 (483*k + 29*(b - b)) (498*k + 30*(b - b)) b 0 (run s fPath) := by
    simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
    refine ⟨inv.regs.keep _ (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [run_keeps _ _ _ (by decide)]; exact inv.x22
    · rw [run_keeps _ _ _ (by decide)]; exact x25
    · simp (disch := omega) [run, fPath, execInstrBr, inv.pc, inv.x22, inv.x29, ne1, x30, w_sub, w_divu]
      congr 1 <;> omega
    · rw [run_keeps _ _ _ (by decide)]; exact inv.x29
    · rw [run_keeps _ _ _ (by decide)]; exact x30
    · intro a; rw [getByte_of_mem (run_mem fPath s (by decide)), inv.mem]
  have pcA : (run s fPath).pc = pcOf 262 := by
    simp [run, fPath, execInstrBr, inv.pc, inv.x22, inv.x29, ne1, x30]
    all_goals decide
  obtain ⟨s2, pc2, seg2, r2⟩ := front_seg k b base P s1 fits room src b (run s fPath) hb le_rfl pcA segA
  have okE : PathOK s2 [324] := by
    simp [PathOK, execInstrBr, pc2, ordinaryInstr, memoryArgumentsValid, memAccess]
    all_goals decide
  have rE := (runs_path _ s2 okE).cast (s2 := 1) (c2 := 1) rfl (by decide)
  have pcE : (run s2 [324]).pc = pcOf 57 := by simp [run, execInstrBr, pc2]; all_goals decide
  have keepE := keeps_all s2 [324] (by intro r hr; cases r <;> first | exact absurd rfl hr | decide)
  have memE := run_mem [324] s2 (by decide)
  refine ⟨run s2 [324], ⟨seg2.regs.of_keep (fun r _ => keepE r), pcE, ?_, (keepE _).trans seg2.x29, le_rfl,
    fun h => absurd h (Nat.lt_irrefl _), fun h => absurd h (Nat.lt_irrefl _), fun a => ?_⟩,
    ((rA.trans r2).trans rE).cast (by ring) (by ring)⟩
  · rw [keepE, seg2.x22, hB]
  · rw [getByte_of_mem memE, seg2.mem, hB]

def initPath (k : Nat) : List Nat := if 0 < k then [48, 49, 50, 51, 52, 53, 54]
  else [48, 49, 50, 51, 52, 53, 54, 55, 56]

set_option maxHeartbeats 1600000 in
theorem init_top (k b base : Nat) (P : List Byte) (s1 s : MachineState)
    (inv : PackBody k b base P s1 0 s) (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36) :
    PathOK s (initPath k) ∧ Top k b base P s1 0 (run s (initPath k)) := by
  have regs := inv.regs
  have fits' := fits
  unfold capacityBytes at fits'
  have hb : bodyLen k b + base < 2^64 := by unfold bodyLen count; omega
  have mem0 : ∀ a : Word, (run s (initPath k)).getByte a = s1.getByte a := by
    intro a
    rw [getByte_of_mem (run_mem _ s (by unfold initPath; split_ifs <;> decide)), inv.mem, if_neg (by omega)]
  have s0 : ProofCodec.packedSource k 0 = 0 := by unfold ProofCodec.packedSource; split_ifs <;> omega
  by_cases hk : 0 < k
  · have ne : BitVec.ofNat 64 k ≠ 0#64 := by
      intro e; have := congrArg BitVec.toNat e; simp at this; omega
    have q0 : recs k 0 = k := by unfold recs; split_ifs <;> omega
    rw [show initPath k = [48, 49, 50, 51, 52, 53, 54] by simp [initPath, hk]] at mem0 ⊢
    constructor
    · simp [PathOK, execInstrBr, inv.pc, regs.x16, ne, ordinaryInstr, memoryArgumentsValid, memAccess]
    · refine ⟨regs.keep _ (by decide), ?_, ?_, ?_, by omega, fun _ => ?_, fun _ => ?_, ?_⟩
      · simp [run, execInstrBr, inv.pc, regs.x16, ne]
      · simp [run, execInstrBr, inv.pc, regs.x16, ne, regs.x20]
      · simp [run, execInstrBr, inv.pc, regs.x16, ne, regs.x20, regs.x27, w_add, Nat.add_comm]
      · simp [run, execInstrBr, inv.pc, regs.x16, ne, regs.x20, s0]
      · simp [run, execInstrBr, inv.pc, regs.x16, ne, q0]
      · intro a; rw [mem0]; simp
  · have k0 : k = 0 := by omega
    subst k0
    have q0 : recs 0 0 = 0 := by unfold recs; split_ifs <;> omega
    rw [show initPath 0 = [48, 49, 50, 51, 52, 53, 54, 55, 56] by simp [initPath]] at mem0 ⊢
    constructor
    · simp [PathOK, execInstrBr, inv.pc, regs.x16, ordinaryInstr, memoryArgumentsValid, memAccess]
    · refine ⟨regs.keep _ (by decide), ?_, ?_, ?_, by omega, fun _ => ?_, fun _ => ?_, ?_⟩
      · simp [run, execInstrBr, inv.pc, regs.x16]
      · simp [run, execInstrBr, inv.pc, regs.x16, regs.x20]
      · simp [run, execInstrBr, inv.pc, regs.x16, regs.x20, regs.x27, w_add, Nat.add_comm]
      · simp [run, execInstrBr, inv.pc, regs.x16, regs.x20, s0]
      · simp [run, execInstrBr, inv.pc, regs.x16, q0]
      · intro a; rw [mem0]; simp

theorem pack_loop (k b base : Nat) (P : List Byte) (s1 s : MachineState)
    (inv : PackBody k b base P s1 0 s) (src : Unpacked k b base P s1)
    (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36) (b8 : base % 8 = 0) :
    ∃ s', Body k b base P s1 (bodyLen k b) s' ∧ Runs s s' (packLoopSteps k b) (packLoopCost k b) := by
  obtain ⟨ok, t0⟩ := init_top k b base P s1 s inv fits room
  have r0 := runs_path _ s ok
  have c7 : pathCycles [48, 49, 50, 51, 52, 53, 54] = 7 := by decide
  have c9 : pathCycles [48, 49, 50, 51, 52, 53, 54, 55, 56] = 9 := by decide
  obtain ⟨s2, t2, r2⟩ : ∃ s2, Top k b base P s1 (483*k) s2 ∧
      Runs s s2 (if 0 < k then 10 + cycSum k else 9) (if 0 < k then 10 + cycSum k else 9) := by
    by_cases hk : 0 < k
    · obtain ⟨sa, ia, ra⟩ := rec_entry k b base P s1 _ hk t0 fits room
      obtain ⟨sb, tb, rb⟩ := rec_loop k b base P s1 sa hk b8 fits room src ia
      refine ⟨sb, tb, ((r0.trans ra).trans rb).cast ?_ ?_⟩
      · simp [initPath, hk] <;> omega
      · simp [initPath, hk, c7] <;> omega
    · have k0 : k = 0 := by omega
      subst k0
      refine ⟨_, by simpa using t0, r0.cast ?_ ?_⟩
      · simp [initPath]
      · simp [initPath, c9]
  obtain ⟨s3, t3, r3⟩ : ∃ s3, Top k b base P s1 (bodyLen k b) s3 ∧
      Runs s2 s3 (if 0 < b then 7 + 62*b else 0) (if 0 < b then 10 + 62*b else 0) := by
    by_cases hb : 0 < b
    · obtain ⟨s3, t3, r3⟩ := front_all k b base P s1 s2 t2 hb fits room src
      exact ⟨s3, t3, r3.cast (by rw [if_pos hb]) (by rw [if_pos hb])⟩
    · have b0 : b = 0 := by omega
      subst b0
      have e : bodyLen k 0 = 483*k := by unfold bodyLen count; ring
      exact ⟨s2, by rw [e]; exact t2, (Runs.refl s2).cast (by simp) (by simp)⟩
  refine ⟨s3, ⟨t3.regs, t3.pc, t3.x22, t3.x29, t3.bound, fun h => absurd h (Nat.lt_irrefl _), t3.mem⟩,
    (r2.trans r3).cast ?_ ?_⟩
  · unfold packLoopSteps; rfl
  · unfold packLoopCost; rfl


/-! ### Record gather (ppk). Word 18 jumps to packer index 325 once, with `j = 0`: `x25 = base` and
`x24 = scratch`. Every record then moves its fifteen six-bit remainders with `lbu`/`andi`/`sb` triples (indices
327..371), advances `x25` by 498 and `x24`, `x22` by 15, and loops while `x22 < 15 k` (index 375). Index 376
returns to word 14 with `j = 15 k`. -/

@[simp] theorem jal_18 : pcOf 18 + signExtend21 1228#21 = pcOf 325 := by decide
@[simp] theorem instrAt_325 : instrAt 325 = .ADD .x25 .x20 .x0 := rfl
@[simp] theorem instrAt_326 : instrAt 326 = .ADD .x24 .x18 .x0 := rfl
@[simp] theorem instrAt_372 : instrAt 372 = .ADDI .x25 .x25 498 := rfl
@[simp] theorem instrAt_373 : instrAt 373 = .ADDI .x24 .x24 15 := rfl
@[simp] theorem instrAt_374 : instrAt 374 = .ADDI .x22 .x22 15 := rfl
@[simp] theorem instrAt_375 : instrAt 375 = .BLTU .x22 .x9 8000 := rfl
@[simp] theorem br_375 : pcOf 375 + signExtend13 8000#13 = pcOf 327 := by decide
@[simp] theorem instrAt_376 : instrAt 376 = .JAL .x0 2095704 := rfl
@[simp] theorem jal_376 : pcOf 376 + signExtend21 2095704#21 = pcOf 14 := by decide

theorem gtrip_code : ∀ d < 15, instrAt (327 + 3*d) = .LBU .x23 .x25 (BitVec.ofNat 12 (77 + 30*d)) ∧
    instrAt (327 + 3*d + 1) = .ANDI .x23 .x23 63 ∧
    instrAt (327 + 3*d + 2) = .SB .x24 .x23 (BitVec.ofNat 12 d) := by decide

theorem sext_rec : ∀ d : Fin 15, signExtend12 (BitVec.ofNat 12 (77 + 30*d.val)) = BitVec.ofNat 64 (77 + 30*d.val) := by
  decide

theorem sext_d : ∀ d : Fin 15, signExtend12 (BitVec.ofNat 12 d.val) = BitVec.ofNat 64 d.val := by decide

/-- Inside the record gather of record `r`: `d` remainders of it are in the scratch area. -/
structure Gathering (k b base : Nat) (P : List Byte) (s0 : MachineState) (r d : Nat) (s : MachineState) : Prop where
  regs : GatherRegs k b base s
  x22 : s.getReg .x22 = BitVec.ofNat 64 (15*r)
  x24 : s.getReg .x24 = BitVec.ofNat 64 (scratch base + 15*r)
  x25 : s.getReg .x25 = BitVec.ofNat 64 (base + 498*r)
  mem : ∀ a : Word, s.getByte a =
    if scratch base ≤ a.toNat ∧ a.toNat < scratch base + (15*r + d) then gathered P k b (a.toNat - scratch base)
    else s0.getByte a

theorem GatherRegs.of_keep {k b base : Nat} {s u : MachineState} (regs : GatherRegs k b base s)
    (h : ∀ r, r ≠ .x23 → u.getReg r = s.getReg r) : GatherRegs k b base u :=
  ⟨⟨(h _ (by decide)).trans regs.x5, (h _ (by decide)).trans regs.x10, (h _ (by decide)).trans regs.x16,
    (h _ (by decide)).trans regs.x20⟩, (h _ (by decide)).trans regs.x7, (h _ (by decide)).trans regs.x8,
    (h _ (by decide)).trans regs.x9, (h _ (by decide)).trans regs.x18, (h _ (by decide)).trans regs.x19⟩

theorem gathered_rec (P : List Byte) (k b r d : Nat) (hr : r < k) (hd : d < 15) :
    gathered P k b (15*r + d) = BitVec.ofNat 8 ((P.getD (498*r + 77 + 30*d) 0).toNat % 64) := by
  have h1 : (15*r + d)/15 = r := by omega
  have h2 : (15*r + d)%15 = d := by omega
  unfold gathered ProofCodec.remainderBits ProofCodec.unpackedDigest
  rw [if_pos (by unfold count; omega), if_pos (by omega), h1, h2,
    show 498*r + 48 + 30*d + 29 = 498*r + 77 + 30*d by omega]

theorem gand63 (v : Byte) : v.zeroExtend 64 &&& signExtend12 (63 : BitVec 12) = BitVec.ofNat 64 (v.toNat % 64) := by
  rw [show signExtend12 (63 : BitVec 12) = 63#64 by decide]
  exact byte_and63 v

theorem gtrunc (n : Nat) : (BitVec.ofNat 64 n).truncate 8 = BitVec.ofNat 8 n := truncate_w n

set_option maxHeartbeats 1600000 in
theorem gather_triple (k b base : Nat) (P : List Byte) (s0 t : MachineState) (r d : Nat)
    (hr : r < k) (hd : d < 15) (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36)
    (src : Source k b base P s0) (pc : t.pc = pcOf (327 + 3*d)) (g : Gathering k b base P s0 r d t) :
    PathOK t [327 + 3*d, 327 + 3*d + 1, 327 + 3*d + 2] ∧
      (run t [327 + 3*d, 327 + 3*d + 1, 327 + 3*d + 2]).pc = pcOf (327 + 3*(d+1)) ∧
      Gathering k b base P s0 r (d+1) (run t [327 + 3*d, 327 + 3*d + 1, 327 + 3*d + 2]) := by
  obtain ⟨ld, an, st⟩ := gtrip_code d hd
  have fits' := fits
  unfold capacityBytes at fits'
  have e1 : base + 498*r + (77 + 30*d) < 2^64 := by omega
  have e2 : scratch base + (15*r + d) < 2^64 := by unfold scratch; omega
  have a1 : t.getReg .x25 + signExtend12 (BitVec.ofNat 12 (77 + 30*d)) =
      BitVec.ofNat 64 (base + 498*r + (77 + 30*d)) := by
    rw [g.x25, sext_rec ⟨d, hd⟩, w_add]
  have rd : t.getByte (BitVec.ofNat 64 (base + 498*r + (77 + 30*d))) = P.getD (498*r + 77 + 30*d) 0 := by
    rw [g.mem, toNat_w _ e1, if_neg (by unfold scratch; omega), src _ (by rw [toNat_w _ e1]; omega)
      (by rw [toNat_w _ e1]; omega), toNat_w _ e1]
    congr 1; omega
  let t1 := execInstrBr t (.LBU .x23 .x25 (BitVec.ofNat 12 (77 + 30*d)))
  have t1def : t1 = (t.setReg .x23 ((t.getByte (BitVec.ofNat 64 (base + 498*r + (77 + 30*d)))).zeroExtend 64)).setPC
      (t.pc + 4) := by
    simp only [t1, execInstrBr, a1]
  have t1r : ∀ q, q ≠ .x23 → t1.getReg q = t.getReg q := by
    intro q hq; rw [t1def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hq)]
  have t1_23 : t1.getReg .x23 = (P.getD (498*r + 77 + 30*d) 0).zeroExtend 64 := by
    rw [t1def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), rd]
  have t1m : t1.mem = t.mem := by rw [t1def]; rfl
  have t1pc : t1.pc = pcOf (327 + 3*d + 1) := by rw [t1def]; change t.pc + 4 = _; rw [pc, pcOf_add4]
  let t2 := execInstrBr t1 (.ANDI .x23 .x23 63)
  have t2def : t2 = (t1.setReg .x23 (t1.getReg .x23 &&& signExtend12 63)).setPC (t1.pc + 4) := by
    simp only [t2, execInstrBr]
  have t2r : ∀ q, q ≠ .x23 → t2.getReg q = t.getReg q := by
    intro q hq
    rw [t2def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hq), t1r q hq]
  have t2_23 : t2.getReg .x23 = BitVec.ofNat 64 ((P.getD (498*r + 77 + 30*d) 0).toNat % 64) := by
    rw [t2def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), t1_23, gand63]
  have t2m : t2.mem = t.mem := by rw [t2def]; exact t1m
  have t2pc : t2.pc = pcOf (327 + 3*d + 2) := by rw [t2def]; change t1.pc + 4 = _; rw [t1pc, pcOf_add4]
  have b2 : t2.getReg .x24 + signExtend12 (BitVec.ofNat 12 d) = BitVec.ofNat 64 (scratch base + (15*r + d)) := by
    rw [t2r _ (by decide), g.x24, sext_d ⟨d, hd⟩, w_add, Nat.add_assoc]
  let t3 := execInstrBr t2 (.SB .x24 .x23 (BitVec.ofNat 12 d))
  have t3def : t3 = (t2.setByte (BitVec.ofNat 64 (scratch base + (15*r + d)))
      (BitVec.ofNat 8 ((P.getD (498*r + 77 + 30*d) 0).toNat % 64))).setPC (t2.pc + 4) := by
    simp only [t3, execInstrBr, b2, t2_23, gtrunc]
  have runEq : run t [327 + 3*d, 327 + 3*d + 1, 327 + 3*d + 2] = t3 := by
    simp only [run, List.foldl_cons, List.foldl_nil, ld, an, st]; rfl
  have va : accessValid (BitVec.ofNat 64 (base + 498*r + (77 + 30*d))) 1 = true := by
    apply accessValid_of; rw [toNat_w _ e1]; omega
  have vb : accessValid (BitVec.ofNat 64 (scratch base + (15*r + d))) 1 = true := by
    apply accessValid_of; rw [toNat_w _ e2]; unfold scratch; omega
  refine ⟨⟨Or.inr ⟨by omega, by omega⟩, pc, by rw [ld]; rfl, ?_, Or.inr ⟨by omega, by omega⟩, ?_, by rw [an]; rfl,
    ?_, Or.inr ⟨by omega, by omega⟩, ?_, by rw [st]; rfl, ?_, trivial⟩, ?_, ?_⟩
  · rw [ld]; simp only [memoryArgumentsValid, memAccess, a1, va]
  · rw [ld]; exact t1pc
  · rw [ld, an]; rfl
  · rw [ld, an]; exact t2pc
  · rw [ld, an, st]; change memoryArgumentsValid t2 _ = true
    simp only [memoryArgumentsValid, memAccess, b2, vb]
  · rw [runEq, t3def]; change t2.pc + 4 = _; rw [t2pc, pcOf_add4, show 327 + 3*d + 2 + 1 = 327 + 3*(d+1) by ring]
  · have keep : ∀ q, q ≠ .x23 → (run t [327 + 3*d, 327 + 3*d + 1, 327 + 3*d + 2]).getReg q = t.getReg q := by
      intro q hq; rw [runEq, t3def, MachineState.getReg_setPC, getReg_setByte, t2r q hq]
    refine ⟨g.regs.of_keep keep, (keep _ (by decide)).trans g.x22, (keep _ (by decide)).trans g.x24,
      (keep _ (by decide)).trans g.x25, ?_⟩
    have st' := extend_region t3 t (scratch base) (15*r + d) (gathered P k b) s0.getByte
      (BitVec.ofNat 8 ((P.getD (498*r + 77 + 30*d) 0).toNat % 64)) e2 g.mem ?_ (gathered_rec P k b r d hr hd).symm
    · intro a; rw [runEq, st' a, Nat.add_assoc]
    · intro a
      rw [t3def]
      change (t2.setByte _ _).getByte a = _
      rw [set_byte_read, getByte_of_mem t2m]

def trips : Nat → List Nat
  | 0 => []
  | n + 1 => trips n ++ [327 + 3*n, 327 + 3*n + 1, 327 + 3*n + 2]

theorem trips_succ (n : Nat) : trips (n+1) = trips n ++ [327 + 3*n, 327 + 3*n + 1, 327 + 3*n + 2] := rfl

theorem trips_run (k b base : Nat) (P : List Byte) (s0 : MachineState) (r : Nat) (hr : r < k)
    (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36) (src : Source k b base P s0)
    (s : MachineState) (pc : s.pc = pcOf 327) (g : Gathering k b base P s0 r 0 s) :
    ∀ n ≤ 15, PathOK s (trips n) ∧ (run s (trips n)).pc = pcOf (327 + 3*n) ∧
      Gathering k b base P s0 r n (run s (trips n)) := by
  intro n
  induction n with
  | zero => intro _; exact ⟨trivial, pc, g⟩
  | succ n ih =>
    intro hn
    obtain ⟨ok, npc, ng⟩ := ih (by omega)
    obtain ⟨ok2, pc2, g2⟩ := gather_triple k b base P s0 (run s (trips n)) r n hr (by omega) fits room src npc ng
    rw [trips_succ, path_append, run_append]
    exact ⟨⟨ok, ok2⟩, pc2, g2⟩

theorem trips_len : (trips 15).length = 45 := by decide
theorem trips_cycles : pathCycles (trips 15) = 45 := by decide

def gEntry : List Nat := [14, 15, 16, 17, 18, 325, 326]
def gLoop : List Nat := [372, 373, 374, 375]

set_option maxHeartbeats 4000000 in
theorem gather_entry (k b base : Nat) (P : List Byte) (s0 s : MachineState) (r : Nat)
    (inv : Gather k b base P s0 (15*r) s) (hr : r < k) (h0 : r = 0)
    (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36) :
    PathOK s gEntry ∧ (run s gEntry).pc = pcOf 327 ∧ Gathering k b base P s0 r 0 (run s gEntry) := by
  have fits' := fits
  unfold capacityBytes at fits'
  have regs := inv.regs
  have j1 : 15*r < count k b := by unfold count; omega
  have hr' : 15*r < 15*k := by omega
  have c2 := ult_ofNat (15*r) (count k b) (by omega) (by unfold count; omega)
  have c3 := ult_ofNat (15*r) (15*k) (by omega) (by omega)
  have ne1 : BitVec.ofNat 64 (15*r) ≠ BitVec.ofNat 64 (rounded k b) := by
    rw [Ne, w_inj _ _ (by omega) (by unfold rounded count; omega)]; unfold rounded count; omega
  refine ⟨?_, ?_, ⟨regs.keep _ (by decide), ?_, ?_, ?_, ?_⟩⟩
  · simp (disch := omega) [PathOK, gEntry, execInstrBr, inv.pc, inv.x22, regs.x19, regs.x8, regs.x9,
      regs.x20, regs.x18, c2, c3, ne1, ordinaryInstr, memoryArgumentsValid, memAccess, j1, hr']
  · simp [run, gEntry, execInstrBr, inv.pc, inv.x22, regs.x19, regs.x8, regs.x9, c2, c3, ne1, j1, hr']
  · rw [run_keeps _ _ _ (by decide)]; exact inv.x22
  · simp (disch := omega) [run, gEntry, execInstrBr, inv.pc, inv.x22, regs.x19, regs.x8, regs.x9, regs.x18,
      regs.x20, c2, c3, ne1, j1, hr'] <;> simp [h0]
  · simp (disch := omega) [run, gEntry, execInstrBr, inv.pc, inv.x22, regs.x19, regs.x8, regs.x9, regs.x18,
      regs.x20, c2, c3, ne1, j1, hr'] <;> simp [h0]
  · intro a; rw [getByte_of_mem (run_mem gEntry s (by decide)), inv.mem]; simp

set_option maxHeartbeats 4000000 in
theorem gather_rec_step (k b base : Nat) (P : List Byte) (s0 s : MachineState) (r : Nat) (hr : r < k)
    (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36) (src : Source k b base P s0)
    (pc : s.pc = pcOf 327) (g : Gathering k b base P s0 r 0 s) :
    ∃ s', s'.pc = (if r + 1 < k then pcOf 327 else pcOf 376) ∧ Gathering k b base P s0 (r+1) 0 s' ∧
      Runs s s' 49 49 := by
  have fits' := fits
  unfold capacityBytes at fits'
  obtain ⟨okB, pcB, gB⟩ := trips_run k b base P s0 r hr fits room src s pc g 15 le_rfl
  have rB := (runs_path _ s okB).cast (s2 := 45) (c2 := 45) trips_len trips_cycles
  generalize run s (trips 15) = u at pcB gB rB
  have pcU : u.pc = pcOf 372 := pcB
  have regs := gB.regs
  have c9 := ult_ofNat (15*r + 15) (15*k) (by omega) (by omega)
  have okC : PathOK u gLoop := by
    simp [PathOK, gLoop, execInstrBr, pcU, gB.x22, gB.x24, gB.x25, regs.x9, w_add, c9, ordinaryInstr,
      memoryArgumentsValid, memAccess]
    all_goals decide
  have rC := (runs_path _ u okC).cast (s2 := 4) (c2 := 4) rfl (by decide)
  have memL : ∀ a : Word, (run u gLoop).getByte a =
      if scratch base ≤ a.toNat ∧ a.toNat < scratch base + (15*(r+1) + 0) then gathered P k b (a.toNat - scratch base)
      else s0.getByte a := by
    intro a
    rw [getByte_of_mem (run_mem gLoop u (by decide)), gB.mem, show 15*r + 15 = 15*(r+1) + 0 by ring]
  by_cases h : r + 1 < k
  · have h' : 15*r + 15 < 15*k := by omega
    refine ⟨run u gLoop, ?_, ⟨regs.keep _ (by decide), ?_, ?_, ?_, memL⟩, (rB.trans rC).cast rfl rfl⟩
    · rw [if_pos h]
      simp [run, gLoop, execInstrBr, pcU, gB.x22, regs.x9, w_add, c9, h']
    · simp [run, gLoop, execInstrBr, pcU, gB.x22, regs.x9, w_add, c9, h'] <;> ring_nf
    · simp [run, gLoop, execInstrBr, pcU, gB.x22, gB.x24, regs.x9, w_add, c9, h'] <;> ring_nf
    · simp [run, gLoop, execInstrBr, pcU, gB.x22, gB.x25, regs.x9, w_add, c9, h'] <;> ring_nf
  · have h' : ¬ 15*r + 15 < 15*k := by omega
    refine ⟨run u gLoop, ?_, ⟨regs.keep _ (by decide), ?_, ?_, ?_, memL⟩, (rB.trans rC).cast rfl rfl⟩
    · rw [if_neg h]
      simp [run, gLoop, execInstrBr, pcU, gB.x22, regs.x9, w_add, c9, h']
    · simp [run, gLoop, execInstrBr, pcU, gB.x22, regs.x9, w_add, c9, h'] <;> ring_nf
    · simp [run, gLoop, execInstrBr, pcU, gB.x22, gB.x24, regs.x9, w_add, c9, h'] <;> ring_nf
    · simp [run, gLoop, execInstrBr, pcU, gB.x22, gB.x25, regs.x9, w_add, c9, h'] <;> ring_nf

theorem gather_recs (k b base : Nat) (P : List Byte) (s0 s : MachineState) (hk : 0 < k)
    (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36) (src : Source k b base P s0)
    (pc : s.pc = pcOf 327) (g : Gathering k b base P s0 0 0 s) :
    ∀ r ≤ k, ∃ s', s'.pc = (if r < k then pcOf 327 else pcOf 376) ∧ Gathering k b base P s0 r 0 s' ∧
      Runs s s' (49*r) (49*r) := by
  intro r
  induction r with
  | zero => intro _; exact ⟨s, by rw [if_pos hk]; exact pc, g, (Runs.refl s).cast (by simp) (by simp)⟩
  | succ r ih =>
    intro hr
    obtain ⟨s', pc', g', r'⟩ := ih (by omega)
    rw [if_pos (by omega)] at pc'
    obtain ⟨s'', pc'', g'', r''⟩ := gather_rec_step k b base P s0 s' r (by omega) fits room src pc' g'
    exact ⟨s'', pc'', g'', (r'.trans r'').cast (by ring) (by ring)⟩

set_option maxHeartbeats 4000000 in
theorem gather_block (k b base : Nat) (P : List Byte) (s0 s : MachineState)
    (inv : Gather k b base P s0 0 s) (src : Source k b base P s0) (hk : 0 < k)
    (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36) :
    ∃ s', Gather k b base P s0 (15*k) s' ∧ Runs s s' (49*k + 8) (49*k + 8) := by
  have fits' := fits
  unfold capacityBytes at fits'
  obtain ⟨okA, pcA, gA⟩ := gather_entry k b base P s0 s 0 (by simpa using inv) hk rfl fits room
  have rA := (runs_path _ s okA).cast (s2 := 7) (c2 := 7) rfl (by decide)
  obtain ⟨s2, pc2, g2, r2⟩ := gather_recs k b base P s0 _ hk fits room src pcA gA k le_rfl
  rw [if_neg (Nat.lt_irrefl k)] at pc2
  have okC : PathOK s2 [376] := by
    simp [PathOK, execInstrBr, pc2, ordinaryInstr, memoryArgumentsValid, memAccess]
  have rC := (runs_path _ s2 okC).cast (s2 := 1) (c2 := 1) rfl (by decide)
  refine ⟨run s2 [376], ⟨g2.regs.keep _ (by decide), ?_, ?_, by unfold rounded count; omega, ?_⟩,
    ((rA.trans r2).trans rC).cast (by omega) (by omega)⟩
  · simp [run, execInstrBr, pc2]
  · rw [run_keeps _ _ _ (by decide)]; exact g2.x22
  · intro a; rw [getByte_of_mem (run_mem [376] s2 (by decide)), g2.mem, Nat.add_zero]

/-- Footer digests and padding (`15 k ≤ j`). -/
theorem gather_iter (k b base : Nat) (P : List Byte) (s0 s : MachineState) (j : Nat)
    (inv : Gather k b base P s0 j s) (src : Source k b base P s0) (hj : j < rounded k b) (hd : 15*k ≤ j)
    (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36) :
    ∃ s', Gather k b base P s0 (j + 1) s' ∧
      Runs s s' (if j < count k b then 17 else 7) (if j < count k b then 23 else 7) := by
  have mem0 (ts : List Nat) (h : (ts.all fun t => loadsOnly (instrAt t)) = true) (a : Word) :
      (run s ts).getByte a = _ := (getByte_of_mem (run_mem ts s h) a).trans (inv.mem a)
  have finish (head : List Nat) (v : Nat) (hh : (head.all fun t => loadsOnly (instrAt t)) = true)
      (keep : ([.x5, .x10, .x16, .x20, .x7, .x8, .x9, .x18, .x19] : List Reg).all
        (fun r => !writesAny head r) = true) (k22 : writesAny head .x22 = false)
      (ok : PathOK s head) (pc : (run s head).pc = pcOf 38)
      (x23 : (run s head).getReg .x23 = BitVec.ofNat 64 v) (hv : gathered P k b j = BitVec.ofNat 8 v) :
      PathOK s (head ++ [38, 39, 40, 41]) ∧
        Gather k b base P s0 (j + 1) (run s (head ++ [38, 39, 40, 41])) := by
    have st := gather_store k b base P s0 (run s head) j v (inv.regs.keep head keep) pc
      ((run_keeps _ head s k22).trans inv.x22) x23 hj fits room (mem0 head hh) hv
    rw [path_append, run_append]
    exact ⟨⟨ok, st.1⟩, st.2⟩
  by_cases hn : j < count k b
  · obtain ⟨ok, pc, x23⟩ := gather_footer k b base P s0 s j inv src hn hd fits room
    have := finish pathB _ (by decide) (by decide) (by decide) ok pc x23
      (by rw [gathered, if_pos hn])
    refine ⟨_, this.2, (runs_path _ s this.1).cast ?_ ?_⟩
    · rw [if_pos hn]; rfl
    · rw [if_pos hn]; decide
  · obtain ⟨ok, pc, x23⟩ := gather_pad k b base P s0 s j inv hj (by omega) fits
    have := finish pathC _ (by decide) (by decide) (by decide) ok pc x23
      (by rw [gathered, if_neg hn]; rfl)
    refine ⟨_, this.2, (runs_path _ s this.1).cast ?_ ?_⟩
    · rw [if_neg hn]; rfl
    · rw [if_neg hn]; decide

def gRec (k : Nat) : Nat := if 0 < k then 49*k + 8 else 0
def fSteps (b i : Nat) : Nat := if i < b then 17 else 7
def fCycles (b i : Nat) : Nat := if i < b then 23 else 7

theorem fsteps_sum (b N : Nat) : ∑ i ∈ Finset.range N, fSteps b i = 17 * min N b + 7 * (N - min N b) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; unfold fSteps; split_ifs <;> omega

theorem fcycles_sum (b N : Nat) : ∑ i ∈ Finset.range N, fCycles b i = 23 * min N b + 7 * (N - min N b) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; unfold fCycles; split_ifs <;> omega

theorem gather_loop (k b base : Nat) (P : List Byte) (s0 s : MachineState)
    (inv : Gather k b base P s0 0 s) (src : Source k b base P s0)
    (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36) :
    ∃ s', Gather k b base P s0 (rounded k b) s' ∧
      Runs s s' (gRec k + 17*b + 7*(rounded k b - count k b)) (gRec k + 23*b + 7*(rounded k b - count k b)) := by
  have hN : 15*k + b ≤ rounded k b := by unfold rounded count; omega
  obtain ⟨s1, g1, r1⟩ : ∃ s1, Gather k b base P s0 (15*k) s1 ∧ Runs s s1 (gRec k) (gRec k) := by
    by_cases hk : 0 < k
    · obtain ⟨s1, g1, r1⟩ := gather_block k b base P s0 s inv src hk fits room
      exact ⟨s1, g1, r1.cast (by unfold gRec; rw [if_pos hk]) (by unfold gRec; rw [if_pos hk])⟩
    · have k0 : k = 0 := by omega
      subst k0
      exact ⟨s, by simpa using inv, (Runs.refl s).cast (by simp [gRec]) (by simp [gRec])⟩
  obtain ⟨s', inv', run⟩ := runs_loop (fun i s => Gather k b base P s0 (15*k + i) s) (rounded k b - 15*k)
    (fSteps b) (fCycles b)
    (fun i hi s inv => by
      obtain ⟨s', g', r'⟩ := gather_iter k b base P s0 s (15*k + i) inv src (by omega) (by omega) fits room
      refine ⟨s', g', r'.cast ?_ ?_⟩
      · unfold fSteps count; split_ifs <;> omega
      · unfold fCycles count; split_ifs <;> omega)
    (rounded k b - 15*k) 0 s1 (by omega) (by simpa using g1)
  have pend : 15*k + (rounded k b - 15*k) = rounded k b := by omega
  rw [pend] at inv'
  refine ⟨s', inv', (r1.trans run).cast ?_ ?_⟩
  · rw [← Finset.range_eq_Ico, fsteps_sum]; unfold rounded count at *; omega
  · rw [← Finset.range_eq_Ico, fcycles_sum]; unfold rounded count at *; omega


/-! ### Remainder loop: four six-bit remainders become three bytes. -/

theorem extend_fn (F G : Word → Byte) (lo i : Nat) (f : Nat → Byte) (old : Word → Byte)
    (v : Byte) (fit : lo + i < 2^64)
    (hs : ∀ a, G a = if lo ≤ a.toNat ∧ a.toNat < lo + i then f (a.toNat - lo) else old a)
    (hs' : ∀ a, F a = if a = BitVec.ofNat 64 (lo + i) then v else G a)
    (hv : v = f i) :
    ∀ a, F a = if lo ≤ a.toNat ∧ a.toNat < lo + (i + 1) then f (a.toNat - lo) else old a := by
  intro a
  rw [hs', hs]
  by_cases e : a = BitVec.ofNat 64 (lo + i)
  · have : a.toNat = lo + i := by rw [e, toNat_w _ fit]
    rw [if_pos e, if_pos (by omega), hv, show a.toNat - lo = i by omega]
  · have : a.toNat ≠ lo + i := by
      intro h; apply e; apply BitVec.eq_of_toNat_eq; rw [h, toNat_w _ fit]
    rw [if_neg e]
    by_cases r : lo ≤ a.toNat ∧ a.toNat < lo + i
    · rw [if_pos r, if_pos (by omega)]
    · rw [if_neg r, if_neg (by omega)]

def gbits (P : List Byte) (k b j : Nat) : Nat :=
  if j < count k b then ProofCodec.remainderBits P k j else 0

theorem gbits_lt (P : List Byte) (k b j : Nat) : gbits P k b j < 64 := by
  unfold gbits ProofCodec.remainderBits; split_ifs <;> omega

theorem gathered_setWidth (P : List Byte) (k b j : Nat) :
    (gathered P k b j).setWidth 64 = BitVec.ofNat 64 (gbits P k b j) := by
  apply BitVec.eq_of_toNat_eq
  have := gbits_lt P k b j
  unfold gathered gbits at *
  split_ifs at * <;> simp <;> omega

theorem w_or_mul (a c p : Nat) (s : Nat) (hp : p = 2^s) (ha : a < p) (h1 : a < 2^64) (h2 : c * p < 2^64)
    (h3 : a + c * p < 2^64) :
    BitVec.ofNat 64 a ||| BitVec.ofNat 64 (c * p) = BitVec.ofNat 64 (a + c * p) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, toNat_w _ h1, toNat_w _ h2, toNat_w _ h3]
  subst hp
  rw [Nat.add_comm, Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt ha, Nat.or_comm]

theorem w_or6 (a c : Nat) (ha : a < 64) (h2 : c < 2^58) :
    BitVec.ofNat 64 a ||| BitVec.ofNat 64 (c * 64) = BitVec.ofNat 64 (a + c * 64) :=
  w_or_mul a c 64 6 rfl ha (by omega) (by omega) (by omega)
theorem w_or12 (a c : Nat) (ha : a < 4096) (h2 : c < 2^52) :
    BitVec.ofNat 64 a ||| BitVec.ofNat 64 (c * 4096) = BitVec.ofNat 64 (a + c * 4096) :=
  w_or_mul a c 4096 12 rfl ha (by omega) (by omega) (by omega)
theorem w_or18 (a c : Nat) (ha : a < 262144) (h2 : c < 2^46) :
    BitVec.ofNat 64 a ||| BitVec.ofNat 64 (c * 262144) = BitVec.ofNat 64 (a + c * 262144) :=
  w_or_mul a c 262144 18 rfl ha (by omega) (by omega) (by omega)

structure Remainder (k b base : Nat) (P : List Byte) (s1 : MachineState) (g : Nat) (s : MachineState) : Prop where
  regs : PackRegs k b base s
  pc : s.pc = pcOf 90
  x22 : s.getReg .x22 = BitVec.ofNat 64 (4*g)
  x26 : s.getReg .x26 = BitVec.ofNat 64 (base + (bodyLen k b + 3*g))
  bound : 4*g ≤ rounded k b
  mem : ∀ a : Word, s.getByte a =
    if base ≤ a.toNat ∧ a.toNat < base + (bodyLen k b + 3*g) then
      ProofCodec.packedByte P k (count k b) (a.toNat - base)
    else s1.getByte a

def remA : List Nat := [90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101]

set_option maxHeartbeats 800000 in
theorem rem_word (k b base : Nat) (P : List Byte) (s1 s : MachineState) (g : Nat)
    (inv : Remainder k b base P s1 g s)
    (scr : ∀ j < rounded k b, s1.getByte (BitVec.ofNat 64 (scratch base + j)) = gathered P k b j)
    (hg : 4*g < rounded k b)
    (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36) :
    PathOK s remA ∧ (run s remA).pc = pcOf 102 ∧
      (run s remA).getReg .x23 = BitVec.ofNat 64 (ProofCodec.remainderWord P k (count k b) g) := by
  have hg' := hg
  have fits' := fits
  unfold rounded count at hg'
  unfold capacityBytes at fits'
  have regs := inv.regs
  have ne1 : BitVec.ofNat 64 (4*g) ≠ BitVec.ofNat 64 (rounded k b) := by
    rw [Ne, w_inj _ _ (by omega) (by unfold rounded count; omega)]; omega
  have rd (m : Nat) (hm : m < 4) : s.getByte (BitVec.ofNat 64 (scratch base + 4*g + m)) =
      gathered P k b (4*g + m) := by
    have e : scratch base + 4*g + m < 2^64 := by unfold scratch; omega
    rw [inv.mem, toNat_w _ e, if_neg (by unfold bodyLen scratch count; omega), Nat.add_assoc, scr _ (by unfold rounded count; omega)]
  have rd0 := rd 0 (by omega)
  have rd1 := rd 1 (by omega)
  have rd2 := rd 2 (by omega)
  have rd3 := rd 3 (by omega)
  simp only [Nat.add_zero] at rd0
  refine ⟨?_, ?_, ?_⟩
  · simp (disch := omega) [PathOK, remA, execInstrBr, inv.pc, inv.x22, regs.x19, regs.x18, ne1,
      ordinaryInstr, memoryArgumentsValid, memAccess, w_add]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply accessValid_of <;> rw [toNat_w _ (by unfold scratch; omega)] <;>
      unfold scratch <;> omega
  · simp [run, remA, execInstrBr, inv.pc, inv.x22, regs.x19, ne1]
  · simp (disch := omega) [run, remA, execInstrBr, inv.pc, inv.x22, regs.x19, regs.x18, ne1, w_add,
      rd0, rd1, rd2, rd3, gathered_setWidth, w_shl]
    have h0 := gbits_lt P k b (4*g)
    have h1 := gbits_lt P k b (4*g+1)
    have h2 := gbits_lt P k b (4*g+2)
    have h3 := gbits_lt P k b (4*g+3)
    rw [w_or6 _ _ h0 (by omega), w_or12 _ _ (by omega) (by omega), w_or18 _ _ (by omega) (by omega)]
    congr 1
    simp only [ProofCodec.remainderWord, Finset.sum_range_succ, Finset.sum_range_zero, gbits, Nat.add_zero]
    split_ifs <;> simp <;> omega

theorem packed_rem_byte (P : List Byte) (k b g m : Nat) (hm : m < 3) :
    ProofCodec.packedByte P k (count k b) (bodyLen k b + 3*g + m) =
      BitVec.ofNat 8 (ProofCodec.remainderWord P k (count k b) g / 256^m) := by
  unfold ProofCodec.packedByte
  have e : bodyLen k b = ProofCodec.bodyLength k (count k b) := rfl
  rw [← e, if_neg (by omega), show (bodyLen k b + 3*g + m - bodyLen k b) / 3 = g by omega,
    show (bodyLen k b + 3*g + m - bodyLen k b) % 3 = m by omega]

def remB : List Nat := [102, 103, 104, 105, 106, 107, 108, 109]

set_option maxHeartbeats 800000 in
theorem rem_store (k b base : Nat) (P : List Byte) (s1 u : MachineState) (g W : Nat)
    (regs : PackRegs k b base u) (pc : u.pc = pcOf 102)
    (x22 : u.getReg .x22 = BitVec.ofNat 64 (4*g))
    (x26 : u.getReg .x26 = BitVec.ofNat 64 (base + (bodyLen k b + 3*g)))
    (x23 : u.getReg .x23 = BitVec.ofNat 64 W) (hW : W = ProofCodec.remainderWord P k (count k b) g)
    (hg : 4*g < rounded k b)
    (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36)
    (mem : ∀ a : Word, u.getByte a =
      if base ≤ a.toNat ∧ a.toNat < base + (bodyLen k b + 3*g) then
        ProofCodec.packedByte P k (count k b) (a.toNat - base)
      else s1.getByte a) :
    PathOK u remB ∧ Remainder k b base P s1 (g + 1) (run u remB) := by
  have hg' := hg
  have fits' := fits
  unfold rounded count at hg'
  unfold capacityBytes at fits'
  have hB : bodyLen k b = 48*k + 29*(15*k+b) := rfl
  have hW' : W < 2^24 := by
    rw [hW]
    exact (ProofCodec.remainderWord_digits P k (count k b) g 0 (by omega) (by unfold count; omega)).1
  have fit : base + (bodyLen k b + 3*g) + 3 < 2^64 := by omega
  constructor
  · simp [PathOK, remB, execInstrBr, pc, ordinaryInstr, memoryArgumentsValid, memAccess, x26, w_add]
    refine ⟨?_, ?_, ?_⟩ <;> apply accessValid_of <;> rw [toNat_w _ (by omega)] <;> omega
  · refine ⟨regs.keep _ (by decide), ?_, ?_, ?_, by unfold rounded count; omega, ?_⟩
    · simp [run, remB, execInstrBr, pc]
    · simp [run, remB, execInstrBr, x22, w_add]; exact congrArg _ (by ring)
    · simp [run, remB, execInstrBr, x26, w_add]; exact congrArg _ (by ring)
    · let F0 : Word → Byte := fun a => if a = BitVec.ofNat 64 (base + (bodyLen k b + 3*g)) then
          BitVec.ofNat 8 W else u.getByte a
      let F1 : Word → Byte := fun a => if a = BitVec.ofNat 64 (base + (bodyLen k b + 3*g + 1)) then
          BitVec.ofNat 8 (W / 256) else F0 a
      let F2 : Word → Byte := fun a => if a = BitVec.ofNat 64 (base + (bodyLen k b + 3*g + 2)) then
          BitVec.ofNat 8 (W / 256 / 256) else F1 a
      have m0 := extend_fn F0 u.getByte base (bodyLen k b + 3*g)
        (fun p => ProofCodec.packedByte P k (count k b) p) s1.getByte (BitVec.ofNat 8 W) (by omega) mem
        (fun a => rfl) (by
          rw [show bodyLen k b + 3*g = bodyLen k b + 3*g + 0 from rfl, packed_rem_byte P k b g 0 (by omega), hW]
          simp)
      have m1 := extend_fn F1 F0 base (bodyLen k b + 3*g + 1)
        (fun p => ProofCodec.packedByte P k (count k b) p) s1.getByte (BitVec.ofNat 8 (W / 256)) (by omega) m0
        (fun a => rfl) (by
          rw [packed_rem_byte P k b g 1 (by omega), hW]
          simp)
      have m2 := extend_fn F2 F1 base (bodyLen k b + 3*g + 2)
        (fun p => ProofCodec.packedByte P k (count k b) p) s1.getByte (BitVec.ofNat 8 (W / 256 / 256)) (by omega) m1
        (fun a => rfl) (by
          rw [packed_rem_byte P k b g 2 (by omega), hW, Nat.div_div_eq_div_mul]
          simp)
      intro a
      rw [show bodyLen k b + 3 * (g + 1) = bodyLen k b + 3*g + 2 + 1 by omega, ← m2 a]
      simp (disch := omega) [run, remB, execInstrBr, x26, x23, w_add, w_shr, truncate_w, F2, F1, F0,
        Nat.add_assoc, Nat.div_div_eq_div_mul]

theorem rem_iter (k b base : Nat) (P : List Byte) (s1 s : MachineState) (g : Nat)
    (inv : Remainder k b base P s1 g s)
    (scr : ∀ j < rounded k b, s1.getByte (BitVec.ofNat 64 (scratch base + j)) = gathered P k b j)
    (hg : 4*g < rounded k b)
    (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36) :
    ∃ s', Remainder k b base P s1 (g + 1) s' ∧ Runs s s' 20 20 := by
  obtain ⟨ok, pc, x23⟩ := rem_word k b base P s1 s g inv scr hg fits room
  have st := rem_store k b base P s1 (run s remA) g _ (inv.regs.keep remA (by decide)) pc
    ((run_keeps _ remA s (by decide)).trans inv.x22) ((run_keeps _ remA s (by decide)).trans inv.x26)
    x23 rfl hg fits room (fun a => (getByte_of_mem (run_mem remA s (by decide)) a).trans (inv.mem a))
  rw [← run_append] at st
  have okAll : PathOK s (remA ++ remB) := (path_append _ _ _).2 ⟨ok, st.1⟩
  exact ⟨_, st.2, (runs_path _ s okAll).cast rfl (by decide)⟩

theorem rem_loop (k b base : Nat) (P : List Byte) (s1 s : MachineState)
    (inv : Remainder k b base P s1 0 s)
    (scr : ∀ j < rounded k b, s1.getByte (BitVec.ofNat 64 (scratch base + j)) = gathered P k b j)
    (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36) :
    ∃ s', Remainder k b base P s1 (rounded k b / 4) s' ∧
      Runs s s' (20 * (rounded k b / 4)) (20 * (rounded k b / 4)) := by
  obtain ⟨s', inv', run⟩ := runs_loop (fun g s => Remainder k b base P s1 g s) (rounded k b / 4)
    (fun _ => 20) (fun _ => 20)
    (fun g hg s inv => rem_iter k b base P s1 s g inv scr (by unfold rounded at *; omega) fits room)
    (rounded k b / 4) 0 s (by omega) inv
  refine ⟨s', inv', run.cast ?_ ?_⟩ <;> simp [Nat.mul_comm]

/-! ### Entry: the common exit block jumps to the packer. -/

theorem runs_word (s : MachineState) (idx : Nat) (i : Instr) (hidx : idx < 4528)
    (pc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (dec : (openingImage.code[idx]?).bind decodeInstruction = some (.base i))
    (ord : ordinaryInstr i = true) (valid : memoryArgumentsValid s i = true) :
    Runs s (execInstrBr s i) 1 (instructionCycles (.base i)) := by
  intro fuel coins
  rw [Nat.add_comm 1 fuel]
  exact execute_ordinary_step _ _ _ _ _ _ (packed_fetch_raw s idx i hidx pc dec) (ordinary_step_eq s _ ord valid)

def exitWords : List Instr := [.SUB .x11 .x21 .x20, .ADDI .x5 .x0 1, .ADDI .x10 .x0 0, .JAL .x0 3076]

def enterPack (s : MachineState) : MachineState := exitWords.foldl execInstrBr s

theorem runs_enter (s : MachineState) (pc : s.pc = 0x1a5c) : Runs s (enterPack s) 4 4 := by
  have p1 : (execInstrBr s (.SUB .x11 .x21 .x20)).pc = BitVec.ofNat 64 (4096 + 4 * 664) := by
    simp [execInstrBr, pc]
  have p2 : (execInstrBr (execInstrBr s (.SUB .x11 .x21 .x20)) (.ADDI .x5 .x0 1)).pc =
      BitVec.ofNat 64 (4096 + 4 * 665) := by
    simp [execInstrBr, pc]
  have p3 : (execInstrBr (execInstrBr (execInstrBr s (.SUB .x11 .x21 .x20)) (.ADDI .x5 .x0 1))
      (.ADDI .x10 .x0 0)).pc = BitVec.ofNat 64 (4096 + 4 * 666) := by
    simp [execInstrBr, pc]
  have r := (((runs_word s 663 (.SUB .x11 .x21 .x20) (by decide) (by rw [pc]; decide) rfl rfl rfl).trans
    (runs_word _ 664 (.ADDI .x5 .x0 1) (by decide) p1 rfl rfl rfl)).trans
    (runs_word _ 665 (.ADDI .x10 .x0 0) (by decide) p2 rfl rfl rfl)).trans
    (runs_word _ 666 (.JAL .x0 3076) (by decide) p3 rfl rfl rfl)
  exact r

theorem enter_facts (s : MachineState) (pc : s.pc = 0x1a5c) :
    (enterPack s).pc = pcOf 0 ∧ (enterPack s).getReg .x5 = 1 ∧ (enterPack s).getReg .x10 = 0 ∧
    (enterPack s).getReg .x11 = s.getReg .x21 - s.getReg .x20 ∧
    (∀ r, r ≠ .x11 → r ≠ .x5 → r ≠ .x10 → (enterPack s).getReg r = s.getReg r) ∧
    (enterPack s).mem = s.mem := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [enterPack, exitWords, execInstrBr, pc]
    decide
  · simp [enterPack, exitWords, execInstrBr]
  · simp [enterPack, exitWords, execInstrBr]
  · simp [enterPack, exitWords, execInstrBr]
  · intro r h1 h2 h3
    simp [enterPack, exitWords, execInstrBr, Ne.symm h1, Ne.symm h2, Ne.symm h3]
  · simp [enterPack, exitWords, execInstrBr, mem_setReg', MachineState.setPC]

def prelude : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]

set_option maxHeartbeats 800000 in
theorem prelude_run (k b base : Nat) (P : List Byte) (s0 e : MachineState)
    (pc : e.pc = pcOf 0) (x5 : e.getReg .x5 = 1) (x10 : e.getReg .x10 = 0)
    (x16 : e.getReg .x16 = BitVec.ofNat 64 k) (x20 : e.getReg .x20 = BitVec.ofNat 64 base)
    (x11 : e.getReg .x11 = BitVec.ofNat 64 (498*k + 30*b)) (mem : e.mem = s0.mem)
    (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36) :
    PathOK e prelude ∧ Gather k b base P s0 0 (run e prelude) := by
  have fits' := fits
  unfold capacityBytes at fits'
  constructor
  · simp [PathOK, prelude, execInstrBr, pc, ordinaryInstr, memoryArgumentsValid, memAccess]
  · refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, by omega, ?_⟩
    · simp [run, prelude, execInstrBr, x5]
    · simp [run, prelude, execInstrBr, x10]
    · simp [run, prelude, execInstrBr, x16]
    · simp [run, prelude, execInstrBr, x20]
    · simp [run, prelude, execInstrBr, x16, w_mul]; exact congrArg _ (by ring)
    · simp (disch := omega) [run, prelude, execInstrBr, x16, x11, w_mul, w_sub, w_divu]
      exact congrArg _ (by unfold count; omega)
    · simp [run, prelude, execInstrBr, x16, w_mul]; exact congrArg _ (by ring)
    · simp (disch := omega) [run, prelude, execInstrBr, x20, w_add, w_shl]
      exact congrArg _ (by unfold scratch; omega)
    · simp (disch := omega) [run, prelude, execInstrBr, x16, x11, w_mul, w_sub, w_divu, w_add, w_shl, w_shr]
      exact congrArg _ (by unfold rounded count; omega)
    · simp [run, prelude, execInstrBr, pc]
    · simp [run, prelude, execInstrBr]
    · intro a
      rw [getByte_of_mem ((run_mem prelude e (by decide)).trans mem), if_neg (by omega)]

def gatherExit : List Nat := [14, 42, 43, 44, 45, 46, 47]

set_option maxHeartbeats 800000 in
theorem gather_exit (k b base : Nat) (P : List Byte) (s0 s : MachineState)
    (inv : Gather k b base P s0 (rounded k b) s) :
    PathOK s gatherExit ∧ PackBody k b base P s 0 (run s gatherExit) := by
  have regs := inv.regs
  constructor
  · simp [PathOK, gatherExit, execInstrBr, inv.pc, inv.x22, regs.x19, ordinaryInstr, memoryArgumentsValid,
      memAccess]
  · have keep : ∀ r ∈ ([.x5, .x10, .x16, .x20, .x18, .x19] : List Reg),
        (run s gatherExit).getReg r = s.getReg r := by
      intro r hr; apply run_keeps; revert r; decide
    refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_, by omega, ?_⟩
    · rw [keep _ (by simp)]; exact regs.x5
    · rw [keep _ (by simp)]; exact regs.x10
    · rw [keep _ (by simp)]; exact regs.x16
    · rw [keep _ (by simp)]; exact regs.x20
    · rw [keep _ (by simp)]; exact regs.x18
    · rw [keep _ (by simp)]; exact regs.x19
    · simp [run, gatherExit, execInstrBr, regs.x8, regs.x7, inv.x22, regs.x19, w_mul, w_add]
      exact congrArg _ (by unfold bodyLen; ring)
    · simp [run, gatherExit, execInstrBr, regs.x16, inv.x22, regs.x19, w_mul]
      exact congrArg _ (by ring)
    · simp [run, gatherExit, execInstrBr, inv.pc, inv.x22, regs.x19]
    · simp [run, gatherExit, execInstrBr, inv.x22, regs.x19]
    · intro a
      rw [getByte_of_mem (run_mem gatherExit s (by decide)), if_neg (by omega)]

def packExit : List Nat := [57, 88, 89]

set_option maxHeartbeats 800000 in
theorem pack_exit (k b base : Nat) (P : List Byte) (s1 s : MachineState)
    (inv : Body k b base P s1 (bodyLen k b) s) :
    PathOK s packExit ∧ Remainder k b base P s1 0 (run s packExit) := by
  have regs := inv.regs
  constructor
  · simp [PathOK, packExit, execInstrBr, inv.pc, inv.x22, inv.x29, ordinaryInstr, memoryArgumentsValid,
      memAccess]
  · refine ⟨regs.keep _ (by decide), ?_, ?_, ?_, by omega, ?_⟩
    · simp [run, packExit, execInstrBr, inv.pc, inv.x22, inv.x29]
    · simp [run, packExit, execInstrBr]
    · simp [run, packExit, execInstrBr, inv.pc, inv.x22, inv.x29, regs.x27, regs.x20, w_add]
      exact congrArg _ (Nat.add_comm _ _)
    · intro a
      rw [getByte_of_mem (run_mem packExit s (by decide)), inv.mem]
      by_cases h : base ≤ a.toNat ∧ a.toNat < base + bodyLen k b
      · have h' : a.toNat - base < ProofCodec.bodyLength k (count k b) := by
          unfold bodyLen at h; unfold ProofCodec.bodyLength; omega
        rw [if_pos h, if_pos (by omega), ProofCodec.packedByte, if_pos h']
      · rw [if_neg h, if_neg (by omega)]

def remExit : List Nat := [90, 110, 111, 112, 113]

set_option maxHeartbeats 800000 in
theorem rem_exit (k b base : Nat) (P : List Byte) (s1 s : MachineState)
    (inv : Remainder k b base P s1 (rounded k b / 4) s) (fits : 498*k + 30*b ≤ capacityBytes) :
    PathOK s remExit ∧ (run s remExit).pc = pcOf 114 ∧
      (run s remExit).getReg .x11 = BitVec.ofNat 64 (ProofCodec.packedLength k (count k b)) ∧
      (run s remExit).getReg .x5 = 1 ∧ (run s remExit).getReg .x10 = 0 ∧
      (run s remExit).mem = s.mem := by
  have regs := inv.regs
  have fits' := fits
  unfold capacityBytes at fits'
  have e : 4 * (rounded k b / 4) = rounded k b := by unfold rounded; omega
  have hr : rounded k b < 2^64 := by unfold rounded count; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, run_mem _ _ (by decide)⟩
  · simp [PathOK, remExit, execInstrBr, inv.pc, inv.x22, regs.x19, e, ordinaryInstr, memoryArgumentsValid,
      memAccess]
  · simp [run, remExit, execInstrBr, inv.pc, inv.x22, regs.x19, e]
  · simp (disch := omega) [run, remExit, execInstrBr, inv.x22, regs.x19, regs.x27, e, w_add, w_shr]
    congr 1
    unfold ProofCodec.packedLength ProofCodec.bodyLength bodyLen rounded count; omega
  · simp [run, remExit, execInstrBr, inv.x22, regs.x19, e, regs.x5]
  · simp [run, remExit, execInstrBr, inv.x22, regs.x19, e, regs.x10]

theorem halt_run (f : MachineState) (pc : f.pc = pcOf 114) (x5 : f.getReg .x5 = 1)
    (x10 : f.getReg .x10 = 0) (fuel : Nat) (coins : Bool) :
    execute openingImage (1 + fuel) f coins = pure ⟨.success, f, 1, 0⟩ := by
  have fetched := fetch_pack f 114 (by decide) pc
  rw [show instrAt 114 = .ECALL from rfl] at fetched
  rw [Nat.add_comm]
  simp [execute, fetched, x5, x10]

/-! ### The whole postpass. -/

/-- Fuel from the exit block at `0x1a5c` through the packer's final `ECALL`. -/
def exitSteps (k b : Nat) : Nat :=
  34 + gRec k + 17*b + 7*(rounded k b - count k b) + 5*rounded k b + packLoopSteps k b

/-- Cycles from the exit block at `0x1a5c` through the packer's final `ECALL`. -/
def exitCycles (k b : Nat) : Nat :=
  49 + gRec k + 23*b + 7*(rounded k b - count k b) + 5*rounded k b + packLoopCost k b

theorem execute_pack (k b base : Nat) (P : List Byte) (s : MachineState) (pc : s.pc = 0x1a5c)
    (x16 : s.getReg .x16 = BitVec.ofNat 64 k) (x20 : s.getReg .x20 = BitVec.ofNat 64 base)
    (len : s.getReg .x21 - s.getReg .x20 = BitVec.ofNat 64 (498*k + 30*b))
    (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36)
    (src : Source k b base P s) (b8 : base % 8 = 0) :
    ∃ final : MachineState,
      (∀ fuel coins, execute openingImage (exitSteps k b + fuel) s coins =
        pure ⟨.success, final, exitCycles k b, 0⟩) ∧
      final.getReg .x11 = BitVec.ofNat 64 (ProofCodec.packedLength k (count k b)) ∧
      ∀ a : Word, final.getByte a =
        if base ≤ a.toNat ∧ a.toNat < base + ProofCodec.packedLength k (count k b) then
          ProofCodec.packedByte P k (count k b) (a.toNat - base)
        else if scratch base ≤ a.toNat ∧ a.toNat < scratch base + rounded k b then
          gathered P k b (a.toNat - scratch base)
        else s.getByte a := by
  -- exit block
  have r0 := runs_enter s pc
  obtain ⟨epc, e5, e10, e11, ekeep, emem⟩ := enter_facts s pc
  let e := enterPack s
  -- prelude
  have pre := prelude_run k b base P s e epc e5 e10
    ((ekeep .x16 (by decide) (by decide) (by decide)).trans x16)
    ((ekeep .x20 (by decide) (by decide) (by decide)).trans x20) (e11.trans len) emem fits room
  have r1 := (runs_path _ e pre.1).cast (s2 := 14) (c2 := 23) rfl (by decide)
  -- gather loop
  obtain ⟨s1, g1, r2⟩ := gather_loop k b base P s (run e prelude) pre.2 src fits room
  have ge := gather_exit k b base P s s1 g1
  have r3 := (runs_path _ s1 ge.1).cast (s2 := 7) (c2 := 13) rfl (by decide)
  have unpacked : Unpacked k b base P s1 := fun a lo hi => g1.read src fits a lo hi
  -- pack loop
  obtain ⟨s2, p2, r4⟩ := pack_loop k b base P s1 _ ge.2 unpacked fits room b8
  have pe := pack_exit k b base P s1 s2 p2
  have r5 := (runs_path _ s2 pe.1).cast (s2 := 3) (c2 := 3) rfl (by decide)
  -- remainder loop
  have scr : ∀ j < rounded k b, s1.getByte (BitVec.ofNat 64 (scratch base + j)) = gathered P k b j := by
    intro j hj
    have fit : scratch base + j < 2^64 := by
      unfold scratch rounded count capacityBytes at *; omega
    rw [g1.mem, toNat_w _ fit, if_pos (by omega), Nat.add_sub_cancel_left]
  obtain ⟨s3, p3, r6⟩ := rem_loop k b base P s1 _ pe.2 scr fits room
  obtain ⟨ok, fpc, f11, f5, f10, fmem⟩ := rem_exit k b base P s1 s3 p3 fits
  have r7 := (runs_path _ s3 ok).cast (s2 := 5) (c2 := 5) rfl (by decide)
  have all := (((((((r0.trans r1).trans r2).trans r3).trans r4).trans r5).trans r6).trans r7)
  refine ⟨run s3 remExit, ?_, f11, ?_⟩
  · intro fuel coins
    have h := all (1 + fuel) coins
    rw [halt_run _ fpc f5 f10] at h
    rw [show exitSteps k b + fuel = 4 + 14 + (gRec k + 17*b + 7*(rounded k b - count k b)) + 7 +
      packLoopSteps k b + 3 + 20 * (rounded k b / 4) + 5 + (1 + fuel) by
        unfold exitSteps rounded; omega, h]
    simp only [pure_bind, Execution.charge]
    congr 2
    unfold exitCycles rounded; omega
  · intro a
    rw [getByte_of_mem fmem, p3.mem, g1.mem]
    have e1 : bodyLen k b + 3 * (rounded k b / 4) = ProofCodec.packedLength k (count k b) := by
      unfold bodyLen ProofCodec.packedLength ProofCodec.bodyLength rounded; omega
    rw [e1]

theorem exit_cycles_le (k b : Nat) (hk : k ≤ 128) (hb : b ≤ 128) : exitCycles k b ≤ 70781 := by
  unfold exitCycles rounded count packLoopCost gRec
  split_ifs
  all_goals have c1 := cyc_mono k 128 hk
  all_goals have c2 := cyc128
  all_goals have c3 := cyc_gap k 128 hk
  all_goals generalize hm : (15*k + b + 3) / 4 = m
  all_goals have h1 : 4*m ≤ 15*k + b + 3 := by omega
  all_goals have h2 : 15*k + b ≤ 4*m := by omega
  all_goals have h3 : m ≤ 512 := by omega
  all_goals rcases Nat.lt_or_ge k 128 with hk' | hk'
  all_goals try omega
  all_goals (have e : k = 128 := by omega); subst e; omega

theorem exit_cycles_max : exitCycles 128 128 = 70781 := by decide

theorem exit_steps_le (k b : Nat) (hk : k ≤ 128) (hb : b ≤ 128) : exitSteps k b ≤ 1739170 := by
  unfold exitSteps rounded count packLoopSteps gRec
  split_ifs
  all_goals have c1 := cyc_lin k
  all_goals generalize hm : (15*k + b + 3) / 4 = m
  all_goals have h1 : 4*m ≤ 15*k + b + 3 := by omega
  all_goals have h2 : 15*k + b ≤ 4*m := by omega
  all_goals have h3 : m ≤ 512 := by omega
  all_goals omega

theorem exit_steps_le_cardinality (k b : Nat) (hk : k ≤ 16777216) (hb : b ≤ 128) :
    exitSteps k b ≤ 218338762402 := by
  unfold exitSteps rounded count packLoopSteps gRec
  split_ifs
  all_goals have c1 := cyc_lin k
  all_goals generalize hm : (15*k + b + 3) / 4 = m
  all_goals have h1 : 4*m ≤ 15*k + b + 3 := by omega
  all_goals have h2 : 15*k + b ≤ 4*m := by omega
  all_goals have h3 : m ≤ 62914592 := by omega
  all_goals omega

theorem exit_steps_le_cycles (k b : Nat) : exitSteps k b ≤ exitCycles k b := by
  unfold exitSteps exitCycles packLoopSteps packLoopCost; split_ifs <;> omega

/-- `execute_pack` in terms of `ProofCodec.pack`, for a proof list of the unpacked length. -/
theorem packed_bytes (k b : Nat) (P : List Byte) (hlen : P.length = 498*k + 30*b) (p : Nat)
    (hp : p < ProofCodec.packedLength k (count k b)) :
    ProofCodec.packedByte P k (count k b) p = (ProofCodec.pack k P).getD p 0 := by
  have hc : ProofCodec.unpackedCount k P.length = count k b := by
    rw [hlen, ProofCodec.unpackedCount, count]; omega
  rw [ProofCodec.getD_pack k P p (by rw [hc]; exact hp), hc]
end TwoPermutationPrototype.PackedOpening.Pack
