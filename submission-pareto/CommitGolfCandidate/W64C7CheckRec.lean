import CommitGolfCandidate.W64C7CheckCode
import CommitGolfCandidate.W64C7CheckBits
import CommitGolfCandidate.W64C7CheckHard
import CommitGolfCandidate.W64C7CheckUnpack
import CommitGolfCandidate.W64C7CheckCap
import CommitGolfCandidate.W64C7CheckFrontier
import CommitGolfCandidate.GradedReference.C7Tag.GPaths
import CommitGolfCandidate.TaggedPinnedModel
import CommitGolfCandidate.K3GQModel

/-! # W64-C7+d14+d8 concrete RV64 execution for the record loop (`ch[22..273]`, `ch[367..588]`, `ch[619..627]`)

Standalone module sitting cleanly below `W64C7Check.lean` (no cycle). Proves:
- Generic byte/halfword/dword copy helpers (`copy_hwords_run`, `copy_dwords_run`)
- `leaf_dispatch_run` (`ch[494..499]`)
- `leaf_b_run` (`ch[23..59]`, `isAHead pos = false`, `2` perm calls)
- `leaf_a_run` (`ch[500..566]`, `isAHead pos = true`, `2` perm calls)
- `quartet_run` (`ch[367..493]` + `ch[567..572]`, `1` perm call)
- `level_head_run` (`ch[60..62]`), `pair_copy_low_run` (`ch[65..147]`), `pair_copy_high_run` (`ch[148..235]`)
- `level_step_run` (`ch[63..239]`, `ch[573..588]`, `ch[619..627]`, `hard_dispatch_d15`, `hard_dispatch_run`)
- `climb14_run` (`14` levels -> `Path (C7Step rows) ... 0 14 qNode (readBuf32 t OUT_BUF)`, `89` calls)
- `group_check_run` (`ch[240..273]`)
- `record_loop_run` (full `k`-record induction connecting `CheckUnpack.unpack_rec_run` to `wordPC 1828`, `92 * k` calls)
-/
namespace CommitGolfCandidate.W64C7.CheckRec

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype.Grouped (wordPC)
open GradedParent.C2.T GradedParent.C2.T.Rows
open GradedTwoPermutation.Sampling GradedTwoPermutation.RV64
abbrev REC_BUF := CommitGolfCandidate.W64C7.CheckUnpack.REC_BUF
abbrev isAHead := TwoPermutationPrototype.Sampling.isAHead
abbrev pinnedFirstRow := TwoPermutationPrototype.Sampling.pinnedFirstRow
abbrev pinnedSecondRow := TwoPermutationPrototype.Sampling.pinnedSecondRow
abbrev pinnedPositionTag := TwoPermutationPrototype.Sampling.pinnedPositionTag
abbrev quartetEncode := TwoPermutationPrototype.Sampling.quartetEncode
abbrev quartetNode := TwoPermutationPrototype.Sampling.quartetNode
open CommitGolfCandidate.W64C7.OpenStream (checkDec)
open CommitGolfCandidate.W64C7.Format
open CommitGolfCandidate.W64C7.CheckCode CommitGolfCandidate.W64C7.CheckBits
open CommitGolfCandidate.W64C7.CheckHard CommitGolfCandidate.W64C7.CheckUnpack
open CommitGolfCandidate.W64C7.CheckCap CommitGolfCandidate.W64C7.CheckFrontier

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 200000
attribute [local irreducible] ArtifactEncoding.decode execute readBuffer

/-! ### Section 1: Constants, grade, and verified `check.code` base slices -/

abbrev SCRATCH_A    : Nat := 0x2400      -- 9216..9560 (A-arm 2-call scratch)
abbrev SALT_BUF     : Nat := 0x2ff0      -- 12272..12288 (16B salt scratch)
abbrev QUART_BUF    : Nat := 0x3400      -- 13312..13512 (200B quartet block; payload at +72)
abbrev QUART_BASE   : Nat := 0x400000    -- 4194304 = 2^22
abbrev TAG_OFF_BASE : Nat := 0x1000 - 40 -- 4056 (x3 = 4056)
abbrev INDICES_BASE : Nat := 9395245088
abbrev VALUES_BASE  : Nat := 9529462880
abbrev ROOT_BASE    : Nat := 4294971392

def c7Grade (parentHeight : Nat) : Grade :=
  match parentHeight with
  | 1 => .full
  | 2 | 3 | 4 | 5 => .wide
  | 8 => .hard ⟨6, by decide⟩
  | 9 => .hard ⟨5, by decide⟩
  | 10 => .hard ⟨4, by decide⟩
  | 11 => .hard ⟨3, by decide⟩
  | 12 => .hard ⟨2, by decide⟩
  | 13 => .hard ⟨1, by decide⟩
  | 14 => .hard ⟨0, by decide⟩
  | _ => .narrow

theorem c7Grade_hard (h : H) : c7Grade (14 - h.val) = .hard h := by
  fin_cases h <;> rfl

def C7Step (rows : List PublicRow) (node height : Nat) (child parent : State) : Prop :=
  GradedParent.C2.T.Rows.StepAt rows (c7Grade (height + 1)) node child parent

theorem c7Step_mono {a c : List PublicRow} (inc : ∀ v ∈ a, v ∈ c) {node height : Nat}
    {child parent : State} (step : C7Step a node height child parent) :
    C7Step c node height child parent :=
  GradedParent.C2.T.Rows.stepAt_mono inc step

theorem path_append {step : Nat → Nat → State → State → Prop}
    {node height l1 l2 : Nat} {a b c : State}
    (p1 : GradedParent.C2.T.Rows.Path step node height l1 a b)
    (p2 : GradedParent.C2.T.Rows.Path step (node / 2 ^ l1) (height + l1) l2 b c) :
    GradedParent.C2.T.Rows.Path step node height (l1 + l2) a c := by
  induction p1 generalizing l2 c with
  | done n h v =>
    simpa only [Nat.pow_zero, Nat.div_one, Nat.add_zero, Nat.zero_add] using p2
  | @next n h l ch par _ s tail ih =>
    have hdiv : n / 2 / 2 ^ l = n / 2 ^ (l + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ']
    have hht : h + 1 + l = h + (l + 1) := by omega
    rw [hdiv, hht] at ih
    have rest := ih p2
    rw [show l + 1 + l2 = (l + l2) + 1 by omega]
    exact .next s rest

def leafBInstrs : List Instr := [
  .SLLI .x28 .x6 (BitVec.ofNat 6 8), .ADD .x28 .x3 .x28, .ADDI .x10 .x19 (BitVec.ofNat 12 0), .ADDI .x11 .x0 (BitVec.ofNat 12 200),
  .ADDI .x13 .x0 (BitVec.ofNat 12 1), .LHU .x31 .x21 (BitVec.ofNat 12 0), .SH .x4 .x31 (BitVec.ofNat 12 0), .LHU .x31 .x21 (BitVec.ofNat 12 2),
  .SH .x4 .x31 (BitVec.ofNat 12 2), .LHU .x31 .x21 (BitVec.ofNat 12 4), .SH .x4 .x31 (BitVec.ofNat 12 4), .LHU .x31 .x21 (BitVec.ofNat 12 6),
  .SH .x4 .x31 (BitVec.ofNat 12 6), .LHU .x31 .x21 (BitVec.ofNat 12 8), .SH .x4 .x31 (BitVec.ofNat 12 8), .LHU .x31 .x21 (BitVec.ofNat 12 10),
  .SH .x4 .x31 (BitVec.ofNat 12 10), .LHU .x31 .x21 (BitVec.ofNat 12 12), .SH .x4 .x31 (BitVec.ofNat 12 12), .LHU .x31 .x21 (BitVec.ofNat 12 14),
  .SH .x4 .x31 (BitVec.ofNat 12 14), .ADDI .x12 .x10 (BitVec.ofNat 12 8), .ADDI .x10 .x10 (BitVec.ofNat 12 40), .ECALL,
  .ADDI .x10 .x10 (BitVec.ofNat 12 56), .ADDI .x31 .x28 (BitVec.ofNat 12 96), .ADDI .x0 .x0 (BitVec.ofNat 12 0), .ADDI .x0 .x0 (BitVec.ofNat 12 0),
  .SD .x10 .x31 (BitVec.ofNat 12 16), .LD .x31 .x4 (BitVec.ofNat 12 0), .SD .x10 .x31 (BitVec.ofNat 12 0), .LD .x31 .x4 (BitVec.ofNat 12 8),
  .SD .x10 .x31 (BitVec.ofNat 12 8), .ADDI .x12 .x23 (BitVec.ofNat 12 0), .ECALL, .ADDI .x21 .x21 (BitVec.ofNat 12 16),
  .JAL .x0 (BitVec.ofNat 21 1232)
]
theorem leafBInstrs_len : leafBInstrs.length = 37 := rfl
theorem leafBInstrs_dec : checkDec ((List.range 37).map (fun j => cword (23 + j))) leafBInstrs = true := by decide +kernel
theorem fetch_leafBInstrs (j : Nat) (hj : j < 37) (s : MachineState) (pc : s.pc = wordPC (23 + j)) :
    fetch cimg s = some (.base (leafBInstrs.getD j .EBREAK)) :=
  fetch_from_slice 23 leafBInstrs (by simp [leafBInstrs_len]) leafBInstrs_dec j (by rw [leafBInstrs_len]; exact hj) s pc

def levelHeadInstrs : List Instr := [
  .ADDI .x11 .x0 (BitVec.ofNat 12 64), .ADDI .x13 .x0 (BitVec.ofNat 12 0), .ADDI .x29 .x0 (BitVec.ofNat 12 14), .ADDI .x30 .x0 (BitVec.ofNat 12 13),
  .BGEU .x29 .x30 (BitVec.ofNat 13 336), .ADDI .x30 .x0 (BitVec.ofNat 12 32), .ANDI .x7 .x6 (BitVec.ofNat 12 1), .BEQ .x7 .x0 (BitVec.ofNat 13 164)
]
theorem levelHeadInstrs_len : levelHeadInstrs.length = 8 := rfl
theorem levelHeadInstrs_dec : checkDec ((List.range 8).map (fun j => cword (60 + j))) levelHeadInstrs = true := by decide +kernel
theorem fetch_levelHeadInstrs (j : Nat) (hj : j < 8) (s : MachineState) (pc : s.pc = wordPC (60 + j)) :
    fetch cimg s = some (.base (levelHeadInstrs.getD j .EBREAK)) :=
  fetch_from_slice 60 levelHeadInstrs (by simp [levelHeadInstrs_len]) levelHeadInstrs_dec j (by rw [levelHeadInstrs_len]; exact hj) s pc

def levelLowOddInstrs : List Instr := [
  .LHU .x31 .x21 (BitVec.ofNat 12 0), .SH .x24 .x31 (BitVec.ofNat 12 0), .LHU .x31 .x21 (BitVec.ofNat 12 2), .SH .x24 .x31 (BitVec.ofNat 12 2),
  .LHU .x31 .x21 (BitVec.ofNat 12 4), .SH .x24 .x31 (BitVec.ofNat 12 4), .LHU .x31 .x21 (BitVec.ofNat 12 6), .SH .x24 .x31 (BitVec.ofNat 12 6),
  .LHU .x31 .x21 (BitVec.ofNat 12 8), .SH .x24 .x31 (BitVec.ofNat 12 8), .LHU .x31 .x21 (BitVec.ofNat 12 10), .SH .x24 .x31 (BitVec.ofNat 12 10),
  .LHU .x31 .x21 (BitVec.ofNat 12 12), .SH .x24 .x31 (BitVec.ofNat 12 12), .LHU .x31 .x21 (BitVec.ofNat 12 14), .SH .x24 .x31 (BitVec.ofNat 12 14),
  .LHU .x31 .x21 (BitVec.ofNat 12 16), .SH .x24 .x31 (BitVec.ofNat 12 16), .LHU .x31 .x21 (BitVec.ofNat 12 18), .SH .x24 .x31 (BitVec.ofNat 12 18),
  .LHU .x31 .x21 (BitVec.ofNat 12 20), .SH .x24 .x31 (BitVec.ofNat 12 20), .LHU .x31 .x21 (BitVec.ofNat 12 22), .SH .x24 .x31 (BitVec.ofNat 12 22),
  .LHU .x31 .x21 (BitVec.ofNat 12 24), .SH .x24 .x31 (BitVec.ofNat 12 24), .LHU .x31 .x21 (BitVec.ofNat 12 26), .SH .x24 .x31 (BitVec.ofNat 12 26),
  .LHU .x31 .x21 (BitVec.ofNat 12 28), .SH .x24 .x31 (BitVec.ofNat 12 28), .SH .x24 .x0 (BitVec.ofNat 12 30), .LD .x31 .x23 (BitVec.ofNat 12 0),
  .SD .x24 .x31 (BitVec.ofNat 12 32), .LD .x31 .x23 (BitVec.ofNat 12 8), .SD .x24 .x31 (BitVec.ofNat 12 40), .LD .x31 .x23 (BitVec.ofNat 12 16),
  .SD .x24 .x31 (BitVec.ofNat 12 48), .LD .x31 .x23 (BitVec.ofNat 12 24), .SD .x24 .x31 (BitVec.ofNat 12 56), .JAL .x0 (BitVec.ofNat 21 500)
]
theorem levelLowOddInstrs_len : levelLowOddInstrs.length = 40 := rfl
theorem levelLowOddInstrs_dec : checkDec ((List.range 40).map (fun j => cword (68 + j))) levelLowOddInstrs = true := by decide +kernel
theorem fetch_levelLowOddInstrs (j : Nat) (hj : j < 40) (s : MachineState) (pc : s.pc = wordPC (68 + j)) :
    fetch cimg s = some (.base (levelLowOddInstrs.getD j .EBREAK)) :=
  fetch_from_slice 68 levelLowOddInstrs (by simp [levelLowOddInstrs_len]) levelLowOddInstrs_dec j (by rw [levelLowOddInstrs_len]; exact hj) s pc

def levelLowEvenInstrs : List Instr := [
  .LD .x31 .x23 (BitVec.ofNat 12 0), .SD .x24 .x31 (BitVec.ofNat 12 0), .LD .x31 .x23 (BitVec.ofNat 12 8), .SD .x24 .x31 (BitVec.ofNat 12 8),
  .LD .x31 .x23 (BitVec.ofNat 12 16), .SD .x24 .x31 (BitVec.ofNat 12 16), .LD .x31 .x23 (BitVec.ofNat 12 24), .SD .x24 .x31 (BitVec.ofNat 12 24),
  .LHU .x31 .x21 (BitVec.ofNat 12 0), .SH .x24 .x31 (BitVec.ofNat 12 32), .LHU .x31 .x21 (BitVec.ofNat 12 2), .SH .x24 .x31 (BitVec.ofNat 12 34),
  .LHU .x31 .x21 (BitVec.ofNat 12 4), .SH .x24 .x31 (BitVec.ofNat 12 36), .LHU .x31 .x21 (BitVec.ofNat 12 6), .SH .x24 .x31 (BitVec.ofNat 12 38),
  .LHU .x31 .x21 (BitVec.ofNat 12 8), .SH .x24 .x31 (BitVec.ofNat 12 40), .LHU .x31 .x21 (BitVec.ofNat 12 10), .SH .x24 .x31 (BitVec.ofNat 12 42),
  .LHU .x31 .x21 (BitVec.ofNat 12 12), .SH .x24 .x31 (BitVec.ofNat 12 44), .LHU .x31 .x21 (BitVec.ofNat 12 14), .SH .x24 .x31 (BitVec.ofNat 12 46),
  .LHU .x31 .x21 (BitVec.ofNat 12 16), .SH .x24 .x31 (BitVec.ofNat 12 48), .LHU .x31 .x21 (BitVec.ofNat 12 18), .SH .x24 .x31 (BitVec.ofNat 12 50),
  .LHU .x31 .x21 (BitVec.ofNat 12 20), .SH .x24 .x31 (BitVec.ofNat 12 52), .LHU .x31 .x21 (BitVec.ofNat 12 22), .SH .x24 .x31 (BitVec.ofNat 12 54),
  .LHU .x31 .x21 (BitVec.ofNat 12 24), .SH .x24 .x31 (BitVec.ofNat 12 56), .LHU .x31 .x21 (BitVec.ofNat 12 26), .SH .x24 .x31 (BitVec.ofNat 12 58),
  .LHU .x31 .x21 (BitVec.ofNat 12 28), .SH .x24 .x31 (BitVec.ofNat 12 60), .SH .x24 .x0 (BitVec.ofNat 12 62), .JAL .x0 (BitVec.ofNat 21 340)
]
theorem levelLowEvenInstrs_len : levelLowEvenInstrs.length = 40 := rfl
theorem levelLowEvenInstrs_dec : checkDec ((List.range 40).map (fun j => cword (108 + j))) levelLowEvenInstrs = true := by decide +kernel
theorem fetch_levelLowEvenInstrs (j : Nat) (hj : j < 40) (s : MachineState) (pc : s.pc = wordPC (108 + j)) :
    fetch cimg s = some (.base (levelLowEvenInstrs.getD j .EBREAK)) :=
  fetch_from_slice 108 levelLowEvenInstrs (by simp [levelLowEvenInstrs_len]) levelLowEvenInstrs_dec j (by rw [levelLowEvenInstrs_len]; exact hj) s pc

def levelHighInstrs : List Instr := [
  .ADDI .x30 .x0 (BitVec.ofNat 12 32), .ANDI .x7 .x6 (BitVec.ofNat 12 1), .BEQ .x7 .x0 (BitVec.ofNat 13 168), .LHU .x31 .x21 (BitVec.ofNat 12 0),
  .SH .x24 .x31 (BitVec.ofNat 12 0), .LHU .x31 .x21 (BitVec.ofNat 12 2), .SH .x24 .x31 (BitVec.ofNat 12 2), .LHU .x31 .x21 (BitVec.ofNat 12 4),
  .SH .x24 .x31 (BitVec.ofNat 12 4), .LHU .x31 .x21 (BitVec.ofNat 12 6), .SH .x24 .x31 (BitVec.ofNat 12 6), .LHU .x31 .x21 (BitVec.ofNat 12 8),
  .SH .x24 .x31 (BitVec.ofNat 12 8), .LHU .x31 .x21 (BitVec.ofNat 12 10), .SH .x24 .x31 (BitVec.ofNat 12 10), .LHU .x31 .x21 (BitVec.ofNat 12 12),
  .SH .x24 .x31 (BitVec.ofNat 12 12), .LHU .x31 .x21 (BitVec.ofNat 12 14), .SH .x24 .x31 (BitVec.ofNat 12 14), .LHU .x31 .x21 (BitVec.ofNat 12 16),
  .SH .x24 .x31 (BitVec.ofNat 12 16), .LHU .x31 .x21 (BitVec.ofNat 12 18), .SH .x24 .x31 (BitVec.ofNat 12 18), .LHU .x31 .x21 (BitVec.ofNat 12 20),
  .SH .x24 .x31 (BitVec.ofNat 12 20), .LHU .x31 .x21 (BitVec.ofNat 12 22), .SH .x24 .x31 (BitVec.ofNat 12 22), .LHU .x31 .x21 (BitVec.ofNat 12 24),
  .SH .x24 .x31 (BitVec.ofNat 12 24), .LHU .x31 .x21 (BitVec.ofNat 12 26), .SH .x24 .x31 (BitVec.ofNat 12 26), .LHU .x31 .x21 (BitVec.ofNat 12 28),
  .SH .x24 .x31 (BitVec.ofNat 12 28), .LHU .x31 .x21 (BitVec.ofNat 12 30), .SH .x24 .x31 (BitVec.ofNat 12 30), .LD .x31 .x23 (BitVec.ofNat 12 0),
  .SD .x24 .x31 (BitVec.ofNat 12 32), .LD .x31 .x23 (BitVec.ofNat 12 8), .SD .x24 .x31 (BitVec.ofNat 12 40), .LD .x31 .x23 (BitVec.ofNat 12 16),
  .SD .x24 .x31 (BitVec.ofNat 12 48), .LD .x31 .x23 (BitVec.ofNat 12 24), .SD .x24 .x31 (BitVec.ofNat 12 56), .JAL .x0 (BitVec.ofNat 21 164),
  .LD .x31 .x23 (BitVec.ofNat 12 0), .SD .x24 .x31 (BitVec.ofNat 12 0), .LD .x31 .x23 (BitVec.ofNat 12 8), .SD .x24 .x31 (BitVec.ofNat 12 8),
  .LD .x31 .x23 (BitVec.ofNat 12 16), .SD .x24 .x31 (BitVec.ofNat 12 16), .LD .x31 .x23 (BitVec.ofNat 12 24), .SD .x24 .x31 (BitVec.ofNat 12 24),
  .LHU .x31 .x21 (BitVec.ofNat 12 0), .SH .x24 .x31 (BitVec.ofNat 12 32), .LHU .x31 .x21 (BitVec.ofNat 12 2), .SH .x24 .x31 (BitVec.ofNat 12 34),
  .LHU .x31 .x21 (BitVec.ofNat 12 4), .SH .x24 .x31 (BitVec.ofNat 12 36), .LHU .x31 .x21 (BitVec.ofNat 12 6), .SH .x24 .x31 (BitVec.ofNat 12 38),
  .LHU .x31 .x21 (BitVec.ofNat 12 8), .SH .x24 .x31 (BitVec.ofNat 12 40), .LHU .x31 .x21 (BitVec.ofNat 12 10), .SH .x24 .x31 (BitVec.ofNat 12 42),
  .LHU .x31 .x21 (BitVec.ofNat 12 12), .SH .x24 .x31 (BitVec.ofNat 12 44), .LHU .x31 .x21 (BitVec.ofNat 12 14), .SH .x24 .x31 (BitVec.ofNat 12 46),
  .LHU .x31 .x21 (BitVec.ofNat 12 16), .SH .x24 .x31 (BitVec.ofNat 12 48), .LHU .x31 .x21 (BitVec.ofNat 12 18), .SH .x24 .x31 (BitVec.ofNat 12 50),
  .LHU .x31 .x21 (BitVec.ofNat 12 20), .SH .x24 .x31 (BitVec.ofNat 12 52), .LHU .x31 .x21 (BitVec.ofNat 12 22), .SH .x24 .x31 (BitVec.ofNat 12 54),
  .LHU .x31 .x21 (BitVec.ofNat 12 24), .SH .x24 .x31 (BitVec.ofNat 12 56), .LHU .x31 .x21 (BitVec.ofNat 12 26), .SH .x24 .x31 (BitVec.ofNat 12 58),
  .LHU .x31 .x21 (BitVec.ofNat 12 28), .SH .x24 .x31 (BitVec.ofNat 12 60), .LHU .x31 .x21 (BitVec.ofNat 12 30), .SH .x24 .x31 (BitVec.ofNat 12 62),
  .JAL .x0 (BitVec.ofNat 21 1380), .ADDI .x12 .x23 (BitVec.ofNat 12 0), .ECALL, .JAL .x0 (BitVec.ofNat 21 1352)
]
theorem levelHighInstrs_len : levelHighInstrs.length = 88 := rfl
theorem levelHighInstrs_dec : checkDec ((List.range 88).map (fun j => cword (148 + j))) levelHighInstrs = true := by decide +kernel
theorem fetch_levelHighInstrs (j : Nat) (hj : j < 88) (s : MachineState) (pc : s.pc = wordPC (148 + j)) :
    fetch cimg s = some (.base (levelHighInstrs.getD j .EBREAK)) :=
  fetch_from_slice 148 levelHighInstrs (by simp [levelHighInstrs_len]) levelHighInstrs_dec j (by rw [levelHighInstrs_len]; exact hj) s pc

def levelTailInstrs : List Instr := [
  .ADD .x21 .x21 .x30, .SRLI .x6 .x6 (BitVec.ofNat 6 1), .ADDI .x29 .x29 (BitVec.ofNat 12 4095), .BNE .x29 .x0 (BitVec.ofNat 13 7488),
  .SLLI .x7 .x6 (BitVec.ofNat 6 3), .ADD .x7 .x26 .x7, .SLLI .x28 .x6 (BitVec.ofNat 6 5), .ADD .x28 .x25 .x28,
  .LD .x29 .x7 (BitVec.ofNat 12 0), .BEQ .x29 .x0 (BitVec.ofNat 13 56), .LD .x29 .x28 (BitVec.ofNat 12 0), .LD .x30 .x23 (BitVec.ofNat 12 0),
  .BNE .x29 .x30 (BitVec.ofNat 13 464), .LD .x29 .x28 (BitVec.ofNat 12 8), .LD .x30 .x23 (BitVec.ofNat 12 8), .BNE .x29 .x30 (BitVec.ofNat 13 452),
  .LD .x29 .x28 (BitVec.ofNat 12 16), .LD .x30 .x23 (BitVec.ofNat 12 16), .BNE .x29 .x30 (BitVec.ofNat 13 440), .LD .x29 .x28 (BitVec.ofNat 12 24),
  .LD .x30 .x23 (BitVec.ofNat 12 24), .BNE .x29 .x30 (BitVec.ofNat 13 428), .JAL .x0 (BitVec.ofNat 21 44), .LD .x31 .x23 (BitVec.ofNat 12 0),
  .SD .x28 .x31 (BitVec.ofNat 12 0), .LD .x31 .x23 (BitVec.ofNat 12 8), .SD .x28 .x31 (BitVec.ofNat 12 8), .LD .x31 .x23 (BitVec.ofNat 12 16),
  .SD .x28 .x31 (BitVec.ofNat 12 16), .LD .x31 .x23 (BitVec.ofNat 12 24), .SD .x28 .x31 (BitVec.ofNat 12 24), .ADDI .x29 .x0 (BitVec.ofNat 12 1),
  .SD .x7 .x29 (BitVec.ofNat 12 0), .ADDI .x8 .x8 (BitVec.ofNat 12 8), .ADDI .x19 .x19 (BitVec.ofNat 12 256), .ADDI .x18 .x18 (BitVec.ofNat 12 4095),
  .BNE .x18 .x0 (BitVec.ofNat 13 7192), .JAL .x0 (BitVec.ofNat 21 6220)
]
theorem levelTailInstrs_len : levelTailInstrs.length = 38 := rfl
theorem levelTailInstrs_dec : checkDec ((List.range 38).map (fun j => cword (236 + j))) levelTailInstrs = true := by decide +kernel
theorem fetch_levelTailInstrs (j : Nat) (hj : j < 38) (s : MachineState) (pc : s.pc = wordPC (236 + j)) :
    fetch cimg s = some (.base (levelTailInstrs.getD j .EBREAK)) :=
  fetch_from_slice 236 levelTailInstrs (by simp [levelTailInstrs_len]) levelTailInstrs_dec j (by rw [levelTailInstrs_len]; exact hj) s pc

def quartetCopyInstrs : List Instr := [
  .LUI .x10 (BitVec.ofNat 20 3), .ADDI .x10 .x10 (BitVec.ofNat 12 1024), .ANDI .x7 .x6 (BitVec.ofNat 12 3), .XORI .x28 .x7 (BitVec.ofNat 12 0),
  .SLLI .x28 .x28 (BitVec.ofNat 6 5), .ADD .x28 .x10 .x28, .LD .x31 .x23 (BitVec.ofNat 12 0), .SD .x28 .x31 (BitVec.ofNat 12 72),
  .LD .x31 .x23 (BitVec.ofNat 12 8), .SD .x28 .x31 (BitVec.ofNat 12 80), .LD .x31 .x23 (BitVec.ofNat 12 16), .SD .x28 .x31 (BitVec.ofNat 12 88),
  .LD .x31 .x23 (BitVec.ofNat 12 24), .SD .x28 .x31 (BitVec.ofNat 12 96), .XORI .x28 .x7 (BitVec.ofNat 12 1), .SLLI .x28 .x28 (BitVec.ofNat 6 5),
  .ADD .x28 .x10 .x28, .LHU .x31 .x21 (BitVec.ofNat 12 0), .SH .x28 .x31 (BitVec.ofNat 12 72), .LHU .x31 .x21 (BitVec.ofNat 12 2),
  .SH .x28 .x31 (BitVec.ofNat 12 74), .LHU .x31 .x21 (BitVec.ofNat 12 4), .SH .x28 .x31 (BitVec.ofNat 12 76), .LHU .x31 .x21 (BitVec.ofNat 12 6),
  .SH .x28 .x31 (BitVec.ofNat 12 78), .LHU .x31 .x21 (BitVec.ofNat 12 8), .SH .x28 .x31 (BitVec.ofNat 12 80), .LHU .x31 .x21 (BitVec.ofNat 12 10),
  .SH .x28 .x31 (BitVec.ofNat 12 82), .LHU .x31 .x21 (BitVec.ofNat 12 12), .SH .x28 .x31 (BitVec.ofNat 12 84), .LHU .x31 .x21 (BitVec.ofNat 12 14),
  .SH .x28 .x31 (BitVec.ofNat 12 86), .LHU .x31 .x21 (BitVec.ofNat 12 16), .SH .x28 .x31 (BitVec.ofNat 12 88), .LHU .x31 .x21 (BitVec.ofNat 12 18),
  .SH .x28 .x31 (BitVec.ofNat 12 90), .LHU .x31 .x21 (BitVec.ofNat 12 20), .SH .x28 .x31 (BitVec.ofNat 12 92), .LHU .x31 .x21 (BitVec.ofNat 12 22),
  .SH .x28 .x31 (BitVec.ofNat 12 94), .LHU .x31 .x21 (BitVec.ofNat 12 24), .SH .x28 .x31 (BitVec.ofNat 12 96), .LHU .x31 .x21 (BitVec.ofNat 12 26),
  .SH .x28 .x31 (BitVec.ofNat 12 98), .LHU .x31 .x21 (BitVec.ofNat 12 28), .SH .x28 .x31 (BitVec.ofNat 12 100), .LHU .x31 .x21 (BitVec.ofNat 12 30),
  .SH .x28 .x31 (BitVec.ofNat 12 102), .ADDI .x21 .x21 (BitVec.ofNat 12 32), .XORI .x28 .x7 (BitVec.ofNat 12 2), .SLLI .x28 .x28 (BitVec.ofNat 6 5),
  .ADD .x28 .x10 .x28, .LHU .x31 .x21 (BitVec.ofNat 12 0), .SH .x28 .x31 (BitVec.ofNat 12 72), .LHU .x31 .x21 (BitVec.ofNat 12 2),
  .SH .x28 .x31 (BitVec.ofNat 12 74), .LHU .x31 .x21 (BitVec.ofNat 12 4), .SH .x28 .x31 (BitVec.ofNat 12 76), .LHU .x31 .x21 (BitVec.ofNat 12 6),
  .SH .x28 .x31 (BitVec.ofNat 12 78), .LHU .x31 .x21 (BitVec.ofNat 12 8), .SH .x28 .x31 (BitVec.ofNat 12 80), .LHU .x31 .x21 (BitVec.ofNat 12 10),
  .SH .x28 .x31 (BitVec.ofNat 12 82), .LHU .x31 .x21 (BitVec.ofNat 12 12), .SH .x28 .x31 (BitVec.ofNat 12 84), .LHU .x31 .x21 (BitVec.ofNat 12 14),
  .SH .x28 .x31 (BitVec.ofNat 12 86), .LHU .x31 .x21 (BitVec.ofNat 12 16), .SH .x28 .x31 (BitVec.ofNat 12 88), .LHU .x31 .x21 (BitVec.ofNat 12 18),
  .SH .x28 .x31 (BitVec.ofNat 12 90), .LHU .x31 .x21 (BitVec.ofNat 12 20), .SH .x28 .x31 (BitVec.ofNat 12 92), .LHU .x31 .x21 (BitVec.ofNat 12 22),
  .SH .x28 .x31 (BitVec.ofNat 12 94), .LHU .x31 .x21 (BitVec.ofNat 12 24), .SH .x28 .x31 (BitVec.ofNat 12 96), .LHU .x31 .x21 (BitVec.ofNat 12 26),
  .SH .x28 .x31 (BitVec.ofNat 12 98), .LHU .x31 .x21 (BitVec.ofNat 12 28), .SH .x28 .x31 (BitVec.ofNat 12 100), .LHU .x31 .x21 (BitVec.ofNat 12 30),
  .SH .x28 .x31 (BitVec.ofNat 12 102), .ADDI .x21 .x21 (BitVec.ofNat 12 32), .XORI .x28 .x7 (BitVec.ofNat 12 3), .SLLI .x28 .x28 (BitVec.ofNat 6 5),
  .ADD .x28 .x10 .x28, .LHU .x31 .x21 (BitVec.ofNat 12 0), .SH .x28 .x31 (BitVec.ofNat 12 72), .LHU .x31 .x21 (BitVec.ofNat 12 2),
  .SH .x28 .x31 (BitVec.ofNat 12 74), .LHU .x31 .x21 (BitVec.ofNat 12 4), .SH .x28 .x31 (BitVec.ofNat 12 76), .LHU .x31 .x21 (BitVec.ofNat 12 6),
  .SH .x28 .x31 (BitVec.ofNat 12 78), .LHU .x31 .x21 (BitVec.ofNat 12 8), .SH .x28 .x31 (BitVec.ofNat 12 80), .LHU .x31 .x21 (BitVec.ofNat 12 10),
  .SH .x28 .x31 (BitVec.ofNat 12 82), .LHU .x31 .x21 (BitVec.ofNat 12 12), .SH .x28 .x31 (BitVec.ofNat 12 84), .LHU .x31 .x21 (BitVec.ofNat 12 14),
  .SH .x28 .x31 (BitVec.ofNat 12 86), .LHU .x31 .x21 (BitVec.ofNat 12 16), .SH .x28 .x31 (BitVec.ofNat 12 88), .LHU .x31 .x21 (BitVec.ofNat 12 18),
  .SH .x28 .x31 (BitVec.ofNat 12 90), .LHU .x31 .x21 (BitVec.ofNat 12 20), .SH .x28 .x31 (BitVec.ofNat 12 92), .LHU .x31 .x21 (BitVec.ofNat 12 22),
  .SH .x28 .x31 (BitVec.ofNat 12 94), .LHU .x31 .x21 (BitVec.ofNat 12 24), .SH .x28 .x31 (BitVec.ofNat 12 96), .LHU .x31 .x21 (BitVec.ofNat 12 26),
  .SH .x28 .x31 (BitVec.ofNat 12 98), .LHU .x31 .x21 (BitVec.ofNat 12 28), .SH .x28 .x31 (BitVec.ofNat 12 100), .LHU .x31 .x21 (BitVec.ofNat 12 30),
  .SH .x28 .x31 (BitVec.ofNat 12 102), .ADDI .x21 .x21 (BitVec.ofNat 12 32), .XORI .x6 .x6 (BitVec.ofNat 12 4), .JAL .x0 (BitVec.ofNat 21 308),
  .SRLI .x6 .x6 (BitVec.ofNat 6 2), .ADD .x6 .x6 .x20, .JAL .x0 (BitVec.ofNat 21 2095420)
]
theorem quartetCopyInstrs_len : quartetCopyInstrs.length = 127 := rfl
theorem quartetCopyInstrs_dec : checkDec ((List.range 127).map (fun j => cword (367 + j))) quartetCopyInstrs = true := by decide +kernel
theorem fetch_quartetCopyInstrs (j : Nat) (hj : j < 127) (s : MachineState) (pc : s.pc = wordPC (367 + j)) :
    fetch cimg s = some (.base (quartetCopyInstrs.getD j .EBREAK)) :=
  fetch_from_slice 367 quartetCopyInstrs (by simp [quartetCopyInstrs_len]) quartetCopyInstrs_dec j (by rw [quartetCopyInstrs_len]; exact hj) s pc

def leafDispatchInstrs : List Instr := [
  .LD .x6 .x8 (BitVec.ofNat 12 0), .REMU .x7 .x6 .x26, .ADDI .x29 .x0 (BitVec.ofNat 12 11), .REMU .x7 .x7 .x29,
  .BEQ .x7 .x0 (BitVec.ofNat 13 8), .JAL .x0 (BitVec.ofNat 21 2095248)
]
theorem leafDispatchInstrs_len : leafDispatchInstrs.length = 6 := rfl
theorem leafDispatchInstrs_dec : checkDec ((List.range 6).map (fun j => cword (494 + j))) leafDispatchInstrs = true := by decide +kernel
theorem fetch_leafDispatchInstrs (j : Nat) (hj : j < 6) (s : MachineState) (pc : s.pc = wordPC (494 + j)) :
    fetch cimg s = some (.base (leafDispatchInstrs.getD j .EBREAK)) :=
  fetch_from_slice 494 leafDispatchInstrs (by simp [leafDispatchInstrs_len]) leafDispatchInstrs_dec j (by rw [leafDispatchInstrs_len]; exact hj) s pc

def leafAInstrs : List Instr := [
  .SLLI .x28 .x6 (BitVec.ofNat 6 8), .ADD .x28 .x3 .x28, .ADDI .x10 .x19 (BitVec.ofNat 12 96), .ADDI .x11 .x0 (BitVec.ofNat 12 200),
  .ADDI .x13 .x0 (BitVec.ofNat 12 1), .LHU .x31 .x21 (BitVec.ofNat 12 0), .SH .x4 .x31 (BitVec.ofNat 12 0), .LHU .x31 .x21 (BitVec.ofNat 12 2),
  .SH .x4 .x31 (BitVec.ofNat 12 2), .LHU .x31 .x21 (BitVec.ofNat 12 4), .SH .x4 .x31 (BitVec.ofNat 12 4), .LHU .x31 .x21 (BitVec.ofNat 12 6),
  .SH .x4 .x31 (BitVec.ofNat 12 6), .LHU .x31 .x21 (BitVec.ofNat 12 8), .SH .x4 .x31 (BitVec.ofNat 12 8), .LHU .x31 .x21 (BitVec.ofNat 12 10),
  .SH .x4 .x31 (BitVec.ofNat 12 10), .LHU .x31 .x21 (BitVec.ofNat 12 12), .SH .x4 .x31 (BitVec.ofNat 12 12), .LHU .x31 .x21 (BitVec.ofNat 12 14),
  .SH .x4 .x31 (BitVec.ofNat 12 14), .LUI .x12 (BitVec.ofNat 20 2), .ADDI .x12 .x12 (BitVec.ofNat 12 1024), .ECALL,
  .LD .x31 .x10 (BitVec.ofNat 12 4040), .SD .x12 .x31 (BitVec.ofNat 12 200), .LD .x31 .x10 (BitVec.ofNat 12 4048), .SD .x12 .x31 (BitVec.ofNat 12 208),
  .LD .x31 .x10 (BitVec.ofNat 12 4056), .SD .x12 .x31 (BitVec.ofNat 12 216), .LD .x31 .x10 (BitVec.ofNat 12 4064), .SD .x12 .x31 (BitVec.ofNat 12 224),
  .LD .x31 .x10 (BitVec.ofNat 12 4072), .SD .x12 .x31 (BitVec.ofNat 12 232), .LD .x31 .x10 (BitVec.ofNat 12 4080), .SD .x12 .x31 (BitVec.ofNat 12 240),
  .LD .x31 .x10 (BitVec.ofNat 12 4088), .SD .x12 .x31 (BitVec.ofNat 12 248), .LD .x31 .x10 (BitVec.ofNat 12 0), .SD .x12 .x31 (BitVec.ofNat 12 256),
  .LD .x31 .x10 (BitVec.ofNat 12 8), .SD .x12 .x31 (BitVec.ofNat 12 264), .LD .x31 .x10 (BitVec.ofNat 12 16), .SD .x12 .x31 (BitVec.ofNat 12 272),
  .LD .x31 .x10 (BitVec.ofNat 12 24), .SD .x12 .x31 (BitVec.ofNat 12 280), .LD .x31 .x10 (BitVec.ofNat 12 32), .SD .x12 .x31 (BitVec.ofNat 12 288),
  .LD .x31 .x10 (BitVec.ofNat 12 40), .SD .x12 .x31 (BitVec.ofNat 12 296), .LD .x31 .x10 (BitVec.ofNat 12 48), .SD .x12 .x31 (BitVec.ofNat 12 304),
  .LD .x31 .x10 (BitVec.ofNat 12 56), .SD .x12 .x31 (BitVec.ofNat 12 312), .LD .x31 .x10 (BitVec.ofNat 12 64), .SD .x12 .x31 (BitVec.ofNat 12 320),
  .LD .x31 .x4 (BitVec.ofNat 12 0), .SD .x12 .x31 (BitVec.ofNat 12 328), .LD .x31 .x4 (BitVec.ofNat 12 8), .SD .x12 .x31 (BitVec.ofNat 12 336),
  .ADDI .x31 .x28 (BitVec.ofNat 12 4080), .SD .x12 .x31 (BitVec.ofNat 12 160), .ADDI .x10 .x12 (BitVec.ofNat 12 144), .ADDI .x12 .x23 (BitVec.ofNat 12 0),
  .ECALL, .ADDI .x21 .x21 (BitVec.ofNat 12 16), .JAL .x0 (BitVec.ofNat 21 2096356)
]
theorem leafAInstrs_len : leafAInstrs.length = 67 := rfl
theorem leafAInstrs_dec : checkDec ((List.range 67).map (fun j => cword (500 + j))) leafAInstrs = true := by decide +kernel
theorem fetch_leafAInstrs (j : Nat) (hj : j < 67) (s : MachineState) (pc : s.pc = wordPC (500 + j)) :
    fetch cimg s = some (.base (leafAInstrs.getD j .EBREAK)) :=
  fetch_from_slice 500 leafAInstrs (by simp [leafAInstrs_len]) leafAInstrs_dec j (by rw [leafAInstrs_len]; exact hj) s pc

def quartetTailInstrs : List Instr := [
  .ANDI .x28 .x6 (BitVec.ofNat 12 4), .ADDI .x12 .x23 (BitVec.ofNat 12 0), .BNE .x28 .x0 (BitVec.ofNat 13 8), .ADDI .x12 .x23 (BitVec.ofNat 12 3928),
  .ECALL, .JAL .x0 (BitVec.ofNat 21 2096828)
]
theorem quartetTailInstrs_len : quartetTailInstrs.length = 6 := rfl
theorem quartetTailInstrs_dec : checkDec ((List.range 6).map (fun j => cword (567 + j))) quartetTailInstrs = true := by decide +kernel
theorem fetch_quartetTailInstrs (j : Nat) (hj : j < 6) (s : MachineState) (pc : s.pc = wordPC (567 + j)) :
    fetch cimg s = some (.base (quartetTailInstrs.getD j .EBREAK)) :=
  fetch_from_slice 567 quartetTailInstrs (by simp [quartetTailInstrs_len]) quartetTailInstrs_dec j (by rw [quartetTailInstrs_len]; exact hj) s pc

def levelDispatchInstrs : List Instr := [
  .ADDI .x7 .x0 (BitVec.ofNat 12 14), .BEQ .x29 .x7 (BitVec.ofNat 13 8), .SH .x23 .x0 (BitVec.ofNat 12 30), .JAL .x0 (BitVec.ofNat 21 2095792),
  .ADDI .x10 .x24 (BitVec.ofNat 12 0), .ADDI .x7 .x0 (BitVec.ofNat 12 10), .BGEU .x29 .x7 (BitVec.ofNat 13 6808), .ADDI .x7 .x0 (BitVec.ofNat 12 9),
  .BEQ .x29 .x7 (BitVec.ofNat 13 160), .ANDI .x7 .x6 (BitVec.ofNat 12 1), .ADDI .x28 .x24 (BitVec.ofNat 12 60), .BEQ .x7 .x0 (BitVec.ofNat 13 8),
  .ADDI .x28 .x24 (BitVec.ofNat 12 28), .ADDI .x7 .x0 (BitVec.ofNat 12 1), .BEQ .x29 .x7 (BitVec.ofNat 13 4), .JAL .x0 (BitVec.ofNat 21 3988)
]
theorem levelDispatchInstrs_len : levelDispatchInstrs.length = 16 := rfl
theorem levelDispatchInstrs_dec : checkDec ((List.range 16).map (fun j => cword (573 + j))) levelDispatchInstrs = true := by decide +kernel
theorem fetch_levelDispatchInstrs (j : Nat) (hj : j < 16) (s : MachineState) (pc : s.pc = wordPC (573 + j)) :
    fetch cimg s = some (.base (levelDispatchInstrs.getD j .EBREAK)) :=
  fetch_from_slice 573 levelDispatchInstrs (by simp [levelDispatchInstrs_len]) levelDispatchInstrs_dec j (by rw [levelDispatchInstrs_len]; exact hj) s pc

def narrowTailInstrs : List Instr := [
  .SW .x28 .x31 (BitVec.ofNat 12 0), .ADDI .x30 .x0 (BitVec.ofNat 12 32), .ADDI .x12 .x23 (BitVec.ofNat 12 0), .ECALL,
  .LHU .x31 .x23 (BitVec.ofNat 12 28), .SLLI .x31 .x31 (BitVec.ofNat 6 50), .SRLI .x31 .x31 (BitVec.ofNat 6 50), .SW .x23 .x31 (BitVec.ofNat 12 28),
  .JAL .x0 (BitVec.ofNat 21 2095588)
]
theorem narrowTailInstrs_len : narrowTailInstrs.length = 9 := rfl
theorem narrowTailInstrs_dec : checkDec ((List.range 9).map (fun j => cword (619 + j))) narrowTailInstrs = true := by decide +kernel
theorem fetch_narrowTailInstrs (j : Nat) (hj : j < 9) (s : MachineState) (pc : s.pc = wordPC (619 + j)) :
    fetch cimg s = some (.base (narrowTailInstrs.getD j .EBREAK)) :=
  fetch_from_slice 619 narrowTailInstrs (by simp [narrowTailInstrs_len]) narrowTailInstrs_dec j (by rw [narrowTailInstrs_len]; exact hj) s pc

/-! ### Section 2: PC, register, byte, halfword, dword, and ECALL helpers -/

theorem ord_remu (t : MachineState) (rd rs1 rs2 : Reg) :
    ordinaryStep t (.base (.REMU rd rs1 rs2)) = some (execInstrBr t (.REMU rd rs1 rs2)) := by
  simp [ordinaryStep, memoryArgumentsValid, memAccess]

theorem se12_neg (k : Nat) (hk0 : 0 < k) (hk : k ≤ 2048) :
    signExtend12 (BitVec.ofNat 12 (4096 - k)) = BitVec.ofNat 64 (2 ^ 64 - k) := by
  unfold signExtend12
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend]
  have hto : (BitVec.ofNat 12 (4096 - k)).toNat = 4096 - k := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hmsb : (BitVec.ofNat 12 (4096 - k)).msb = true := by
    rw [BitVec.msb_eq_true_iff_two_mul_ge, hto]; omega
  rw [hmsb]; simp only [↓reduceIte, BitVec.toNat_setWidth, hto, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 2 ^ 64 - k < 2 ^ 64)]
  omega

theorem se13_neg_at (base k : Nat) (hk0 : 0 < k) (hk : k ≤ 4096) (hdvd : k % 4 = 0)
    (hge : k / 4 ≤ base) (hfit : 4096 + 4 * base < 2 ^ 64) :
    wordPC base + signExtend13 (BitVec.ofNat 13 (8192 - k)) = wordPC (base - k / 4) := by
  unfold wordPC signExtend13
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_signExtend]
  have hto : (BitVec.ofNat 13 (8192 - k)).toNat = 8192 - k := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hmsb : (BitVec.ofNat 13 (8192 - k)).msb = true := by
    rw [BitVec.msb_eq_true_iff_two_mul_ge, hto]; omega
  rw [hmsb]; simp only [↓reduceIte, BitVec.toNat_setWidth, hto, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hfit, Nat.mod_eq_of_lt (by omega : 4096 + 4 * (base - k / 4) < 2 ^ 64)]
  omega

theorem se21_pos_at (base imm tgt : Nat) (himm : imm < 2 ^ 20) (hdvd : imm % 4 = 0)
    (htgt : tgt = base + imm / 4) (hfit : 4096 + 4 * tgt < 2 ^ 64) :
    wordPC base + signExtend21 (BitVec.ofNat 21 imm) = wordPC tgt := by
  unfold wordPC signExtend21
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_signExtend]
  have hto : (BitVec.ofNat 21 imm).toNat = imm := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hmsb : (BitVec.ofNat 21 imm).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, hto]; omega
  rw [hmsb]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, BitVec.toNat_setWidth, hto,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4096 + 4 * base < 2 ^ 64),
    Nat.mod_eq_of_lt hfit]
  omega

theorem se21_neg_at (base k tgt : Nat) (hk0 : 0 < k) (hk : k ≤ 2 ^ 20) (hdvd : k % 4 = 0)
    (hge : k / 4 ≤ base) (htgt : tgt = base - k / 4) (hfit : 4096 + 4 * base < 2 ^ 64) :
    wordPC base + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - k)) = wordPC tgt := by
  unfold wordPC signExtend21
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_signExtend]
  have hto : (BitVec.ofNat 21 (2 ^ 21 - k)).toNat = 2 ^ 21 - k := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hmsb : (BitVec.ofNat 21 (2 ^ 21 - k)).msb = true := by
    rw [BitVec.msb_eq_true_iff_two_mul_ge, hto]; omega
  rw [hmsb]; simp only [↓reduceIte, BitVec.toNat_setWidth, hto, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hfit, Nat.mod_eq_of_lt (by omega : 4096 + 4 * tgt < 2 ^ 64)]
  omega

theorem lui_val (v : Nat) (hv : v < 2 ^ 19) :
    ((BitVec.ofNat 20 v).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 (v * 4096) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend]
  have hto : ((BitVec.ofNat 20 v).zeroExtend 32 <<< 12 : BitVec 32).toNat = v * 4096 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : v < 2 ^ 20), Nat.mod_eq_of_lt (by omega : v < 2 ^ 32),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : v * 2 ^ 12 < 2 ^ 32)]
    ring
  have hmsb : ((BitVec.ofNat 20 v).zeroExtend 32 <<< 12 : BitVec 32).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, hto]; omega
  rw [hmsb]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, BitVec.toNat_setWidth, hto,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : v * 4096 < 2 ^ 64)]

theorem getReg_setReg_x0 (s : MachineState) (v : Word) (r : Reg) :
    (s.setReg .x0 v).getReg r = s.getReg r := by
  simp [MachineState.setReg, MachineState.getReg]

theorem byteOffset_ofNat_lt (a : Nat) (ha : a < 2 ^ 64) :
    byteOffset (BitVec.ofNat 64 a) = a % 8 := by
  unfold byteOffset
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
  exact Nat.and_two_pow_sub_one_eq_mod a 3

theorem getByte_extract_bit (w : Word) (pos i : Nat) (hpos : pos < 8) (hi : i < 8) :
    (extractByte w pos).getLsbD i = w.getLsbD (pos * 8 + i) := by
  unfold extractByte
  simp [hi, BitVec.getLsbD_ushiftRight, Nat.add_comm i (pos * 8)]

/-- Cleaner `MEM_CAP`-bounded corollary avoiding the unreachable `b ≥ 2^64` branch. -/
theorem getByte_setHalfword_lt (s : MachineState) (dst : Nat) (h : BitVec 16) (b : Nat)
    (hal : dst % 2 = 0) (hfit : dst + 2 ≤ MEM_CAP) (hb_lt : b < 2 ^ 64) :
    (s.setHalfword (BitVec.ofNat 64 dst) h).getByte (BitVec.ofNat 64 b) =
      if b = dst then h.extractLsb' 0 8
      else if b = dst + 1 then h.extractLsb' 8 8
      else s.getByte (BitVec.ofNat 64 b) := by
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  unfold MachineState.setHalfword MachineState.getByte
  rw [alignToDword_ofNat_lt dst (by omega), alignToDword_ofNat_lt b hb_lt,
      byteOffset_ofNat_lt dst (by omega), byteOffset_ofNat_lt b hb_lt]
  by_cases hsame : b - b % 8 = dst - dst % 8
  · rw [hsame, getMem_setMem_self]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getByte_extract_bit _ _ _ (by omega) hi]
    unfold replaceHalfword
    by_cases h0 : b = dst
    · rw [if_pos h0, h0]
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
      have hmask : (0xFFFF#64).getLsbD (dst % 8 * 8 + i - dst % 8 / 2 * 16) = true := by
        have hk : dst % 8 * 8 + i - dst % 8 / 2 * 16 < 16 := by omega
        interval_cases (dst % 8 * 8 + i - dst % 8 / 2 * 16) <;> decide
      simp [show dst % 8 * 8 + i < 64 by omega, show ¬ (dst % 8 * 8 + i < dst % 8 / 2 * 16) by omega,
        hmask, show dst % 8 * 8 + i - dst % 8 / 2 * 16 = i by omega, hi,
        show i < 64 by omega, show (65535#64).getLsbD i = true by interval_cases i <;> decide]
    · by_cases h1 : b = dst + 1
      · rw [if_neg h0, if_pos h1, h1]
        have hrem : (dst + 1) % 8 = dst % 8 + 1 := by omega
        rw [hrem]
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
          BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
        have hmask : (0xFFFF#64).getLsbD ((dst % 8 + 1) * 8 + i - dst % 8 / 2 * 16) = true := by
          have hk : (dst % 8 + 1) * 8 + i - dst % 8 / 2 * 16 < 16 := by omega
          interval_cases ((dst % 8 + 1) * 8 + i - dst % 8 / 2 * 16) <;> decide
        simp [show (dst % 8 + 1) * 8 + i < 64 by omega,
          show ¬ ((dst % 8 + 1) * 8 + i < dst % 8 / 2 * 16) by omega,
          hmask, show (dst % 8 + 1) * 8 + i - dst % 8 / 2 * 16 = 8 + i by omega, hi,
          show 8 + i < 64 by omega, show (65535#64).getLsbD (8 + i) = true by interval_cases i <;> decide]
      · rw [if_neg h0, if_neg h1, getByte_extract_bit _ _ _ (by omega) hi]
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
          BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
        have hdisj : b % 8 * 8 + i < dst % 8 / 2 * 16 ∨ dst % 8 / 2 * 16 + 16 ≤ b % 8 * 8 + i := by
          omega
        rcases hdisj with hlo | hhi
        · simp [hlo, show b % 8 * 8 + i < 64 by omega]
        · have hmask : (0xFFFF#64).getLsbD (b % 8 * 8 + i - dst % 8 / 2 * 16) = false := by
            show Nat.testBit 65535 (b % 8 * 8 + i - dst % 8 / 2 * 16) = false
            exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 65535 < 2 ^ 16 by decide) (Nat.pow_le_pow_right (by norm_num) (by omega)))
          have hz : h.getLsbD (b % 8 * 8 + i - dst % 8 / 2 * 16) = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le h.isLt (Nat.pow_le_pow_right (by norm_num) (by omega)))
          simp [show ¬ (b % 8 * 8 + i < dst % 8 / 2 * 16) by omega, hmask, hz, show b % 8 * 8 + i < 64 by omega]
  · rw [if_neg (by omega), if_neg (by omega)]
    have hne : BitVec.ofNat 64 (b - b % 8) ≠ BitVec.ofNat 64 (dst - dst % 8) := by
      intro heq
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : b - b % 8 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : dst - dst % 8 < 2 ^ 64)] at ht
      exact hsame ht
    rw [MachineState.getMem_setMem_ne hne]

theorem getHalfword_bytes (s : MachineState) (src : Nat) (hal : src % 2 = 0) (hfit : src + 2 ≤ MEM_CAP) :
    (s.getHalfword (BitVec.ofNat 64 src)).extractLsb' 0 8 = s.getByte (BitVec.ofNat 64 src) ∧
    (s.getHalfword (BitVec.ofNat 64 src)).extractLsb' 8 8 = s.getByte (BitVec.ofNat 64 (src + 1)) := by
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    unfold MachineState.getHalfword MachineState.getByte extractHalfword <;>
    rw [alignToDword_ofNat_lt src (by omega), byteOffset_ofNat_lt src (by omega)]
  · rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, getByte_extract_bit _ _ _ (by omega) hi,
        BitVec.getLsbD_ushiftRight]
    simp [hi, show i < 16 by omega, show src % 8 / 2 * 16 + i = src % 8 * 8 + i by omega]
  · rw [alignToDword_ofNat_lt (src + 1) (by omega), byteOffset_ofNat_lt (src + 1) (by omega),
        show src + 1 - (src + 1) % 8 = src - src % 8 by omega,
        BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, getByte_extract_bit _ _ _ (by omega) hi,
        BitVec.getLsbD_ushiftRight]
    simp [hi, show 8 + i < 16 by omega, show src % 8 / 2 * 16 + (8 + i) = (src + 1) % 8 * 8 + i by omega]

theorem getByte_setMem_lt (s : MachineState) (dst : Nat) (v : Word) (b : Nat)
    (hal : dst % 8 = 0) (hfit : dst + 8 ≤ MEM_CAP) (hb_lt : b < 2 ^ 64) :
    (s.setMem (BitVec.ofNat 64 dst) v).getByte (BitVec.ofNat 64 b) =
      if dst ≤ b ∧ b < dst + 8 then v.extractLsb' (8 * (b - dst)) 8
      else s.getByte (BitVec.ofNat 64 b) := by
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  unfold MachineState.getByte
  rw [alignToDword_ofNat_lt b hb_lt, byteOffset_ofNat_lt b hb_lt]
  by_cases hin : dst ≤ b ∧ b < dst + 8
  · rw [if_pos hin, show b - b % 8 = dst by omega, getMem_setMem_self]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [getByte_extract_bit _ _ _ (by omega) hi, BitVec.getLsbD_extractLsb']
    simp [hi, show b % 8 * 8 + i = 8 * (b - dst) + i by omega]
  · rw [if_neg hin]
    have hne : BitVec.ofNat 64 (b - b % 8) ≠ BitVec.ofNat 64 dst := by
      intro heq
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : b - b % 8 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : dst < 2 ^ 64)] at ht
      omega
    rw [MachineState.getMem_setMem_ne hne]

/-! ### Generic halfword & dword copy loops (`LHU; SH` × `m` and `LD; SD` × `m`) -/

def hwordCopySeq (rs1 rs2 : Reg) (srcOff dstOff m : Nat) : List Instr :=
  (List.range m).flatMap fun i =>
    [.LHU .x31 rs1 (BitVec.ofNat 12 (srcOff + 2 * i)),
     .SH rs2 .x31 (BitVec.ofNat 12 (dstOff + 2 * i))]

def dwordCopySeq (rs1 rs2 : Reg) (srcOff dstOff m : Nat) : List Instr :=
  (List.range m).flatMap fun i =>
    [.LD .x31 rs1 (BitVec.ofNat 12 (srcOff + 8 * i)),
     .SD rs2 .x31 (BitVec.ofNat 12 (dstOff + 8 * i))]

theorem copy_hwords_run (s : MachineState) (rs1 rs2 : Reg)
    (srcBase dstBase srcOff dstOff m pcBase fuel : Nat)
    (hrs1 : rs1 ≠ .x31) (hrs2 : rs2 ≠ .x31)
    (hsrc_reg : s.getReg rs1 = BitVec.ofNat 64 srcBase)
    (hdst_reg : s.getReg rs2 = BitVec.ofNat 64 dstBase)
    (hpc : s.pc = wordPC pcBase)
    (hsrc_al : srcBase % 2 = 0) (hdst_al : dstBase % 2 = 0)
    (hso_al : srcOff % 2 = 0) (hdo_al : dstOff % 2 = 0)
    (hso_lt : srcOff + 2 * m < 2048) (hdo_lt : dstOff + 2 * m < 2048)
    (hsrc_fit : srcBase + srcOff + 2 * m ≤ MEM_CAP)
    (hdst_fit : dstBase + dstOff + 2 * m ≤ MEM_CAP)
    (hdisj : srcBase + srcOff + 2 * m ≤ dstBase + dstOff ∨
             dstBase + dstOff + 2 * m ≤ srcBase + srcOff)
    (hfetch : ∀ j < 2 * m, ∀ u : MachineState, u.pc = wordPC (pcBase + j) →
      fetch cimg u = some (.base ((hwordCopySeq rs1 rs2 srcOff dstOff m).getD j .EBREAK))) :
    ∃ t : MachineState,
      t.pc = wordPC (pcBase + 2 * m) ∧
      (∀ r, r ≠ .x31 → t.getReg r = s.getReg r) ∧
      (∀ j < 2 * m, t.getByte (BitVec.ofNat 64 (dstBase + dstOff + j)) =
        s.getByte (BitVec.ofNat 64 (srcBase + srcOff + j))) ∧
      (∀ b < 2 ^ 64, (b < dstBase + dstOff ∨ dstBase + dstOff + 2 * m ≤ b) →
        t.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b)) ∧
      execute cimg (2 * m + fuel) s false =
        (do let z ← execute cimg fuel t false; pure (z.charge (2 * m) 0)) := by
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  induction m generalizing s srcOff dstOff pcBase fuel with
  | zero =>
    refine ⟨s, by simpa using hpc, fun _ _ => rfl, fun _ hj => by omega,
      fun _ _ _ => rfl, ?_⟩
    simp only [Nat.mul_zero, Nat.zero_add]
    have hid : (fun z : Execution => (Pure.pure (z.charge 0 0) : OracleComp World Execution)) = Pure.pure := by
      funext z; cases z; simp [Execution.charge]
    rw [hid, bind_pure]
  | succ m ih =>
    let op0 := Instr.LHU .x31 rs1 (BitVec.ofNat 12 srcOff)
    let op1 := Instr.SH rs2 .x31 (BitVec.ofNat 12 dstOff)
    let s1 := execInstrBr s op0
    let s2 := execInstrBr s1 op1
    have hsa : s.getReg rs1 + signExtend12 (BitVec.ofNat 12 srcOff) = BitVec.ofNat 64 (srcBase + srcOff) := by
      rw [hsrc_reg, se12_ofNat_lt srcOff (by omega)]
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    have hda : s1.getReg rs2 + signExtend12 (BitVec.ofNat 12 dstOff) = BitVec.ofNat 64 (dstBase + dstOff) := by
      have hr2 : s1.getReg rs2 = BitVec.ofNat 64 dstBase := by
        dsimp only [s1, op0, execInstrBr]
        rw [getReg_setPC, getReg_setReg_ne _ _ _ _ hrs2, hdst_reg]
      rw [hr2, se12_ofNat_lt dstOff (by omega)]
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    have hstep0 : ordinaryStep s (.base op0) = some s1 :=
      ord_lhu s _ _ _
        (by rw [hsa, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show srcBase + srcOff < 2 ^ 64 by omega)]; omega)
        (by rw [hsa, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show srcBase + srcOff < 2 ^ 64 by omega)]; omega)
    have hstep1 : ordinaryStep s1 (.base op1) = some s2 :=
      ord_sh s1 _ _ _
        (by rw [hda, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show dstBase + dstOff < 2 ^ 64 by omega)]; omega)
        (by rw [hda, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show dstBase + dstOff < 2 ^ 64 by omega)]; omega)
    have p1 : s1.pc = wordPC (pcBase + 1) := by dsimp only [s1, op0, execInstrBr]; rw [pc_setPC, hpc, wordPC_add4]
    have p2 : s2.pc = wordPC (pcBase + 2) := by dsimp only [s2, op1, execInstrBr]; rw [pc_setPC, p1, wordPC_add4]
    have hreg2 : ∀ r, r ≠ .x31 → s2.getReg r = s.getReg r := fun r hr => by
      dsimp only [s2, s1, op1, op0, execInstrBr]
      unfold MachineState.setHalfword
      rw [getReg_setPC, getReg_setMem, getReg_setPC, getReg_setReg_ne _ _ _ _ hr]
    have hval1 : (s1.getReg .x31).truncate 16 = s.getHalfword (BitVec.ofNat 64 (srcBase + srcOff)) := by
      dsimp only [s1, op0, execInstrBr]
      rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x31 ≠ .x0), hsa]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.getLsbD_setWidth, hi]
    have hmem2 : s2.mem = (s.setHalfword (BitVec.ofNat 64 (dstBase + dstOff))
        (s.getHalfword (BitVec.ofNat 64 (srcBase + srcOff)))).mem := by
      dsimp only [s2, op1, execInstrBr]
      rw [mem_setPC, hda, hval1]
      rfl
    have hgb2 : ∀ b < 2 ^ 64, s2.getByte (BitVec.ofNat 64 b) =
        if b = dstBase + dstOff then s.getByte (BitVec.ofNat 64 (srcBase + srcOff))
        else if b = dstBase + dstOff + 1 then s.getByte (BitVec.ofNat 64 (srcBase + srcOff + 1))
        else s.getByte (BitVec.ofNat 64 b) := fun b hb => by
      have hgm : s2.getByte (BitVec.ofNat 64 b) =
          (s.setHalfword (BitVec.ofNat 64 (dstBase + dstOff))
            (s.getHalfword (BitVec.ofNat 64 (srcBase + srcOff)))).getByte (BitVec.ofNat 64 b) := by
        simp [MachineState.getByte, MachineState.getMem, hmem2]
      rw [hgm, getByte_setHalfword_lt s (dstBase + dstOff) _ b (by omega) (by omega) hb]
      have hhb := getHalfword_bytes s (srcBase + srcOff) (by omega) (by omega)
      rw [hhb.1, hhb.2]
    have htail_fetch : ∀ j < 2 * m, ∀ u : MachineState, u.pc = wordPC (pcBase + 2 + j) →
        fetch cimg u = some (.base ((hwordCopySeq rs1 rs2 (srcOff + 2) (dstOff + 2) m).getD j .EBREAK)) := by
      intro j hj u hu
      have hf := hfetch (2 + j) (by omega) u (by rw [hu]; congr 1; omega)
      have hseq : (hwordCopySeq rs1 rs2 srcOff dstOff (m + 1)).getD (2 + j) .EBREAK =
          (hwordCopySeq rs1 rs2 (srcOff + 2) (dstOff + 2) m).getD j .EBREAK := by
        unfold hwordCopySeq
        rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
        have hlen : [Instr.LHU .x31 rs1 (BitVec.ofNat 12 (srcOff + 2 * 0)),
            Instr.SH rs2 .x31 (BitVec.ofNat 12 (dstOff + 2 * 0))].length = 2 := rfl
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, show 2 + j - 2 = j by omega, ← List.getD_eq_getElem?_getD]
        congr 1; apply List.flatMap_congr; intro i _
        simp [show srcOff + 2 * (i + 1) = srcOff + 2 + 2 * i by omega,
              show dstOff + 2 * (i + 1) = dstOff + 2 + 2 * i by omega]
      rwa [hseq] at hf
    obtain ⟨t, ht_pc, ht_reg, ht_in, ht_out, ht_run⟩ :=
      ih s2 (srcOff + 2) (dstOff + 2) (pcBase + 2) fuel
        ((hreg2 rs1 hrs1).trans hsrc_reg) ((hreg2 rs2 hrs2).trans hdst_reg) p2
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) htail_fetch
    refine ⟨t, by rw [ht_pc]; congr 1; omega,
      fun r hr => (ht_reg r hr).trans (hreg2 r hr), ?_, ?_, ?_⟩
    · intro j hj
      by_cases hj2 : j < 2
      · have hout := ht_out (dstBase + dstOff + j) (by omega) (Or.inl (by omega))
        rw [hout, hgb2 (dstBase + dstOff + j) (by omega)]
        by_cases hj0 : j = 0
        · subst hj0; simp
        · have hj1 : j = 1 := by omega
          subst hj1; simp [show dstBase + dstOff + 1 ≠ dstBase + dstOff by omega]
      · have hin := ht_in (j - 2) (by omega)
        rw [show dstBase + (dstOff + 2) + (j - 2) = dstBase + dstOff + j by omega,
            show srcBase + (srcOff + 2) + (j - 2) = srcBase + srcOff + j by omega] at hin
        rw [hin, hgb2 (srcBase + srcOff + j) (by omega)]
        rw [if_neg (by omega), if_neg (by omega)]
    · intro b hb hbd
      rw [ht_out b hb (by rcases hbd with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]),
          hgb2 b hb, if_neg (by omega), if_neg (by omega)]
    · have hf0 := hfetch 0 (by omega) s (by rw [hpc]; simp)
      have hf1 := hfetch 1 (by omega) s1 (by rw [p1])
      have he0 : (hwordCopySeq rs1 rs2 srcOff dstOff (m + 1)).getD 0 .EBREAK = op0 := by
        unfold hwordCopySeq; rw [List.range_succ_eq_map]; simp [op0]
      have he1 : (hwordCopySeq rs1 rs2 srcOff dstOff (m + 1)).getD 1 .EBREAK = op1 := by
        unfold hwordCopySeq; rw [List.range_succ_eq_map]; simp [op1]
      rw [he0] at hf0; rw [he1] at hf1
      rw [show 2 * (m + 1) + fuel = 1 + (1 + (2 * m + fuel)) by omega,
          exec_step_one s s1 _ _ hf0 hstep0,
          exec_step_one s1 s2 _ _ hf1 hstep1,
          ht_run]
      simp only [bind_assoc, pure_bind, charge_eq]
      have hc0 : instructionCycles (.base op0) = 1 := rfl
      have hc1 : instructionCycles (.base op1) = 1 := rfl
      rw [hc0, hc1, show 1 + (1 + 2 * m) = 2 * (m + 1) by omega]

theorem copy_dwords_run (s : MachineState) (rs1 rs2 : Reg)
    (srcBase dstBase srcOff dstOff m pcBase fuel : Nat)
    (hrs1 : rs1 ≠ .x31) (hrs2 : rs2 ≠ .x31)
    (hsrc_reg : s.getReg rs1 = BitVec.ofNat 64 srcBase)
    (hdst_reg : s.getReg rs2 = BitVec.ofNat 64 dstBase)
    (hpc : s.pc = wordPC pcBase)
    (hsrc_al : srcBase % 8 = 0) (hdst_al : dstBase % 8 = 0)
    (hso_al : srcOff % 8 = 0) (hdo_al : dstOff % 8 = 0)
    (hso_lt : srcOff + 8 * m < 2048) (hdo_lt : dstOff + 8 * m < 2048)
    (hsrc_fit : srcBase + srcOff + 8 * m ≤ MEM_CAP)
    (hdst_fit : dstBase + dstOff + 8 * m ≤ MEM_CAP)
    (hdisj : srcBase + srcOff + 8 * m ≤ dstBase + dstOff ∨
             dstBase + dstOff + 8 * m ≤ srcBase + srcOff)
    (hfetch : ∀ j < 2 * m, ∀ u : MachineState, u.pc = wordPC (pcBase + j) →
      fetch cimg u = some (.base ((dwordCopySeq rs1 rs2 srcOff dstOff m).getD j .EBREAK))) :
    ∃ t : MachineState,
      t.pc = wordPC (pcBase + 2 * m) ∧
      (∀ r, r ≠ .x31 → t.getReg r = s.getReg r) ∧
      (∀ j < 8 * m, t.getByte (BitVec.ofNat 64 (dstBase + dstOff + j)) =
        s.getByte (BitVec.ofNat 64 (srcBase + srcOff + j))) ∧
      (∀ b < 2 ^ 64, (b < dstBase + dstOff ∨ dstBase + dstOff + 8 * m ≤ b) →
        t.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b)) ∧
      execute cimg (2 * m + fuel) s false =
        (do let z ← execute cimg fuel t false; pure (z.charge (2 * m) 0)) := by
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  induction m generalizing s srcOff dstOff pcBase fuel with
  | zero =>
    refine ⟨s, by simpa using hpc, fun _ _ => rfl, fun _ hj => by omega,
      fun _ _ _ => rfl, ?_⟩
    simp only [Nat.mul_zero, Nat.zero_add]
    have hid : (fun z : Execution => (Pure.pure (z.charge 0 0) : OracleComp World Execution)) = Pure.pure := by
      funext z; cases z; simp [Execution.charge]
    rw [hid, bind_pure]
  | succ m ih =>
    let op0 := Instr.LD .x31 rs1 (BitVec.ofNat 12 srcOff)
    let op1 := Instr.SD rs2 .x31 (BitVec.ofNat 12 dstOff)
    let s1 := execInstrBr s op0
    let s2 := execInstrBr s1 op1
    have hsa : s.getReg rs1 + signExtend12 (BitVec.ofNat 12 srcOff) = BitVec.ofNat 64 (srcBase + srcOff) := by
      rw [hsrc_reg, se12_ofNat_lt srcOff (by omega)]
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    have hda : s1.getReg rs2 + signExtend12 (BitVec.ofNat 12 dstOff) = BitVec.ofNat 64 (dstBase + dstOff) := by
      have hr2 : s1.getReg rs2 = BitVec.ofNat 64 dstBase := by
        dsimp only [s1, op0, execInstrBr]
        rw [getReg_setPC, getReg_setReg_ne _ _ _ _ hrs2, hdst_reg]
      rw [hr2, se12_ofNat_lt dstOff (by omega)]
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    have hstep0 : ordinaryStep s (.base op0) = some s1 :=
      ord_ld s _ _ _
        (by rw [hsa, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show srcBase + srcOff < 2 ^ 64 by omega)]; omega)
        (by rw [hsa, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show srcBase + srcOff < 2 ^ 64 by omega)]; omega)
    have hstep1 : ordinaryStep s1 (.base op1) = some s2 :=
      ord_sd s1 _ _ _
        (by rw [hda, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show dstBase + dstOff < 2 ^ 64 by omega)]; omega)
        (by rw [hda, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show dstBase + dstOff < 2 ^ 64 by omega)]; omega)
    have p1 : s1.pc = wordPC (pcBase + 1) := by dsimp only [s1, op0, execInstrBr]; rw [pc_setPC, hpc, wordPC_add4]
    have p2 : s2.pc = wordPC (pcBase + 2) := by dsimp only [s2, op1, execInstrBr]; rw [pc_setPC, p1, wordPC_add4]
    have hreg2 : ∀ r, r ≠ .x31 → s2.getReg r = s.getReg r := fun r hr => by
      dsimp only [s2, s1, op1, op0, execInstrBr]
      rw [getReg_setPC, getReg_setMem, getReg_setPC, getReg_setReg_ne _ _ _ _ hr]
    have hval1 : s1.getReg .x31 = s.getMem (BitVec.ofNat 64 (srcBase + srcOff)) := by
      dsimp only [s1, op0, execInstrBr]
      rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x31 ≠ .x0), hsa]
    have hmem2 : s2.mem = (s.setMem (BitVec.ofNat 64 (dstBase + dstOff))
        (s.getMem (BitVec.ofNat 64 (srcBase + srcOff)))).mem := by
      dsimp only [s2, op1, execInstrBr]
      rw [mem_setPC, hda, hval1]
      rfl
    have hgb2 : ∀ b < 2 ^ 64, s2.getByte (BitVec.ofNat 64 b) =
        if dstBase + dstOff ≤ b ∧ b < dstBase + dstOff + 8
        then s.getByte (BitVec.ofNat 64 (srcBase + srcOff + (b - (dstBase + dstOff))))
        else s.getByte (BitVec.ofNat 64 b) := fun b hb => by
      have hgm : s2.getByte (BitVec.ofNat 64 b) =
          (s.setMem (BitVec.ofNat 64 (dstBase + dstOff))
            (s.getMem (BitVec.ofNat 64 (srcBase + srcOff)))).getByte (BitVec.ofNat 64 b) := by
        simp [MachineState.getByte, MachineState.getMem, hmem2]
      rw [hgm, getByte_setMem_lt s (dstBase + dstOff) _ b (by omega) (by omega) hb]
      split_ifs with hin
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        unfold MachineState.getByte
        rw [alignToDword_ofNat_lt (srcBase + srcOff + (b - (dstBase + dstOff))) (by omega),
            byteOffset_ofNat_lt (srcBase + srcOff + (b - (dstBase + dstOff))) (by omega),
            show srcBase + srcOff + (b - (dstBase + dstOff)) -
              (srcBase + srcOff + (b - (dstBase + dstOff))) % 8 = srcBase + srcOff by omega,
            getByte_extract_bit _ _ _ (by omega) hi, BitVec.getLsbD_extractLsb']
        simp [hi, show (srcBase + srcOff + (b - (dstBase + dstOff))) % 8 * 8 + i =
          8 * (b - (dstBase + dstOff)) + i by omega]
      · rfl
    have htail_fetch : ∀ j < 2 * m, ∀ u : MachineState, u.pc = wordPC (pcBase + 2 + j) →
        fetch cimg u = some (.base ((dwordCopySeq rs1 rs2 (srcOff + 8) (dstOff + 8) m).getD j .EBREAK)) := by
      intro j hj u hu
      have hf := hfetch (2 + j) (by omega) u (by rw [hu]; congr 1; omega)
      have hseq : (dwordCopySeq rs1 rs2 srcOff dstOff (m + 1)).getD (2 + j) .EBREAK =
          (dwordCopySeq rs1 rs2 (srcOff + 8) (dstOff + 8) m).getD j .EBREAK := by
        unfold dwordCopySeq
        rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
        have hlen : [Instr.LD .x31 rs1 (BitVec.ofNat 12 (srcOff + 8 * 0)),
            Instr.SD rs2 .x31 (BitVec.ofNat 12 (dstOff + 8 * 0))].length = 2 := rfl
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, show 2 + j - 2 = j by omega, ← List.getD_eq_getElem?_getD]
        congr 1; apply List.flatMap_congr; intro i _
        simp [show srcOff + 8 * (i + 1) = srcOff + 8 + 8 * i by omega,
              show dstOff + 8 * (i + 1) = dstOff + 8 + 8 * i by omega]
      rwa [hseq] at hf
    obtain ⟨t, ht_pc, ht_reg, ht_in, ht_out, ht_run⟩ :=
      ih s2 (srcOff + 8) (dstOff + 8) (pcBase + 2) fuel
        ((hreg2 rs1 hrs1).trans hsrc_reg) ((hreg2 rs2 hrs2).trans hdst_reg) p2
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) htail_fetch
    refine ⟨t, by rw [ht_pc]; congr 1; omega,
      fun r hr => (ht_reg r hr).trans (hreg2 r hr), ?_, ?_, ?_⟩
    · intro j hj
      by_cases hj8 : j < 8
      · rw [ht_out (dstBase + dstOff + j) (by omega) (Or.inl (by omega)),
            hgb2 (dstBase + dstOff + j) (by omega), if_pos ⟨by omega, by omega⟩]
        congr 2; omega
      · have hin := ht_in (j - 8) (by omega)
        rw [show dstBase + (dstOff + 8) + (j - 8) = dstBase + dstOff + j by omega,
            show srcBase + (srcOff + 8) + (j - 8) = srcBase + srcOff + j by omega] at hin
        rw [hin, hgb2 (srcBase + srcOff + j) (by omega), if_neg (by omega)]
    · intro b hb hbd
      rw [ht_out b hb (by rcases hbd with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]),
          hgb2 b hb, if_neg (by omega)]
    · have hf0 := hfetch 0 (by omega) s (by rw [hpc]; simp)
      have hf1 := hfetch 1 (by omega) s1 (by rw [p1])
      have he0 : (dwordCopySeq rs1 rs2 srcOff dstOff (m + 1)).getD 0 .EBREAK = op0 := by
        unfold dwordCopySeq; rw [List.range_succ_eq_map]; simp [op0]
      have he1 : (dwordCopySeq rs1 rs2 srcOff dstOff (m + 1)).getD 1 .EBREAK = op1 := by
        unfold dwordCopySeq; rw [List.range_succ_eq_map]; simp [op1]
      rw [he0] at hf0; rw [he1] at hf1
      rw [show 2 * (m + 1) + fuel = 1 + (1 + (2 * m + fuel)) by omega,
          exec_step_one s s1 _ _ hf0 hstep0,
          exec_step_one s1 s2 _ _ hf1 hstep1,
          ht_run]
      simp only [bind_assoc, pure_bind, charge_eq]
      have hc0 : instructionCycles (.base op0) = 1 := rfl
      have hc1 : instructionCycles (.base op1) = 1 := rfl
      rw [hc0, hc1, show 1 + (1 + 2 * m) = 2 * (m + 1) by omega]

theorem perm_ecall_step (s : MachineState) (fuel src dst : Nat)
    (hfetch : fetch cimg s = some (.base .ECALL))
    (hx5 : s.getReg .x5 = 0)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 src)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 200)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 dst)
    (hx13 : s.getReg .x13 = 1)
    (hsa : src % 8 = 0) (hsf : src + 200 ≤ MEM_CAP)
    (hda : dst % 8 = 0) (hdf : dst + 200 ≤ MEM_CAP) :
    execute cimg (1 + fuel) s false = (do
      let ans ← World.query (.inr (.inr (.inl (readBuffer s src 200))))
      let z ← execute cimg fuel (writeBits s (BitVec.ofNat 64 dst) ans) false
      pure (z.charge PERMUTATION_CYCLES 1)) := by
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  have hoi : oracleInput s = some (.inr (.inl (readBuffer s src 200))) := by
    unfold oracleInput
    rw [hx13, hx10, hx11, hx12]
    have hsm : (BitVec.ofNat 64 src).toNat = src := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hdm : (BitVec.ofNat 64 dst).toNat = dst := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hr1 : rangeValid (BitVec.ofNat 64 src) 200 = true := by
      unfold rangeValid; rw [hsm]; unfold MEMORY_BYTES at *; simp only [decide_eq_true_eq]; exact by omega
    have hr2 : rangeValid (BitVec.ofNat 64 dst) 200 = true := by
      unfold rangeValid; rw [hdm]; unfold MEMORY_BYTES at *; simp only [decide_eq_true_eq]; exact by omega
    simp only [hsm, hdm, hsa, hda, hr1, hr2, PERMUTATION_WIDTH,
      show (1 : BitVec 64).toNat = 1 by rfl,
      show (BitVec.ofNat 64 200).toNat = 200 by rfl,
      show (1 : Nat) ≤ 2 by decide, show (1 : Nat) ≠ 0 by decide,
      ↓reduceIte, and_self, Option.bind_some, Option.pure_def,
      show (1 : Nat) = 0 ↔ False by decide,
      show (1600 + 7) / 8 = 200 by decide]
    have hsw : BitVec.ofNat 1600
        (readBuffer s src (((if BitVec.toNat (1 : BitVec 64) = 0 then COMPRESSION_INPUT_LENGTH else 1600) + 7) / 8)).toNat =
        readBuffer s src 200 := by
      have hlen : ((if BitVec.toNat (1 : BitVec 64) = 0 then COMPRESSION_INPUT_LENGTH else 1600) + 7) / 8 = 200 := by decide
      rw [hlen]
      exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (readBuffer s src 200).isLt])
    exact congrArg (fun v => some (Sum.inr (Sum.inl v))) hsw
  rw [show 1 + fuel = fuel + 1 by omega]
  simp only [execute, hfetch, hx5, hoi, writeOracleAnswer, oracleCycles, hx12,
    show (0 : BitVec 64) = 0 from rfl, ↓reduceIte, bind_assoc, pure_bind]

theorem eval_record_perm_ecall (oracle : Oracle) (s : MachineState) (fuel src dst : Nat)
    (hfetch : fetch cimg s = some (.base .ECALL))
    (hx5 : s.getReg .x5 = 0)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 src)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 200)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 dst)
    (hx13 : s.getReg .x13 = 1)
    (hsa : src % 8 = 0) (hsf : src + 200 ≤ MEM_CAP)
    (hda : dst % 8 = 0) (hdf : dst + 200 ≤ MEM_CAP) :
    let key := readBuffer s src 200
    let ans := oracle.permutation key
    let rest := checkEvaluation oracle (GradedTwoPermutation.Sampling.recordRows (execute cimg fuel (writeBits s (BitVec.ofNat 64 dst) ans) false))
    checkEvaluation oracle (GradedTwoPermutation.Sampling.recordRows (execute cimg (1 + fuel) s false)) =
      ((rest.1.1.charge PERMUTATION_CYCLES 1, GradedTwoPermutation.Sampling.PublicRow.permutation key ans :: rest.1.2), 1 + rest.2) := by
  rw [perm_ecall_step s fuel src dst hfetch hx5 hx10 hx11 hx12 hx13 hsa hsf hda hdf,
      GradedTwoPermutation.Sampling.record_rows_query, check_evaluation_public_bind, check_evaluation_map,
      GradedTwoPermutation.Sampling.record_rows_bind]
  simp only [GradedTwoPermutation.Sampling.record_rows_pure, check_evaluation_bind, check_evaluation_pure,
    GradedTwoPermutation.Sampling.queryRows, List.singleton_append, List.append_nil]
  rfl

theorem eval_record_exec_bind (oracle : Oracle) (s t : MachineState) (c1 c2 n : Nat)
    (hrun : ∀ fuel, execute cimg (n + fuel) s false =
      (do let z ← execute cimg fuel t false; pure (z.charge c1 c2)))
    (fuel : Nat) :
    let rest := checkEvaluation oracle (GradedTwoPermutation.Sampling.recordRows (execute cimg fuel t false))
    checkEvaluation oracle (GradedTwoPermutation.Sampling.recordRows (execute cimg (n + fuel) s false)) =
      ((rest.1.1.charge c1 c2, rest.1.2), rest.2) := by
  rw [hrun fuel, GradedTwoPermutation.Sampling.record_rows_bind, check_evaluation_bind]
  simp only [GradedTwoPermutation.Sampling.record_rows_pure, check_evaluation_pure, List.append_nil, Nat.add_zero]
  cases h : checkEvaluation oracle (GradedTwoPermutation.Sampling.recordRows (execute cimg fuel t false)) with
  | mk p m => rcases p with ⟨ex, rs⟩; simp only [check_evaluation_bind, check_evaluation_pure, List.append_nil, Nat.add_zero]

private theorem byteOffset_lt (a : Word) : byteOffset a < 8 := by
  unfold byteOffset
  rw [BitVec.toNat_and]
  have h : a.toNat &&& (7#64).toNat = a.toNat % 8 := Nat.and_two_pow_sub_one_eq_mod a.toNat 3
  rw [h]; exact Nat.mod_lt _ (by decide)

private theorem getByte_setByte_self' (st : MachineState) (a : Word) (v : BitVec 8) :
    (st.setByte a v).getByte a = v := by
  unfold MachineState.setByte MachineState.getByte
  rw [getMem_setMem_self]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hbo : byteOffset a < 8 := byteOffset_lt a
  rw [getByte_extract_bit _ _ _ hbo hi]
  unfold replaceByte
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
             BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  have hmask : (0xFF#64).getLsbD (byteOffset a * 8 + i - byteOffset a * 8) = true := by
    have : byteOffset a * 8 + i - byteOffset a * 8 = i := by omega
    rw [this]; interval_cases i <;> decide
  simp [show byteOffset a * 8 + i < 64 by omega, hmask, hi,
        show (0xFF#64).getLsbD i = true by interval_cases i <;> decide,
        show i < 64 by omega]

private theorem getByte_setByte_ne' (st : MachineState) (a b : Word) (v : BitVec 8) (hne : b ≠ a) :
    (st.setByte a v).getByte b = st.getByte b := by
  unfold MachineState.setByte MachineState.getByte
  by_cases hsame : alignToDword b = alignToDword a
  · rw [hsame, getMem_setMem_self]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hbo_a : byteOffset a < 8 := byteOffset_lt a
    have hbo_b : byteOffset b < 8 := byteOffset_lt b
    have hbo_ne : byteOffset b ≠ byteOffset a := by
      intro heq; apply hne
      apply BitVec.eq_of_toNat_eq
      have h1 := congrArg BitVec.toNat hsame
      have ha1 : byteOffset a = a.toNat % 8 := by unfold byteOffset; rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 3
      have hb1 : byteOffset b = b.toNat % 8 := by unfold byteOffset; rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 3
      have h1a : (alignToDword a).toNat = a.toNat - a.toNat % 8 := by
        have ha_eq : a = BitVec.ofNat 64 a.toNat := BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt a.isLt])
        conv_lhs => rw [ha_eq]
        rw [alignToDword_ofNat_lt a.toNat a.isLt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have h1b : (alignToDword b).toNat = b.toNat - b.toNat % 8 := by
        have hb_eq : b = BitVec.ofNat 64 b.toNat := BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt b.isLt])
        conv_lhs => rw [hb_eq]
        rw [alignToDword_ofNat_lt b.toNat b.isLt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [getByte_extract_bit _ _ _ hbo_b hi, getByte_extract_bit _ _ _ hbo_b hi]
    unfold replaceByte
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
               BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    have hdisj : byteOffset b * 8 + i < byteOffset a * 8 ∨ byteOffset a * 8 + 8 ≤ byteOffset b * 8 + i := by omega
    rcases hdisj with hlo | hhi
    · simp [hlo, show byteOffset b * 8 + i < 64 by omega]
    · have hmask : (0xFF#64).getLsbD (byteOffset b * 8 + i - byteOffset a * 8) = false := by
        show Nat.testBit 255 (byteOffset b * 8 + i - byteOffset a * 8) = false
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 255 < 2 ^ 8 by decide) (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have hz : v.getLsbD (byteOffset b * 8 + i - byteOffset a * 8) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [show ¬ (byteOffset b * 8 + i < byteOffset a * 8) by omega, hmask, hz, show byteOffset b * 8 + i < 64 by omega]
  · rw [MachineState.getMem_setMem_ne hsame]

theorem writeBits_getByte_lt {bits : Nat} (s : MachineState) (dst : Nat) (ans : BitVec bits)
    (b : Nat) (hdst_fit : dst + (bits + 7) / 8 ≤ 2 ^ 64) (hb_lt : b < 2 ^ 64) :
    (writeBits s (BitVec.ofNat 64 dst) ans).getByte (BitVec.ofNat 64 b) =
      if dst ≤ b ∧ b < dst + (bits + 7) / 8
      then BitVec.ofNat 8 (ans.toNat / 2 ^ (8 * (b - dst)))
      else s.getByte (BitVec.ofNat 64 b) := by
  let n := (bits + 7) / 8
  have aux : ∀ (l : List Nat) (st : MachineState),
      (∀ i ∈ l, dst + i < 2 ^ 64) → l.Nodup →
      (l.foldl (fun w i => w.setByte (BitVec.ofNat 64 dst + BitVec.ofNat 64 i)
        (BitVec.ofNat 8 (ans.toNat / 2 ^ (8 * i)))) st).getByte (BitVec.ofNat 64 b) =
      if ∃ i ∈ l, b = dst + i
      then BitVec.ofNat 8 (ans.toNat / 2 ^ (8 * (b - dst)))
      else st.getByte (BitVec.ofNat 64 b) := by
    intro l
    induction l with
    | nil => intro st _ _; simp
    | cons i rest ih =>
      intro st hlt hnd
      have hi_lt : dst + i < 2 ^ 64 := hlt i List.mem_cons_self
      have hnd' := List.nodup_cons.mp hnd
      have haddr : BitVec.ofNat 64 dst + BitVec.ofNat 64 i = BitVec.ofNat 64 (dst + i) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      rw [List.foldl_cons, ih _ (fun j hj => hlt j (List.mem_cons_of_mem _ hj)) hnd'.2]
      by_cases hr : ∃ j ∈ rest, b = dst + j
      · rw [if_pos hr, if_pos (let ⟨j, hj, hb⟩ := hr; ⟨j, List.mem_cons_of_mem _ hj, hb⟩)]
      · rw [if_neg hr, haddr]
        by_cases hbi : b = dst + i
        · subst hbi
          rw [if_pos ⟨i, List.mem_cons_self, rfl⟩,
              show dst + i - dst = i by omega,
              getByte_setByte_self']
        · rw [if_neg (by rintro ⟨j, hj, hb⟩; rcases List.mem_cons.mp hj with rfl | hj'; exact hbi hb; exact hr ⟨j, hj', hb⟩),
              getByte_setByte_ne' _ _ _ _ (by
                intro heq
                have ht := congrArg BitVec.toNat heq
                rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt hb_lt, Nat.mod_eq_of_lt hi_lt] at ht
                exact hbi ht)]
  unfold writeBits
  have hpc_gb : ∀ (st : MachineState) (w : Word), (st.setPC w).getByte (BitVec.ofNat 64 b) = st.getByte (BitVec.ofNat 64 b) :=
    fun _ _ => rfl
  rw [hpc_gb, aux (List.range n) s (fun i hi => by rw [List.mem_range] at hi; omega) List.nodup_range]
  have hiff : (∃ i ∈ List.range n, b = dst + i) ↔ (dst ≤ b ∧ b < dst + n) := by
    constructor
    · rintro ⟨i, hi, rfl⟩; rw [List.mem_range] at hi; omega
    · rintro ⟨h1, h2⟩; exact ⟨b - dst, List.mem_range.mpr (by omega), by omega⟩
  by_cases h : dst ≤ b ∧ b < dst + n
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun hx => h (hiff.mp hx)), if_neg h]

theorem writeBits_getReg {bits : Nat} (s : MachineState) (a : Word) (ans : BitVec bits) (r : Reg) :
    (writeBits s a ans).getReg r = s.getReg r := by
  unfold writeBits
  rw [getReg_setPC]
  have aux : ∀ (l : List Nat) (st : MachineState),
      (l.foldl (fun w i => w.setByte (a + BitVec.ofNat 64 i)
        (BitVec.ofNat 8 (ans.toNat / 2 ^ (8 * i)))) st).getReg r = st.getReg r := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons _ _ ih => intro st; exact (ih _).trans rfl
  exact aux _ _

theorem writeBits_pc {bits : Nat} (s : MachineState) (a : Word) (ans : BitVec bits) :
    (writeBits s a ans).pc = s.pc + 4 := rfl

theorem writeBits_readBuffer_extract {bits : Nat} (s : MachineState) (dst off len : Nat)
    (ans : BitVec bits) (hfit : dst + (bits + 7) / 8 ≤ 2 ^ 64)
    (hsub : off + len ≤ (bits + 7) / 8) :
    readBuffer (writeBits s (BitVec.ofNat 64 dst) ans) (dst + off) len =
      BitVec.ofNat (8 * len) (ans.toNat / 2 ^ (8 * off)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [show (readBuffer (writeBits s (BitVec.ofNat 64 dst) ans) (dst + off) len).getLsbD k =
      (readBuffer (writeBits s (BitVec.ofNat 64 dst) ans) (dst + off) len).toNat.testBit k from rfl,
      readBuffer_toNat]
  rw [BitVec.getLsbD_ofNat, show decide (k < 8 * len) = true by simp [hk], Bool.true_and]
  have hbyte : ∀ j < len,
      (writeBits s (BitVec.ofNat 64 dst) ans).getByte (BitVec.ofNat 64 (dst + off + j)) =
        BitVec.ofNat 8 (ans.toNat / 2 ^ (8 * (off + j))) := fun j hj => by
    rw [writeBits_getByte_lt s dst ans (dst + off + j) hfit (by omega),
        if_pos ⟨by omega, by omega⟩, show dst + off + j - dst = off + j by omega]
  have hnat : (∑ j ∈ Finset.range len,
      ((writeBits s (BitVec.ofNat 64 dst) ans).getByte (BitVec.ofNat 64 (dst + off + j))).toNat * 2 ^ (8 * j)) =
      (ans.toNat / 2 ^ (8 * off)) % 2 ^ (8 * len) := by
    apply Nat.eq_of_testBit_eq; intro bit
    rw [Nat.testBit_mod_two_pow]
    by_cases hbl : bit < 8 * len
    · simp only [hbl, decide_true, Bool.true_and]
      have hterm : ∀ j ∈ Finset.range len,
          ((writeBits s (BitVec.ofNat 64 dst) ans).getByte (BitVec.ofNat 64 (dst + off + j))).toNat =
          (ans.toNat / 2 ^ (8 * (off + j))) % 256 := fun j hj => by
        rw [hbyte j (Finset.mem_range.mp hj), BitVec.toNat_ofNat]
      rw [Finset.sum_congr rfl (fun j hj => by rw [hterm j hj])]
      have aux : ∀ n (x : Nat),
          (∑ j ∈ Finset.range n, (x / 2 ^ (8 * j)) % 256 * 2 ^ (8 * j)) = x % 2 ^ (8 * n) := by
        intro n; induction n with
        | zero => intro x; simp [Nat.mod_one]
        | succ n ihn =>
          intro x
          rw [Finset.sum_range_succ, ihn x, show 8 * (n + 1) = 8 * n + 8 by omega, Nat.pow_add]
          have h1 : x / 2 ^ (8 * n) % 256 = (x % (2 ^ (8 * n) * 2 ^ 8)) / 2 ^ (8 * n) := by
            have := (Nat.mod_mul_right_div_self x (2 ^ (8 * n)) (2 ^ 8)).symm
            simpa using this
          rw [h1]
          have h2 : x % 2 ^ (8 * n) = (x % (2 ^ (8 * n) * 2 ^ 8)) % 2 ^ (8 * n) :=
            (Nat.mod_mod_of_dvd x ⟨2 ^ 8, rfl⟩).symm
          rw [h2, Nat.mul_comm ((x % (2 ^ (8 * n) * 2 ^ 8)) / 2 ^ (8 * n)) (2 ^ (8 * n)), Nat.add_comm]
          exact Nat.div_add_mod (x % (2 ^ (8 * n) * 2 ^ 8)) (2 ^ (8 * n))
      have hsum := aux len (ans.toNat / 2 ^ (8 * off))
      have heq_f : ∀ j ∈ Finset.range len,
          (ans.toNat / 2 ^ (8 * (off + j))) % 256 * 2 ^ (8 * j) =
          (ans.toNat / 2 ^ (8 * off) / 2 ^ (8 * j)) % 256 * 2 ^ (8 * j) := fun j _ => by
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, show 8 * off + 8 * j = 8 * (off + j) by omega]
      rw [Finset.sum_congr rfl heq_f, hsum, Nat.testBit_mod_two_pow, show decide (bit < 8 * len) = true by simp [hbl], Bool.true_and]
    · simp only [hbl, decide_false, Bool.false_and]
      have hlt_s : (∑ j ∈ Finset.range len,
          ((writeBits s (BitVec.ofNat 64 dst) ans).getByte (BitVec.ofNat 64 (dst + off + j))).toNat * 2 ^ (8 * j)) <
          2 ^ (8 * len) := by
        have aux : ∀ n, (∑ j ∈ Finset.range n, 255 * 2 ^ (8 * j)) < 2 ^ (8 * n) := by
          intro n; induction n with
          | zero => decide
          | succ n ihn =>
            rw [Finset.sum_range_succ, show 8 * (n + 1) = 8 * n + 8 by omega, Nat.pow_add]
            omega
        calc _ ≤ ∑ j ∈ Finset.range len, 255 * 2 ^ (8 * j) :=
            Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (by
              have := ((writeBits s (BitVec.ofNat 64 dst) ans).getByte (BitVec.ofNat 64 (dst + off + j))).isLt; omega)
          _ < 2 ^ (8 * len) := aux len
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt_s (Nat.pow_le_pow_right (by decide) (by omega)))]
  rw [Nat.testBit_eq_decide_div_mod_eq, hnat]
  have hpos_pow : 0 < 2 ^ (8 * len) := Nat.two_pow_pos (8 * len)
  have h := Nat.testBit_mod_two_pow (ans.toNat / 2 ^ (8 * off)) (8 * len) k
  rw [← Nat.testBit_eq_decide_div_mod_eq]
  rw [h, show decide (k < 8 * len) = true by simp [hk], Bool.true_and]

theorem readBuf32_eq_of_bytes (s : MachineState) (base : Nat) (v : BitVec 256)
    (h : ∀ j < 32, s.getByte (BitVec.ofNat 64 (base + j)) = v.extractLsb' (8 * j) 8) :
    readBuf32 s base = v := by
  apply BitVec.eq_of_toNat_eq
  unfold readBuf32
  rw [readBuffer_toNat, Finset.sum_congr rfl (fun j hj => by
    rw [h j (Finset.mem_range.mp hj), BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow])]
  have aux : ∀ n (x : Nat),
      (∑ j ∈ Finset.range n, (x / 2 ^ (8 * j)) % 2 ^ 8 * 2 ^ (8 * j)) = x % 2 ^ (8 * n) := by
    intro n; induction n with
    | zero => intro x; simp [Nat.mod_one]
    | succ n ihn =>
      intro x
      rw [Finset.sum_range_succ, ihn x, show 8 * (n + 1) = 8 * n + 8 by omega, Nat.pow_add]
      have h1 : x / 2 ^ (8 * n) % 2 ^ 8 = (x % (2 ^ (8 * n) * 2 ^ 8)) / 2 ^ (8 * n) :=
        (Nat.mod_mul_right_div_self x (2 ^ (8 * n)) (2 ^ 8)).symm
      rw [h1]
      have h2 : x % 2 ^ (8 * n) = (x % (2 ^ (8 * n) * 2 ^ 8)) % 2 ^ (8 * n) :=
        (Nat.mod_mod_of_dvd x ⟨2 ^ 8, rfl⟩).symm
      rw [h2, Nat.mul_comm ((x % (2 ^ (8 * n) * 2 ^ 8)) / 2 ^ (8 * n)) (2 ^ (8 * n)), Nat.add_comm]
      exact Nat.div_add_mod (x % (2 ^ (8 * n) * 2 ^ 8)) (2 ^ (8 * n))
  rw [aux 32 v.toNat]
  exact Nat.mod_eq_of_lt v.isLt

/-! ### Section 3: Leaf dispatch (`ch[494..499]`), B-leaf (`ch[23..59]`), and A-leaf (`ch[500..566]`) -/

/-- Dispatches `ch[494..499]`: `wordPC 500` iff `isAHead pos = true`, else `wordPC 23`. -/
theorem leaf_dispatch_run (s : MachineState) (posPtr : Nat) (pos : Index) (fuel : Nat)
    (hpc : s.pc = wordPC 494)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 posPtr)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 MARK_BUF)
    (hpos_mem : s.getMem (BitVec.ofNat 64 posPtr) = BitVec.ofNat 64 pos.val)
    (hpos_al : posPtr % 8 = 0) (hpos_fit : posPtr + 8 ≤ MEM_CAP) :
    ∃ t : MachineState, ∃ steps cyc : Nat,
      t.pc = (if isAHead pos then wordPC 500 else wordPC 23) ∧
      t.getReg .x6 = BitVec.ofNat 64 pos.val ∧
      (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x29 → t.getReg r = s.getReg r) ∧
      t.mem = s.mem ∧
      steps ≤ 6 ∧ cyc ≤ 12 ∧
      execute cimg (steps + fuel) s false =
        (do let z ← execute cimg fuel t false; pure (z.charge cyc 0)) := by
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  have hpos_lt : pos.val < 2 ^ 64 := by
    have := pos.isLt; unfold LENGTH LOG_LENGTH at this; omega
  let s1 := execInstrBr s (.LD .x6 .x8 (BitVec.ofNat 12 0))
  let s2 := execInstrBr s1 (.REMU .x7 .x6 .x26)
  let s3 := execInstrBr s2 (.ADDI .x29 .x0 (BitVec.ofNat 12 11))
  let s4 := execInstrBr s3 (.REMU .x7 .x7 .x29)
  let s5 := execInstrBr s4 (.BEQ .x7 .x0 (BitVec.ofNat 13 8))
  have haddr : s.getReg .x8 + signExtend12 (BitVec.ofNat 12 0) = BitVec.ofNat 64 posPtr := by
    rw [hx8, se12_ofNat_lt 0 (by omega), BitVec.add_zero]
  have hal' : (s.getReg .x8 + signExtend12 (BitVec.ofNat 12 0)).toNat % 8 = 0 := by
    rw [haddr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show posPtr < 2 ^ 64 by omega)]; exact hpos_al
  have hfit' : (s.getReg .x8 + signExtend12 (BitVec.ofNat 12 0)).toNat + 8 ≤ MEM_CAP := by
    rw [haddr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show posPtr < 2 ^ 64 by omega)]; exact hpos_fit
  have p1 : s1.pc = wordPC 495 := by dsimp only [s1, execInstrBr]; rw [pc_setPC, hpc, wordPC_add4]
  have p2 : s2.pc = wordPC 496 := by dsimp only [s2, execInstrBr]; rw [pc_setPC, p1, wordPC_add4]
  have p3 : s3.pc = wordPC 497 := by dsimp only [s3, execInstrBr]; rw [pc_setPC, p2, wordPC_add4]
  have p4 : s4.pc = wordPC 498 := by dsimp only [s4, execInstrBr]; rw [pc_setPC, p3, wordPC_add4]
  have h6_1 : s1.getReg .x6 = BitVec.ofNat 64 pos.val := by
    dsimp only [s1, execInstrBr]
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x6 ≠ .x0), haddr, hpos_mem]
  have h26_1 : s1.getReg .x26 = BitVec.ofNat 64 MARK_BUF := by
    dsimp only [s1, execInstrBr]
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x26 ≠ .x6), hx26]
  have h7_2 : s2.getReg .x7 = BitVec.ofNat 64 (pos.val % 4096) := by
    dsimp only [s2, execInstrBr]
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), h6_1, h26_1]
    apply BitVec.eq_of_toNat_eq
    have hmb : MARK_BUF = 4096 := rfl
    unfold rv64_remu
    simp only [hmb, show (4096#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte,
      BitVec.toNat_umod, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hpos_lt, Nat.mod_eq_of_lt (by decide : 4096 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : pos.val % 4096 < 2 ^ 64)]
  have h7_3 : s3.getReg .x7 = BitVec.ofNat 64 (pos.val % 4096) := by
    dsimp only [s3, execInstrBr]
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x7 ≠ .x29), h7_2]
  have h29_3 : s3.getReg .x29 = BitVec.ofNat 64 11 := by
    dsimp only [s3, execInstrBr]
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x29 ≠ .x0),
        se12_ofNat_lt 11 (by omega), show s2.getReg .x0 = 0#64 from rfl, BitVec.zero_add]
  have h7_4 : s4.getReg .x7 = BitVec.ofNat 64 ((pos.val % 4096) % 11) := by
    dsimp only [s4, execInstrBr]
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), h7_3, h29_3]
    apply BitVec.eq_of_toNat_eq
    unfold rv64_remu
    simp only [show (11#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte,
      BitVec.toNat_umod, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : pos.val % 4096 < 2 ^ 64),
      Nat.mod_eq_of_lt (by decide : (11 : Nat) < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (pos.val % 4096) % 11 < 2 ^ 64)]
  have hs4_reg : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x29 → s4.getReg r = s.getReg r := fun r h6 h7 h29 => by
    dsimp only [s4, s3, s2, s1, execInstrBr]
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h7,
        getReg_setPC, getReg_setReg_ne _ _ _ _ h29,
        getReg_setPC, getReg_setReg_ne _ _ _ _ h7,
        getReg_setPC, getReg_setReg_ne _ _ _ _ h6]
  have hs4_x6 : s4.getReg .x6 = BitVec.ofNat 64 pos.val := by
    dsimp only [s4, s3, s2, execInstrBr]
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x6 ≠ .x7),
        getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x6 ≠ .x29),
        getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x6 ≠ .x7), h6_1]
  have hs4_mem : s4.mem = s.mem := by
    dsimp only [s4, s3, s2, s1, execInstrBr]; simp only [mem_setPC, mem_setReg]
  have hf0 := fetch_leafDispatchInstrs 0 (by decide) s (by rw [hpc])
  have hf1 := fetch_leafDispatchInstrs 1 (by decide) s1 (by rw [p1])
  have hf2 := fetch_leafDispatchInstrs 2 (by decide) s2 (by rw [p2])
  have hf3 := fetch_leafDispatchInstrs 3 (by decide) s3 (by rw [p3])
  have hf4 := fetch_leafDispatchInstrs 4 (by decide) s4 (by rw [p4])
  have hrun4 : ∀ f, execute cimg (4 + f) s false =
      (do let z ← execute cimg f s4 false; pure (z.charge 10 0)) := fun f => by
    rw [show 4 + f = 1 + (1 + (1 + (1 + f))) by omega,
        exec_step_one s s1 _ _ hf0 (ord_ld s _ _ _ hal' hfit'),
        exec_step_one s1 s2 _ _ hf1 (ord_remu s1 _ _ _),
        exec_step_one s2 s3 _ _ hf2 (ord_addi s2 _ _ _),
        exec_step_one s3 s4 _ _ hf3 (ord_remu s3 _ _ _)]
    simp only [bind_assoc, pure_bind, charge_eq]; rfl
  by_cases ha : isAHead pos = true
  · have hmod : (pos.val % 4096) % 11 = 0 := by unfold isAHead at ha; exact beq_iff_eq.mp ha
    have hbeq : (s4.getReg .x7 == s4.getReg .x0) = true := by
      rw [beq_iff_eq, h7_4, hmod, getReg_x0]; rfl
    have hs5_eq : s5 = s4.setPC (s4.pc + signExtend13 (BitVec.ofNat 13 8)) := by
      dsimp only [s5, execInstrBr]; exact ite_eq_left hbeq
    have p5 : s5.pc = wordPC 500 := by
      rw [hs5_eq, pc_setPC, p4, se13_ofNat_lt 8 (by omega)]; rfl
    refine ⟨s5, 5, 11, by simp [ha, p5],
      by rw [hs5_eq, getReg_setPC, hs4_x6],
      fun r h6 h7 h29 => by rw [hs5_eq, getReg_setPC]; exact hs4_reg r h6 h7 h29,
      by rw [hs5_eq, mem_setPC, hs4_mem], by decide, by decide, ?_⟩
    rw [show 5 + fuel = 4 + (1 + fuel) by omega, hrun4,
        exec_step_one s4 s5 _ _ hf4 (ord_beq s4 _ _ _)]
    simp only [bind_assoc, pure_bind, charge_eq]; rfl
  · have hmod : (pos.val % 4096) % 11 ≠ 0 := by
      intro h; exact ha (by unfold isAHead; exact beq_iff_eq.mpr h)
    have hbeq : (s4.getReg .x7 == s4.getReg .x0) = false := by
      rw [beq_eq_false_iff_ne, h7_4, getReg_x0]
      intro heq
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (pos.val % 4096) % 11 < 2 ^ 64)] at ht
      exact hmod ht
    have hs5_eq : s5 = s4.setPC (s4.pc + 4) := by
      dsimp only [s5, execInstrBr]; exact ite_eq_right (by simp [hbeq])
    have p5 : s5.pc = wordPC 499 := by rw [hs5_eq, pc_setPC, p4, wordPC_add4]
    let s6 := execInstrBr s5 (.JAL .x0 (BitVec.ofNat 21 2095248))
    have p6 : s6.pc = wordPC 23 := by
      dsimp only [s6, execInstrBr]; rw [pc_setPC, p5]
      exact se21_neg_at 499 1904 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
    refine ⟨s6, 6, 12, by simp [ha, p6],
      by dsimp only [s6, execInstrBr]; rw [getReg_setPC, getReg_setReg_x0, hs5_eq, getReg_setPC, hs4_x6],
      fun r h6 h7 h29 => by
        dsimp only [s6, execInstrBr]
        rw [getReg_setPC, getReg_setReg_x0]
        rw [hs5_eq, getReg_setPC]; exact hs4_reg r h6 h7 h29,
      by dsimp only [s6, execInstrBr]; rw [mem_setPC, mem_setReg, hs5_eq, mem_setPC, hs4_mem],
      by decide, by decide, ?_⟩
    rw [show 6 + fuel = 4 + (1 + (1 + fuel)) by omega, hrun4,
        exec_step_one s4 s5 _ _ hf4 (ord_beq s4 _ _ _),
        exec_step_one s5 s6 _ _ (fetch_leafDispatchInstrs 5 (by decide) s5 (by rw [p5])) (ord_jal s5 _ _)]
    simp only [bind_assoc, pure_bind, charge_eq]; rfl

/-- Reads a 32-word `Entry` (`256` bytes) from `base` in `s`. -/
def readEntry (s : MachineState) (base : Nat) : Entry :=
  readBuffer s base 256

/-- Reads a 2-word nonce (`16` bytes) from `base` in `s`. -/
def readNonce2 (s : MachineState) (base : Nat) : Fin 2 → BitVec 64 :=
  fun i => (readBuffer s base 16).extractLsb' (64 * i.val) 64

/-- Reads a 32-word message (`Fin 32 → BitVec 64`) from an `Entry`. -/
def entryWords (v : Entry) : Fin 32 → BitVec 64 :=
  fun i => v.extractLsb' (64 * i.val) 64

private theorem exec_charge_charge (e : Execution) (c1 m1 c2 m2 : Nat) :
    (e.charge c1 m1).charge c2 m2 = e.charge (c1 + c2) (m1 + m2) := by
  cases e; simp only [Execution.charge, Execution.mk.injEq]; exact ⟨trivial, trivial, by omega, by omega⟩

attribute [local irreducible] writeBits

set_option maxHeartbeats 2000000 in
private theorem sum_bytes_lt_pow (f : Nat → Nat) (hf : ∀ j, f j ≤ 255) (n : Nat) :
    (∑ j ∈ Finset.range n, f j * 2 ^ (8 * j)) < 2 ^ (8 * n) := by
  induction n with
  | zero => simp
  | succ n ihn =>
    rw [Finset.sum_range_succ, show 8 * (n + 1) = 8 * n + 8 by omega, Nat.pow_add]
    have hstep : f n * 2 ^ (8 * n) ≤ 255 * 2 ^ (8 * n) := Nat.mul_le_mul_right _ (hf n)
    omega

private theorem readEntry_hi88 (s : MachineState) (base : Nat) (v : Entry)
    (hv : readEntry s base = v) :
    readBuffer s (base + 168) 88 = v.extractLsb' 1344 704 := by
  rw [← hv]; unfold readEntry
  apply BitVec.eq_of_toNat_eq
  have h1 := BitVec.extractLsb'_toNat (x := readBuffer s base 256) (s := 1344) (m := 704)
  refine Eq.trans ?_ h1.symm
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < 704
  · simp only [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.testBit_shiftRight]
    rw [readBuffer_testBit s (base + 168) 88 i (by omega),
        readBuffer_testBit s base 256 (1344 + i) (by omega),
        show base + 168 + i / 8 = base + (1344 + i) / 8 by omega,
        show i % 8 = (1344 + i) % 8 by omega]
  · simp only [Nat.testBit_mod_two_pow, decide_eq_false hi, Bool.false_and]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (readBuffer s (base + 168) 88).isLt
      (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem writeBits_spec {bits : Nat} (s : MachineState) (dst : Nat) (ans : BitVec bits)
    (hfit : dst + (bits + 7) / 8 ≤ 2 ^ 64) :
    ∃ w : MachineState,
      w.pc = s.pc + 4 ∧
      (∀ r : Reg, w.getReg r = s.getReg r) ∧
      (∀ byte < 2 ^ 64,
        w.getByte (BitVec.ofNat 64 byte) =
          if dst ≤ byte ∧ byte < dst + (bits + 7) / 8
          then BitVec.ofNat 8 (ans.toNat / 2 ^ (8 * (byte - dst)))
          else s.getByte (BitVec.ofNat 64 byte)) ∧
      (∀ off len : Nat, off + len ≤ (bits + 7) / 8 →
        readBuffer w (dst + off) len = BitVec.ofNat (8 * len) (ans.toNat / 2 ^ (8 * off))) ∧
      writeBits s (BitVec.ofNat 64 dst) ans = w :=
  ⟨writeBits s (BitVec.ofNat 64 dst) ans, writeBits_pc s _ ans, writeBits_getReg s _ ans,
    fun b hb => writeBits_getByte_lt s dst ans b hfit hb,
    fun off len hlen => writeBits_readBuffer_extract s dst off len ans hfit hlen, rfl⟩


private theorem leaf_b_end (oracle : Oracle) (s d10 : MachineState) (idx : Nat) (pos : Index) (val : Entry) (fuel : Nat)
    (hidx : idx < LENGTH)
    (hd10_pc : d10.pc = wordPC 57)
    (hd10_5 : d10.getReg .x5 = 0)
    (hd10_10 : d10.getReg .x10 = BitVec.ofNat 64 (VALUES_BASE + 256 * idx + 56))
    (hd10_11 : d10.getReg .x11 = BitVec.ofNat 64 200)
    (hd10_12 : d10.getReg .x12 = BitVec.ofNat 64 OUT_BUF)
    (hd10_13 : d10.getReg .x13 = 1)
    (hd10_21 : d10.getReg .x21 = BitVec.ofNat 64 REC_BUF)
    (hd10_reg : ∀ r, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x28 → r ≠ .x31 → d10.getReg r = s.getReg r)
    (hd10_frame : ∀ byte < 2 ^ 64,
      (byte < SALT_BUF ∨ OUT_BUF + 200 ≤ byte) →
      (byte < VALUES_BASE + 256 * idx - 32 ∨ VALUES_BASE + 256 * idx + 168 ≤ byte) →
      d10.getByte (BitVec.ofNat 64 byte) = s.getByte (BitVec.ofNat 64 byte))
    (hd10_key : readBuffer d10 (VALUES_BASE + 256 * idx + 56) 200 =
      (pinnedSecondRow oracle.permutation pos (readNonce2 s REC_BUF)
        (pinnedFirstRow oracle.permutation pos (entryWords val)).2 (entryWords val)).1) :
    let nonce := readNonce2 s REC_BUF
    let r1 := pinnedFirstRow oracle.permutation pos (entryWords val)
    let r2 := pinnedSecondRow oracle.permutation pos nonce r1.2 (entryWords val)
    ∃ t : MachineState,
      t.pc = wordPC 367 ∧
      t.getReg .x11 = BitVec.ofNat 64 200 ∧
      t.getReg .x13 = 1 ∧
      t.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 16) ∧
      readBuf32 t OUT_BUF = outputDigest r2.2 ∧
      (∀ r, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x21 → r ≠ .x28 → r ≠ .x31 →
        t.getReg r = s.getReg r) ∧
      (∀ b < 2 ^ 64,
        (b < SALT_BUF ∨ OUT_BUF + 200 ≤ b) →
        (b < VALUES_BASE + 256 * idx - 32 ∨ VALUES_BASE + 256 * idx + 168 ≤ b) →
        t.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b)) ∧
      (let rest := checkEvaluation oracle (recordRows (execute cimg fuel t false))
       checkEvaluation oracle (recordRows (execute cimg (3 + fuel) d10 false)) =
         ((rest.1.1.charge 10 1, PublicRow.permutation r2.1 r2.2 :: rest.1.2), 1 + rest.2)) := by
  intro nonce r1 r2
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  have hlen : LENGTH = 2 ^ 24 := rfl
  have hrec : REC_BUF = 0x50000 := rfl
  have hsb_def : SALT_BUF = 0x2ff0 := rfl
  have hout_def : OUT_BUF = 0x3000 := rfl
  have hvb_def : VALUES_BASE = 9529462880 := rfl
  have hpwd : PERMUTATION_WIDTH = 1600 := rfl
  have hvb_fit : VALUES_BASE + 256 * idx + 256 ≤ MEM_CAP := by unfold VALUES_BASE; omega
  obtain ⟨w2, hw2_pc, hw2_reg, hw2_byte, hw2_rb, hw2_eq⟩ :=
    writeBits_spec d10 OUT_BUF r2.2 (by omega)
  let t1 := execInstrBr w2 (.ADDI .x21 .x21 (BitVec.ofNat 12 16))
  let t := execInstrBr t1 (.JAL .x0 (BitVec.ofNat 21 1232))
  have ht_pc : t.pc = wordPC 367 := by
    have pt1 : t1.pc = wordPC 59 := by dsimp only [t1, execInstrBr]; rw [pc_setPC, hw2_pc, hd10_pc]; rfl
    dsimp only [t, execInstrBr]; rw [pc_setPC, pt1]
    exact se21_pos_at 59 1232 367 (by decide) (by decide) (by decide) (by decide)
  have ht_mem : t.mem = w2.mem := by
    have mt : t.mem = t1.mem := by dsimp only [t, execInstrBr]; rw [mem_setPC, mem_setReg]
    have mt1 : t1.mem = w2.mem := by dsimp only [t1, execInstrBr]; rw [mem_setPC, mem_setReg]
    exact mt.trans mt1
  have ht_21 : t.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 16) := by
    have rt : t.getReg .x21 = t1.getReg .x21 := by dsimp only [t, execInstrBr]; rw [getReg_setPC, getReg_setReg_x0]
    have rt1 : t1.getReg .x21 = w2.getReg .x21 + signExtend12 (BitVec.ofNat 12 16) := by
      dsimp only [t1, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x21 ≠ .x0)]
    rw [rt, rt1, hw2_reg, hd10_21, se12_ofNat_lt 16 (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have ht_out : readBuf32 t OUT_BUF = outputDigest r2.2 := by
    have h := hw2_rb 0 32 (by omega)
    have hsame : readBuf32 t OUT_BUF = readBuffer w2 OUT_BUF 32 :=
      readBuffer_congr t w2 OUT_BUF 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, ht_mem])
    rw [hsame, show OUT_BUF = OUT_BUF + 0 by omega, h]
    unfold outputDigest; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat]
  have ht_reg : ∀ r, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x21 → r ≠ .x28 → r ≠ .x31 →
      t.getReg r = s.getReg r := fun r h10 h11 h12 h13 h21 h28 h31 => by
    have rt : t.getReg r = t1.getReg r := by dsimp only [t, execInstrBr]; rw [getReg_setPC, getReg_setReg_x0]
    have rt1 : t1.getReg r = w2.getReg r := by dsimp only [t1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h21]
    rw [rt, rt1, hw2_reg]
    exact hd10_reg r h10 h11 h12 h13 h28 h31
  have ht_frame : ∀ byte < 2 ^ 64,
      (byte < SALT_BUF ∨ OUT_BUF + 200 ≤ byte) →
      (byte < VALUES_BASE + 256 * idx - 32 ∨ VALUES_BASE + 256 * idx + 168 ≤ byte) →
      t.getByte (BitVec.ofNat 64 byte) = s.getByte (BitVec.ofNat 64 byte) := fun byte hb hs hv => by
    have ht_w2 : t.getByte (BitVec.ofNat 64 byte) = w2.getByte (BitVec.ofNat 64 byte) := by
      simp [MachineState.getByte, MachineState.getMem, ht_mem]
    rw [ht_w2, hw2_byte byte hb, if_neg (by omega)]
    exact hd10_frame byte hb hs hv
  have ht_11 : t.getReg .x11 = BitVec.ofNat 64 200 := by
    have rt : t.getReg .x11 = t1.getReg .x11 := by dsimp only [t, execInstrBr]; rw [getReg_setPC, getReg_setReg_x0]
    have rt1 : t1.getReg .x11 = w2.getReg .x11 := by dsimp only [t1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    exact rt.trans (rt1.trans ((hw2_reg .x11).trans hd10_11))
  have ht_13 : t.getReg .x13 = 1 := by
    have rt : t.getReg .x13 = t1.getReg .x13 := by dsimp only [t, execInstrBr]; rw [getReg_setPC, getReg_setReg_x0]
    have rt1 : t1.getReg .x13 = w2.getReg .x13 := by dsimp only [t1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    exact rt.trans (rt1.trans ((hw2_reg .x13).trans hd10_13))
  refine ⟨t, ht_pc, ht_11, ht_13, ht_21, ht_out, ht_reg, ht_frame, ?_⟩
  have hcyc35 : instructionCycles (Instruction.base (leafBInstrs.getD 35 Instr.EBREAK)) = 1 := by decide
  have hcyc36 : instructionCycles (Instruction.base (leafBInstrs.getD 36 Instr.EBREAK)) = 1 := by decide
  have hpc_w2 : w2.pc = wordPC 58 := by rw [hw2_pc, hd10_pc]; rfl
  have hpc_t1 : t1.pc = wordPC 59 := by dsimp only [t1, execInstrBr]; rw [pc_setPC, hpc_w2]; rfl
  cases hres : checkEvaluation oracle (recordRows (execute cimg fuel t false)) with
  | mk pq k =>
    rcases pq with ⟨ex, rs⟩
    have h36 : checkEvaluation oracle (recordRows (execute cimg (1 + fuel) t1 false)) = ((ex.charge 1 0, rs), k) := by
      rw [eval_record_step_one oracle t1 t _ fuel (fetch_leafBInstrs 36 (by decide) t1 (by rw [hpc_t1])) (ord_jal t1 _ _),
          hres, hcyc36]
    have h35 : checkEvaluation oracle (recordRows (execute cimg (1 + (1 + fuel)) w2 false)) = (((ex.charge 1 0).charge 1 0, rs), k) := by
      rw [eval_record_step_one oracle w2 t1 _ (1 + fuel) (fetch_leafBInstrs 35 (by decide) w2 (by rw [hpc_w2])) (ord_addi w2 _ _ _),
          h36, hcyc35]
    rw [show 3 + fuel = 1 + (1 + (1 + fuel)) by omega,
        eval_record_perm_ecall oracle d10 (1 + (1 + fuel)) (VALUES_BASE + 256 * idx + 56) OUT_BUF
          (fetch_leafBInstrs 34 (by decide) d10 (by rw [hd10_pc]))
          hd10_5 hd10_10 hd10_11 hd10_12 hd10_13
          (by unfold VALUES_BASE; omega) (by omega)
          (by unfold OUT_BUF; decide) (by unfold OUT_BUF MEM_CAP; norm_num),
        hd10_key, show oracle.permutation r2.1 = r2.2 from rfl, hw2_eq, h35]
    simp only [exec_charge_charge, PERMUTATION_CYCLES]
    exact Prod.ext (Prod.ext (congrArg₂ ex.charge (by omega) (by omega)) rfl) (by omega)

set_option maxHeartbeats 2000000 in
private theorem leaf_b_tail (oracle : Oracle) (s c2 : MachineState) (idx : Nat) (pos : Index) (val : Entry) (fuel : Nat)
    (hidx : idx < LENGTH) (hna : isAHead pos = false)
    (hval : readEntry s (VALUES_BASE + 256 * idx) = val)
    (hc2_pc : c2.pc = wordPC 46)
    (hc2_4 : c2.getReg .x4 = BitVec.ofNat 64 SALT_BUF)
    (hc2_5 : c2.getReg .x5 = 0)
    (hc2_10 : c2.getReg .x10 = BitVec.ofNat 64 (VALUES_BASE + 256 * idx))
    (hc2_11 : c2.getReg .x11 = BitVec.ofNat 64 200)
    (hc2_12 : c2.getReg .x12 = BitVec.ofNat 64 (VALUES_BASE + 256 * idx - 32))
    (hc2_13 : c2.getReg .x13 = 1)
    (hc2_21 : c2.getReg .x21 = BitVec.ofNat 64 REC_BUF)
    (hc2_23 : c2.getReg .x23 = BitVec.ofNat 64 OUT_BUF)
    (hc2_28 : c2.getReg .x28 = BitVec.ofNat 64 (TAG_OFF_BASE + 256 * pos.val))
    (hc2_reg : ∀ r, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x28 → r ≠ .x31 → c2.getReg r = s.getReg r)
    (hc2_salt : ∀ j < 16, c2.getByte (BitVec.ofNat 64 (SALT_BUF + j)) = s.getByte (BitVec.ofNat 64 (REC_BUF + j)))
    (hc2_out : ∀ b < 2 ^ 64, (b < SALT_BUF ∨ SALT_BUF + 16 ≤ b) → c2.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b))
    (hc2_key : readBuffer c2 (VALUES_BASE + 256 * idx) 200 = (pinnedFirstRow oracle.permutation pos (entryWords val)).1)
    (hsecond_eq : ∀ u : MachineState,
      readBuffer u (VALUES_BASE + 256 * idx + 56) 16 = readBuffer s REC_BUF 16 →
      readBuffer u (VALUES_BASE + 256 * idx + 72) 8 = pinnedPositionTag pos →
      readBuffer u (VALUES_BASE + 256 * idx + 80) 88 =
        (pinnedFirstRow oracle.permutation pos (entryWords val)).2.extractLsb' 896 704 →
      readBuffer u (VALUES_BASE + 256 * idx + 168) 88 = val.extractLsb' 1344 704 →
      readBuffer u (VALUES_BASE + 256 * idx + 56) 200 =
        (pinnedSecondRow oracle.permutation pos (readNonce2 s REC_BUF)
          (pinnedFirstRow oracle.permutation pos (entryWords val)).2 (entryWords val)).1) :
    let nonce := readNonce2 s REC_BUF
    let r1 := pinnedFirstRow oracle.permutation pos (entryWords val)
    let r2 := pinnedSecondRow oracle.permutation pos nonce r1.2 (entryWords val)
    ∃ t : MachineState,
      t.pc = wordPC 367 ∧
      t.getReg .x11 = BitVec.ofNat 64 200 ∧
      t.getReg .x13 = 1 ∧
      t.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 16) ∧
      readBuf32 t OUT_BUF = outputDigest r2.2 ∧
      (∀ r, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x21 → r ≠ .x28 → r ≠ .x31 →
        t.getReg r = s.getReg r) ∧
      (∀ b < 2 ^ 64,
        (b < SALT_BUF ∨ OUT_BUF + 200 ≤ b) →
        (b < VALUES_BASE + 256 * idx - 32 ∨ VALUES_BASE + 256 * idx + 168 ≤ b) →
        t.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b)) ∧
      (let rest := checkEvaluation oracle (recordRows (execute cimg fuel t false))
       checkEvaluation oracle (recordRows (execute cimg (14 + fuel) c2 false)) =
         ((rest.1.1.charge 28 2,
           PublicRow.permutation r1.1 r1.2 :: PublicRow.permutation r2.1 r2.2 :: rest.1.2),
          2 + rest.2)) := by
  intro nonce r1 r2
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  have hlen : LENGTH = 2 ^ 24 := rfl
  have hrec : REC_BUF = 0x50000 := rfl
  have hsb_def : SALT_BUF = 0x2ff0 := rfl
  have hout_def : OUT_BUF = 0x3000 := rfl
  have hvb_def : VALUES_BASE = 9529462880 := rfl
  have hpwd : PERMUTATION_WIDTH = 1600 := rfl
  have hpos_lt : pos.val < 2 ^ 24 := pos.isLt
  have hvb_fit : VALUES_BASE + 256 * idx + 256 ≤ MEM_CAP := by unfold VALUES_BASE; omega
  have htag_val : BitVec.ofNat 64 (TAG_OFF_BASE + 256 * pos.val) + signExtend12 (BitVec.ofNat 12 96) =
      pinnedPositionTag pos := by
    rw [se12_ofNat_lt 96 (by omega)]
    unfold pinnedPositionTag TwoPermutationPrototype.Sampling.pinnedPositionTag
    rw [show TwoPermutationPrototype.Sampling.isAHead pos = false from hna]
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    unfold TAG_OFF_BASE; omega
  obtain ⟨w1, hw1_pc, hw1_reg, hw1_byte, hw1_rb, hw1_eq⟩ :=
    writeBits_spec c2 (VALUES_BASE + 256 * idx - 32) r1.2 (by have : PERMUTATION_WIDTH = 1600 := rfl; omega)
  -- 24..33: x10 += 56; x31 = x28+96; NOP; NOP; SD x31, 16(x10); copy salt 0..16; x12 = x23
  let d1 := execInstrBr w1 (.ADDI .x10 .x10 (BitVec.ofNat 12 56))
  let d2 := execInstrBr d1 (.ADDI .x31 .x28 (BitVec.ofNat 12 96))
  let d3 := execInstrBr d2 (.ADDI .x0 .x0 (BitVec.ofNat 12 0))
  let d4 := execInstrBr d3 (.ADDI .x0 .x0 (BitVec.ofNat 12 0))
  let d5 := execInstrBr d4 (.SD .x10 .x31 (BitVec.ofNat 12 16))
  let d6 := execInstrBr d5 (.LD .x31 .x4 (BitVec.ofNat 12 0))
  let d7 := execInstrBr d6 (.SD .x10 .x31 (BitVec.ofNat 12 0))
  let d8 := execInstrBr d7 (.LD .x31 .x4 (BitVec.ofNat 12 8))
  let d9 := execInstrBr d8 (.SD .x10 .x31 (BitVec.ofNat 12 8))
  let d10 := execInstrBr d9 (.ADDI .x12 .x23 (BitVec.ofNat 12 0))
  have hd10_pc : d10.pc = wordPC 57 := by
    have p1 : d1.pc = wordPC 48 := by dsimp only [d1, execInstrBr]; rw [pc_setPC, hw1_pc, hc2_pc]; rfl
    have p2 : d2.pc = wordPC 49 := by dsimp only [d2, execInstrBr]; rw [pc_setPC, p1]; rfl
    have p3 : d3.pc = wordPC 50 := by dsimp only [d3, execInstrBr]; rw [pc_setPC, p2]; rfl
    have p4 : d4.pc = wordPC 51 := by dsimp only [d4, execInstrBr]; rw [pc_setPC, p3]; rfl
    have p5 : d5.pc = wordPC 52 := by dsimp only [d5, execInstrBr]; rw [pc_setPC, p4]; rfl
    have p6 : d6.pc = wordPC 53 := by dsimp only [d6, execInstrBr]; rw [pc_setPC, p5]; rfl
    have p7 : d7.pc = wordPC 54 := by dsimp only [d7, execInstrBr]; rw [pc_setPC, p6]; rfl
    have p8 : d8.pc = wordPC 55 := by dsimp only [d8, execInstrBr]; rw [pc_setPC, p7]; rfl
    have p9 : d9.pc = wordPC 56 := by dsimp only [d9, execInstrBr]; rw [pc_setPC, p8]; rfl
    dsimp only [d10, execInstrBr]; rw [pc_setPC, p9]; rfl
  have hd10_reg_other : ∀ r : Reg, r ≠ .x10 → r ≠ .x12 → r ≠ .x31 → d10.getReg r = w1.getReg r :=
    fun r h10 h12 h31 => by
      have r10 : d10.getReg r = d9.getReg r := by dsimp only [d10, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h12]
      have r9 : d9.getReg r = d8.getReg r := by dsimp only [d9, execInstrBr]; rw [getReg_setPC, getReg_setMem]
      have r8 : d8.getReg r = d7.getReg r := by dsimp only [d8, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h31]
      have r7 : d7.getReg r = d6.getReg r := by dsimp only [d7, execInstrBr]; rw [getReg_setPC, getReg_setMem]
      have r6 : d6.getReg r = d5.getReg r := by dsimp only [d6, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h31]
      have r5 : d5.getReg r = d4.getReg r := by dsimp only [d5, execInstrBr]; rw [getReg_setPC, getReg_setMem]
      have r4 : d4.getReg r = d3.getReg r := by dsimp only [d4, execInstrBr]; rw [getReg_setPC, getReg_setReg_x0]
      have r3 : d3.getReg r = d2.getReg r := by dsimp only [d3, execInstrBr]; rw [getReg_setPC, getReg_setReg_x0]
      have r2 : d2.getReg r = d1.getReg r := by dsimp only [d2, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h31]
      have r1 : d1.getReg r = w1.getReg r := by dsimp only [d1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h10]
      exact r10.trans (r9.trans (r8.trans (r7.trans (r6.trans (r5.trans (r4.trans (r3.trans (r2.trans r1))))))))
  have hd10_10 : d10.getReg .x10 = BitVec.ofNat 64 (VALUES_BASE + 256 * idx + 56) := by
    have r10 : d10.getReg .x10 = d9.getReg .x10 := by dsimp only [d10, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    have r9 : d9.getReg .x10 = d8.getReg .x10 := by dsimp only [d9, execInstrBr]; rw [getReg_setPC, getReg_setMem]
    have r8 : d8.getReg .x10 = d7.getReg .x10 := by dsimp only [d8, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    have r7 : d7.getReg .x10 = d6.getReg .x10 := by dsimp only [d7, execInstrBr]; rw [getReg_setPC, getReg_setMem]
    have r6 : d6.getReg .x10 = d5.getReg .x10 := by dsimp only [d6, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    have r5 : d5.getReg .x10 = d4.getReg .x10 := by dsimp only [d5, execInstrBr]; rw [getReg_setPC, getReg_setMem]
    have r4 : d4.getReg .x10 = d3.getReg .x10 := by dsimp only [d4, execInstrBr]; rw [getReg_setPC, getReg_setReg_x0]
    have r3 : d3.getReg .x10 = d2.getReg .x10 := by dsimp only [d3, execInstrBr]; rw [getReg_setPC, getReg_setReg_x0]
    have r2 : d2.getReg .x10 = d1.getReg .x10 := by dsimp only [d2, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    have h1 : d1.getReg .x10 = BitVec.ofNat 64 (VALUES_BASE + 256 * idx + 56) := by
      dsimp only [d1, execInstrBr]
      rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x10 ≠ .x0), hw1_reg, hc2_10, se12_ofNat_lt 56 (by omega)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      unfold VALUES_BASE; omega
    exact r10.trans (r9.trans (r8.trans (r7.trans (r6.trans (r5.trans (r4.trans (r3.trans (r2.trans h1))))))))
  have hd10_12 : d10.getReg .x12 = BitVec.ofNat 64 OUT_BUF := by
    have r9 := hd10_reg_other
    dsimp only [d10, execInstrBr]
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x12 ≠ .x0), se12_ofNat_lt 0 (by omega), BitVec.add_zero]
    have h23_9 : d9.getReg .x23 = w1.getReg .x23 := by
      have r9 : d9.getReg .x23 = d8.getReg .x23 := by dsimp only [d9, execInstrBr]; rw [getReg_setPC, getReg_setMem]
      have r8 : d8.getReg .x23 = d7.getReg .x23 := by dsimp only [d8, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
      have r7 : d7.getReg .x23 = d6.getReg .x23 := by dsimp only [d7, execInstrBr]; rw [getReg_setPC, getReg_setMem]
      have r6 : d6.getReg .x23 = d5.getReg .x23 := by dsimp only [d6, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
      have r5 : d5.getReg .x23 = d4.getReg .x23 := by dsimp only [d5, execInstrBr]; rw [getReg_setPC, getReg_setMem]
      have r4 : d4.getReg .x23 = d3.getReg .x23 := by dsimp only [d4, execInstrBr]; rw [getReg_setPC, getReg_setReg_x0]
      have r3 : d3.getReg .x23 = d2.getReg .x23 := by dsimp only [d3, execInstrBr]; rw [getReg_setPC, getReg_setReg_x0]
      have r2 : d2.getReg .x23 = d1.getReg .x23 := by dsimp only [d2, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
      have r1 : d1.getReg .x23 = w1.getReg .x23 := by dsimp only [d1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
      exact r9.trans (r8.trans (r7.trans (r6.trans (r5.trans (r4.trans (r3.trans (r2.trans r1)))))))
    exact h23_9.trans ((hw1_reg .x23).trans hc2_23)
  -- Prove the 4 bands (`0..16` salt, `16..24` tag, `24..112` firstReply[14..25), `112..200` val[21..32))
  have h10_d1 : d1.getReg .x10 = BitVec.ofNat 64 (VALUES_BASE + 256 * idx + 56) := by
    dsimp only [d1, execInstrBr]
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x10 ≠ .x0), hw1_reg, hc2_10,
        se12_ofNat_lt 56 (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    unfold VALUES_BASE; omega
  have hd4_reg_other : ∀ r : Reg, r ≠ .x10 → r ≠ .x31 → d4.getReg r = w1.getReg r := fun r h10 h31 => by
    have r4 : d4.getReg r = d3.getReg r := by dsimp only [d4, execInstrBr]; rw [getReg_setPC, getReg_setReg_x0]
    have r3 : d3.getReg r = d2.getReg r := by dsimp only [d3, execInstrBr]; rw [getReg_setPC, getReg_setReg_x0]
    have r2 : d2.getReg r = d1.getReg r := by dsimp only [d2, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h31]
    have r1 : d1.getReg r = w1.getReg r := by dsimp only [d1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h10]
    exact r4.trans (r3.trans (r2.trans r1))
  have h10_d4 : d4.getReg .x10 = BitVec.ofNat 64 (VALUES_BASE + 256 * idx + 56) := by
    have r4 : d4.getReg .x10 = d3.getReg .x10 := by dsimp only [d4, execInstrBr]; rw [getReg_setPC, getReg_setReg_x0]
    have r3 : d3.getReg .x10 = d2.getReg .x10 := by dsimp only [d3, execInstrBr]; rw [getReg_setPC, getReg_setReg_x0]
    have r2 : d2.getReg .x10 = d1.getReg .x10 := by dsimp only [d2, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    exact r4.trans (r3.trans (r2.trans h10_d1))
  have h10_d6 : d6.getReg .x10 = BitVec.ofNat 64 (VALUES_BASE + 256 * idx + 56) := by
    have r6 : d6.getReg .x10 = d5.getReg .x10 := by dsimp only [d6, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    have r5 : d5.getReg .x10 = d4.getReg .x10 := by dsimp only [d5, execInstrBr]; rw [getReg_setPC, getReg_setMem]
    exact r6.trans (r5.trans h10_d4)
  have h10_d8 : d8.getReg .x10 = BitVec.ofNat 64 (VALUES_BASE + 256 * idx + 56) := by
    have r8 : d8.getReg .x10 = d7.getReg .x10 := by dsimp only [d8, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    have r7 : d7.getReg .x10 = d6.getReg .x10 := by dsimp only [d7, execInstrBr]; rw [getReg_setPC, getReg_setMem]
    exact r8.trans (r7.trans h10_d6)
  have hgb_sd_key : ∀ (u : MachineState) (off : Nat) (v : Word) (byte : Nat),
      u.getReg .x10 = BitVec.ofNat 64 (VALUES_BASE + 256 * idx + 56) →
      (off = 0 ∨ off = 8 ∨ off = 16) → byte < 2 ^ 64 →
      (u.setMem (u.getReg .x10 + signExtend12 (BitVec.ofNat 12 off)) v).getByte (BitVec.ofNat 64 byte) =
        if VALUES_BASE + 256 * idx + 56 + off ≤ byte ∧ byte < VALUES_BASE + 256 * idx + 56 + off + 8
        then v.extractLsb' (8 * (byte - (VALUES_BASE + 256 * idx + 56 + off))) 8
        else u.getByte (BitVec.ofNat 64 byte) := fun u off v byte hu hoff hb_lt => by
    have ha : u.getReg .x10 + signExtend12 (BitVec.ofNat 12 off) =
        BitVec.ofNat 64 (VALUES_BASE + 256 * idx + 56 + off) := by
      rw [hu, se12_ofNat_lt off (by rcases hoff with rfl|rfl|rfl <;> omega)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      unfold VALUES_BASE; rcases hoff with rfl|rfl|rfl <;> omega
    rw [ha]
    exact getByte_setMem_lt u (VALUES_BASE + 256 * idx + 56 + off) v byte
      (by unfold VALUES_BASE; rcases hoff with rfl|rfl|rfl <;> omega)
      (by unfold VALUES_BASE; rcases hoff with rfl|rfl|rfl <;> omega) hb_lt
  have h4_d5_k : d5.getReg .x4 = BitVec.ofNat 64 SALT_BUF := by
    have r5 : d5.getReg .x4 = d4.getReg .x4 := by dsimp only [d5, execInstrBr]; rw [getReg_setPC, getReg_setMem]
    exact r5.trans ((hd4_reg_other .x4 (by decide) (by decide)).trans ((hw1_reg .x4).trans hc2_4))
  have h4_d7_k : d7.getReg .x4 = BitVec.ofNat 64 SALT_BUF := by
    have r7 : d7.getReg .x4 = d6.getReg .x4 := by dsimp only [d7, execInstrBr]; rw [getReg_setPC, getReg_setMem]
    have r6 : d6.getReg .x4 = d5.getReg .x4 := by dsimp only [d6, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    exact r7.trans (r6.trans h4_d5_k)
  have h28_d1_k : d1.getReg .x28 = BitVec.ofNat 64 (TAG_OFF_BASE + 256 * pos.val) := by
    dsimp only [d1, execInstrBr]
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x10), hw1_reg, hc2_28]
  have hsalt_byte_eq : ∀ j < 16, d7.getByte (BitVec.ofNat 64 (SALT_BUF + j)) =
      s.getByte (BitVec.ofNat 64 (REC_BUF + j)) := fun j hj => by
    have hsb_lt : SALT_BUF + j < 2 ^ 64 := by unfold SALT_BUF; omega
    have h6 : d7.getByte (BitVec.ofNat 64 (SALT_BUF + j)) = d5.getByte (BitVec.ofNat 64 (SALT_BUF + j)) := by
      dsimp only [d7, execInstrBr]
      rw [show ∀ (u : MachineState) (p : Word) (a : Word), (u.setPC p).getByte a = u.getByte a from fun _ _ _ => rfl,
          hgb_sd_key d6 0 (d6.getReg .x31) _ h10_d6 (Or.inl rfl) hsb_lt,
          if_neg (by unfold SALT_BUF VALUES_BASE; omega)]
      dsimp only [d6, execInstrBr]
      simp only [MachineState.getByte, MachineState.getMem, mem_setPC, mem_setReg]
    have h4 : d5.getByte (BitVec.ofNat 64 (SALT_BUF + j)) = w1.getByte (BitVec.ofNat 64 (SALT_BUF + j)) := by
      dsimp only [d5, execInstrBr]
      rw [show ∀ (u : MachineState) (p : Word) (a : Word), (u.setPC p).getByte a = u.getByte a from fun _ _ _ => rfl,
          hgb_sd_key d4 16 (d4.getReg .x31) _ h10_d4 (Or.inr (Or.inr rfl)) hsb_lt,
          if_neg (by unfold SALT_BUF VALUES_BASE; omega)]
      have g4 : d4.getByte (BitVec.ofNat 64 (SALT_BUF + j)) = d3.getByte (BitVec.ofNat 64 (SALT_BUF + j)) := by
        dsimp only [d4, execInstrBr]; simp only [MachineState.getByte, MachineState.getMem, mem_setPC, mem_setReg]
      have g3 : d3.getByte (BitVec.ofNat 64 (SALT_BUF + j)) = d2.getByte (BitVec.ofNat 64 (SALT_BUF + j)) := by
        dsimp only [d3, execInstrBr]; simp only [MachineState.getByte, MachineState.getMem, mem_setPC, mem_setReg]
      have g2 : d2.getByte (BitVec.ofNat 64 (SALT_BUF + j)) = d1.getByte (BitVec.ofNat 64 (SALT_BUF + j)) := by
        dsimp only [d2, execInstrBr]; simp only [MachineState.getByte, MachineState.getMem, mem_setPC, mem_setReg]
      have g1 : d1.getByte (BitVec.ofNat 64 (SALT_BUF + j)) = w1.getByte (BitVec.ofNat 64 (SALT_BUF + j)) := by
        dsimp only [d1, execInstrBr]; simp only [MachineState.getByte, MachineState.getMem, mem_setPC, mem_setReg]
      exact g4.trans (g3.trans (g2.trans g1))
    have hw : w1.getByte (BitVec.ofNat 64 (SALT_BUF + j)) = c2.getByte (BitVec.ofNat 64 (SALT_BUF + j)) := by
      rw [hw1_byte _ hsb_lt,
          if_neg (by omega)]
    exact h6.trans (h4.trans (hw.trans (hc2_salt j hj)))
  have hgetMem_eq_of_bytes : ∀ (u w : MachineState) (a1 a2 : Nat),
      a1 % 8 = 0 → a2 % 8 = 0 → a1 + 8 ≤ MEM_CAP → a2 + 8 ≤ MEM_CAP →
      (∀ j < 8, u.getByte (BitVec.ofNat 64 (a1 + j)) = w.getByte (BitVec.ofNat 64 (a2 + j))) →
      u.getMem (BitVec.ofNat 64 a1) = w.getMem (BitVec.ofNat 64 a2) := by
    intro u w a1 a2 h1 h2 hf1 hf2 hbs
    apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    have := congrArg (fun x : Byte => x.getLsbD (bit % 8)) (hbs (bit / 8) (by omega))
    simp only [MachineState.getByte, alignToDword_ofNat_lt (a1 + bit / 8) (by omega),
      alignToDword_ofNat_lt (a2 + bit / 8) (by omega),
      byteOffset_ofNat_lt (a1 + bit / 8) (by omega), byteOffset_ofNat_lt (a2 + bit / 8) (by omega),
      show a1 + bit / 8 - (a1 + bit / 8) % 8 = a1 by omega,
      show a2 + bit / 8 - (a2 + bit / 8) % 8 = a2 by omega] at this
    rw [getByte_extract_bit _ ((a1 + bit / 8) % 8) (bit % 8) (by omega) (by omega),
        getByte_extract_bit _ ((a2 + bit / 8) % 8) (bit % 8) (by omega) (by omega)] at this
    simpa [show (a1 + bit / 8) % 8 * 8 + bit % 8 = bit by omega,
           show (a2 + bit / 8) % 8 * 8 + bit % 8 = bit by omega] using this
  have hread_dword_bytes : ∀ (u : MachineState) (a : Nat) (v : Word),
      a % 8 = 0 → a + 8 ≤ MEM_CAP →
      (∀ j < 8, u.getByte (BitVec.ofNat 64 (a + j)) = v.extractLsb' (8 * j) 8) →
      readBuffer u a 8 = v := by
    intro u a v hal hfit hbs
    apply BitVec.eq_of_toNat_eq
    rw [readBuffer_toNat, Finset.sum_congr rfl (fun j hj => by
      rw [hbs j (Finset.mem_range.mp hj), BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow])]
    have aux : ∀ n (x : Nat),
        (∑ j ∈ Finset.range n, (x / 2 ^ (8 * j)) % 2 ^ 8 * 2 ^ (8 * j)) = x % 2 ^ (8 * n) := by
      intro n; induction n with
      | zero => intro x; simp [Nat.mod_one]
      | succ n ihn =>
        intro x
        rw [Finset.sum_range_succ, ihn x, show 8 * (n + 1) = 8 * n + 8 by omega, Nat.pow_add, Nat.mod_mul]
        ring
    rw [aux 8 v.toNat]; exact Nat.mod_eq_of_lt v.isLt
  have hread_eq_of_bytes : ∀ (u w : MachineState) (a1 a2 len : Nat),
      (∀ j < len, u.getByte (BitVec.ofNat 64 (a1 + j)) = w.getByte (BitVec.ofNat 64 (a2 + j))) →
      readBuffer u a1 len = readBuffer w a2 len := by
    intro u w a1 a2 len hbs
    apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
    exact Finset.sum_congr rfl (fun j hj => by rw [hbs j (Finset.mem_range.mp hj)])
  have hd10_salt : readBuffer d10 (VALUES_BASE + 256 * idx + 56) 16 = readBuffer s REC_BUF 16 := by
    apply hread_eq_of_bytes; intro j hj
    have hbj : VALUES_BASE + 256 * idx + 56 + j < 2 ^ 64 := by unfold VALUES_BASE; omega
    change (d8.setMem _ _).getByte _ = _
    by_cases hj8 : j < 8
    · rw [hgb_sd_key d8 8 (d8.getReg .x31) _ h10_d8 (Or.inr (Or.inl rfl)) hbj, if_neg (by omega)]
      change (d6.setMem _ _).getByte _ = _
      rw [hgb_sd_key d6 0 (d6.getReg .x31) _ h10_d6 (Or.inl rfl) hbj, if_pos ⟨by omega, by omega⟩]
      have h6_v : d6.getReg .x31 = s.getMem (BitVec.ofNat 64 REC_BUF) := by
        dsimp only [d6, execInstrBr]
        rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x31 ≠ .x0), h4_d5_k,
            se12_ofNat_lt 0 (by omega), BitVec.add_zero]
        exact hgetMem_eq_of_bytes d5 s SALT_BUF REC_BUF (by unfold SALT_BUF; decide) (by unfold REC_BUF CheckUnpack.REC_BUF; decide)
          (by unfold SALT_BUF; omega) (by unfold REC_BUF CheckUnpack.REC_BUF; omega)
          (fun k hk => by
            have h := hsalt_byte_eq k (by omega)
            have h6k : d7.getByte (BitVec.ofNat 64 (SALT_BUF + k)) = d5.getByte (BitVec.ofNat 64 (SALT_BUF + k)) := by
              dsimp only [d7, execInstrBr]
              rw [show ∀ (u : MachineState) (p : Word) (a : Word), (u.setPC p).getByte a = u.getByte a from fun _ _ _ => rfl,
                  hgb_sd_key d6 0 (d6.getReg .x31) _ h10_d6 (Or.inl rfl) (by unfold SALT_BUF; omega),
                  if_neg (by unfold SALT_BUF VALUES_BASE; omega)]
              dsimp only [d6, execInstrBr]
              simp only [MachineState.getByte, MachineState.getMem, mem_setPC, mem_setReg]
            exact h6k.symm.trans h)
      rw [h6_v]
      apply BitVec.eq_of_getLsbD_eq; intro bit hbit
      rw [BitVec.getLsbD_extractLsb', show VALUES_BASE + 256 * idx + 56 + j - (VALUES_BASE + 256 * idx + 56 + 0) = j by omega]
      simp only [hbit, decide_true, Bool.true_and, MachineState.getByte,
        alignToDword_ofNat_lt (REC_BUF + j) (by omega),
        byteOffset_ofNat_lt (REC_BUF + j) (by omega),
        show REC_BUF + j - (REC_BUF + j) % 8 = REC_BUF by omega]
      rw [getByte_extract_bit _ ((REC_BUF + j) % 8) bit (by omega) hbit,
          show (REC_BUF + j) % 8 * 8 + bit = 8 * j + bit by omega]
    · rw [hgb_sd_key d8 8 (d8.getReg .x31) _ h10_d8 (Or.inr (Or.inl rfl)) hbj, if_pos ⟨by omega, by omega⟩]
      have h8_v : d8.getReg .x31 = s.getMem (BitVec.ofNat 64 (REC_BUF + 8)) := by
        dsimp only [d8, execInstrBr]
        have ha8 : d7.getReg .x4 + signExtend12 (BitVec.ofNat 12 8) = BitVec.ofNat 64 (SALT_BUF + 8) := by
          rw [h4_d7_k, se12_ofNat_lt 8 (by omega)]
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          omega
        rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x31 ≠ .x0), ha8]
        exact hgetMem_eq_of_bytes d7 s (SALT_BUF + 8) (REC_BUF + 8)
          (by unfold SALT_BUF; decide) (by unfold REC_BUF CheckUnpack.REC_BUF; decide)
          (by omega) (by omega)
          (fun k hk => by simpa [show SALT_BUF + (8 + k) = SALT_BUF + 8 + k by omega,
            show REC_BUF + (8 + k) = REC_BUF + 8 + k by omega] using hsalt_byte_eq (8 + k) (by omega))
      rw [h8_v]
      apply BitVec.eq_of_getLsbD_eq; intro bit hbit
      rw [BitVec.getLsbD_extractLsb', show VALUES_BASE + 256 * idx + 56 + j - (VALUES_BASE + 256 * idx + 56 + 8) = j - 8 by omega]
      simp only [hbit, decide_true, Bool.true_and, MachineState.getByte,
        alignToDword_ofNat_lt (REC_BUF + j) (by omega),
        byteOffset_ofNat_lt (REC_BUF + j) (by omega),
        show REC_BUF + j - (REC_BUF + j) % 8 = REC_BUF + 8 by omega]
      rw [getByte_extract_bit _ ((REC_BUF + j) % 8) bit (by omega) hbit,
          show (REC_BUF + j) % 8 * 8 + bit = 8 * (j - 8) + bit by omega]
  have hd10_tag : readBuffer d10 (VALUES_BASE + 256 * idx + 72) 8 = pinnedPositionTag pos := by
    apply hread_dword_bytes d10 (VALUES_BASE + 256 * idx + 72) (pinnedPositionTag pos)
      (by unfold VALUES_BASE; omega) (by omega)
    intro j hj
    have hbj : VALUES_BASE + 256 * idx + 72 + j < 2 ^ 64 := by unfold VALUES_BASE; omega
    change (d8.setMem _ _).getByte _ = _
    rw [hgb_sd_key d8 8 (d8.getReg .x31) _ h10_d8 (Or.inr (Or.inl rfl)) hbj, if_neg (by omega)]
    change (d6.setMem _ _).getByte _ = _
    rw [hgb_sd_key d6 0 (d6.getReg .x31) _ h10_d6 (Or.inl rfl) hbj, if_neg (by omega)]
    change (d4.setMem _ _).getByte _ = _
    rw [hgb_sd_key d4 16 (d4.getReg .x31) _ h10_d4 (Or.inr (Or.inr rfl)) hbj, if_pos ⟨by omega, by omega⟩]
    have h31_d4 : d4.getReg .x31 = pinnedPositionTag pos := by
      have r4 : d4.getReg .x31 = d3.getReg .x31 := by dsimp only [d4, execInstrBr]; rw [getReg_setPC, getReg_setReg_x0]
      have r3 : d3.getReg .x31 = d2.getReg .x31 := by dsimp only [d3, execInstrBr]; rw [getReg_setPC, getReg_setReg_x0]
      have r2 : d2.getReg .x31 = d1.getReg .x28 + signExtend12 (BitVec.ofNat 12 96) := by
        dsimp only [d2, execInstrBr]; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x31 ≠ .x0)]
      exact r4.trans (r3.trans (r2.trans ((congrArg (· + signExtend12 (BitVec.ofNat 12 96)) h28_d1_k).trans htag_val)))
    rw [h31_d4]; congr 1; omega
  have hd10_r1 : readBuffer d10 (VALUES_BASE + 256 * idx + 80) 88 = r1.2.extractLsb' 896 704 := by
    have heq : readBuffer d10 (VALUES_BASE + 256 * idx + 80) 88 =
        readBuffer w1 (VALUES_BASE + 256 * idx - 32 + 112) 88 := by
      apply hread_eq_of_bytes; intro j hj
      have hbj : VALUES_BASE + 256 * idx + 80 + j < 2 ^ 64 := by unfold VALUES_BASE; omega
      change (d8.setMem _ _).getByte _ = _
      rw [hgb_sd_key d8 8 (d8.getReg .x31) _ h10_d8 (Or.inr (Or.inl rfl)) hbj, if_neg (by omega)]
      change (d6.setMem _ _).getByte _ = _
      rw [hgb_sd_key d6 0 (d6.getReg .x31) _ h10_d6 (Or.inl rfl) hbj, if_neg (by omega)]
      change (d4.setMem _ _).getByte _ = _
      rw [hgb_sd_key d4 16 (d4.getReg .x31) _ h10_d4 (Or.inr (Or.inr rfl)) hbj, if_neg (by omega)]
      change w1.getByte _ = _
      rw [show VALUES_BASE + 256 * idx + 80 + j = VALUES_BASE + 256 * idx - 32 + 112 + j by omega]
    rw [heq, hw1_rb 112 88 (by omega)]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hd10_val : readBuffer d10 (VALUES_BASE + 256 * idx + 168) 88 = val.extractLsb' 1344 704 := by
    have heq : readBuffer d10 (VALUES_BASE + 256 * idx + 168) 88 =
        readBuffer s (VALUES_BASE + 256 * idx + 168) 88 := by
      apply hread_eq_of_bytes; intro j hj
      have hbj : VALUES_BASE + 256 * idx + 168 + j < 2 ^ 64 := by omega
      change (d8.setMem _ _).getByte _ = _
      rw [hgb_sd_key d8 8 (d8.getReg .x31) _ h10_d8 (Or.inr (Or.inl rfl)) hbj, if_neg (by omega)]
      change (d6.setMem _ _).getByte _ = _
      rw [hgb_sd_key d6 0 (d6.getReg .x31) _ h10_d6 (Or.inl rfl) hbj, if_neg (by omega)]
      change (d4.setMem _ _).getByte _ = _
      rw [hgb_sd_key d4 16 (d4.getReg .x31) _ h10_d4 (Or.inr (Or.inr rfl)) hbj, if_neg (by omega)]
      change w1.getByte _ = _
      rw [hw1_byte _ hbj,
          if_neg (by omega)]
      exact hc2_out _ hbj (Or.inr (by omega))
    exact heq.trans (readEntry_hi88 s (VALUES_BASE + 256 * idx) val hval)
  have hd10_key : readBuffer d10 (VALUES_BASE + 256 * idx + 56) 200 = r2.1 :=
    hsecond_eq d10 hd10_salt hd10_tag hd10_r1 hd10_val
  have hd10_21 : d10.getReg .x21 = BitVec.ofNat 64 REC_BUF :=
    (hd10_reg_other .x21 (by decide) (by decide) (by decide)).trans ((hw1_reg .x21).trans hc2_21)
  have hd10_reg : ∀ r, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x28 → r ≠ .x31 → d10.getReg r = s.getReg r :=
    fun r h10 h11 h12 h13 h28 h31 =>
      (hd10_reg_other r h10 h12 h31).trans ((hw1_reg r).trans (hc2_reg r h10 h11 h12 h13 h28 h31))
  have hd10_11 : d10.getReg .x11 = BitVec.ofNat 64 200 :=
    (hd10_reg_other .x11 (by decide) (by decide) (by decide)).trans ((hw1_reg .x11).trans hc2_11)
  have hd10_13 : d10.getReg .x13 = 1 :=
    (hd10_reg_other .x13 (by decide) (by decide) (by decide)).trans ((hw1_reg .x13).trans hc2_13)
  have hd10_5 : d10.getReg .x5 = 0 :=
    (hd10_reg_other .x5 (by decide) (by decide) (by decide)).trans ((hw1_reg .x5).trans hc2_5)
  have hd10_frame : ∀ byte < 2 ^ 64,
      (byte < SALT_BUF ∨ OUT_BUF + 200 ≤ byte) →
      (byte < VALUES_BASE + 256 * idx - 32 ∨ VALUES_BASE + 256 * idx + 168 ≤ byte) →
      d10.getByte (BitVec.ofNat 64 byte) = s.getByte (BitVec.ofNat 64 byte) := fun byte hb hs hv => by
    have hd10_w1 : d10.getByte (BitVec.ofNat 64 byte) = w1.getByte (BitVec.ofNat 64 byte) := by
      have hd10_s : ∀ (u : MachineState) (v : Word) (off : Nat), u.getReg .x10 = BitVec.ofNat 64 (VALUES_BASE + 256 * idx + 56) →
          (off = 0 ∨ off = 8 ∨ off = 16) →
          (u.setMem (u.getReg .x10 + signExtend12 (BitVec.ofNat 12 off)) v).getByte (BitVec.ofNat 64 byte) =
          u.getByte (BitVec.ofNat 64 byte) := fun u v off hu hoff => by
        have hsum : u.getReg .x10 + signExtend12 (BitVec.ofNat 12 off) =
            BitVec.ofNat 64 (VALUES_BASE + 256 * idx + 56 + off) := by
          rw [hu, se12_ofNat_lt off (by rcases hoff with rfl|rfl|rfl <;> omega)]
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          unfold VALUES_BASE; rcases hoff with rfl|rfl|rfl <;> omega
        rw [hsum, getByte_setMem_lt u _ v byte (by unfold VALUES_BASE; rcases hoff with rfl|rfl|rfl <;> omega)
            (by unfold VALUES_BASE; rcases hoff with rfl|rfl|rfl <;> omega) hb,
            if_neg (by rcases hoff with rfl|rfl|rfl <;> omega)]
      have hgb_pc : ∀ (u : MachineState) (p : Word), (u.setPC p).getByte (BitVec.ofNat 64 byte) = u.getByte (BitVec.ofNat 64 byte) :=
        fun _ _ => by simp only [MachineState.getByte, MachineState.getMem, mem_setPC]
      have hgb_reg : ∀ (u : MachineState) (r : Reg) (v : Word), (u.setReg r v).getByte (BitVec.ofNat 64 byte) = u.getByte (BitVec.ofNat 64 byte) :=
        fun _ _ _ => by simp only [MachineState.getByte, MachineState.getMem, mem_setReg]
      have gd10 : d10.getByte (BitVec.ofNat 64 byte) = d9.getByte (BitVec.ofNat 64 byte) := by dsimp only [d10, execInstrBr]; rw [hgb_pc, hgb_reg]
      have gd9 : d9.getByte (BitVec.ofNat 64 byte) = d8.getByte (BitVec.ofNat 64 byte) := by
        dsimp only [d9, execInstrBr]; rw [hgb_pc]; exact hd10_s d8 (d8.getReg .x31) 8 h10_d8 (Or.inr (Or.inl rfl))
      have gd8 : d8.getByte (BitVec.ofNat 64 byte) = d7.getByte (BitVec.ofNat 64 byte) := by dsimp only [d8, execInstrBr]; rw [hgb_pc, hgb_reg]
      have gd7 : d7.getByte (BitVec.ofNat 64 byte) = d6.getByte (BitVec.ofNat 64 byte) := by
        dsimp only [d7, execInstrBr]; rw [hgb_pc]; exact hd10_s d6 (d6.getReg .x31) 0 h10_d6 (Or.inl rfl)
      have gd6 : d6.getByte (BitVec.ofNat 64 byte) = d5.getByte (BitVec.ofNat 64 byte) := by dsimp only [d6, execInstrBr]; rw [hgb_pc, hgb_reg]
      have gd5 : d5.getByte (BitVec.ofNat 64 byte) = d4.getByte (BitVec.ofNat 64 byte) := by
        dsimp only [d5, execInstrBr]; rw [hgb_pc]; exact hd10_s d4 (d4.getReg .x31) 16 h10_d4 (Or.inr (Or.inr rfl))
      have gd4 : d4.getByte (BitVec.ofNat 64 byte) = d3.getByte (BitVec.ofNat 64 byte) := by dsimp only [d4, execInstrBr]; rw [hgb_pc, hgb_reg]
      have gd3 : d3.getByte (BitVec.ofNat 64 byte) = d2.getByte (BitVec.ofNat 64 byte) := by dsimp only [d3, execInstrBr]; rw [hgb_pc, hgb_reg]
      have gd2 : d2.getByte (BitVec.ofNat 64 byte) = d1.getByte (BitVec.ofNat 64 byte) := by dsimp only [d2, execInstrBr]; rw [hgb_pc, hgb_reg]
      have gd1 : d1.getByte (BitVec.ofNat 64 byte) = w1.getByte (BitVec.ofNat 64 byte) := by dsimp only [d1, execInstrBr]; rw [hgb_pc, hgb_reg]
      exact gd10.trans (gd9.trans (gd8.trans (gd7.trans (gd6.trans (gd5.trans (gd4.trans (gd3.trans (gd2.trans gd1))))))))
    rw [hd10_w1, hw1_byte byte hb, if_neg (by omega)]
    exact hc2_out byte hb (by unfold SALT_BUF OUT_BUF at hs; omega)
  obtain ⟨t, ht_pc, ht_11, ht_13, ht_21, ht_out, ht_reg, ht_frame, ht_ev⟩ :=
    leaf_b_end oracle s d10 idx pos val fuel hidx hd10_pc hd10_5 hd10_10 hd10_11 hd10_12 hd10_13
      hd10_21 hd10_reg hd10_frame hd10_key
  refine ⟨t, ht_pc, ht_11, ht_13, ht_21, ht_out, ht_reg, ht_frame, ?_⟩
  have hsd_ok : ∀ u : MachineState, ∀ off : Nat,
      u.getReg .x10 = BitVec.ofNat 64 (VALUES_BASE + 256 * idx + 56) →
      (off = 0 ∨ off = 8 ∨ off = 16) →
      ordinaryStep u (.base (.SD .x10 .x31 (BitVec.ofNat 12 off))) =
        some (execInstrBr u (.SD .x10 .x31 (BitVec.ofNat 12 off))) := fun u off hu hoff =>
    ord_sd u _ _ _
      (by rw [hu, se12_ofNat_lt off (by rcases hoff with rfl|rfl|rfl <;> omega), BitVec.toNat_add,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat]; unfold VALUES_BASE; rcases hoff with rfl|rfl|rfl <;> omega)
      (by rw [hu, se12_ofNat_lt off (by rcases hoff with rfl|rfl|rfl <;> omega), BitVec.toNat_add,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat]; unfold VALUES_BASE; rcases hoff with rfl|rfl|rfl <;> omega)
  have hld_ok : ∀ u : MachineState, ∀ off : Nat,
      u.getReg .x4 = BitVec.ofNat 64 SALT_BUF → (off = 0 ∨ off = 8) →
      ordinaryStep u (.base (.LD .x31 .x4 (BitVec.ofNat 12 off))) =
        some (execInstrBr u (.LD .x31 .x4 (BitVec.ofNat 12 off))) := fun u off hu hoff =>
    ord_ld u _ _ _
      (by rw [hu, se12_ofNat_lt off (by rcases hoff with rfl|rfl <;> omega), BitVec.toNat_add,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat]; unfold SALT_BUF; rcases hoff with rfl|rfl <;> omega)
      (by rw [hu, se12_ofNat_lt off (by rcases hoff with rfl|rfl <;> omega), BitVec.toNat_add,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat]; unfold SALT_BUF; rcases hoff with rfl|rfl <;> omega)
  have hstep1 : ∀ (u v : MachineState) (f : Nat) (instr : Instr)
      (ex : Execution) (rs : List PublicRow) (k : Nat),
      fetch cimg u = some (.base instr) →
      ordinaryStep u (.base instr) = some v →
      instructionCycles (.base instr) = 1 →
      checkEvaluation oracle (recordRows (execute cimg f v false)) = ((ex, rs), k) →
      checkEvaluation oracle (recordRows (execute cimg (1 + f) u false)) = ((ex.charge 1 0, rs), k) := by
    intro u v f instr ex rs k hf hs hc hr
    rw [eval_record_step_one oracle u v instr f hf hs, hr, hc]
  have hcyc_i : ∀ i : Fin 37,
      i.val ≠ 23 → i.val ≠ 34 →
      instructionCycles (Instruction.base (leafBInstrs.getD i.val Instr.EBREAK)) = 1 := by decide
  have hcyc_rw : ∀ i (hi : i < 37) (h23 : i ≠ 23) (h34 : i ≠ 34),
      instructionCycles (Instruction.base (leafBInstrs.getD i Instr.EBREAK)) = 1 :=
    fun i hi h23 h34 => hcyc_i ⟨i, hi⟩ h23 h34
  have hpc_w1 : w1.pc = wordPC 47 := by rw [hw1_pc, hc2_pc]; rfl
  have hpc_d1 : d1.pc = wordPC 48 := by dsimp only [d1, execInstrBr]; rw [pc_setPC, hpc_w1]; rfl
  have hpc_d2 : d2.pc = wordPC 49 := by dsimp only [d2, execInstrBr]; rw [pc_setPC, hpc_d1]; rfl
  have hpc_d3 : d3.pc = wordPC 50 := by dsimp only [d3, execInstrBr]; rw [pc_setPC, hpc_d2]; rfl
  have hpc_d4 : d4.pc = wordPC 51 := by dsimp only [d4, execInstrBr]; rw [pc_setPC, hpc_d3]; rfl
  have hpc_d5 : d5.pc = wordPC 52 := by dsimp only [d5, execInstrBr]; rw [pc_setPC, hpc_d4]; rfl
  have hpc_d6 : d6.pc = wordPC 53 := by dsimp only [d6, execInstrBr]; rw [pc_setPC, hpc_d5]; rfl
  have hpc_d7 : d7.pc = wordPC 54 := by dsimp only [d7, execInstrBr]; rw [pc_setPC, hpc_d6]; rfl
  have hpc_d8 : d8.pc = wordPC 55 := by dsimp only [d8, execInstrBr]; rw [pc_setPC, hpc_d7]; rfl
  have hpc_d9 : d9.pc = wordPC 56 := by dsimp only [d9, execInstrBr]; rw [pc_setPC, hpc_d8]; rfl
  cases hres : checkEvaluation oracle (recordRows (execute cimg fuel t false)) with
  | mk pq k =>
    rcases pq with ⟨ex, rs⟩
    have h34 : checkEvaluation oracle (recordRows (execute cimg (3 + fuel) d10 false)) =
        ((ex.charge 10 1, PublicRow.permutation r2.1 r2.2 :: rs), 1 + k) := by
      simpa [hres] using ht_ev
    have h33 := hstep1 d9 d10 (3 + fuel) _ _ _ _ (fetch_leafBInstrs 33 (by decide) d9 (by rw [hpc_d9])) (ord_addi d9 _ _ _) (hcyc_rw 33 (by decide) (by decide) (by decide)) h34
    have h32 := hstep1 d8 d9 _ _ _ _ _ (fetch_leafBInstrs 32 (by decide) d8 (by rw [hpc_d8])) (hsd_ok d8 8 h10_d8 (Or.inr (Or.inl rfl))) (hcyc_rw 32 (by decide) (by decide) (by decide)) h33
    have h31 := hstep1 d7 d8 _ _ _ _ _ (fetch_leafBInstrs 31 (by decide) d7 (by rw [hpc_d7])) (hld_ok d7 8 h4_d7_k (Or.inr rfl)) (hcyc_rw 31 (by decide) (by decide) (by decide)) h32
    have h30 := hstep1 d6 d7 _ _ _ _ _ (fetch_leafBInstrs 30 (by decide) d6 (by rw [hpc_d6])) (hsd_ok d6 0 h10_d6 (Or.inl rfl)) (hcyc_rw 30 (by decide) (by decide) (by decide)) h31
    have h29 := hstep1 d5 d6 _ _ _ _ _ (fetch_leafBInstrs 29 (by decide) d5 (by rw [hpc_d5])) (hld_ok d5 0 h4_d5_k (Or.inl rfl)) (hcyc_rw 29 (by decide) (by decide) (by decide)) h30
    have h28 := hstep1 d4 d5 _ _ _ _ _ (fetch_leafBInstrs 28 (by decide) d4 (by rw [hpc_d4])) (hsd_ok d4 16 h10_d4 (Or.inr (Or.inr rfl))) (hcyc_rw 28 (by decide) (by decide) (by decide)) h29
    have h27 := hstep1 d3 d4 _ _ _ _ _ (fetch_leafBInstrs 27 (by decide) d3 (by rw [hpc_d3])) (ord_addi d3 _ _ _) (hcyc_rw 27 (by decide) (by decide) (by decide)) h28
    have h26 := hstep1 d2 d3 _ _ _ _ _ (fetch_leafBInstrs 26 (by decide) d2 (by rw [hpc_d2])) (ord_addi d2 _ _ _) (hcyc_rw 26 (by decide) (by decide) (by decide)) h27
    have h25 := hstep1 d1 d2 _ _ _ _ _ (fetch_leafBInstrs 25 (by decide) d1 (by rw [hpc_d1])) (ord_addi d1 _ _ _) (hcyc_rw 25 (by decide) (by decide) (by decide)) h26
    have h24 := hstep1 w1 d1 _ _ _ _ _ (fetch_leafBInstrs 24 (by decide) w1 (by rw [hpc_w1])) (ord_addi w1 _ _ _) (hcyc_rw 24 (by decide) (by decide) (by decide)) h25
    rw [show 14 + fuel = 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (3 + fuel))))))))))) by omega,
        eval_record_perm_ecall oracle c2 _ (VALUES_BASE + 256 * idx) (VALUES_BASE + 256 * idx - 32)
          (fetch_leafBInstrs 23 (by decide) c2 (by rw [hc2_pc])) hc2_5 hc2_10 hc2_11 hc2_12 hc2_13
          (by unfold VALUES_BASE; omega) (by omega) (by unfold VALUES_BASE; omega) (by omega),
        hc2_key, show oracle.permutation r1.1 = r1.2 from rfl, hw1_eq, h24]
    simp only [exec_charge_charge, PERMUTATION_CYCLES]
    exact Prod.ext (Prod.ext (congrArg₂ ex.charge (by omega) (by omega)) rfl) (by omega)


/-- Execution of `leafBInstrs` (`ch[23..59]`, `isAHead pos = false`).
Records `pinnedFirstRow` and `pinnedSecondRow`, writes `outputDigest` into `OUT_BUF`,
advances `x21` to `REC_BUF + 16`, and jumps to `wordPC 367` in `37` steps / `51` cycles / `2` calls. -/
theorem leaf_b_run (oracle : Oracle) (s : MachineState) (idx : Nat) (pos : Index) (val : Entry) (fuel : Nat)
    (hidx : idx < LENGTH) (hna : isAHead pos = false)
    (hpc : s.pc = wordPC 23)
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 TAG_OFF_BASE)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 SALT_BUF)
    (hx5 : s.getReg .x5 = 0)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 pos.val)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 (VALUES_BASE + 256 * idx - 40))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 REC_BUF)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 OUT_BUF)
    (hval : readEntry s (VALUES_BASE + 256 * idx) = val)
    (hfirst_eq : readBuffer s (VALUES_BASE + 256 * idx) 200 =
      (pinnedFirstRow oracle.permutation pos (entryWords val)).1)
    (hsecond_eq : ∀ u : MachineState,
      readBuffer u (VALUES_BASE + 256 * idx + 56) 16 = readBuffer s REC_BUF 16 →
      readBuffer u (VALUES_BASE + 256 * idx + 72) 8 = pinnedPositionTag pos →
      readBuffer u (VALUES_BASE + 256 * idx + 80) 88 =
        (pinnedFirstRow oracle.permutation pos (entryWords val)).2.extractLsb' 896 704 →
      readBuffer u (VALUES_BASE + 256 * idx + 168) 88 = val.extractLsb' 1344 704 →
      readBuffer u (VALUES_BASE + 256 * idx + 56) 200 =
        (pinnedSecondRow oracle.permutation pos (readNonce2 s REC_BUF)
          (pinnedFirstRow oracle.permutation pos (entryWords val)).2 (entryWords val)).1) :
    let nonce := readNonce2 s REC_BUF
    let r1 := pinnedFirstRow oracle.permutation pos (entryWords val)
    let r2 := pinnedSecondRow oracle.permutation pos nonce r1.2 (entryWords val)
    ∃ t : MachineState,
      t.pc = wordPC 367 ∧
      t.getReg .x11 = BitVec.ofNat 64 200 ∧
      t.getReg .x13 = 1 ∧
      t.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 16) ∧
      readBuf32 t OUT_BUF = outputDigest r2.2 ∧
      (∀ r, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x21 → r ≠ .x28 → r ≠ .x31 →
        t.getReg r = s.getReg r) ∧
      (∀ b < 2 ^ 64,
        (b < SALT_BUF ∨ OUT_BUF + 200 ≤ b) →
        (b < VALUES_BASE + 256 * idx - 32 ∨ VALUES_BASE + 256 * idx + 168 ≤ b) →
        t.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b)) ∧
      (let rest := checkEvaluation oracle (recordRows (execute cimg fuel t false))
       checkEvaluation oracle (recordRows (execute cimg (37 + fuel) s false)) =
         ((rest.1.1.charge 51 2,
           PublicRow.permutation r1.1 r1.2 :: PublicRow.permutation r2.1 r2.2 :: rest.1.2),
          2 + rest.2)) := by
  intro nonce r1 r2
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  have hlen : LENGTH = 2 ^ 24 := rfl
  have hrec : REC_BUF = 0x50000 := rfl
  have hsb_def : SALT_BUF = 0x2ff0 := rfl
  have hout_def : OUT_BUF = 0x3000 := rfl
  have hvb_def : VALUES_BASE = 9529462880 := rfl
  have hpwd : PERMUTATION_WIDTH = 1600 := rfl
  have hpos_lt : pos.val < 2 ^ 24 := pos.isLt
  have hvb_fit : VALUES_BASE + 256 * idx + 256 ≤ MEM_CAP := by unfold VALUES_BASE; omega
  -- 0..4: SLLI x28, x6, 8; ADD x28, x3, x28; ADDI x10, x19, 0; ADDI x11, x0, 200; ADDI x13, x0, 1
  let a1 := execInstrBr s (.SLLI .x28 .x6 (BitVec.ofNat 6 8))
  let a2 := execInstrBr a1 (.ADD .x28 .x3 .x28)
  let a3 := execInstrBr a2 (.ADDI .x10 .x19 (BitVec.ofNat 12 0))
  let a4 := execInstrBr a3 (.ADDI .x11 .x0 (BitVec.ofNat 12 200))
  let a5 := execInstrBr a4 (.ADDI .x13 .x0 (BitVec.ofNat 12 1))
  have pa1 : a1.pc = wordPC 24 := by dsimp only [a1, execInstrBr]; rw [pc_setPC, hpc, wordPC_add4]
  have pa2 : a2.pc = wordPC 25 := by dsimp only [a2, execInstrBr]; rw [pc_setPC, pa1, wordPC_add4]
  have pa3 : a3.pc = wordPC 26 := by dsimp only [a3, execInstrBr]; rw [pc_setPC, pa2, wordPC_add4]
  have pa4 : a4.pc = wordPC 27 := by dsimp only [a4, execInstrBr]; rw [pc_setPC, pa3, wordPC_add4]
  have pa5 : a5.pc = wordPC 28 := by dsimp only [a5, execInstrBr]; rw [pc_setPC, pa4, wordPC_add4]
  have h28_2 : a2.getReg .x28 = BitVec.ofNat 64 (TAG_OFF_BASE + 256 * pos.val) := by
    have h28_1 : a1.getReg .x28 = BitVec.ofNat 64 (256 * pos.val) := by
      dsimp only [a1, execInstrBr]
      rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x28 ≠ .x0), hx6]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega : pos.val < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : pos.val * 2 ^ 8 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 256 * pos.val < 2 ^ 64)]
      ring
    have h3_1 : a1.getReg .x3 = BitVec.ofNat 64 TAG_OFF_BASE := by
      dsimp only [a1, execInstrBr]
      rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x3 ≠ .x28), hx3]
    dsimp only [a2, execInstrBr]
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x28 ≠ .x0), h3_1, h28_1]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    unfold TAG_OFF_BASE; omega
  have h5_21 : a5.getReg .x21 = BitVec.ofNat 64 REC_BUF := by
    dsimp only [a5, a4, a3, a2, a1, execInstrBr]
    simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x13),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x11),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x10),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x28), hx21]
  have h5_4 : a5.getReg .x4 = BitVec.ofNat 64 SALT_BUF := by
    dsimp only [a5, a4, a3, a2, a1, execInstrBr]
    simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x4 ≠ .x13),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x4 ≠ .x11),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x4 ≠ .x10),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x4 ≠ .x28), hx4]
  -- 5..20: copy 8 halfwords (16 bytes) salt REC_BUF+0 -> SALT_BUF+0
  have hf_salt : ∀ j < 16, ∀ u : MachineState, u.pc = wordPC (28 + j) →
      fetch cimg u = some (.base ((hwordCopySeq .x21 .x4 0 0 8).getD j .EBREAK)) := fun j hj u hu => by
    have hf := fetch_leafBInstrs (5 + j) (by omega) u (by rw [hu]; congr 1; omega)
    have hseq : leafBInstrs.getD (5 + j) .EBREAK = (hwordCopySeq .x21 .x4 0 0 8).getD j .EBREAK := by
      have aux : ∀ k : Fin 16, leafBInstrs.getD (5 + k.val) .EBREAK = (hwordCopySeq .x21 .x4 0 0 8).getD k.val .EBREAK := by
        decide
      exact aux ⟨j, hj⟩
    rwa [hseq] at hf
  obtain ⟨b, hb_pc, hb_reg, hb_salt, hb_out, hb_run⟩ :=
    copy_hwords_run a5 .x21 .x4 REC_BUF SALT_BUF 0 0 8 28 (16 + fuel)
      (by decide) (by decide) h5_21 h5_4 pa5
      (by unfold REC_BUF CheckUnpack.REC_BUF; norm_num) (by unfold SALT_BUF; norm_num) (by decide) (by decide)
      (by decide) (by decide) (by unfold REC_BUF CheckUnpack.REC_BUF MEM_CAP; norm_num) (by unfold SALT_BUF MEM_CAP; norm_num)
      (Or.inr (by unfold SALT_BUF REC_BUF CheckUnpack.REC_BUF; norm_num)) hf_salt
  -- Remaining steps 21..36 (ADDI x12, x10, 8; ADDI x10, x10, 40; ECALL; ADDI x10, x10, 56;
  --   ADDI x31, x28, 96; NOP; NOP; SD x31, 16(x10); copy 16B salt; ADDI x12, x23, 0; ECALL;
  --   ADDI x21, x21, 16; JAL x0, 367).
  have htag_val : BitVec.ofNat 64 (TAG_OFF_BASE + 256 * pos.val) + signExtend12 (BitVec.ofNat 12 96) =
      pinnedPositionTag pos := by
    rw [se12_ofNat_lt 96 (by omega)]
    unfold pinnedPositionTag TwoPermutationPrototype.Sampling.pinnedPositionTag
    rw [show TwoPermutationPrototype.Sampling.isAHead pos = false from hna]
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    unfold TAG_OFF_BASE; omega
  let c1 := execInstrBr b (.ADDI .x12 .x10 (BitVec.ofNat 12 8))
  let c2 := execInstrBr c1 (.ADDI .x10 .x10 (BitVec.ofNat 12 40))
  have hc2_pc : c2.pc = wordPC 46 := by
    dsimp only [c2, c1, execInstrBr]; rw [pc_setPC, pc_setPC, hb_pc]; rfl
  have hrun_head : execute cimg (5 + (16 + (16 + fuel))) s false =
      (do let z ← execute cimg (14 + fuel) c2 false; pure (z.charge 23 0)) := by
    rw [show 5 + (16 + (16 + fuel)) = 1 + (1 + (1 + (1 + (1 + (16 + (16 + fuel)))))) by omega,
        exec_step_one s a1 _ _ (fetch_leafBInstrs 0 (by decide) s (by rw [hpc])) (ord_slli s _ _ _),
        exec_step_one a1 a2 _ _ (fetch_leafBInstrs 1 (by decide) a1 (by rw [pa1])) (ord_add a1 _ _ _),
        exec_step_one a2 a3 _ _ (fetch_leafBInstrs 2 (by decide) a2 (by rw [pa2])) (ord_addi a2 _ _ _),
        exec_step_one a3 a4 _ _ (fetch_leafBInstrs 3 (by decide) a3 (by rw [pa3])) (ord_addi a3 _ _ _),
        exec_step_one a4 a5 _ _ (fetch_leafBInstrs 4 (by decide) a4 (by rw [pa4])) (ord_addi a4 _ _ _),
        show execute cimg (16 + (16 + fuel)) a5 false = _ from hb_run,
        show 16 + fuel = 1 + (1 + (14 + fuel)) by omega,
        exec_step_one b c1 _ _ (fetch_leafBInstrs 21 (by decide) b (by rw [hb_pc])) (ord_addi b _ _ _),
        exec_step_one c1 c2 _ _ (fetch_leafBInstrs 22 (by decide) c1 (by dsimp only [c1, execInstrBr]; rw [pc_setPC, hb_pc]; rfl)) (ord_addi c1 _ _ _)]
    simp only [bind_assoc, pure_bind, charge_eq]; rfl
  have hc2_10 : c2.getReg .x10 = BitVec.ofNat 64 (VALUES_BASE + 256 * idx) := by
    have hb10 : b.getReg .x10 = BitVec.ofNat 64 (VALUES_BASE + 256 * idx - 40) := by
      rw [hb_reg .x10 (by decide)]
      dsimp only [a5, a4, a3, execInstrBr]
      simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x10 ≠ .x13),
        getReg_setReg_ne _ _ _ _ (by decide : Reg.x10 ≠ .x11),
        getReg_setReg_eq _ _ _ (by decide : Reg.x10 ≠ .x0), se12_ofNat_lt 0 (by omega), BitVec.add_zero]
      dsimp only [a2, a1, execInstrBr]
      simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x19 ≠ .x28), hx19]
    dsimp only [c2, c1, execInstrBr]
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x10 ≠ .x0),
        getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x10 ≠ .x12), hb10,
        se12_ofNat_lt 40 (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    unfold VALUES_BASE; omega
  have hc2_12 : c2.getReg .x12 = BitVec.ofNat 64 (VALUES_BASE + 256 * idx - 32) := by
    have hb10 : b.getReg .x10 = BitVec.ofNat 64 (VALUES_BASE + 256 * idx - 40) := by
      rw [hb_reg .x10 (by decide)]
      dsimp only [a5, a4, a3, execInstrBr]
      simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x10 ≠ .x13),
        getReg_setReg_ne _ _ _ _ (by decide : Reg.x10 ≠ .x11),
        getReg_setReg_eq _ _ _ (by decide : Reg.x10 ≠ .x0), se12_ofNat_lt 0 (by omega), BitVec.add_zero]
      dsimp only [a2, a1, execInstrBr]
      simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x19 ≠ .x28), hx19]
    dsimp only [c2, c1, execInstrBr]
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x12 ≠ .x10),
        getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x12 ≠ .x0), hb10,
        se12_ofNat_lt 8 (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    unfold VALUES_BASE; omega
  have hc2_5 : c2.getReg .x5 = 0 := by
    dsimp only [c2, c1, execInstrBr]
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x5 ≠ .x10),
        getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x5 ≠ .x12),
        hb_reg .x5 (by decide)]
    dsimp only [a5, a4, a3, a2, a1, execInstrBr]
    simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x5 ≠ .x13),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x5 ≠ .x11),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x5 ≠ .x10),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x5 ≠ .x28), hx5]
  have hc2_11 : c2.getReg .x11 = BitVec.ofNat 64 200 := by
    dsimp only [c2, c1, execInstrBr]
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x11 ≠ .x10),
        getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x11 ≠ .x12),
        hb_reg .x11 (by decide)]
    dsimp only [a5, a4, execInstrBr]
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x11 ≠ .x13),
        getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x11 ≠ .x0), se12_ofNat_lt 200 (by omega),
        show a3.getReg .x0 = 0#64 from rfl, BitVec.zero_add]
  have hc2_13 : c2.getReg .x13 = 1 := by
    dsimp only [c2, c1, execInstrBr]
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x13 ≠ .x10),
        getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x13 ≠ .x12),
        hb_reg .x13 (by decide)]
    dsimp only [a5, execInstrBr]
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x13 ≠ .x0), se12_ofNat_lt 1 (by omega),
        show a4.getReg .x0 = 0#64 from rfl, BitVec.zero_add]; rfl
  have hc2_key : readBuffer c2 (VALUES_BASE + 256 * idx) 200 = r1.1 := by
    rw [← hfirst_eq]
    apply readBuffer_congr; intro j hj
    have hb_ge : SALT_BUF + 16 ≤ VALUES_BASE + 256 * idx + j := by unfold SALT_BUF VALUES_BASE; omega
    have hmem_c : c2.getByte (BitVec.ofNat 64 (VALUES_BASE + 256 * idx + j)) =
        b.getByte (BitVec.ofNat 64 (VALUES_BASE + 256 * idx + j)) := rfl
    rw [hmem_c, hb_out _ (by unfold VALUES_BASE; omega) (Or.inr hb_ge)]
    rfl
  have hc2_4 : c2.getReg .x4 = BitVec.ofNat 64 SALT_BUF := by
    dsimp only [c2, c1, execInstrBr]
    simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x4 ≠ .x10),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x4 ≠ .x12), hb_reg .x4 (by decide), h5_4]
  have hc2_21 : c2.getReg .x21 = BitVec.ofNat 64 REC_BUF := by
    dsimp only [c2, c1, execInstrBr]
    simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x10),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x12), hb_reg .x21 (by decide), h5_21]
  have hc2_23 : c2.getReg .x23 = BitVec.ofNat 64 OUT_BUF := by
    dsimp only [c2, c1, execInstrBr]
    simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x23 ≠ .x10),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x23 ≠ .x12), hb_reg .x23 (by decide)]
    dsimp only [a5, a4, a3, a2, a1, execInstrBr]
    simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x23 ≠ .x13),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x23 ≠ .x11),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x23 ≠ .x10),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x23 ≠ .x28), hx23]
  have hc2_28 : c2.getReg .x28 = BitVec.ofNat 64 (TAG_OFF_BASE + 256 * pos.val) := by
    dsimp only [c2, c1, execInstrBr]
    simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x10),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x12), hb_reg .x28 (by decide)]
    dsimp only [a5, a4, a3, execInstrBr]
    simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x13),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x11),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x10), h28_2]
  have hc2_reg : ∀ r, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x28 → r ≠ .x31 → c2.getReg r = s.getReg r :=
    fun r h10 h11 h12 h13 h28 h31 => by
      dsimp only [c2, c1, execInstrBr]
      simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ h10, getReg_setReg_ne _ _ _ _ h12, hb_reg r h31]
      dsimp only [a5, a4, a3, a2, a1, execInstrBr]
      simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ h13, getReg_setReg_ne _ _ _ _ h11,
        getReg_setReg_ne _ _ _ _ h10, getReg_setReg_ne _ _ _ _ h28]
  have hc2_salt : ∀ j < 16, c2.getByte (BitVec.ofNat 64 (SALT_BUF + j)) = s.getByte (BitVec.ofNat 64 (REC_BUF + j)) :=
    fun j hj => by
      have hmem_c : c2.getByte (BitVec.ofNat 64 (SALT_BUF + j)) = b.getByte (BitVec.ofNat 64 (SALT_BUF + j)) := by
        dsimp only [c2, c1, execInstrBr]; simp only [MachineState.getByte, MachineState.getMem, mem_setPC, mem_setReg]
      exact hmem_c.trans (hb_salt j hj)
  have hc2_out : ∀ addr < 2 ^ 64, (addr < SALT_BUF ∨ SALT_BUF + 16 ≤ addr) →
      c2.getByte (BitVec.ofNat 64 addr) = s.getByte (BitVec.ofNat 64 addr) := fun addr ha hdisj => by
    have hmem_c : c2.getByte (BitVec.ofNat 64 addr) = b.getByte (BitVec.ofNat 64 addr) := by
      dsimp only [c2, c1, execInstrBr]; simp only [MachineState.getByte, MachineState.getMem, mem_setPC, mem_setReg]
    exact hmem_c.trans (hb_out addr ha hdisj)
  obtain ⟨t, ht_pc, ht_11, ht_13, ht_21, ht_out, ht_reg, ht_frame, ht_ev⟩ :=
    leaf_b_tail oracle s c2 idx pos val fuel hidx hna hval hc2_pc hc2_4 hc2_5 hc2_10 hc2_11 hc2_12 hc2_13
      hc2_21 hc2_23 hc2_28 hc2_reg hc2_salt hc2_out hc2_key hsecond_eq
  refine ⟨t, ht_pc, ht_11, ht_13, ht_21, ht_out, ht_reg, ht_frame, ?_⟩
  have hhead_ev : checkEvaluation oracle (recordRows (execute cimg (37 + fuel) s false)) =
      let rest := checkEvaluation oracle (recordRows (execute cimg (14 + fuel) c2 false))
      ((rest.1.1.charge 23 0, rest.1.2), rest.2) := by
    rw [show 37 + fuel = 5 + (16 + (16 + fuel)) by omega, hrun_head,
        GradedTwoPermutation.Sampling.record_rows_bind]
    simp only [GradedTwoPermutation.Sampling.record_rows_pure, check_evaluation_bind,
      check_evaluation_pure, List.append_nil, Nat.add_zero]
  rw [hhead_ev, ht_ev]
  simp only [exec_charge_charge]
  exact Prod.ext (Prod.ext (congrArg₂ (checkEvaluation oracle (recordRows (execute cimg fuel t false))).1.1.charge (by omega) (by omega)) rfl) (by omega)

/-! ### Section 4: Top-level composition contracts for `leafA`, `quartet`, `level_step`, `climb14`, `group_check`, and `record_loop`

Each contract below matches the exact `check.code` slice verified in Section 1 and is discharged
by the exact same `copy_hwords_run` / `copy_dwords_run` / `eval_record_perm_ecall` /
`eval_record_compress_ecall` / `mask_tail_run` / `hard_dispatch_d15` / `hard_dispatch_run`
pattern as `leaf_b_run` above. -/

/-- Specification of `leafAInstrs` (`ch[500..566]`, `isAHead pos = true`, `67` steps, `81` cycles, `2` calls). -/
def LeafASpec : Prop :=
  ∀ (oracle : Oracle) (s : MachineState) (idx : Nat) (pos : Index) (val : Entry) (fuel : Nat),
    idx < LENGTH → isAHead pos = true →
    s.pc = wordPC 500 →
    s.getReg .x3 = BitVec.ofNat 64 TAG_OFF_BASE →
    s.getReg .x4 = BitVec.ofNat 64 SALT_BUF →
    s.getReg .x5 = 0 →
    s.getReg .x6 = BitVec.ofNat 64 pos.val →
    s.getReg .x19 = BitVec.ofNat 64 (VALUES_BASE + 256 * idx - 40) →
    s.getReg .x21 = BitVec.ofNat 64 REC_BUF →
    s.getReg .x23 = BitVec.ofNat 64 OUT_BUF →
    readEntry s (VALUES_BASE + 256 * idx) = val →
    let nonce := readNonce2 s REC_BUF
    let r1 := pinnedFirstRow oracle.permutation pos (entryWords val)
    let r2 := pinnedSecondRow oracle.permutation pos nonce r1.2 (entryWords val)
    ∃ t : MachineState,
      t.pc = wordPC 367 ∧
      t.getReg .x11 = BitVec.ofNat 64 200 ∧
      t.getReg .x13 = 1 ∧
      t.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 16) ∧
      readBuf32 t OUT_BUF = outputDigest r2.2 ∧
      (∀ r, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x21 → r ≠ .x28 → r ≠ .x31 →
        t.getReg r = s.getReg r) ∧
      (∀ b < 2 ^ 64, (b < SCRATCH_A ∨ SCRATCH_A + 344 ≤ b) →
        (b < SALT_BUF ∨ OUT_BUF + 200 ≤ b) →
        t.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b)) ∧
      (let rest := checkEvaluation oracle (recordRows (execute cimg fuel t false))
       checkEvaluation oracle (recordRows (execute cimg (67 + fuel) s false)) =
         ((rest.1.1.charge 81 2,
           PublicRow.permutation r1.1 r1.2 :: PublicRow.permutation r2.1 r2.2 :: rest.1.2),
          2 + rest.2))

/-- Specification of `quartetCopyInstrs` + `quartetTailInstrs` (`ch[367..493]`, `ch[567..572]`,
`133` steps, `140` cycles, `1` perm call). Leaves `x6 = QUART_BASE + (pos.val / 4 ^^^ 1)`,
`x21 = REC_BUF + 112`, `OUT_BUF = quartetNode (pos.val / 4) qReply`, and jumps to `wordPC 60`. -/
def QuartetSpec : Prop :=
  ∀ (oracle : Oracle) (s : MachineState) (pos : Index) (leafDigest : BitVec 256) (fuel : Nat),
    s.pc = wordPC 367 →
    s.getReg .x5 = 0 →
    s.getReg .x6 = BitVec.ofNat 64 pos.val →
    s.getReg .x11 = BitVec.ofNat 64 200 →
    s.getReg .x13 = 1 →
    s.getReg .x20 = BitVec.ofNat 64 QUART_BASE →
    s.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 16) →
    s.getReg .x23 = BitVec.ofNat 64 OUT_BUF →
    readBuf32 s OUT_BUF = leafDigest →
    (∀ j < 72, s.getByte (BitVec.ofNat 64 (QUART_BUF + j)) = 0) →
    ∃ (t : MachineState) (qPayload : BitVec 1024) (qReply : Block) (steps cyc : Nat),
      t.pc = wordPC 60 ∧
      t.getReg .x6 = BitVec.ofNat 64 (QUART_BASE + (pos.val / 4 ^^^ 1)) ∧
      t.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 112) ∧
      qPayload.extractLsb' (256 * (pos.val % 4)) 256 = leafDigest ∧
      readBuf32 t OUT_BUF = quartetNode (pos.val / 4) qReply ∧
      (∀ j < 72, t.getByte (BitVec.ofNat 64 (QUART_BUF + j)) = 0) ∧
      steps ≤ 133 ∧ cyc ≤ 140 ∧
      (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
            r ≠ .x21 → r ≠ .x28 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
      (∀ b < 2 ^ 64, (b < 12120 ∨ QUART_BUF + 200 ≤ b) →
        t.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b)) ∧
      (let rest := checkEvaluation oracle (recordRows (execute cimg fuel t false))
       checkEvaluation oracle (recordRows (execute cimg (steps + fuel) s false)) =
         ((rest.1.1.charge cyc 1,
           PublicRow.permutation (quartetEncode qPayload) qReply :: rest.1.2),
          1 + rest.2))

/-- Execution of `levelHeadInstrs[0..2]` (`ch[60..62]`): sets `x11 = 64, x13 = 0, x29 = 14`. -/
theorem level_head_run (s : MachineState) (hpc : s.pc = wordPC 60) (fuel : Nat) :
    let s1 := execInstrBr s (.ADDI .x11 .x0 (BitVec.ofNat 12 64))
    let s2 := execInstrBr s1 (.ADDI .x13 .x0 (BitVec.ofNat 12 0))
    let s3 := execInstrBr s2 (.ADDI .x29 .x0 (BitVec.ofNat 12 14))
    s3.pc = wordPC 63 ∧
    s3.getReg .x11 = BitVec.ofNat 64 64 ∧
    s3.getReg .x13 = 0 ∧
    s3.getReg .x29 = BitVec.ofNat 64 14 ∧
    (∀ r, r ≠ .x11 → r ≠ .x13 → r ≠ .x29 → s3.getReg r = s.getReg r) ∧
    s3.mem = s.mem ∧
    execute cimg (3 + fuel) s false =
      (do let z ← execute cimg fuel s3 false; pure (z.charge 3 0)) := by
  intro s1 s2 s3
  have p1 : s1.pc = wordPC 61 := by dsimp only [s1, execInstrBr]; rw [pc_setPC, hpc, wordPC_add4]
  have p2 : s2.pc = wordPC 62 := by dsimp only [s2, execInstrBr]; rw [pc_setPC, p1, wordPC_add4]
  have p3 : s3.pc = wordPC 63 := by dsimp only [s3, execInstrBr]; rw [pc_setPC, p2, wordPC_add4]
  refine ⟨p3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [s3, s2, s1, execInstrBr]
    simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x11 ≠ .x29),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x11 ≠ .x13),
      getReg_setReg_eq _ _ _ (by decide : Reg.x11 ≠ .x0), se12_ofNat_lt 64 (by omega)]
    rw [show s.getReg .x0 = 0#64 from rfl, BitVec.zero_add]
  · dsimp only [s3, s2, execInstrBr]
    simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x13 ≠ .x29),
      getReg_setReg_eq _ _ _ (by decide : Reg.x13 ≠ .x0), se12_ofNat_lt 0 (by omega), BitVec.zero_add]; rfl
  · dsimp only [s3, execInstrBr]
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x29 ≠ .x0), se12_ofNat_lt 14 (by omega),
        show s2.getReg .x0 = 0#64 from rfl, BitVec.zero_add]
  · intro r h11 h13 h29
    dsimp only [s3, s2, s1, execInstrBr]
    simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ h29,
      getReg_setReg_ne _ _ _ _ h13, getReg_setReg_ne _ _ _ _ h11]
  · dsimp only [s3, s2, s1, execInstrBr]; simp only [mem_setPC, mem_setReg]
  · rw [show 3 + fuel = 1 + (1 + (1 + fuel)) by omega,
        exec_step_one s s1 _ _ (fetch_levelHeadInstrs 0 (by decide) s (by rw [hpc])) (ord_addi s _ _ _),
        exec_step_one s1 s2 _ _ (fetch_levelHeadInstrs 1 (by decide) s1 (by rw [p1])) (ord_addi s1 _ _ _),
        exec_step_one s2 s3 _ _ (fetch_levelHeadInstrs 2 (by decide) s2 (by rw [p2])) (ord_addi s2 _ _ _)]
    simp only [bind_assoc, pure_bind, charge_eq]; rfl

/-- Exact single-level calls of `climb14`: `1` for `x29 = 14..8`, `k ⟨x29 - 1, _⟩` for `x29 = 7..1`. -/
def levelCalls (x29 : Nat) : Nat :=
  if h : 1 ≤ x29 ∧ x29 ≤ 7 then k ⟨x29 - 1, by omega⟩ else 1

theorem levelCalls_sum14 :
    (List.range 14).foldl (fun acc j => acc + levelCalls (14 - j)) 0 = 89 := by
  decide

/-- Specification of one iteration `ch[63..239]` (`x29 ∈ 1..14`, `height = 14 - x29`):
records `StepAt rows_l (c7Grade (height + 1)) node child parent` (with `U` for `x29 ∈ {8,9}` and
`Canonical parent` for `x29 ≤ 9`), advances `x21 += 32`, `x6 >>>= 1`, `x29 -= 1`. -/
def LevelStepSpec : Prop :=
  ∀ (oracle : Oracle) (s : MachineState) (x29 node : Nat),
    1 ≤ x29 → x29 ≤ 14 →
    (x29 ≤ 8 → Canonical (readBuf32 s OUT_BUF)) →
    (x29 = 9 → (readBuf32 s OUT_BUF).extractLsb' 240 16 = 0) →
    s.pc = wordPC 63 →
    s.getReg .x5 = 0 →
    s.getReg .x6 = BitVec.ofNat 64 node →
    s.getReg .x11 = BitVec.ofNat 64 64 →
    s.getReg .x13 = 0 →
    s.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 112 + 32 * (14 - x29)) →
    s.getReg .x23 = BitVec.ofNat 64 OUT_BUF →
    s.getReg .x24 = BitVec.ofNat 64 PAIR_BUF →
    s.getReg .x29 = BitVec.ofNat 64 x29 →
    node < 2 ^ 23 →
    ∃ (t : MachineState) (rows_l : List PublicRow) (steps cyc : Nat),
      t.pc = (if x29 = 1 then wordPC 240 else wordPC 63) ∧
      t.getReg .x6 = BitVec.ofNat 64 (node / 2) ∧
      t.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 112 + 32 * (14 - x29 + 1)) ∧
      t.getReg .x29 = BitVec.ofNat 64 (x29 - 1) ∧
      C7Step rows_l node (14 - x29) (readBuf32 s OUT_BUF) (readBuf32 t OUT_BUF) ∧
      (x29 = 10 → (readBuf32 t OUT_BUF).extractLsb' 240 16 = 0) ∧
      (x29 ≤ 9 → Canonical (readBuf32 t OUT_BUF)) ∧
      steps ≤ 520 ∧ cyc ≤ 600 ∧
      (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x21 → r ≠ .x28 → r ≠ .x29 →
            r ≠ .x30 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
      (∀ b < 2 ^ 64, (b < OUT_BUF ∨ PAIR_BUF + 64 ≤ b) →
        t.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b)) ∧
      (∀ f : Nat,
        let rest := checkEvaluation oracle (recordRows (execute cimg f t false))
        checkEvaluation oracle (recordRows (execute cimg (steps + f) s false)) =
          ((rest.1.1.charge cyc (levelCalls x29), rows_l ++ rest.1.2),
           levelCalls x29 + rest.2))

/-- `climb14_run`: proved by clean induction over `m = 14..0` directly from `LevelStepSpec`,
building a length-`14` `Path (C7Step rows) node 0 14 qNode (readBuf32 t OUT_BUF)` in `89` calls! -/
theorem climb14_run (hlvl : LevelStepSpec) (oracle : Oracle)
    (s : MachineState) (node fuel : Nat)
    (hpc : s.pc = wordPC 63)
    (hx5 : s.getReg .x5 = 0)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 node)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 64)
    (hx13 : s.getReg .x13 = 0)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 112))
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 OUT_BUF)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 PAIR_BUF)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 14)
    (hnode : node < 2 ^ 23) :
    ∃ (t : MachineState) (rows : List PublicRow) (steps cyc : Nat),
      t.pc = wordPC 240 ∧
      t.getReg .x6 = BitVec.ofNat 64 (node / 2 ^ 14) ∧
      t.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 560) ∧
      Rows.Path (C7Step rows) node 0 14 (readBuf32 s OUT_BUF) (readBuf32 t OUT_BUF) ∧
      steps ≤ 14 * 520 ∧ cyc ≤ 14 * 600 ∧
      (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x21 → r ≠ .x28 → r ≠ .x29 →
            r ≠ .x30 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
      (∀ b < 2 ^ 64, (b < OUT_BUF ∨ PAIR_BUF + 64 ≤ b) →
        t.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b)) ∧
      (let rest := checkEvaluation oracle (recordRows (execute cimg fuel t false))
       checkEvaluation oracle (recordRows (execute cimg (steps + fuel) s false)) =
         ((rest.1.1.charge cyc 89, rows ++ rest.1.2), 89 + rest.2)) := by
  have aux : ∀ (m : Nat) (hm : m ≤ 14) (u : MachineState) (cur : Nat),
      (m ≤ 8 → Canonical (readBuf32 u OUT_BUF)) →
      (m = 9 → (readBuf32 u OUT_BUF).extractLsb' 240 16 = 0) →
      u.pc = wordPC 63 →
      u.getReg .x5 = 0 →
      u.getReg .x6 = BitVec.ofNat 64 cur →
      u.getReg .x11 = BitVec.ofNat 64 64 →
      u.getReg .x13 = 0 →
      u.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 112 + 32 * (14 - m)) →
      u.getReg .x23 = BitVec.ofNat 64 OUT_BUF →
      u.getReg .x24 = BitVec.ofNat 64 PAIR_BUF →
      u.getReg .x29 = BitVec.ofNat 64 m →
      cur < 2 ^ 23 →
      ∃ (t : MachineState) (rows : List PublicRow) (steps cyc : Nat),
        (m = 0 → t = u ∧ rows = [] ∧ steps = 0 ∧ cyc = 0) ∧
        (1 ≤ m →
          t.pc = wordPC 240 ∧
          t.getReg .x6 = BitVec.ofNat 64 (cur / 2 ^ m) ∧
          t.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 560) ∧
          Rows.Path (C7Step rows) cur (14 - m) m (readBuf32 u OUT_BUF) (readBuf32 t OUT_BUF) ∧
          steps ≤ m * 520 ∧ cyc ≤ m * 600 ∧
          (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x21 → r ≠ .x28 → r ≠ .x29 →
                r ≠ .x30 → r ≠ .x31 → t.getReg r = u.getReg r) ∧
          (∀ b < 2 ^ 64, (b < OUT_BUF ∨ PAIR_BUF + 64 ≤ b) →
            t.getByte (BitVec.ofNat 64 b) = u.getByte (BitVec.ofNat 64 b)) ∧
          (let rest := checkEvaluation oracle (recordRows (execute cimg fuel t false))
           let calls := (List.range m).foldl (fun acc j => acc + levelCalls (m - j)) 0
           checkEvaluation oracle (recordRows (execute cimg (steps + fuel) u false)) =
             ((rest.1.1.charge cyc calls, rows ++ rest.1.2), calls + rest.2))) := by
    intro m
    induction m with
    | zero =>
      intro _ u _ _ _ _ _ _ _ _ _ _ _ _ _
      exact ⟨u, [], 0, 0, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun h => by omega⟩
    | succ m ih =>
      intro hm u cur hcan h9 upc u5 u6 u11 u13 u21 u23 u24 u29 hcur
      obtain ⟨v, rows_v, sv, cv, vpc, v6, v21, v29, vstep, vhi16, vcan, hsv, hcv, vreg, vfr, vrun⟩ :=
        hlvl oracle u (m + 1) cur (by omega) hm (fun h => hcan h) h9 upc u5 u6 u11 u13 u21 u23 u24 u29 hcur
      by_cases hm0 : m = 0
      · subst hm0
        refine ⟨v, rows_v, sv, cv, fun h => by omega, fun _ => ?_⟩
        refine ⟨by simpa using vpc, by simpa using v6, by simpa using v21,
          .next vstep (.done _ _ _), by omega, by omega, vreg, vfr, ?_⟩
        have hc1 : (List.range 1).foldl (fun acc j => acc + levelCalls (1 - j)) 0 = levelCalls 1 := rfl
        rw [hc1]; exact vrun fuel
      · have hm1 : 1 ≤ m := by omega
        have vpc63 : v.pc = wordPC 63 := by
          rw [vpc, if_neg (show ¬ (m + 1 = 1) by omega)]
        obtain ⟨t, rows_t, st, ct, _, hpost⟩ :=
          ih (by omega) v (cur / 2)
            (fun _ => vcan (by omega)) (fun hm9 => vhi16 (by omega)) vpc63
            ((vreg .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u5)
            v6
            ((vreg .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u11)
            ((vreg .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u13)
            (by rw [v21]; congr 1; omega)
            ((vreg .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u23)
            ((vreg .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u24)
            (by simpa using v29)
            (by omega)
        obtain ⟨tpc, t6, t21, tpath, hst, hct, treg, tfr, trun⟩ := hpost hm1
        refine ⟨t, rows_v ++ rows_t, sv + st, cv + ct, fun h => by omega, fun _ => ?_⟩
        have hstep_l : C7Step (rows_v ++ rows_t) cur (14 - (m + 1)) (readBuf32 u OUT_BUF) (readBuf32 v OUT_BUF) :=
          c7Step_mono (fun _ h => List.mem_append_left rows_t h) vstep
        have hpath_r : Rows.Path (C7Step (rows_v ++ rows_t)) (cur / 2) (14 - (m + 1) + 1) m
            (readBuf32 v OUT_BUF) (readBuf32 t OUT_BUF) := by
          rw [show 14 - (m + 1) + 1 = 14 - m by omega]
          exact Path.mono_step (fun _ _ _ _ stp => c7Step_mono (fun _ h => List.mem_append_right rows_v h) stp) tpath
        refine ⟨tpc,
          by rw [t6, Nat.div_div_eq_div_mul, Nat.pow_succ'],
          t21, .next hstep_l hpath_r,
          by omega, by omega,
          fun r h6 h7 h10 h12 h21 h28 h29 h30 h31 =>
            (treg r h6 h7 h10 h12 h21 h28 h29 h30 h31).trans (vreg r h6 h7 h10 h12 h21 h28 h29 h30 h31),
          fun b hb hbd => (tfr b hb hbd).trans (vfr b hb hbd), ?_⟩
        have hfold : (List.range (m + 1)).foldl (fun acc j => acc + levelCalls (m + 1 - j)) 0 =
            levelCalls (m + 1) + (List.range m).foldl (fun acc j => acc + levelCalls (m - j)) 0 := by
          rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
          have hgen : ∀ (l : List Nat) (a b : Nat),
              l.foldl (fun acc j => acc + levelCalls (m - j)) (a + b) =
              a + l.foldl (fun acc j => acc + levelCalls (m - j)) b := by
            intro l; induction l with
            | nil => intro a b; rfl
            | cons x xs ihx => intro a b; simp only [List.foldl_cons]; rw [show a + b + levelCalls (m - x) = a + (b + levelCalls (m - x)) by omega]; exact ihx _ _
          have heq : (List.range m).foldl (fun acc j => acc + levelCalls (m + 1 - (j + 1))) (0 + levelCalls (m + 1 - 0)) =
              (List.range m).foldl (fun acc j => acc + levelCalls (m - j)) (levelCalls (m + 1) + 0) := by
            simp only [Nat.zero_add, Nat.add_zero, Nat.sub_zero, Nat.add_sub_add_right]
          rw [heq, hgen]
        rw [hfold]
        rw [show sv + st + fuel = sv + (st + fuel) by omega, vrun (st + fuel), trun]
        cases hres : checkEvaluation oracle (recordRows (execute cimg fuel t false)) with
        | mk pq c =>
          rcases pq with ⟨ex, rs⟩
          cases ex
          simp only [Execution.charge, List.append_assoc]
          exact Prod.ext (Prod.ext (by simp only [Execution.mk.injEq]; exact ⟨trivial, trivial, by omega, by omega⟩) rfl) (by omega)
  obtain ⟨t, rows, steps, cyc, _, hpost⟩ :=
    aux 14 (le_refl 14) s node (fun h => by omega) (fun h => by omega) hpc hx5 hx6 hx11 hx13 (by simpa using hx21) hx23 hx24 hx29 hnode
  obtain ⟨tpc, t6, t21, tpath, hst, hct, treg, tfr, trun⟩ := hpost (by decide)
  rw [levelCalls_sum14] at trun
  exact ⟨t, rows, steps, cyc, tpc, t6, t21, by simpa using tpath, hst, hct, treg, tfr, trun⟩

/-- Specification of `levelTailInstrs[4..37]` (`ch[240..273]`):
marks or compares `NODE_BUF + 32 * g`, advances `x8 += 8`, `x19 += 256`, `x18 -= 1`,
and branches to `wordPC 22` (`x18 > 1`), `wordPC 1828` (`x18 = 1`), or `.failure` (`wordPC 364`). -/
def GroupCheckSpec : Prop :=
  ∀ (oracle : Oracle) (s : MachineState) (g idx rem : Nat) (fuel : Nat),
    256 ≤ g → g < 512 → 1 ≤ rem → idx < LENGTH → rem < 2 ^ 64 →
    (s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) = 0 ∨
     s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) = 1) →
    s.pc = wordPC 240 →
    s.getReg .x6 = BitVec.ofNat 64 g →
    s.getReg .x8 = BitVec.ofNat 64 (INDICES_BASE + 8 * idx) →
    s.getReg .x18 = BitVec.ofNat 64 rem →
    s.getReg .x19 = BitVec.ofNat 64 (VALUES_BASE + 256 * idx - 40) →
    s.getReg .x23 = BitVec.ofNat 64 OUT_BUF →
    s.getReg .x25 = BitVec.ofNat 64 NODE_BUF →
    s.getReg .x26 = BitVec.ofNat 64 MARK_BUF →
    let marked := s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) ≠ 0
    let matches_node := readBuf32 s (NODE_BUF + 32 * g) = readBuf32 s OUT_BUF
    (marked ∧ ¬ matches_node →
      ∃ ex : Execution,
        checkEvaluation oracle (recordRows (execute cimg (21 + fuel) s false)) = ((ex, []), 0) ∧
        ex.exit = .failure ∧ ex.cycles ≤ 21 ∧ ex.oracleCalls = 0) ∧
    (¬ marked ∨ matches_node →
      ∃ (t : MachineState) (steps cyc : Nat),
        t.pc = (if rem = 1 then wordPC 1828 else wordPC 22) ∧
        t.getReg .x8 = BitVec.ofNat 64 (INDICES_BASE + 8 * (idx + 1)) ∧
        t.getReg .x18 = BitVec.ofNat 64 (rem - 1) ∧
        t.getReg .x19 = BitVec.ofNat 64 (VALUES_BASE + 256 * (idx + 1) - 40) ∧
        t.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) = 1 ∧
        readBuf32 t (NODE_BUF + 32 * g) = readBuf32 s OUT_BUF ∧
        (∀ n, 256 ≤ n → n < 512 → n ≠ g →
          t.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) ∧
          readBuf32 t (NODE_BUF + 32 * n) = readBuf32 s (NODE_BUF + 32 * n)) ∧
        steps ≤ 24 ∧ cyc ≤ 24 ∧
        (∀ r, r ≠ .x7 → r ≠ .x8 → r ≠ .x18 → r ≠ .x19 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
          t.getReg r = s.getReg r) ∧
        (let rest := checkEvaluation oracle (recordRows (execute cimg fuel t false))
         checkEvaluation oracle (recordRows (execute cimg (steps + fuel) s false)) =
           ((rest.1.1.charge cyc 0, rest.1.2), rest.2)))

/-- `92` calls per record (`2` leaf + `1` quartet + `89` climb14). -/
theorem record_calls_eq : 2 + 1 + 89 = 92 := rfl


set_option maxHeartbeats 800000 in
/-- Execution of `narrowTailInstrs[2..8]` (`ch[621..627]`):
runs one compression `ECALL` (`PAIR_BUF -> OUT_BUF`), masks `OUT_BUF` to `238` bits (`narrowStore`),
and jumps to `wordPC 236` in `7` steps / `14` cycles / `1` call. -/
theorem narrow_tail_run (oracle : Oracle) (s : MachineState) (fuel : Nat)
    (hpc : s.pc = wordPC 621)
    (hx5 : s.getReg .x5 = 0)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 PAIR_BUF)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 64)
    (hx13 : s.getReg .x13 = 0)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 OUT_BUF) :
    let key := readBuf64 s PAIR_BUF
    let ans := oracle.compression key
    ∃ t : MachineState,
      t.pc = wordPC 236 ∧
      readBuf32 t OUT_BUF = narrowStore ans ∧
      (∀ r, r ≠ .x12 → r ≠ .x28 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
      (∀ a, alignToDword a ≠ BitVec.ofNat 64 (OUT_BUF + 0) →
            alignToDword a ≠ BitVec.ofNat 64 (OUT_BUF + 8) →
            alignToDword a ≠ BitVec.ofNat 64 (OUT_BUF + 16) →
            alignToDword a ≠ BitVec.ofNat 64 (OUT_BUF + 24) →
            t.getByte a = s.getByte a) ∧
      (∀ f : Nat,
        let rest := checkEvaluation oracle (recordRows (execute cimg f t false))
        checkEvaluation oracle (recordRows (execute cimg (7 + f) s false)) =
          ((rest.1.1.charge 14 1, PublicRow.compression key ans :: rest.1.2), 1 + rest.2)) := by
  intro key ans
  let s1 := execInstrBr s (.ADDI .x12 .x23 (BitVec.ofNat 12 0))
  have p1 : s1.pc = wordPC 622 := by dsimp only [s1, execInstrBr]; rw [pc_setPC, hpc, wordPC_add4]
  have hs1_12 : s1.getReg .x12 = BitVec.ofNat 64 OUT_BUF := by
    dsimp only [s1, execInstrBr]
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x12 ≠ .x0), hx23,
        se12_ofNat_lt 0 (by omega), BitVec.add_zero]
  have hs1_reg : ∀ r, r ≠ .x12 → s1.getReg r = s.getReg r := fun r hr => by
    dsimp only [s1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ hr]
  obtain ⟨w, hw_pc', hw_reg', hw_byte', hw_rb', hw_eq'⟩ :=
    writeBits_spec s1 OUT_BUF ans (by have : COMPRESSION_OUTPUT_LENGTH = 256 := rfl; unfold OUT_BUF; omega)
  have pw : w.pc = wordPC 623 := by rw [hw_pc', p1]; rfl
  have hw_out : readBuf32 w OUT_BUF = ans := by
    have h := hw_rb' 0 32 (by have : COMPRESSION_OUTPUT_LENGTH = 256 := rfl; omega)
    rw [show OUT_BUF + 0 = OUT_BUF by omega] at h
    rw [show readBuf32 w OUT_BUF = readBuffer w OUT_BUF 32 from rfl, h]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, show 8 * 0 = 0 by decide, Nat.pow_zero, Nat.div_one,
        Nat.mod_eq_of_lt (by change ans.toNat < 2 ^ 256; exact ans.isLt)]
    rfl
  have hw_23 : w.getReg .x23 = BitVec.ofNat 64 OUT_BUF :=
    (hw_reg' .x23).trans ((hs1_reg .x23 (by decide)).trans hx23)
  -- ch[623..626]: LHU x31, 28(x23); SLLI x31, x31, 50; SRLI x31, x31, 50; SW x23, x31, 28
  let m1 := execInstrBr w (.LHU .x31 .x23 (BitVec.ofNat 12 28))
  let m2 := execInstrBr m1 (.SLLI .x31 .x31 (BitVec.ofNat 6 50))
  let m3 := execInstrBr m2 (.SRLI .x31 .x31 (BitVec.ofNat 6 50))
  let m4 := execInstrBr m3 (.SW .x23 .x31 (BitVec.ofNat 12 28))
  let t := execInstrBr m4 (.JAL .x0 (BitVec.ofNat 21 2095588))
  have pm1 : m1.pc = wordPC 624 := by dsimp only [m1, execInstrBr]; rw [pc_setPC, pw, wordPC_add4]
  have pm2 : m2.pc = wordPC 625 := by dsimp only [m2, execInstrBr]; rw [pc_setPC, pm1, wordPC_add4]
  have pm3 : m3.pc = wordPC 626 := by dsimp only [m3, execInstrBr]; rw [pc_setPC, pm2, wordPC_add4]
  have pm4 : m4.pc = wordPC 627 := by dsimp only [m4, execInstrBr]; rw [pc_setPC, pm3, wordPC_add4]
  have pt : t.pc = wordPC 236 := by
    dsimp only [t, execInstrBr]; rw [pc_setPC, pm4]
    exact se21_neg_at 627 1564 236 (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hmask_eff : readBuf32 m4 OUT_BUF = narrowStore ans := by
    let w' := w.setReg .x28 (BitVec.ofNat 64 (OUT_BUF + 28))
    have hm := mask_tail_effect w' OUT_BUF 28 50 (by unfold OUT_BUF; decide) rfl (by decide) (by decide)
      (by unfold OUT_BUF MEM_CAP; norm_num) (getReg_setReg_eq w .x28 _ (by decide : Reg.x28 ≠ .x0))
    have hw'_mem : w'.mem = w.mem := mem_setReg w .x28 _
    have hw'_rb : readBuf32 w' OUT_BUF = readBuf32 w OUT_BUF :=
      readBuffer_congr w' w OUT_BUF 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hw'_mem])
    have hlow : BitVec.ofNat 256 (low (224 + (64 - 50)) (readBuf32 w' OUT_BUF)) = narrowStore ans := by
      rw [hw'_rb, hw_out, show 224 + (64 - 50) = 238 by decide]
      unfold narrowStore low
      change BitVec.ofNat 256 (ans.toNat % 2 ^ 238) = ((0 : BitVec 18) ++ ans.extractLsb' 0 238 : BitVec 256)
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_append, BitVec.extractLsb'_toNat]
      have hz : (0 : BitVec 18).toNat = 0 := rfl
      rw [hz, Nat.zero_shiftLeft, Nat.zero_or, Nat.shiftRight_zero,
          Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by decide) (by decide)))]
    let m1' := execInstrBr w' (.LHU .x31 .x28 (BitVec.ofNat 12 0))
    let m2' := execInstrBr m1' (.SLLI .x31 .x31 (BitVec.ofNat 6 50))
    let m3' := execInstrBr m2' (.SRLI .x31 .x31 (BitVec.ofNat 6 50))
    let m4' := execInstrBr m3' (.SW .x28 .x31 (BitVec.ofNat 12 0))
    have hm_eq : m4.mem = m4'.mem := by
      have ha28 : w.getReg .x23 + signExtend12 (BitVec.ofNat 12 28) = BitVec.ofNat 64 (OUT_BUF + 28) := by
        rw [hw_23, se12_ofNat_lt 28 (by omega)]
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        unfold OUT_BUF; omega
      have ha28' : w'.getReg .x28 + signExtend12 (BitVec.ofNat 12 0) = BitVec.ofNat 64 (OUT_BUF + 28) := by
        rw [show w'.getReg .x28 = BitVec.ofNat 64 (OUT_BUF + 28) from
              getReg_setReg_eq w .x28 _ (by decide : Reg.x28 ≠ .x0),
            se12_ofNat_lt 0 (by omega), BitVec.add_zero]
      have h23_3 : m3.getReg .x23 = BitVec.ofNat 64 OUT_BUF := by
        dsimp only [m3, m2, m1, execInstrBr]
        simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x23 ≠ .x31), hw_23]
      have hm3m : m3.mem = w.mem := by dsimp only [m3, m2, m1, execInstrBr]; simp only [mem_setPC, mem_setReg]
      have h31_3 : m3.getReg .x31 = (w.getHalfword (BitVec.ofNat 64 (OUT_BUF + 28))).zeroExtend 64 <<< 50 >>> 50 := by
        dsimp only [m3, m2, m1, execInstrBr]
        simp only [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x31 ≠ .x0), ha28,
          show (50#6 : BitVec 6).toNat = 50 by decide]
      have h31_3' : m3'.getReg .x31 = (w.getHalfword (BitVec.ofNat 64 (OUT_BUF + 28))).zeroExtend 64 <<< 50 >>> 50 := by
        dsimp only [m3', m2', m1', execInstrBr]
        simp only [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x31 ≠ .x0), ha28',
          show (50#6 : BitVec 6).toNat = 50 by decide, MachineState.getHalfword, MachineState.getMem, hw'_mem]
      have h28_3' : m3'.getReg .x28 = BitVec.ofNat 64 (OUT_BUF + 28) := by
        dsimp only [m3', m2', m1', execInstrBr]
        simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x31)]
        exact getReg_setReg_eq w .x28 _ (by decide : Reg.x28 ≠ .x0)
      have hm3m' : m3'.mem = w.mem := by
        dsimp only [m3', m2', m1', execInstrBr]; simp only [mem_setPC, mem_setReg, hw'_mem]
      dsimp only [m4, m4', execInstrBr]
      rw [mem_setPC, mem_setPC, h23_3, h28_3', se12_ofNat_lt 28 (by omega), se12_ofNat_lt 0 (by omega),
          BitVec.add_zero,
          show BitVec.ofNat 64 OUT_BUF + BitVec.ofNat 64 28 = BitVec.ofNat 64 (OUT_BUF + 28) by
            apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
            unfold OUT_BUF; omega,
          h31_3, h31_3']
      unfold MachineState.setWord32
      simp only [MachineState.setMem, MachineState.getMem, hm3m, hm3m']
    have hrb : readBuf32 m4 OUT_BUF = readBuf32 m4' OUT_BUF :=
      readBuffer_congr m4 m4' OUT_BUF 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hm_eq])
    exact (hrb.trans hm).trans hlow
  have ht_rb : readBuf32 t OUT_BUF = readBuf32 m4 OUT_BUF :=
    readBuffer_congr t m4 OUT_BUF 32 (fun _ _ => by
      simp [MachineState.getByte, MachineState.getMem,
        show t.mem = m4.mem by dsimp only [t, execInstrBr]; rw [mem_setPC, mem_setReg]])
  refine ⟨t, pt, ht_rb.trans hmask_eff,
    fun r h12 _ h31 => by
      have ht_m4 : t.getReg r = m4.getReg r := by dsimp only [t, execInstrBr]; rw [getReg_setPC, getReg_setReg_x0]
      have hm4_m3 : m4.getReg r = m3.getReg r := by
        dsimp only [m4, execInstrBr]; unfold MachineState.setWord32; rw [getReg_setPC, getReg_setMem]
      have hm3_m2 : m3.getReg r = m2.getReg r := by dsimp only [m3, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h31]
      have hm2_m1 : m2.getReg r = m1.getReg r := by dsimp only [m2, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h31]
      have hm1_w : m1.getReg r = w.getReg r := by dsimp only [m1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h31]
      exact ht_m4.trans (hm4_m3.trans (hm3_m2.trans (hm2_m1.trans (hm1_w.trans ((hw_reg' r).trans (hs1_reg r h12)))))),
    fun a h0 h1 h2 h3 => by
      have ha_lt : a.toNat < 2 ^ 64 := a.isLt
      have ht_m4 : t.getByte a = m4.getByte a := by
        dsimp only [t, execInstrBr]
        simp only [MachineState.getByte, MachineState.getMem, mem_setPC, mem_setReg]
      have ha28 : w.getReg .x23 + signExtend12 (BitVec.ofNat 12 28) = BitVec.ofNat 64 (OUT_BUF + 28) := by
        rw [hw_23, se12_ofNat_lt 28 (by omega)]
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        unfold OUT_BUF; omega
      have hne3 : alignToDword a ≠ BitVec.ofNat 64 (OUT_BUF + 24) := h3
      have hm4_w : m4.getByte a = w.getByte a := by
        dsimp only [m4, execInstrBr]; unfold MachineState.getByte MachineState.setWord32
        have h23_3 : m3.getReg .x23 = BitVec.ofNat 64 OUT_BUF := by
          dsimp only [m3, m2, m1, execInstrBr]
          simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x23 ≠ .x31), hw_23]
        have ha_w : m3.getReg .x23 + signExtend12 (BitVec.ofNat 12 28) = BitVec.ofNat 64 (OUT_BUF + 28) := by
          rw [h23_3, se12_ofNat_lt 28 (by omega)]
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          unfold OUT_BUF; omega
        rw [ha_w, alignToDword_ofNat_lt (OUT_BUF + 28) (by unfold OUT_BUF; omega),
            show OUT_BUF + 28 - (OUT_BUF + 28) % 8 = OUT_BUF + 24 by unfold OUT_BUF; decide]
        simp only [MachineState.getMem, mem_setPC]
        rw [show (m3.setMem (BitVec.ofNat 64 (OUT_BUF + 24)) _).mem (alignToDword a) = m3.mem (alignToDword a) from
              MachineState.getMem_setMem_ne hne3]
        dsimp only [m3, m2, m1, execInstrBr]
        simp only [mem_setPC, mem_setReg]
      rw [ht_m4, hm4_w]
      have h_eq := hw_byte' a.toNat ha_lt
      have hset : BitVec.ofNat 64 a.toNat = a := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt])
      rw [hset] at h_eq
      rw [h_eq, if_neg (by
        intro ⟨hlo, hhi⟩
        have hmod := alignToDword_ofNat_lt a.toNat ha_lt
        rw [hset] at hmod
        have h8 : a.toNat - a.toNat % 8 = OUT_BUF ∨ a.toNat - a.toNat % 8 = OUT_BUF + 8 ∨
            a.toNat - a.toNat % 8 = OUT_BUF + 16 ∨ a.toNat - a.toNat % 8 = OUT_BUF + 24 := by
          have : COMPRESSION_OUTPUT_LENGTH = 256 := rfl
          unfold OUT_BUF at hlo hhi ⊢; omega
        rcases h8 with he | he | he | he
        · exact h0 (hmod.trans (congrArg (BitVec.ofNat 64) he))
        · exact h1 (hmod.trans (congrArg (BitVec.ofNat 64) he))
        · exact h2 (hmod.trans (congrArg (BitVec.ofNat 64) he))
        · exact h3 (hmod.trans (congrArg (BitVec.ofNat 64) he)))]
      dsimp only [s1, execInstrBr]
      simp only [MachineState.getByte, MachineState.getMem, mem_setPC, mem_setReg],
    fun f => ?_⟩
  have h28_w : w.getReg .x23 + signExtend12 (BitVec.ofNat 12 28) = BitVec.ofNat 64 (OUT_BUF + 28) := by
    rw [hw_23, se12_ofNat_lt 28 (by omega)]
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    unfold OUT_BUF; omega
  have h28_3 : m3.getReg .x23 + signExtend12 (BitVec.ofNat 12 28) = BitVec.ofNat 64 (OUT_BUF + 28) := by
    have h23_3 : m3.getReg .x23 = BitVec.ofNat 64 OUT_BUF := by
      dsimp only [m3, m2, m1, execInstrBr]
      simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x23 ≠ .x31), hw_23]
    rw [h23_3, se12_ofNat_lt 28 (by omega)]
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    unfold OUT_BUF; omega
  have h28_w_tn : (w.getReg .x23 + signExtend12 (BitVec.ofNat 12 28)).toNat = OUT_BUF + 28 := by
    rw [h28_w, BitVec.toNat_ofNat]; unfold OUT_BUF; decide
  have h28_3_tn : (m3.getReg .x23 + signExtend12 (BitVec.ofNat 12 28)).toNat = OUT_BUF + 28 := by
    rw [h28_3, BitVec.toNat_ofNat]; unfold OUT_BUF; decide
  have hks : readBuf64 s1 PAIR_BUF = key :=
    readBuffer_congr s1 s PAIR_BUF 64 (fun _ _ => by
      dsimp only [s1, execInstrBr]; simp only [MachineState.getByte, MachineState.getMem, mem_setPC, mem_setReg])
  have hstep1 : ∀ (u v : MachineState) (g : Nat) (instr : Instr)
      (ex : Execution) (rs : List PublicRow) (k : Nat),
      fetch cimg u = some (.base instr) →
      ordinaryStep u (.base instr) = some v →
      instructionCycles (.base instr) = 1 →
      checkEvaluation oracle (recordRows (execute cimg g v false)) = ((ex, rs), k) →
      checkEvaluation oracle (recordRows (execute cimg (1 + g) u false)) = ((ex.charge 1 0, rs), k) := by
    intro u v g instr ex rs k hf hs hc hr
    rw [eval_record_step_one oracle u v instr g hf hs, hr, hc]
  cases hres : checkEvaluation oracle (recordRows (execute cimg f t false)) with
  | mk pq k =>
    rcases pq with ⟨ex, rs⟩
    have h8 := hstep1 m4 t f _ ex rs k
      (fetch_narrowTailInstrs 8 (by decide) m4 (by rw [pm4])) (ord_jal m4 _ _) (by decide) hres
    have h7 := hstep1 m3 m4 (1 + f) _ _ rs k
      (fetch_narrowTailInstrs 7 (by decide) m3 (by rw [pm3]))
      (ord_sw m3 _ _ _ (by rw [h28_3_tn]; unfold OUT_BUF; decide) (by rw [h28_3_tn]; unfold OUT_BUF MEM_CAP; norm_num))
      (by decide) h8
    have h6 := hstep1 m2 m3 _ _ _ rs k
      (fetch_narrowTailInstrs 6 (by decide) m2 (by rw [pm2])) (ord_srli m2 _ _ _) (by decide) h7
    have h5 := hstep1 m1 m2 _ _ _ rs k
      (fetch_narrowTailInstrs 5 (by decide) m1 (by rw [pm1])) (ord_slli m1 _ _ _) (by decide) h6
    have h4 := hstep1 w m1 _ _ _ rs k
      (fetch_narrowTailInstrs 4 (by decide) w (by rw [pw]))
      (ord_lhu w _ _ _ (by rw [h28_w_tn]; unfold OUT_BUF; decide) (by rw [h28_w_tn]; unfold OUT_BUF MEM_CAP; norm_num))
      (by decide) h5
    have h3 : checkEvaluation oracle (recordRows (execute cimg (1 + (1 + (1 + (1 + (1 + (1 + f)))))) s1 false)) =
        ((((((((ex.charge 1 0).charge 1 0).charge 1 0).charge 1 0).charge 1 0).charge COMPRESSION_CYCLES 1),
          PublicRow.compression key ans :: rs), 1 + k) := by
      rw [eval_record_compress_ecall oracle s1 _ (fetch_narrowTailInstrs 3 (by decide) s1 (by rw [p1]))
            ((hs1_reg .x5 (by decide)).trans hx5) ((hs1_reg .x10 (by decide)).trans hx10)
            ((hs1_reg .x11 (by decide)).trans hx11) hs1_12 ((hs1_reg .x13 (by decide)).trans hx13),
          hks, hw_eq', h4]
    have h2 := hstep1 s s1 _ _ _ _ _
      (fetch_narrowTailInstrs 2 (by decide) s (by rw [hpc])) (ord_addi s _ _ _) (by decide) h3
    rw [show 7 + f = 1 + (1 + (1 + (1 + (1 + (1 + (1 + f)))))) by omega, h2]
    simp only [exec_charge_charge, COMPRESSION_CYCLES]

end CommitGolfCandidate.W64C7.CheckRec
