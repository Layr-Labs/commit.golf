import CommitGolfCandidate.W64CommonCode
import CommitGolfCandidate.GroupOpenSetup

namespace CommitGolfCandidate.W64.Upper
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 TwoPermutationPrototype.RV64
open TwoPermutationPrototype.Grouped (wordPC)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 600000
attribute [local irreducible] ArtifactEncoding.decode

def setup : Nat → List Instr
  | 15 => [.LUI .x10 256, .ADDI .x10 .x10 513, .SLLI .x10 .x10 12, .ADDI .x10 .x10 32, .LUI .x12 256, .ADDI .x12 .x12 257, .SLLI .x12 .x12 12, .ADDI .x12 .x12 32, .ADDI .x20 .x0 32]
  | 14 => [.LUI .x10 256, .ADDI .x10 .x10 257, .SLLI .x10 .x10 12, .ADDI .x10 .x10 32, .LUI .x12 256, .ADDI .x12 .x12 129, .SLLI .x12 .x12 12, .ADDI .x12 .x12 32, .ADDI .x20 .x0 16]
  | 13 => [.LUI .x10 256, .ADDI .x10 .x10 129, .SLLI .x10 .x10 12, .ADDI .x10 .x10 32, .LUI .x12 256, .ADDI .x12 .x12 65, .SLLI .x12 .x12 12, .ADDI .x12 .x12 32, .ADDI .x20 .x0 8]
  | 12 => [.LUI .x10 256, .ADDI .x10 .x10 65, .SLLI .x10 .x10 12, .ADDI .x10 .x10 32, .LUI .x12 256, .ADDI .x12 .x12 33, .SLLI .x12 .x12 12, .ADDI .x12 .x12 32, .ADDI .x20 .x0 4]
  | 11 => [.LUI .x10 256, .ADDI .x10 .x10 33, .SLLI .x10 .x10 12, .ADDI .x10 .x10 32, .LUI .x12 256, .ADDI .x12 .x12 17, .SLLI .x12 .x12 12, .ADDI .x12 .x12 32, .ADDI .x20 .x0 2]
  | 10 => [.LUI .x10 256, .ADDI .x10 .x10 17, .SLLI .x10 .x10 12, .ADDI .x10 .x10 32, .LUI .x12 256, .ADDI .x12 .x12 9, .SLLI .x12 .x12 12, .ADDI .x12 .x12 32, .ADDI .x20 .x0 1]
  | 9 => [.LUI .x10 256, .ADDI .x10 .x10 9, .SLLI .x10 .x10 12, .ADDI .x10 .x10 32, .LUI .x12 256, .ADDI .x12 .x12 5, .SLLI .x12 .x12 12, .ADDI .x12 .x12 32, .ADDI .x20 .x0 1]
  | 8 => [.LUI .x10 256, .ADDI .x10 .x10 5, .SLLI .x10 .x10 12, .ADDI .x10 .x10 32, .LUI .x12 256, .ADDI .x12 .x12 3, .SLLI .x12 .x12 12, .ADDI .x12 .x12 32, .ADDI .x20 .x0 1]
  | 7 => [.LUI .x10 256, .ADDI .x10 .x10 3, .SLLI .x10 .x10 12, .ADDI .x10 .x10 32, .LUI .x12 256, .ADDI .x12 .x12 2, .SLLI .x12 .x12 12, .ADDI .x12 .x12 32, .ADDI .x20 .x0 1]
  | 6 => [.LUI .x10 256, .ADDI .x10 .x10 2, .SLLI .x10 .x10 12, .ADDI .x10 .x10 32, .LUI .x12 256, .ADDI .x12 .x12 1, .SLLI .x12 .x12 12, .ADDI .x12 .x12 2047, .ADDI .x12 .x12 33, .ADDI .x20 .x0 1]
  | 5 => [.LUI .x10 256, .ADDI .x10 .x10 1, .SLLI .x10 .x10 12, .ADDI .x10 .x10 2047, .ADDI .x10 .x10 33, .LUI .x12 256, .ADDI .x12 .x12 1, .SLLI .x12 .x12 12, .ADDI .x12 .x12 1056, .ADDI .x20 .x0 1]
  | 4 => [.LUI .x10 256, .ADDI .x10 .x10 1, .SLLI .x10 .x10 12, .ADDI .x10 .x10 1056, .LUI .x12 256, .ADDI .x12 .x12 1, .SLLI .x12 .x12 12, .ADDI .x12 .x12 544, .ADDI .x20 .x0 1]
  | 3 => [.LUI .x10 256, .ADDI .x10 .x10 1, .SLLI .x10 .x10 12, .ADDI .x10 .x10 544, .LUI .x12 256, .ADDI .x12 .x12 1, .SLLI .x12 .x12 12, .ADDI .x12 .x12 288, .ADDI .x20 .x0 1]
  | 2 => [.LUI .x10 256, .ADDI .x10 .x10 1, .SLLI .x10 .x10 12, .ADDI .x10 .x10 288, .LUI .x12 256, .ADDI .x12 .x12 1, .SLLI .x12 .x12 12, .ADDI .x12 .x12 160, .ADDI .x20 .x0 1]
  | 1 => [.LUI .x10 256, .ADDI .x10 .x10 1, .SLLI .x10 .x10 12, .ADDI .x10 .x10 160, .LUI .x12 256, .ADDI .x12 .x12 1, .SLLI .x12 .x12 12, .ADDI .x12 .x12 96, .ADDI .x20 .x0 1]
  | 0 => [.LUI .x10 256, .ADDI .x10 .x10 1, .SLLI .x10 .x10 12, .ADDI .x10 .x10 96, .LUI .x12 256, .ADDI .x12 .x12 1, .SLLI .x12 .x12 12, .ADDI .x12 .x12 64, .ADDI .x20 .x0 1]
  | _ => []

def start : Nat → Nat
  | 15 => 193726
  | 14 => 199882
  | 13 => 206038
  | 12 => 212194
  | 11 => 218350
  | 10 => 224506
  | 9 => 230659
  | 8 => 233740
  | 7 => 235285
  | 6 => 236062
  | 5 => 236456
  | 4 => 236658
  | 3 => 236763
  | 2 => 236820
  | 1 => 236853
  | 0 => 236874
  | _ => 0

def count (d : Nat) := 2^d
def width (d : Nat) := min 1024 (count d)
def groups (d : Nat) := count d / width d
def head (d : Nat) := start d+(setup d).length

def body : List Instr := [.ECALL,.LHU .x31 .x12 28,.AND .x31 .x31 .x6,.SW .x12 .x31 28,
    .ADDI .x10 .x10 64,.ADDI .x12 .x12 32]
def edge : List Instr := [.ADDI .x20 .x20 4095,.BEQ .x20 .x0 8,.JAL .x0 2072568]

def raw (i : Nat) := if h : i < 251557 then Artifact.commitCode.get 32 ⟨i,h⟩ else 0

def testedSetup (d : Nat) := (List.range (setup d).length).all fun j =>
  Manifest.decodeBase (raw (start d+j)) == some ((setup d)[j]?.getD .EBREAK)
def testedEdge (d : Nat) := groups d ≤ 1 ∨ ∀ j : Fin 3,
  Manifest.decodeBase (raw (head d+6*width d+j.val)) = some (edge[j.val]?.getD .EBREAK)
theorem setup_sites (d : Fin 16) : testedSetup d.val=true := by
  have check : ∀ i : Fin 16, testedSetup i.val=true := by decide +kernel
  exact check d
theorem edge_sites (d : Fin 16) : testedEdge d.val := by
  have check : ∀ i : Fin 16, testedEdge i.val := by unfold testedEdge;decide +kernel
  exact check d

private def pattern (i : Nat) : BitVec 32 := match i%6 with
  | 0 => 0x73 | 1 => 0x01c65f83 | 2 => 0x006fffb3 | 3 => 0x01f62e23 | 4 => 0x04050513 | _ => 0x02060613

private def checkSlice (d first len : Nat) := (List.range len).all fun j =>
  raw (head d + (first+j)) == pattern (first+j)

private theorem s15_0 : checkSlice 15 0 256=true := by decide +kernel
private theorem s15_1 : checkSlice 15 256 256=true := by decide +kernel
private theorem s15_2 : checkSlice 15 512 256=true := by decide +kernel
private theorem s15_3 : checkSlice 15 768 256=true := by decide +kernel
private theorem s15_4 : checkSlice 15 1024 256=true := by decide +kernel
private theorem s15_5 : checkSlice 15 1280 256=true := by decide +kernel
private theorem s15_6 : checkSlice 15 1536 256=true := by decide +kernel
private theorem s15_7 : checkSlice 15 1792 256=true := by decide +kernel
private theorem s15_8 : checkSlice 15 2048 256=true := by decide +kernel
private theorem s15_9 : checkSlice 15 2304 256=true := by decide +kernel
private theorem s15_10 : checkSlice 15 2560 256=true := by decide +kernel
private theorem s15_11 : checkSlice 15 2816 256=true := by decide +kernel
private theorem s15_12 : checkSlice 15 3072 256=true := by decide +kernel
private theorem s15_13 : checkSlice 15 3328 256=true := by decide +kernel
private theorem s15_14 : checkSlice 15 3584 256=true := by decide +kernel
private theorem s15_15 : checkSlice 15 3840 256=true := by decide +kernel
private theorem s15_16 : checkSlice 15 4096 256=true := by decide +kernel
private theorem s15_17 : checkSlice 15 4352 256=true := by decide +kernel
private theorem s15_18 : checkSlice 15 4608 256=true := by decide +kernel
private theorem s15_19 : checkSlice 15 4864 256=true := by decide +kernel
private theorem s15_20 : checkSlice 15 5120 256=true := by decide +kernel
private theorem s15_21 : checkSlice 15 5376 256=true := by decide +kernel
private theorem s15_22 : checkSlice 15 5632 256=true := by decide +kernel
private theorem s15_23 : checkSlice 15 5888 256=true := by decide +kernel
private theorem s14_0 : checkSlice 14 0 256=true := by decide +kernel
private theorem s14_1 : checkSlice 14 256 256=true := by decide +kernel
private theorem s14_2 : checkSlice 14 512 256=true := by decide +kernel
private theorem s14_3 : checkSlice 14 768 256=true := by decide +kernel
private theorem s14_4 : checkSlice 14 1024 256=true := by decide +kernel
private theorem s14_5 : checkSlice 14 1280 256=true := by decide +kernel
private theorem s14_6 : checkSlice 14 1536 256=true := by decide +kernel
private theorem s14_7 : checkSlice 14 1792 256=true := by decide +kernel
private theorem s14_8 : checkSlice 14 2048 256=true := by decide +kernel
private theorem s14_9 : checkSlice 14 2304 256=true := by decide +kernel
private theorem s14_10 : checkSlice 14 2560 256=true := by decide +kernel
private theorem s14_11 : checkSlice 14 2816 256=true := by decide +kernel
private theorem s14_12 : checkSlice 14 3072 256=true := by decide +kernel
private theorem s14_13 : checkSlice 14 3328 256=true := by decide +kernel
private theorem s14_14 : checkSlice 14 3584 256=true := by decide +kernel
private theorem s14_15 : checkSlice 14 3840 256=true := by decide +kernel
private theorem s14_16 : checkSlice 14 4096 256=true := by decide +kernel
private theorem s14_17 : checkSlice 14 4352 256=true := by decide +kernel
private theorem s14_18 : checkSlice 14 4608 256=true := by decide +kernel
private theorem s14_19 : checkSlice 14 4864 256=true := by decide +kernel
private theorem s14_20 : checkSlice 14 5120 256=true := by decide +kernel
private theorem s14_21 : checkSlice 14 5376 256=true := by decide +kernel
private theorem s14_22 : checkSlice 14 5632 256=true := by decide +kernel
private theorem s14_23 : checkSlice 14 5888 256=true := by decide +kernel
private theorem s13_0 : checkSlice 13 0 256=true := by decide +kernel
private theorem s13_1 : checkSlice 13 256 256=true := by decide +kernel
private theorem s13_2 : checkSlice 13 512 256=true := by decide +kernel
private theorem s13_3 : checkSlice 13 768 256=true := by decide +kernel
private theorem s13_4 : checkSlice 13 1024 256=true := by decide +kernel
private theorem s13_5 : checkSlice 13 1280 256=true := by decide +kernel
private theorem s13_6 : checkSlice 13 1536 256=true := by decide +kernel
private theorem s13_7 : checkSlice 13 1792 256=true := by decide +kernel
private theorem s13_8 : checkSlice 13 2048 256=true := by decide +kernel
private theorem s13_9 : checkSlice 13 2304 256=true := by decide +kernel
private theorem s13_10 : checkSlice 13 2560 256=true := by decide +kernel
private theorem s13_11 : checkSlice 13 2816 256=true := by decide +kernel
private theorem s13_12 : checkSlice 13 3072 256=true := by decide +kernel
private theorem s13_13 : checkSlice 13 3328 256=true := by decide +kernel
private theorem s13_14 : checkSlice 13 3584 256=true := by decide +kernel
private theorem s13_15 : checkSlice 13 3840 256=true := by decide +kernel
private theorem s13_16 : checkSlice 13 4096 256=true := by decide +kernel
private theorem s13_17 : checkSlice 13 4352 256=true := by decide +kernel
private theorem s13_18 : checkSlice 13 4608 256=true := by decide +kernel
private theorem s13_19 : checkSlice 13 4864 256=true := by decide +kernel
private theorem s13_20 : checkSlice 13 5120 256=true := by decide +kernel
private theorem s13_21 : checkSlice 13 5376 256=true := by decide +kernel
private theorem s13_22 : checkSlice 13 5632 256=true := by decide +kernel
private theorem s13_23 : checkSlice 13 5888 256=true := by decide +kernel
private theorem s12_0 : checkSlice 12 0 256=true := by decide +kernel
private theorem s12_1 : checkSlice 12 256 256=true := by decide +kernel
private theorem s12_2 : checkSlice 12 512 256=true := by decide +kernel
private theorem s12_3 : checkSlice 12 768 256=true := by decide +kernel
private theorem s12_4 : checkSlice 12 1024 256=true := by decide +kernel
private theorem s12_5 : checkSlice 12 1280 256=true := by decide +kernel
private theorem s12_6 : checkSlice 12 1536 256=true := by decide +kernel
private theorem s12_7 : checkSlice 12 1792 256=true := by decide +kernel
private theorem s12_8 : checkSlice 12 2048 256=true := by decide +kernel
private theorem s12_9 : checkSlice 12 2304 256=true := by decide +kernel
private theorem s12_10 : checkSlice 12 2560 256=true := by decide +kernel
private theorem s12_11 : checkSlice 12 2816 256=true := by decide +kernel
private theorem s12_12 : checkSlice 12 3072 256=true := by decide +kernel
private theorem s12_13 : checkSlice 12 3328 256=true := by decide +kernel
private theorem s12_14 : checkSlice 12 3584 256=true := by decide +kernel
private theorem s12_15 : checkSlice 12 3840 256=true := by decide +kernel
private theorem s12_16 : checkSlice 12 4096 256=true := by decide +kernel
private theorem s12_17 : checkSlice 12 4352 256=true := by decide +kernel
private theorem s12_18 : checkSlice 12 4608 256=true := by decide +kernel
private theorem s12_19 : checkSlice 12 4864 256=true := by decide +kernel
private theorem s12_20 : checkSlice 12 5120 256=true := by decide +kernel
private theorem s12_21 : checkSlice 12 5376 256=true := by decide +kernel
private theorem s12_22 : checkSlice 12 5632 256=true := by decide +kernel
private theorem s12_23 : checkSlice 12 5888 256=true := by decide +kernel
private theorem s11_0 : checkSlice 11 0 256=true := by decide +kernel
private theorem s11_1 : checkSlice 11 256 256=true := by decide +kernel
private theorem s11_2 : checkSlice 11 512 256=true := by decide +kernel
private theorem s11_3 : checkSlice 11 768 256=true := by decide +kernel
private theorem s11_4 : checkSlice 11 1024 256=true := by decide +kernel
private theorem s11_5 : checkSlice 11 1280 256=true := by decide +kernel
private theorem s11_6 : checkSlice 11 1536 256=true := by decide +kernel
private theorem s11_7 : checkSlice 11 1792 256=true := by decide +kernel
private theorem s11_8 : checkSlice 11 2048 256=true := by decide +kernel
private theorem s11_9 : checkSlice 11 2304 256=true := by decide +kernel
private theorem s11_10 : checkSlice 11 2560 256=true := by decide +kernel
private theorem s11_11 : checkSlice 11 2816 256=true := by decide +kernel
private theorem s11_12 : checkSlice 11 3072 256=true := by decide +kernel
private theorem s11_13 : checkSlice 11 3328 256=true := by decide +kernel
private theorem s11_14 : checkSlice 11 3584 256=true := by decide +kernel
private theorem s11_15 : checkSlice 11 3840 256=true := by decide +kernel
private theorem s11_16 : checkSlice 11 4096 256=true := by decide +kernel
private theorem s11_17 : checkSlice 11 4352 256=true := by decide +kernel
private theorem s11_18 : checkSlice 11 4608 256=true := by decide +kernel
private theorem s11_19 : checkSlice 11 4864 256=true := by decide +kernel
private theorem s11_20 : checkSlice 11 5120 256=true := by decide +kernel
private theorem s11_21 : checkSlice 11 5376 256=true := by decide +kernel
private theorem s11_22 : checkSlice 11 5632 256=true := by decide +kernel
private theorem s11_23 : checkSlice 11 5888 256=true := by decide +kernel
private theorem s10_0 : checkSlice 10 0 256=true := by decide +kernel
private theorem s10_1 : checkSlice 10 256 256=true := by decide +kernel
private theorem s10_2 : checkSlice 10 512 256=true := by decide +kernel
private theorem s10_3 : checkSlice 10 768 256=true := by decide +kernel
private theorem s10_4 : checkSlice 10 1024 256=true := by decide +kernel
private theorem s10_5 : checkSlice 10 1280 256=true := by decide +kernel
private theorem s10_6 : checkSlice 10 1536 256=true := by decide +kernel
private theorem s10_7 : checkSlice 10 1792 256=true := by decide +kernel
private theorem s10_8 : checkSlice 10 2048 256=true := by decide +kernel
private theorem s10_9 : checkSlice 10 2304 256=true := by decide +kernel
private theorem s10_10 : checkSlice 10 2560 256=true := by decide +kernel
private theorem s10_11 : checkSlice 10 2816 256=true := by decide +kernel
private theorem s10_12 : checkSlice 10 3072 256=true := by decide +kernel
private theorem s10_13 : checkSlice 10 3328 256=true := by decide +kernel
private theorem s10_14 : checkSlice 10 3584 256=true := by decide +kernel
private theorem s10_15 : checkSlice 10 3840 256=true := by decide +kernel
private theorem s10_16 : checkSlice 10 4096 256=true := by decide +kernel
private theorem s10_17 : checkSlice 10 4352 256=true := by decide +kernel
private theorem s10_18 : checkSlice 10 4608 256=true := by decide +kernel
private theorem s10_19 : checkSlice 10 4864 256=true := by decide +kernel
private theorem s10_20 : checkSlice 10 5120 256=true := by decide +kernel
private theorem s10_21 : checkSlice 10 5376 256=true := by decide +kernel
private theorem s10_22 : checkSlice 10 5632 256=true := by decide +kernel
private theorem s10_23 : checkSlice 10 5888 256=true := by decide +kernel
private theorem s9_0 : checkSlice 9 0 256=true := by decide +kernel
private theorem s9_1 : checkSlice 9 256 256=true := by decide +kernel
private theorem s9_2 : checkSlice 9 512 256=true := by decide +kernel
private theorem s9_3 : checkSlice 9 768 256=true := by decide +kernel
private theorem s9_4 : checkSlice 9 1024 256=true := by decide +kernel
private theorem s9_5 : checkSlice 9 1280 256=true := by decide +kernel
private theorem s9_6 : checkSlice 9 1536 256=true := by decide +kernel
private theorem s9_7 : checkSlice 9 1792 256=true := by decide +kernel
private theorem s9_8 : checkSlice 9 2048 256=true := by decide +kernel
private theorem s9_9 : checkSlice 9 2304 256=true := by decide +kernel
private theorem s9_10 : checkSlice 9 2560 256=true := by decide +kernel
private theorem s9_11 : checkSlice 9 2816 256=true := by decide +kernel
private theorem s8_0 : checkSlice 8 0 256=true := by decide +kernel
private theorem s8_1 : checkSlice 8 256 256=true := by decide +kernel
private theorem s8_2 : checkSlice 8 512 256=true := by decide +kernel
private theorem s8_3 : checkSlice 8 768 256=true := by decide +kernel
private theorem s8_4 : checkSlice 8 1024 256=true := by decide +kernel
private theorem s8_5 : checkSlice 8 1280 256=true := by decide +kernel
private theorem s7_0 : checkSlice 7 0 256=true := by decide +kernel
private theorem s7_1 : checkSlice 7 256 256=true := by decide +kernel
private theorem s7_2 : checkSlice 7 512 256=true := by decide +kernel
private theorem s6_0 : checkSlice 6 0 256=true := by decide +kernel
private theorem s6_1 : checkSlice 6 256 128=true := by decide +kernel
private theorem s5_0 : checkSlice 5 0 192=true := by decide +kernel
private theorem s4_0 : checkSlice 4 0 96=true := by decide +kernel
private theorem s3_0 : checkSlice 3 0 48=true := by decide +kernel
private theorem s2_0 : checkSlice 2 0 24=true := by decide +kernel
private theorem s1_0 : checkSlice 1 0 12=true := by decide +kernel
private theorem s0_0 : checkSlice 0 0 6=true := by decide +kernel

private theorem sliceWord (d st len j : Nat) (ok : checkSlice d st len=true) (lo : st≤j) (hi : j<st+len) :
    raw (head d+j)=pattern j := by
  simp only [checkSlice,List.all_eq_true,beq_iff_eq] at ok
  simpa only [Nat.add_sub_of_le lo] using ok (j-st) (List.mem_range.mpr (by omega))

def wordOk (d j : Nat) := raw (head d+j)=pattern j

private theorem stage15 (j : Nat) (h : j<6144) : wordOk 15 j := by
  by_cases h0 : j<256
  · exact sliceWord _ _ _ _ s15_0 (by omega) (by omega)
  by_cases h256 : j<512
  · exact sliceWord _ _ _ _ s15_1 (by omega) (by omega)
  by_cases h512 : j<768
  · exact sliceWord _ _ _ _ s15_2 (by omega) (by omega)
  by_cases h768 : j<1024
  · exact sliceWord _ _ _ _ s15_3 (by omega) (by omega)
  by_cases h1024 : j<1280
  · exact sliceWord _ _ _ _ s15_4 (by omega) (by omega)
  by_cases h1280 : j<1536
  · exact sliceWord _ _ _ _ s15_5 (by omega) (by omega)
  by_cases h1536 : j<1792
  · exact sliceWord _ _ _ _ s15_6 (by omega) (by omega)
  by_cases h1792 : j<2048
  · exact sliceWord _ _ _ _ s15_7 (by omega) (by omega)
  by_cases h2048 : j<2304
  · exact sliceWord _ _ _ _ s15_8 (by omega) (by omega)
  by_cases h2304 : j<2560
  · exact sliceWord _ _ _ _ s15_9 (by omega) (by omega)
  by_cases h2560 : j<2816
  · exact sliceWord _ _ _ _ s15_10 (by omega) (by omega)
  by_cases h2816 : j<3072
  · exact sliceWord _ _ _ _ s15_11 (by omega) (by omega)
  by_cases h3072 : j<3328
  · exact sliceWord _ _ _ _ s15_12 (by omega) (by omega)
  by_cases h3328 : j<3584
  · exact sliceWord _ _ _ _ s15_13 (by omega) (by omega)
  by_cases h3584 : j<3840
  · exact sliceWord _ _ _ _ s15_14 (by omega) (by omega)
  by_cases h3840 : j<4096
  · exact sliceWord _ _ _ _ s15_15 (by omega) (by omega)
  by_cases h4096 : j<4352
  · exact sliceWord _ _ _ _ s15_16 (by omega) (by omega)
  by_cases h4352 : j<4608
  · exact sliceWord _ _ _ _ s15_17 (by omega) (by omega)
  by_cases h4608 : j<4864
  · exact sliceWord _ _ _ _ s15_18 (by omega) (by omega)
  by_cases h4864 : j<5120
  · exact sliceWord _ _ _ _ s15_19 (by omega) (by omega)
  by_cases h5120 : j<5376
  · exact sliceWord _ _ _ _ s15_20 (by omega) (by omega)
  by_cases h5376 : j<5632
  · exact sliceWord _ _ _ _ s15_21 (by omega) (by omega)
  by_cases h5632 : j<5888
  · exact sliceWord _ _ _ _ s15_22 (by omega) (by omega)
  exact sliceWord _ _ _ _ s15_23 (by omega) (by omega)
private theorem stage14 (j : Nat) (h : j<6144) : wordOk 14 j := by
  by_cases h0 : j<256
  · exact sliceWord _ _ _ _ s14_0 (by omega) (by omega)
  by_cases h256 : j<512
  · exact sliceWord _ _ _ _ s14_1 (by omega) (by omega)
  by_cases h512 : j<768
  · exact sliceWord _ _ _ _ s14_2 (by omega) (by omega)
  by_cases h768 : j<1024
  · exact sliceWord _ _ _ _ s14_3 (by omega) (by omega)
  by_cases h1024 : j<1280
  · exact sliceWord _ _ _ _ s14_4 (by omega) (by omega)
  by_cases h1280 : j<1536
  · exact sliceWord _ _ _ _ s14_5 (by omega) (by omega)
  by_cases h1536 : j<1792
  · exact sliceWord _ _ _ _ s14_6 (by omega) (by omega)
  by_cases h1792 : j<2048
  · exact sliceWord _ _ _ _ s14_7 (by omega) (by omega)
  by_cases h2048 : j<2304
  · exact sliceWord _ _ _ _ s14_8 (by omega) (by omega)
  by_cases h2304 : j<2560
  · exact sliceWord _ _ _ _ s14_9 (by omega) (by omega)
  by_cases h2560 : j<2816
  · exact sliceWord _ _ _ _ s14_10 (by omega) (by omega)
  by_cases h2816 : j<3072
  · exact sliceWord _ _ _ _ s14_11 (by omega) (by omega)
  by_cases h3072 : j<3328
  · exact sliceWord _ _ _ _ s14_12 (by omega) (by omega)
  by_cases h3328 : j<3584
  · exact sliceWord _ _ _ _ s14_13 (by omega) (by omega)
  by_cases h3584 : j<3840
  · exact sliceWord _ _ _ _ s14_14 (by omega) (by omega)
  by_cases h3840 : j<4096
  · exact sliceWord _ _ _ _ s14_15 (by omega) (by omega)
  by_cases h4096 : j<4352
  · exact sliceWord _ _ _ _ s14_16 (by omega) (by omega)
  by_cases h4352 : j<4608
  · exact sliceWord _ _ _ _ s14_17 (by omega) (by omega)
  by_cases h4608 : j<4864
  · exact sliceWord _ _ _ _ s14_18 (by omega) (by omega)
  by_cases h4864 : j<5120
  · exact sliceWord _ _ _ _ s14_19 (by omega) (by omega)
  by_cases h5120 : j<5376
  · exact sliceWord _ _ _ _ s14_20 (by omega) (by omega)
  by_cases h5376 : j<5632
  · exact sliceWord _ _ _ _ s14_21 (by omega) (by omega)
  by_cases h5632 : j<5888
  · exact sliceWord _ _ _ _ s14_22 (by omega) (by omega)
  exact sliceWord _ _ _ _ s14_23 (by omega) (by omega)
private theorem stage13 (j : Nat) (h : j<6144) : wordOk 13 j := by
  by_cases h0 : j<256
  · exact sliceWord _ _ _ _ s13_0 (by omega) (by omega)
  by_cases h256 : j<512
  · exact sliceWord _ _ _ _ s13_1 (by omega) (by omega)
  by_cases h512 : j<768
  · exact sliceWord _ _ _ _ s13_2 (by omega) (by omega)
  by_cases h768 : j<1024
  · exact sliceWord _ _ _ _ s13_3 (by omega) (by omega)
  by_cases h1024 : j<1280
  · exact sliceWord _ _ _ _ s13_4 (by omega) (by omega)
  by_cases h1280 : j<1536
  · exact sliceWord _ _ _ _ s13_5 (by omega) (by omega)
  by_cases h1536 : j<1792
  · exact sliceWord _ _ _ _ s13_6 (by omega) (by omega)
  by_cases h1792 : j<2048
  · exact sliceWord _ _ _ _ s13_7 (by omega) (by omega)
  by_cases h2048 : j<2304
  · exact sliceWord _ _ _ _ s13_8 (by omega) (by omega)
  by_cases h2304 : j<2560
  · exact sliceWord _ _ _ _ s13_9 (by omega) (by omega)
  by_cases h2560 : j<2816
  · exact sliceWord _ _ _ _ s13_10 (by omega) (by omega)
  by_cases h2816 : j<3072
  · exact sliceWord _ _ _ _ s13_11 (by omega) (by omega)
  by_cases h3072 : j<3328
  · exact sliceWord _ _ _ _ s13_12 (by omega) (by omega)
  by_cases h3328 : j<3584
  · exact sliceWord _ _ _ _ s13_13 (by omega) (by omega)
  by_cases h3584 : j<3840
  · exact sliceWord _ _ _ _ s13_14 (by omega) (by omega)
  by_cases h3840 : j<4096
  · exact sliceWord _ _ _ _ s13_15 (by omega) (by omega)
  by_cases h4096 : j<4352
  · exact sliceWord _ _ _ _ s13_16 (by omega) (by omega)
  by_cases h4352 : j<4608
  · exact sliceWord _ _ _ _ s13_17 (by omega) (by omega)
  by_cases h4608 : j<4864
  · exact sliceWord _ _ _ _ s13_18 (by omega) (by omega)
  by_cases h4864 : j<5120
  · exact sliceWord _ _ _ _ s13_19 (by omega) (by omega)
  by_cases h5120 : j<5376
  · exact sliceWord _ _ _ _ s13_20 (by omega) (by omega)
  by_cases h5376 : j<5632
  · exact sliceWord _ _ _ _ s13_21 (by omega) (by omega)
  by_cases h5632 : j<5888
  · exact sliceWord _ _ _ _ s13_22 (by omega) (by omega)
  exact sliceWord _ _ _ _ s13_23 (by omega) (by omega)
private theorem stage12 (j : Nat) (h : j<6144) : wordOk 12 j := by
  by_cases h0 : j<256
  · exact sliceWord _ _ _ _ s12_0 (by omega) (by omega)
  by_cases h256 : j<512
  · exact sliceWord _ _ _ _ s12_1 (by omega) (by omega)
  by_cases h512 : j<768
  · exact sliceWord _ _ _ _ s12_2 (by omega) (by omega)
  by_cases h768 : j<1024
  · exact sliceWord _ _ _ _ s12_3 (by omega) (by omega)
  by_cases h1024 : j<1280
  · exact sliceWord _ _ _ _ s12_4 (by omega) (by omega)
  by_cases h1280 : j<1536
  · exact sliceWord _ _ _ _ s12_5 (by omega) (by omega)
  by_cases h1536 : j<1792
  · exact sliceWord _ _ _ _ s12_6 (by omega) (by omega)
  by_cases h1792 : j<2048
  · exact sliceWord _ _ _ _ s12_7 (by omega) (by omega)
  by_cases h2048 : j<2304
  · exact sliceWord _ _ _ _ s12_8 (by omega) (by omega)
  by_cases h2304 : j<2560
  · exact sliceWord _ _ _ _ s12_9 (by omega) (by omega)
  by_cases h2560 : j<2816
  · exact sliceWord _ _ _ _ s12_10 (by omega) (by omega)
  by_cases h2816 : j<3072
  · exact sliceWord _ _ _ _ s12_11 (by omega) (by omega)
  by_cases h3072 : j<3328
  · exact sliceWord _ _ _ _ s12_12 (by omega) (by omega)
  by_cases h3328 : j<3584
  · exact sliceWord _ _ _ _ s12_13 (by omega) (by omega)
  by_cases h3584 : j<3840
  · exact sliceWord _ _ _ _ s12_14 (by omega) (by omega)
  by_cases h3840 : j<4096
  · exact sliceWord _ _ _ _ s12_15 (by omega) (by omega)
  by_cases h4096 : j<4352
  · exact sliceWord _ _ _ _ s12_16 (by omega) (by omega)
  by_cases h4352 : j<4608
  · exact sliceWord _ _ _ _ s12_17 (by omega) (by omega)
  by_cases h4608 : j<4864
  · exact sliceWord _ _ _ _ s12_18 (by omega) (by omega)
  by_cases h4864 : j<5120
  · exact sliceWord _ _ _ _ s12_19 (by omega) (by omega)
  by_cases h5120 : j<5376
  · exact sliceWord _ _ _ _ s12_20 (by omega) (by omega)
  by_cases h5376 : j<5632
  · exact sliceWord _ _ _ _ s12_21 (by omega) (by omega)
  by_cases h5632 : j<5888
  · exact sliceWord _ _ _ _ s12_22 (by omega) (by omega)
  exact sliceWord _ _ _ _ s12_23 (by omega) (by omega)
private theorem stage11 (j : Nat) (h : j<6144) : wordOk 11 j := by
  by_cases h0 : j<256
  · exact sliceWord _ _ _ _ s11_0 (by omega) (by omega)
  by_cases h256 : j<512
  · exact sliceWord _ _ _ _ s11_1 (by omega) (by omega)
  by_cases h512 : j<768
  · exact sliceWord _ _ _ _ s11_2 (by omega) (by omega)
  by_cases h768 : j<1024
  · exact sliceWord _ _ _ _ s11_3 (by omega) (by omega)
  by_cases h1024 : j<1280
  · exact sliceWord _ _ _ _ s11_4 (by omega) (by omega)
  by_cases h1280 : j<1536
  · exact sliceWord _ _ _ _ s11_5 (by omega) (by omega)
  by_cases h1536 : j<1792
  · exact sliceWord _ _ _ _ s11_6 (by omega) (by omega)
  by_cases h1792 : j<2048
  · exact sliceWord _ _ _ _ s11_7 (by omega) (by omega)
  by_cases h2048 : j<2304
  · exact sliceWord _ _ _ _ s11_8 (by omega) (by omega)
  by_cases h2304 : j<2560
  · exact sliceWord _ _ _ _ s11_9 (by omega) (by omega)
  by_cases h2560 : j<2816
  · exact sliceWord _ _ _ _ s11_10 (by omega) (by omega)
  by_cases h2816 : j<3072
  · exact sliceWord _ _ _ _ s11_11 (by omega) (by omega)
  by_cases h3072 : j<3328
  · exact sliceWord _ _ _ _ s11_12 (by omega) (by omega)
  by_cases h3328 : j<3584
  · exact sliceWord _ _ _ _ s11_13 (by omega) (by omega)
  by_cases h3584 : j<3840
  · exact sliceWord _ _ _ _ s11_14 (by omega) (by omega)
  by_cases h3840 : j<4096
  · exact sliceWord _ _ _ _ s11_15 (by omega) (by omega)
  by_cases h4096 : j<4352
  · exact sliceWord _ _ _ _ s11_16 (by omega) (by omega)
  by_cases h4352 : j<4608
  · exact sliceWord _ _ _ _ s11_17 (by omega) (by omega)
  by_cases h4608 : j<4864
  · exact sliceWord _ _ _ _ s11_18 (by omega) (by omega)
  by_cases h4864 : j<5120
  · exact sliceWord _ _ _ _ s11_19 (by omega) (by omega)
  by_cases h5120 : j<5376
  · exact sliceWord _ _ _ _ s11_20 (by omega) (by omega)
  by_cases h5376 : j<5632
  · exact sliceWord _ _ _ _ s11_21 (by omega) (by omega)
  by_cases h5632 : j<5888
  · exact sliceWord _ _ _ _ s11_22 (by omega) (by omega)
  exact sliceWord _ _ _ _ s11_23 (by omega) (by omega)
private theorem stage10 (j : Nat) (h : j<6144) : wordOk 10 j := by
  by_cases h0 : j<256
  · exact sliceWord _ _ _ _ s10_0 (by omega) (by omega)
  by_cases h256 : j<512
  · exact sliceWord _ _ _ _ s10_1 (by omega) (by omega)
  by_cases h512 : j<768
  · exact sliceWord _ _ _ _ s10_2 (by omega) (by omega)
  by_cases h768 : j<1024
  · exact sliceWord _ _ _ _ s10_3 (by omega) (by omega)
  by_cases h1024 : j<1280
  · exact sliceWord _ _ _ _ s10_4 (by omega) (by omega)
  by_cases h1280 : j<1536
  · exact sliceWord _ _ _ _ s10_5 (by omega) (by omega)
  by_cases h1536 : j<1792
  · exact sliceWord _ _ _ _ s10_6 (by omega) (by omega)
  by_cases h1792 : j<2048
  · exact sliceWord _ _ _ _ s10_7 (by omega) (by omega)
  by_cases h2048 : j<2304
  · exact sliceWord _ _ _ _ s10_8 (by omega) (by omega)
  by_cases h2304 : j<2560
  · exact sliceWord _ _ _ _ s10_9 (by omega) (by omega)
  by_cases h2560 : j<2816
  · exact sliceWord _ _ _ _ s10_10 (by omega) (by omega)
  by_cases h2816 : j<3072
  · exact sliceWord _ _ _ _ s10_11 (by omega) (by omega)
  by_cases h3072 : j<3328
  · exact sliceWord _ _ _ _ s10_12 (by omega) (by omega)
  by_cases h3328 : j<3584
  · exact sliceWord _ _ _ _ s10_13 (by omega) (by omega)
  by_cases h3584 : j<3840
  · exact sliceWord _ _ _ _ s10_14 (by omega) (by omega)
  by_cases h3840 : j<4096
  · exact sliceWord _ _ _ _ s10_15 (by omega) (by omega)
  by_cases h4096 : j<4352
  · exact sliceWord _ _ _ _ s10_16 (by omega) (by omega)
  by_cases h4352 : j<4608
  · exact sliceWord _ _ _ _ s10_17 (by omega) (by omega)
  by_cases h4608 : j<4864
  · exact sliceWord _ _ _ _ s10_18 (by omega) (by omega)
  by_cases h4864 : j<5120
  · exact sliceWord _ _ _ _ s10_19 (by omega) (by omega)
  by_cases h5120 : j<5376
  · exact sliceWord _ _ _ _ s10_20 (by omega) (by omega)
  by_cases h5376 : j<5632
  · exact sliceWord _ _ _ _ s10_21 (by omega) (by omega)
  by_cases h5632 : j<5888
  · exact sliceWord _ _ _ _ s10_22 (by omega) (by omega)
  exact sliceWord _ _ _ _ s10_23 (by omega) (by omega)
private theorem stage9 (j : Nat) (h : j<3072) : wordOk 9 j := by
  by_cases h0 : j<256
  · exact sliceWord _ _ _ _ s9_0 (by omega) (by omega)
  by_cases h256 : j<512
  · exact sliceWord _ _ _ _ s9_1 (by omega) (by omega)
  by_cases h512 : j<768
  · exact sliceWord _ _ _ _ s9_2 (by omega) (by omega)
  by_cases h768 : j<1024
  · exact sliceWord _ _ _ _ s9_3 (by omega) (by omega)
  by_cases h1024 : j<1280
  · exact sliceWord _ _ _ _ s9_4 (by omega) (by omega)
  by_cases h1280 : j<1536
  · exact sliceWord _ _ _ _ s9_5 (by omega) (by omega)
  by_cases h1536 : j<1792
  · exact sliceWord _ _ _ _ s9_6 (by omega) (by omega)
  by_cases h1792 : j<2048
  · exact sliceWord _ _ _ _ s9_7 (by omega) (by omega)
  by_cases h2048 : j<2304
  · exact sliceWord _ _ _ _ s9_8 (by omega) (by omega)
  by_cases h2304 : j<2560
  · exact sliceWord _ _ _ _ s9_9 (by omega) (by omega)
  by_cases h2560 : j<2816
  · exact sliceWord _ _ _ _ s9_10 (by omega) (by omega)
  exact sliceWord _ _ _ _ s9_11 (by omega) (by omega)
private theorem stage8 (j : Nat) (h : j<1536) : wordOk 8 j := by
  by_cases h0 : j<256
  · exact sliceWord _ _ _ _ s8_0 (by omega) (by omega)
  by_cases h256 : j<512
  · exact sliceWord _ _ _ _ s8_1 (by omega) (by omega)
  by_cases h512 : j<768
  · exact sliceWord _ _ _ _ s8_2 (by omega) (by omega)
  by_cases h768 : j<1024
  · exact sliceWord _ _ _ _ s8_3 (by omega) (by omega)
  by_cases h1024 : j<1280
  · exact sliceWord _ _ _ _ s8_4 (by omega) (by omega)
  exact sliceWord _ _ _ _ s8_5 (by omega) (by omega)
private theorem stage7 (j : Nat) (h : j<768) : wordOk 7 j := by
  by_cases h0 : j<256
  · exact sliceWord _ _ _ _ s7_0 (by omega) (by omega)
  by_cases h256 : j<512
  · exact sliceWord _ _ _ _ s7_1 (by omega) (by omega)
  exact sliceWord _ _ _ _ s7_2 (by omega) (by omega)
private theorem stage6 (j : Nat) (h : j<384) : wordOk 6 j := by
  by_cases h0 : j<256
  · exact sliceWord _ _ _ _ s6_0 (by omega) (by omega)
  exact sliceWord _ _ _ _ s6_1 (by omega) (by omega)
private theorem stage5 (j : Nat) (h : j<192) : wordOk 5 j := by
  exact sliceWord _ _ _ _ s5_0 (by omega) (by omega)
private theorem stage4 (j : Nat) (h : j<96) : wordOk 4 j := by
  exact sliceWord _ _ _ _ s4_0 (by omega) (by omega)
private theorem stage3 (j : Nat) (h : j<48) : wordOk 3 j := by
  exact sliceWord _ _ _ _ s3_0 (by omega) (by omega)
private theorem stage2 (j : Nat) (h : j<24) : wordOk 2 j := by
  exact sliceWord _ _ _ _ s2_0 (by omega) (by omega)
private theorem stage1 (j : Nat) (h : j<12) : wordOk 1 j := by
  exact sliceWord _ _ _ _ s1_0 (by omega) (by omega)
private theorem stage0 (j : Nat) (h : j<6) : wordOk 0 j := by
  exact sliceWord _ _ _ _ s0_0 (by omega) (by omega)

theorem body_sites (d : Fin 16) (j : Nat) (hj : j<6*width d.val) : wordOk d.val j := by
  have hd:=d.isLt
  generalize d.val=n at *
  interval_cases n
  · exact stage0 j hj
  · exact stage1 j hj
  · exact stage2 j hj
  · exact stage3 j hj
  · exact stage4 j hj
  · exact stage5 j hj
  · exact stage6 j hj
  · exact stage7 j hj
  · exact stage8 j hj
  · exact stage9 j hj
  · exact stage10 j hj
  · exact stage11 j hj
  · exact stage12 j hj
  · exact stage13 j hj
  · exact stage14 j hj
  · exact stage15 j hj

theorem setup_regs (s : MachineState) (d : Fin 16) :
    let t := (setup d.val).foldl execInstrBr s
    t.getReg .x10 = BitVec.ofNat 64 (4294971424+64*count d.val) ∧
    t.getReg .x12 = BitVec.ofNat 64 (4294971424+32*count d.val) ∧
    t.getReg .x20 = BitVec.ofNat 64 (groups d.val) ∧ t.mem=s.mem := by
  have hd := d.isLt
  generalize d.val=n at *
  interval_cases n <;> simp [setup,execInstrBr,TwoPermutationPrototype.Opening.getReg_setReg,MachineState.getReg_setPC, count,groups,width,signExtend12,show s.getReg .x0=0 from rfl] <;> rfl

end CommitGolfCandidate.W64.Upper
