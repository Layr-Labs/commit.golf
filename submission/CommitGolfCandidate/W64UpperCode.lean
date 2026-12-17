import CommitGolfCandidate.W64CommonCode
import CommitGolfCandidate.GroupOpenSetup

namespace CommitGolfCandidate.W64.Upper
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 TwoPermutationPrototype.RV64
open TwoPermutationPrototype.Grouped (wordPC)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 900000
attribute [local irreducible] ArtifactEncoding.decode

def setup : Nat → List Instr
  | 15 => [.LUI .x12 256, .ADD .x10 .x12 .x12, .ADD .x12 .x9 .x12, .ADD .x10 .x9 .x10, .ADDI .x20 .x0 8]
  | 14 => [.LUI .x12 128, .ADD .x10 .x12 .x12, .ADD .x12 .x9 .x12, .ADD .x10 .x9 .x10, .ADDI .x20 .x0 8]
  | 13 => [.LUI .x12 64, .ADD .x10 .x12 .x12, .ADD .x12 .x9 .x12, .ADD .x10 .x9 .x10, .ADDI .x20 .x0 8]
  | 12 => [.LUI .x12 32, .ADD .x10 .x12 .x12, .ADD .x12 .x9 .x12, .ADD .x10 .x9 .x10, .ADDI .x20 .x0 4]
  | 11 => [.LUI .x12 16, .ADD .x10 .x12 .x12, .ADD .x12 .x9 .x12, .ADD .x10 .x9 .x10, .ADDI .x20 .x0 2]
  | 10 => [.LUI .x12 8, .ADD .x10 .x12 .x12, .ADD .x12 .x9 .x12, .ADD .x10 .x9 .x10]
  | 9 => [.LUI .x12 4, .ADD .x10 .x12 .x12, .ADD .x12 .x9 .x12, .ADD .x10 .x9 .x10]
  | 8 => [.LUI .x12 2, .ADD .x10 .x12 .x12, .ADD .x12 .x9 .x12, .ADD .x10 .x9 .x10]
  | 7 => [.LUI .x12 1, .ADD .x10 .x12 .x12, .ADD .x12 .x9 .x12, .ADD .x10 .x9 .x10]
  | 6 => [.LUI .x10 1, .SRLI .x12 .x10 1, .ADD .x12 .x9 .x12, .ADD .x10 .x9 .x10]
  | 5 => [.ADDI .x12 .x9 1024, .ADDI .x10 .x12 1024]
  | 4 => [.ADDI .x12 .x9 512, .ADDI .x10 .x9 1024]
  | 3 => [.ADDI .x12 .x9 256, .ADDI .x10 .x9 512]
  | 2 => [.ADDI .x12 .x9 128, .ADDI .x10 .x9 256]
  | 1 => [.ADDI .x12 .x9 64, .ADDI .x10 .x9 128]
  | 0 => [.ADDI .x12 .x9 32, .ADDI .x10 .x9 64]
  | _ => []

def start : Nat → Nat
  | 15 => 193667
  | 14 => 218251
  | 13 => 230547
  | 12 => 236699
  | 11 => 242851
  | 10 => 249003
  | 9 => 255151
  | 8 => 258227
  | 7 => 259767
  | 6 => 260539
  | 5 => 260927
  | 4 => 261121
  | 3 => 261219
  | 2 => 261269
  | 1 => 261295
  | 0 => 261309
  | _ => 0

def count (d : Nat) := 2^d
def width (d : Nat) := if d=15 then 4096 else if d=14 then 2048 else min 1024 (count d)
def groups (d : Nat) := count d / width d
def head (d : Nat) := start d+(setup d).length
def backImm (d : Nat) : BitVec 21 := BitVec.ofNat 21 (2097152 - 4*(6*width d+2))

def body : List Instr := [.ECALL,.LHU .x31 .x12 28,.AND .x31 .x31 .x6,.SW .x12 .x31 28,
    .ADDI .x10 .x10 64,.ADDI .x12 .x12 32]
def edge (d : Nat) : List Instr := [.ADDI .x20 .x20 4095,.BEQ .x20 .x0 8,.JAL .x0 (backImm d)]

def raw (i : Nat) := if h : i < 261375 then Artifact.commitCode.get 32 ⟨i,h⟩ else 0

def testedSetup (d : Nat) := (List.range (setup d).length).all fun j =>
  Manifest.decodeBase (raw (start d+j)) == some ((setup d)[j]?.getD .EBREAK)
def testedEdge (d : Nat) := groups d ≤ 1 ∨ ∀ j : Fin 3,
  Manifest.decodeBase (raw (head d+6*width d+j.val)) = some ((edge d)[j.val]?.getD .EBREAK)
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
private theorem s15_24 : checkSlice 15 6144 256=true := by decide +kernel
private theorem s15_25 : checkSlice 15 6400 256=true := by decide +kernel
private theorem s15_26 : checkSlice 15 6656 256=true := by decide +kernel
private theorem s15_27 : checkSlice 15 6912 256=true := by decide +kernel
private theorem s15_28 : checkSlice 15 7168 256=true := by decide +kernel
private theorem s15_29 : checkSlice 15 7424 256=true := by decide +kernel
private theorem s15_30 : checkSlice 15 7680 256=true := by decide +kernel
private theorem s15_31 : checkSlice 15 7936 256=true := by decide +kernel
private theorem s15_32 : checkSlice 15 8192 256=true := by decide +kernel
private theorem s15_33 : checkSlice 15 8448 256=true := by decide +kernel
private theorem s15_34 : checkSlice 15 8704 256=true := by decide +kernel
private theorem s15_35 : checkSlice 15 8960 256=true := by decide +kernel
private theorem s15_36 : checkSlice 15 9216 256=true := by decide +kernel
private theorem s15_37 : checkSlice 15 9472 256=true := by decide +kernel
private theorem s15_38 : checkSlice 15 9728 256=true := by decide +kernel
private theorem s15_39 : checkSlice 15 9984 256=true := by decide +kernel
private theorem s15_40 : checkSlice 15 10240 256=true := by decide +kernel
private theorem s15_41 : checkSlice 15 10496 256=true := by decide +kernel
private theorem s15_42 : checkSlice 15 10752 256=true := by decide +kernel
private theorem s15_43 : checkSlice 15 11008 256=true := by decide +kernel
private theorem s15_44 : checkSlice 15 11264 256=true := by decide +kernel
private theorem s15_45 : checkSlice 15 11520 256=true := by decide +kernel
private theorem s15_46 : checkSlice 15 11776 256=true := by decide +kernel
private theorem s15_47 : checkSlice 15 12032 256=true := by decide +kernel
private theorem s15_48 : checkSlice 15 12288 256=true := by decide +kernel
private theorem s15_49 : checkSlice 15 12544 256=true := by decide +kernel
private theorem s15_50 : checkSlice 15 12800 256=true := by decide +kernel
private theorem s15_51 : checkSlice 15 13056 256=true := by decide +kernel
private theorem s15_52 : checkSlice 15 13312 256=true := by decide +kernel
private theorem s15_53 : checkSlice 15 13568 256=true := by decide +kernel
private theorem s15_54 : checkSlice 15 13824 256=true := by decide +kernel
private theorem s15_55 : checkSlice 15 14080 256=true := by decide +kernel
private theorem s15_56 : checkSlice 15 14336 256=true := by decide +kernel
private theorem s15_57 : checkSlice 15 14592 256=true := by decide +kernel
private theorem s15_58 : checkSlice 15 14848 256=true := by decide +kernel
private theorem s15_59 : checkSlice 15 15104 256=true := by decide +kernel
private theorem s15_60 : checkSlice 15 15360 256=true := by decide +kernel
private theorem s15_61 : checkSlice 15 15616 256=true := by decide +kernel
private theorem s15_62 : checkSlice 15 15872 256=true := by decide +kernel
private theorem s15_63 : checkSlice 15 16128 256=true := by decide +kernel
private theorem s15_64 : checkSlice 15 16384 256=true := by decide +kernel
private theorem s15_65 : checkSlice 15 16640 256=true := by decide +kernel
private theorem s15_66 : checkSlice 15 16896 256=true := by decide +kernel
private theorem s15_67 : checkSlice 15 17152 256=true := by decide +kernel
private theorem s15_68 : checkSlice 15 17408 256=true := by decide +kernel
private theorem s15_69 : checkSlice 15 17664 256=true := by decide +kernel
private theorem s15_70 : checkSlice 15 17920 256=true := by decide +kernel
private theorem s15_71 : checkSlice 15 18176 256=true := by decide +kernel
private theorem s15_72 : checkSlice 15 18432 256=true := by decide +kernel
private theorem s15_73 : checkSlice 15 18688 256=true := by decide +kernel
private theorem s15_74 : checkSlice 15 18944 256=true := by decide +kernel
private theorem s15_75 : checkSlice 15 19200 256=true := by decide +kernel
private theorem s15_76 : checkSlice 15 19456 256=true := by decide +kernel
private theorem s15_77 : checkSlice 15 19712 256=true := by decide +kernel
private theorem s15_78 : checkSlice 15 19968 256=true := by decide +kernel
private theorem s15_79 : checkSlice 15 20224 256=true := by decide +kernel
private theorem s15_80 : checkSlice 15 20480 256=true := by decide +kernel
private theorem s15_81 : checkSlice 15 20736 256=true := by decide +kernel
private theorem s15_82 : checkSlice 15 20992 256=true := by decide +kernel
private theorem s15_83 : checkSlice 15 21248 256=true := by decide +kernel
private theorem s15_84 : checkSlice 15 21504 256=true := by decide +kernel
private theorem s15_85 : checkSlice 15 21760 256=true := by decide +kernel
private theorem s15_86 : checkSlice 15 22016 256=true := by decide +kernel
private theorem s15_87 : checkSlice 15 22272 256=true := by decide +kernel
private theorem s15_88 : checkSlice 15 22528 256=true := by decide +kernel
private theorem s15_89 : checkSlice 15 22784 256=true := by decide +kernel
private theorem s15_90 : checkSlice 15 23040 256=true := by decide +kernel
private theorem s15_91 : checkSlice 15 23296 256=true := by decide +kernel
private theorem s15_92 : checkSlice 15 23552 256=true := by decide +kernel
private theorem s15_93 : checkSlice 15 23808 256=true := by decide +kernel
private theorem s15_94 : checkSlice 15 24064 256=true := by decide +kernel
private theorem s15_95 : checkSlice 15 24320 256=true := by decide +kernel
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
private theorem s14_24 : checkSlice 14 6144 256=true := by decide +kernel
private theorem s14_25 : checkSlice 14 6400 256=true := by decide +kernel
private theorem s14_26 : checkSlice 14 6656 256=true := by decide +kernel
private theorem s14_27 : checkSlice 14 6912 256=true := by decide +kernel
private theorem s14_28 : checkSlice 14 7168 256=true := by decide +kernel
private theorem s14_29 : checkSlice 14 7424 256=true := by decide +kernel
private theorem s14_30 : checkSlice 14 7680 256=true := by decide +kernel
private theorem s14_31 : checkSlice 14 7936 256=true := by decide +kernel
private theorem s14_32 : checkSlice 14 8192 256=true := by decide +kernel
private theorem s14_33 : checkSlice 14 8448 256=true := by decide +kernel
private theorem s14_34 : checkSlice 14 8704 256=true := by decide +kernel
private theorem s14_35 : checkSlice 14 8960 256=true := by decide +kernel
private theorem s14_36 : checkSlice 14 9216 256=true := by decide +kernel
private theorem s14_37 : checkSlice 14 9472 256=true := by decide +kernel
private theorem s14_38 : checkSlice 14 9728 256=true := by decide +kernel
private theorem s14_39 : checkSlice 14 9984 256=true := by decide +kernel
private theorem s14_40 : checkSlice 14 10240 256=true := by decide +kernel
private theorem s14_41 : checkSlice 14 10496 256=true := by decide +kernel
private theorem s14_42 : checkSlice 14 10752 256=true := by decide +kernel
private theorem s14_43 : checkSlice 14 11008 256=true := by decide +kernel
private theorem s14_44 : checkSlice 14 11264 256=true := by decide +kernel
private theorem s14_45 : checkSlice 14 11520 256=true := by decide +kernel
private theorem s14_46 : checkSlice 14 11776 256=true := by decide +kernel
private theorem s14_47 : checkSlice 14 12032 256=true := by decide +kernel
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

private def wordOk (d j : Nat) : Prop := raw (head d + j) = pattern j

private theorem sliceWord (d first len j : Nat) (ok : checkSlice d first len=true)
    (lo : first ≤ j) (hi : j < first+len) : wordOk d j := by
  simp only [checkSlice,List.all_eq_true,beq_iff_eq] at ok
  have hit := ok (j-first) (List.mem_range.mpr (by omega))
  simpa only [wordOk,show first+(j-first)=j by omega] using hit

private theorem stage15 (j : Nat) (h : j<24576) : wordOk 15 j := by
  by_cases h_12288 : j<12288
  · by_cases h_6144 : j<6144
    · by_cases h_3072 : j<3072
      · by_cases h_1536 : j<1536
        · by_cases h_768 : j<768
          · by_cases h_256 : j<256
            · exact sliceWord _ _ _ _ s15_0 (by omega) (by omega)
            · by_cases h_512 : j<512
              · exact sliceWord _ _ _ _ s15_1 (by omega) (by omega)
              · exact sliceWord _ _ _ _ s15_2 (by omega) (by omega)
          · by_cases h_1024 : j<1024
            · exact sliceWord _ _ _ _ s15_3 (by omega) (by omega)
            · by_cases h_1280 : j<1280
              · exact sliceWord _ _ _ _ s15_4 (by omega) (by omega)
              · exact sliceWord _ _ _ _ s15_5 (by omega) (by omega)
        · by_cases h_2304 : j<2304
          · by_cases h_1792 : j<1792
            · exact sliceWord _ _ _ _ s15_6 (by omega) (by omega)
            · by_cases h_2048 : j<2048
              · exact sliceWord _ _ _ _ s15_7 (by omega) (by omega)
              · exact sliceWord _ _ _ _ s15_8 (by omega) (by omega)
          · by_cases h_2560 : j<2560
            · exact sliceWord _ _ _ _ s15_9 (by omega) (by omega)
            · by_cases h_2816 : j<2816
              · exact sliceWord _ _ _ _ s15_10 (by omega) (by omega)
              · exact sliceWord _ _ _ _ s15_11 (by omega) (by omega)
      · by_cases h_4608 : j<4608
        · by_cases h_3840 : j<3840
          · by_cases h_3328 : j<3328
            · exact sliceWord _ _ _ _ s15_12 (by omega) (by omega)
            · by_cases h_3584 : j<3584
              · exact sliceWord _ _ _ _ s15_13 (by omega) (by omega)
              · exact sliceWord _ _ _ _ s15_14 (by omega) (by omega)
          · by_cases h_4096 : j<4096
            · exact sliceWord _ _ _ _ s15_15 (by omega) (by omega)
            · by_cases h_4352 : j<4352
              · exact sliceWord _ _ _ _ s15_16 (by omega) (by omega)
              · exact sliceWord _ _ _ _ s15_17 (by omega) (by omega)
        · by_cases h_5376 : j<5376
          · by_cases h_4864 : j<4864
            · exact sliceWord _ _ _ _ s15_18 (by omega) (by omega)
            · by_cases h_5120 : j<5120
              · exact sliceWord _ _ _ _ s15_19 (by omega) (by omega)
              · exact sliceWord _ _ _ _ s15_20 (by omega) (by omega)
          · by_cases h_5632 : j<5632
            · exact sliceWord _ _ _ _ s15_21 (by omega) (by omega)
            · by_cases h_5888 : j<5888
              · exact sliceWord _ _ _ _ s15_22 (by omega) (by omega)
              · exact sliceWord _ _ _ _ s15_23 (by omega) (by omega)
    · by_cases h_9216 : j<9216
      · by_cases h_7680 : j<7680
        · by_cases h_6912 : j<6912
          · by_cases h_6400 : j<6400
            · exact sliceWord _ _ _ _ s15_24 (by omega) (by omega)
            · by_cases h_6656 : j<6656
              · exact sliceWord _ _ _ _ s15_25 (by omega) (by omega)
              · exact sliceWord _ _ _ _ s15_26 (by omega) (by omega)
          · by_cases h_7168 : j<7168
            · exact sliceWord _ _ _ _ s15_27 (by omega) (by omega)
            · by_cases h_7424 : j<7424
              · exact sliceWord _ _ _ _ s15_28 (by omega) (by omega)
              · exact sliceWord _ _ _ _ s15_29 (by omega) (by omega)
        · by_cases h_8448 : j<8448
          · by_cases h_7936 : j<7936
            · exact sliceWord _ _ _ _ s15_30 (by omega) (by omega)
            · by_cases h_8192 : j<8192
              · exact sliceWord _ _ _ _ s15_31 (by omega) (by omega)
              · exact sliceWord _ _ _ _ s15_32 (by omega) (by omega)
          · by_cases h_8704 : j<8704
            · exact sliceWord _ _ _ _ s15_33 (by omega) (by omega)
            · by_cases h_8960 : j<8960
              · exact sliceWord _ _ _ _ s15_34 (by omega) (by omega)
              · exact sliceWord _ _ _ _ s15_35 (by omega) (by omega)
      · by_cases h_10752 : j<10752
        · by_cases h_9984 : j<9984
          · by_cases h_9472 : j<9472
            · exact sliceWord _ _ _ _ s15_36 (by omega) (by omega)
            · by_cases h_9728 : j<9728
              · exact sliceWord _ _ _ _ s15_37 (by omega) (by omega)
              · exact sliceWord _ _ _ _ s15_38 (by omega) (by omega)
          · by_cases h_10240 : j<10240
            · exact sliceWord _ _ _ _ s15_39 (by omega) (by omega)
            · by_cases h_10496 : j<10496
              · exact sliceWord _ _ _ _ s15_40 (by omega) (by omega)
              · exact sliceWord _ _ _ _ s15_41 (by omega) (by omega)
        · by_cases h_11520 : j<11520
          · by_cases h_11008 : j<11008
            · exact sliceWord _ _ _ _ s15_42 (by omega) (by omega)
            · by_cases h_11264 : j<11264
              · exact sliceWord _ _ _ _ s15_43 (by omega) (by omega)
              · exact sliceWord _ _ _ _ s15_44 (by omega) (by omega)
          · by_cases h_11776 : j<11776
            · exact sliceWord _ _ _ _ s15_45 (by omega) (by omega)
            · by_cases h_12032 : j<12032
              · exact sliceWord _ _ _ _ s15_46 (by omega) (by omega)
              · exact sliceWord _ _ _ _ s15_47 (by omega) (by omega)
  · by_cases h_18432 : j<18432
    · by_cases h_15360 : j<15360
      · by_cases h_13824 : j<13824
        · by_cases h_13056 : j<13056
          · by_cases h_12544 : j<12544
            · exact sliceWord _ _ _ _ s15_48 (by omega) (by omega)
            · by_cases h_12800 : j<12800
              · exact sliceWord _ _ _ _ s15_49 (by omega) (by omega)
              · exact sliceWord _ _ _ _ s15_50 (by omega) (by omega)
          · by_cases h_13312 : j<13312
            · exact sliceWord _ _ _ _ s15_51 (by omega) (by omega)
            · by_cases h_13568 : j<13568
              · exact sliceWord _ _ _ _ s15_52 (by omega) (by omega)
              · exact sliceWord _ _ _ _ s15_53 (by omega) (by omega)
        · by_cases h_14592 : j<14592
          · by_cases h_14080 : j<14080
            · exact sliceWord _ _ _ _ s15_54 (by omega) (by omega)
            · by_cases h_14336 : j<14336
              · exact sliceWord _ _ _ _ s15_55 (by omega) (by omega)
              · exact sliceWord _ _ _ _ s15_56 (by omega) (by omega)
          · by_cases h_14848 : j<14848
            · exact sliceWord _ _ _ _ s15_57 (by omega) (by omega)
            · by_cases h_15104 : j<15104
              · exact sliceWord _ _ _ _ s15_58 (by omega) (by omega)
              · exact sliceWord _ _ _ _ s15_59 (by omega) (by omega)
      · by_cases h_16896 : j<16896
        · by_cases h_16128 : j<16128
          · by_cases h_15616 : j<15616
            · exact sliceWord _ _ _ _ s15_60 (by omega) (by omega)
            · by_cases h_15872 : j<15872
              · exact sliceWord _ _ _ _ s15_61 (by omega) (by omega)
              · exact sliceWord _ _ _ _ s15_62 (by omega) (by omega)
          · by_cases h_16384 : j<16384
            · exact sliceWord _ _ _ _ s15_63 (by omega) (by omega)
            · by_cases h_16640 : j<16640
              · exact sliceWord _ _ _ _ s15_64 (by omega) (by omega)
              · exact sliceWord _ _ _ _ s15_65 (by omega) (by omega)
        · by_cases h_17664 : j<17664
          · by_cases h_17152 : j<17152
            · exact sliceWord _ _ _ _ s15_66 (by omega) (by omega)
            · by_cases h_17408 : j<17408
              · exact sliceWord _ _ _ _ s15_67 (by omega) (by omega)
              · exact sliceWord _ _ _ _ s15_68 (by omega) (by omega)
          · by_cases h_17920 : j<17920
            · exact sliceWord _ _ _ _ s15_69 (by omega) (by omega)
            · by_cases h_18176 : j<18176
              · exact sliceWord _ _ _ _ s15_70 (by omega) (by omega)
              · exact sliceWord _ _ _ _ s15_71 (by omega) (by omega)
    · by_cases h_21504 : j<21504
      · by_cases h_19968 : j<19968
        · by_cases h_19200 : j<19200
          · by_cases h_18688 : j<18688
            · exact sliceWord _ _ _ _ s15_72 (by omega) (by omega)
            · by_cases h_18944 : j<18944
              · exact sliceWord _ _ _ _ s15_73 (by omega) (by omega)
              · exact sliceWord _ _ _ _ s15_74 (by omega) (by omega)
          · by_cases h_19456 : j<19456
            · exact sliceWord _ _ _ _ s15_75 (by omega) (by omega)
            · by_cases h_19712 : j<19712
              · exact sliceWord _ _ _ _ s15_76 (by omega) (by omega)
              · exact sliceWord _ _ _ _ s15_77 (by omega) (by omega)
        · by_cases h_20736 : j<20736
          · by_cases h_20224 : j<20224
            · exact sliceWord _ _ _ _ s15_78 (by omega) (by omega)
            · by_cases h_20480 : j<20480
              · exact sliceWord _ _ _ _ s15_79 (by omega) (by omega)
              · exact sliceWord _ _ _ _ s15_80 (by omega) (by omega)
          · by_cases h_20992 : j<20992
            · exact sliceWord _ _ _ _ s15_81 (by omega) (by omega)
            · by_cases h_21248 : j<21248
              · exact sliceWord _ _ _ _ s15_82 (by omega) (by omega)
              · exact sliceWord _ _ _ _ s15_83 (by omega) (by omega)
      · by_cases h_23040 : j<23040
        · by_cases h_22272 : j<22272
          · by_cases h_21760 : j<21760
            · exact sliceWord _ _ _ _ s15_84 (by omega) (by omega)
            · by_cases h_22016 : j<22016
              · exact sliceWord _ _ _ _ s15_85 (by omega) (by omega)
              · exact sliceWord _ _ _ _ s15_86 (by omega) (by omega)
          · by_cases h_22528 : j<22528
            · exact sliceWord _ _ _ _ s15_87 (by omega) (by omega)
            · by_cases h_22784 : j<22784
              · exact sliceWord _ _ _ _ s15_88 (by omega) (by omega)
              · exact sliceWord _ _ _ _ s15_89 (by omega) (by omega)
        · by_cases h_23808 : j<23808
          · by_cases h_23296 : j<23296
            · exact sliceWord _ _ _ _ s15_90 (by omega) (by omega)
            · by_cases h_23552 : j<23552
              · exact sliceWord _ _ _ _ s15_91 (by omega) (by omega)
              · exact sliceWord _ _ _ _ s15_92 (by omega) (by omega)
          · by_cases h_24064 : j<24064
            · exact sliceWord _ _ _ _ s15_93 (by omega) (by omega)
            · by_cases h_24320 : j<24320
              · exact sliceWord _ _ _ _ s15_94 (by omega) (by omega)
              · exact sliceWord _ _ _ _ s15_95 (by omega) (by omega)
private theorem stage14 (j : Nat) (h : j<12288) : wordOk 14 j := by
  by_cases h_6144 : j<6144
  · by_cases h_3072 : j<3072
    · by_cases h_1536 : j<1536
      · by_cases h_768 : j<768
        · by_cases h_256 : j<256
          · exact sliceWord _ _ _ _ s14_0 (by omega) (by omega)
          · by_cases h_512 : j<512
            · exact sliceWord _ _ _ _ s14_1 (by omega) (by omega)
            · exact sliceWord _ _ _ _ s14_2 (by omega) (by omega)
        · by_cases h_1024 : j<1024
          · exact sliceWord _ _ _ _ s14_3 (by omega) (by omega)
          · by_cases h_1280 : j<1280
            · exact sliceWord _ _ _ _ s14_4 (by omega) (by omega)
            · exact sliceWord _ _ _ _ s14_5 (by omega) (by omega)
      · by_cases h_2304 : j<2304
        · by_cases h_1792 : j<1792
          · exact sliceWord _ _ _ _ s14_6 (by omega) (by omega)
          · by_cases h_2048 : j<2048
            · exact sliceWord _ _ _ _ s14_7 (by omega) (by omega)
            · exact sliceWord _ _ _ _ s14_8 (by omega) (by omega)
        · by_cases h_2560 : j<2560
          · exact sliceWord _ _ _ _ s14_9 (by omega) (by omega)
          · by_cases h_2816 : j<2816
            · exact sliceWord _ _ _ _ s14_10 (by omega) (by omega)
            · exact sliceWord _ _ _ _ s14_11 (by omega) (by omega)
    · by_cases h_4608 : j<4608
      · by_cases h_3840 : j<3840
        · by_cases h_3328 : j<3328
          · exact sliceWord _ _ _ _ s14_12 (by omega) (by omega)
          · by_cases h_3584 : j<3584
            · exact sliceWord _ _ _ _ s14_13 (by omega) (by omega)
            · exact sliceWord _ _ _ _ s14_14 (by omega) (by omega)
        · by_cases h_4096 : j<4096
          · exact sliceWord _ _ _ _ s14_15 (by omega) (by omega)
          · by_cases h_4352 : j<4352
            · exact sliceWord _ _ _ _ s14_16 (by omega) (by omega)
            · exact sliceWord _ _ _ _ s14_17 (by omega) (by omega)
      · by_cases h_5376 : j<5376
        · by_cases h_4864 : j<4864
          · exact sliceWord _ _ _ _ s14_18 (by omega) (by omega)
          · by_cases h_5120 : j<5120
            · exact sliceWord _ _ _ _ s14_19 (by omega) (by omega)
            · exact sliceWord _ _ _ _ s14_20 (by omega) (by omega)
        · by_cases h_5632 : j<5632
          · exact sliceWord _ _ _ _ s14_21 (by omega) (by omega)
          · by_cases h_5888 : j<5888
            · exact sliceWord _ _ _ _ s14_22 (by omega) (by omega)
            · exact sliceWord _ _ _ _ s14_23 (by omega) (by omega)
  · by_cases h_9216 : j<9216
    · by_cases h_7680 : j<7680
      · by_cases h_6912 : j<6912
        · by_cases h_6400 : j<6400
          · exact sliceWord _ _ _ _ s14_24 (by omega) (by omega)
          · by_cases h_6656 : j<6656
            · exact sliceWord _ _ _ _ s14_25 (by omega) (by omega)
            · exact sliceWord _ _ _ _ s14_26 (by omega) (by omega)
        · by_cases h_7168 : j<7168
          · exact sliceWord _ _ _ _ s14_27 (by omega) (by omega)
          · by_cases h_7424 : j<7424
            · exact sliceWord _ _ _ _ s14_28 (by omega) (by omega)
            · exact sliceWord _ _ _ _ s14_29 (by omega) (by omega)
      · by_cases h_8448 : j<8448
        · by_cases h_7936 : j<7936
          · exact sliceWord _ _ _ _ s14_30 (by omega) (by omega)
          · by_cases h_8192 : j<8192
            · exact sliceWord _ _ _ _ s14_31 (by omega) (by omega)
            · exact sliceWord _ _ _ _ s14_32 (by omega) (by omega)
        · by_cases h_8704 : j<8704
          · exact sliceWord _ _ _ _ s14_33 (by omega) (by omega)
          · by_cases h_8960 : j<8960
            · exact sliceWord _ _ _ _ s14_34 (by omega) (by omega)
            · exact sliceWord _ _ _ _ s14_35 (by omega) (by omega)
    · by_cases h_10752 : j<10752
      · by_cases h_9984 : j<9984
        · by_cases h_9472 : j<9472
          · exact sliceWord _ _ _ _ s14_36 (by omega) (by omega)
          · by_cases h_9728 : j<9728
            · exact sliceWord _ _ _ _ s14_37 (by omega) (by omega)
            · exact sliceWord _ _ _ _ s14_38 (by omega) (by omega)
        · by_cases h_10240 : j<10240
          · exact sliceWord _ _ _ _ s14_39 (by omega) (by omega)
          · by_cases h_10496 : j<10496
            · exact sliceWord _ _ _ _ s14_40 (by omega) (by omega)
            · exact sliceWord _ _ _ _ s14_41 (by omega) (by omega)
      · by_cases h_11520 : j<11520
        · by_cases h_11008 : j<11008
          · exact sliceWord _ _ _ _ s14_42 (by omega) (by omega)
          · by_cases h_11264 : j<11264
            · exact sliceWord _ _ _ _ s14_43 (by omega) (by omega)
            · exact sliceWord _ _ _ _ s14_44 (by omega) (by omega)
        · by_cases h_11776 : j<11776
          · exact sliceWord _ _ _ _ s14_45 (by omega) (by omega)
          · by_cases h_12032 : j<12032
            · exact sliceWord _ _ _ _ s14_46 (by omega) (by omega)
            · exact sliceWord _ _ _ _ s14_47 (by omega) (by omega)
private theorem stage13 (j : Nat) (h : j<6144) : wordOk 13 j := by
  by_cases h_3072 : j<3072
  · by_cases h_1536 : j<1536
    · by_cases h_768 : j<768
      · by_cases h_256 : j<256
        · exact sliceWord _ _ _ _ s13_0 (by omega) (by omega)
        · by_cases h_512 : j<512
          · exact sliceWord _ _ _ _ s13_1 (by omega) (by omega)
          · exact sliceWord _ _ _ _ s13_2 (by omega) (by omega)
      · by_cases h_1024 : j<1024
        · exact sliceWord _ _ _ _ s13_3 (by omega) (by omega)
        · by_cases h_1280 : j<1280
          · exact sliceWord _ _ _ _ s13_4 (by omega) (by omega)
          · exact sliceWord _ _ _ _ s13_5 (by omega) (by omega)
    · by_cases h_2304 : j<2304
      · by_cases h_1792 : j<1792
        · exact sliceWord _ _ _ _ s13_6 (by omega) (by omega)
        · by_cases h_2048 : j<2048
          · exact sliceWord _ _ _ _ s13_7 (by omega) (by omega)
          · exact sliceWord _ _ _ _ s13_8 (by omega) (by omega)
      · by_cases h_2560 : j<2560
        · exact sliceWord _ _ _ _ s13_9 (by omega) (by omega)
        · by_cases h_2816 : j<2816
          · exact sliceWord _ _ _ _ s13_10 (by omega) (by omega)
          · exact sliceWord _ _ _ _ s13_11 (by omega) (by omega)
  · by_cases h_4608 : j<4608
    · by_cases h_3840 : j<3840
      · by_cases h_3328 : j<3328
        · exact sliceWord _ _ _ _ s13_12 (by omega) (by omega)
        · by_cases h_3584 : j<3584
          · exact sliceWord _ _ _ _ s13_13 (by omega) (by omega)
          · exact sliceWord _ _ _ _ s13_14 (by omega) (by omega)
      · by_cases h_4096 : j<4096
        · exact sliceWord _ _ _ _ s13_15 (by omega) (by omega)
        · by_cases h_4352 : j<4352
          · exact sliceWord _ _ _ _ s13_16 (by omega) (by omega)
          · exact sliceWord _ _ _ _ s13_17 (by omega) (by omega)
    · by_cases h_5376 : j<5376
      · by_cases h_4864 : j<4864
        · exact sliceWord _ _ _ _ s13_18 (by omega) (by omega)
        · by_cases h_5120 : j<5120
          · exact sliceWord _ _ _ _ s13_19 (by omega) (by omega)
          · exact sliceWord _ _ _ _ s13_20 (by omega) (by omega)
      · by_cases h_5632 : j<5632
        · exact sliceWord _ _ _ _ s13_21 (by omega) (by omega)
        · by_cases h_5888 : j<5888
          · exact sliceWord _ _ _ _ s13_22 (by omega) (by omega)
          · exact sliceWord _ _ _ _ s13_23 (by omega) (by omega)
private theorem stage12 (j : Nat) (h : j<6144) : wordOk 12 j := by
  by_cases h_3072 : j<3072
  · by_cases h_1536 : j<1536
    · by_cases h_768 : j<768
      · by_cases h_256 : j<256
        · exact sliceWord _ _ _ _ s12_0 (by omega) (by omega)
        · by_cases h_512 : j<512
          · exact sliceWord _ _ _ _ s12_1 (by omega) (by omega)
          · exact sliceWord _ _ _ _ s12_2 (by omega) (by omega)
      · by_cases h_1024 : j<1024
        · exact sliceWord _ _ _ _ s12_3 (by omega) (by omega)
        · by_cases h_1280 : j<1280
          · exact sliceWord _ _ _ _ s12_4 (by omega) (by omega)
          · exact sliceWord _ _ _ _ s12_5 (by omega) (by omega)
    · by_cases h_2304 : j<2304
      · by_cases h_1792 : j<1792
        · exact sliceWord _ _ _ _ s12_6 (by omega) (by omega)
        · by_cases h_2048 : j<2048
          · exact sliceWord _ _ _ _ s12_7 (by omega) (by omega)
          · exact sliceWord _ _ _ _ s12_8 (by omega) (by omega)
      · by_cases h_2560 : j<2560
        · exact sliceWord _ _ _ _ s12_9 (by omega) (by omega)
        · by_cases h_2816 : j<2816
          · exact sliceWord _ _ _ _ s12_10 (by omega) (by omega)
          · exact sliceWord _ _ _ _ s12_11 (by omega) (by omega)
  · by_cases h_4608 : j<4608
    · by_cases h_3840 : j<3840
      · by_cases h_3328 : j<3328
        · exact sliceWord _ _ _ _ s12_12 (by omega) (by omega)
        · by_cases h_3584 : j<3584
          · exact sliceWord _ _ _ _ s12_13 (by omega) (by omega)
          · exact sliceWord _ _ _ _ s12_14 (by omega) (by omega)
      · by_cases h_4096 : j<4096
        · exact sliceWord _ _ _ _ s12_15 (by omega) (by omega)
        · by_cases h_4352 : j<4352
          · exact sliceWord _ _ _ _ s12_16 (by omega) (by omega)
          · exact sliceWord _ _ _ _ s12_17 (by omega) (by omega)
    · by_cases h_5376 : j<5376
      · by_cases h_4864 : j<4864
        · exact sliceWord _ _ _ _ s12_18 (by omega) (by omega)
        · by_cases h_5120 : j<5120
          · exact sliceWord _ _ _ _ s12_19 (by omega) (by omega)
          · exact sliceWord _ _ _ _ s12_20 (by omega) (by omega)
      · by_cases h_5632 : j<5632
        · exact sliceWord _ _ _ _ s12_21 (by omega) (by omega)
        · by_cases h_5888 : j<5888
          · exact sliceWord _ _ _ _ s12_22 (by omega) (by omega)
          · exact sliceWord _ _ _ _ s12_23 (by omega) (by omega)
private theorem stage11 (j : Nat) (h : j<6144) : wordOk 11 j := by
  by_cases h_3072 : j<3072
  · by_cases h_1536 : j<1536
    · by_cases h_768 : j<768
      · by_cases h_256 : j<256
        · exact sliceWord _ _ _ _ s11_0 (by omega) (by omega)
        · by_cases h_512 : j<512
          · exact sliceWord _ _ _ _ s11_1 (by omega) (by omega)
          · exact sliceWord _ _ _ _ s11_2 (by omega) (by omega)
      · by_cases h_1024 : j<1024
        · exact sliceWord _ _ _ _ s11_3 (by omega) (by omega)
        · by_cases h_1280 : j<1280
          · exact sliceWord _ _ _ _ s11_4 (by omega) (by omega)
          · exact sliceWord _ _ _ _ s11_5 (by omega) (by omega)
    · by_cases h_2304 : j<2304
      · by_cases h_1792 : j<1792
        · exact sliceWord _ _ _ _ s11_6 (by omega) (by omega)
        · by_cases h_2048 : j<2048
          · exact sliceWord _ _ _ _ s11_7 (by omega) (by omega)
          · exact sliceWord _ _ _ _ s11_8 (by omega) (by omega)
      · by_cases h_2560 : j<2560
        · exact sliceWord _ _ _ _ s11_9 (by omega) (by omega)
        · by_cases h_2816 : j<2816
          · exact sliceWord _ _ _ _ s11_10 (by omega) (by omega)
          · exact sliceWord _ _ _ _ s11_11 (by omega) (by omega)
  · by_cases h_4608 : j<4608
    · by_cases h_3840 : j<3840
      · by_cases h_3328 : j<3328
        · exact sliceWord _ _ _ _ s11_12 (by omega) (by omega)
        · by_cases h_3584 : j<3584
          · exact sliceWord _ _ _ _ s11_13 (by omega) (by omega)
          · exact sliceWord _ _ _ _ s11_14 (by omega) (by omega)
      · by_cases h_4096 : j<4096
        · exact sliceWord _ _ _ _ s11_15 (by omega) (by omega)
        · by_cases h_4352 : j<4352
          · exact sliceWord _ _ _ _ s11_16 (by omega) (by omega)
          · exact sliceWord _ _ _ _ s11_17 (by omega) (by omega)
    · by_cases h_5376 : j<5376
      · by_cases h_4864 : j<4864
        · exact sliceWord _ _ _ _ s11_18 (by omega) (by omega)
        · by_cases h_5120 : j<5120
          · exact sliceWord _ _ _ _ s11_19 (by omega) (by omega)
          · exact sliceWord _ _ _ _ s11_20 (by omega) (by omega)
      · by_cases h_5632 : j<5632
        · exact sliceWord _ _ _ _ s11_21 (by omega) (by omega)
        · by_cases h_5888 : j<5888
          · exact sliceWord _ _ _ _ s11_22 (by omega) (by omega)
          · exact sliceWord _ _ _ _ s11_23 (by omega) (by omega)
private theorem stage10 (j : Nat) (h : j<6144) : wordOk 10 j := by
  by_cases h_3072 : j<3072
  · by_cases h_1536 : j<1536
    · by_cases h_768 : j<768
      · by_cases h_256 : j<256
        · exact sliceWord _ _ _ _ s10_0 (by omega) (by omega)
        · by_cases h_512 : j<512
          · exact sliceWord _ _ _ _ s10_1 (by omega) (by omega)
          · exact sliceWord _ _ _ _ s10_2 (by omega) (by omega)
      · by_cases h_1024 : j<1024
        · exact sliceWord _ _ _ _ s10_3 (by omega) (by omega)
        · by_cases h_1280 : j<1280
          · exact sliceWord _ _ _ _ s10_4 (by omega) (by omega)
          · exact sliceWord _ _ _ _ s10_5 (by omega) (by omega)
    · by_cases h_2304 : j<2304
      · by_cases h_1792 : j<1792
        · exact sliceWord _ _ _ _ s10_6 (by omega) (by omega)
        · by_cases h_2048 : j<2048
          · exact sliceWord _ _ _ _ s10_7 (by omega) (by omega)
          · exact sliceWord _ _ _ _ s10_8 (by omega) (by omega)
      · by_cases h_2560 : j<2560
        · exact sliceWord _ _ _ _ s10_9 (by omega) (by omega)
        · by_cases h_2816 : j<2816
          · exact sliceWord _ _ _ _ s10_10 (by omega) (by omega)
          · exact sliceWord _ _ _ _ s10_11 (by omega) (by omega)
  · by_cases h_4608 : j<4608
    · by_cases h_3840 : j<3840
      · by_cases h_3328 : j<3328
        · exact sliceWord _ _ _ _ s10_12 (by omega) (by omega)
        · by_cases h_3584 : j<3584
          · exact sliceWord _ _ _ _ s10_13 (by omega) (by omega)
          · exact sliceWord _ _ _ _ s10_14 (by omega) (by omega)
      · by_cases h_4096 : j<4096
        · exact sliceWord _ _ _ _ s10_15 (by omega) (by omega)
        · by_cases h_4352 : j<4352
          · exact sliceWord _ _ _ _ s10_16 (by omega) (by omega)
          · exact sliceWord _ _ _ _ s10_17 (by omega) (by omega)
    · by_cases h_5376 : j<5376
      · by_cases h_4864 : j<4864
        · exact sliceWord _ _ _ _ s10_18 (by omega) (by omega)
        · by_cases h_5120 : j<5120
          · exact sliceWord _ _ _ _ s10_19 (by omega) (by omega)
          · exact sliceWord _ _ _ _ s10_20 (by omega) (by omega)
      · by_cases h_5632 : j<5632
        · exact sliceWord _ _ _ _ s10_21 (by omega) (by omega)
        · by_cases h_5888 : j<5888
          · exact sliceWord _ _ _ _ s10_22 (by omega) (by omega)
          · exact sliceWord _ _ _ _ s10_23 (by omega) (by omega)
private theorem stage9 (j : Nat) (h : j<3072) : wordOk 9 j := by
  by_cases h_1536 : j<1536
  · by_cases h_768 : j<768
    · by_cases h_256 : j<256
      · exact sliceWord _ _ _ _ s9_0 (by omega) (by omega)
      · by_cases h_512 : j<512
        · exact sliceWord _ _ _ _ s9_1 (by omega) (by omega)
        · exact sliceWord _ _ _ _ s9_2 (by omega) (by omega)
    · by_cases h_1024 : j<1024
      · exact sliceWord _ _ _ _ s9_3 (by omega) (by omega)
      · by_cases h_1280 : j<1280
        · exact sliceWord _ _ _ _ s9_4 (by omega) (by omega)
        · exact sliceWord _ _ _ _ s9_5 (by omega) (by omega)
  · by_cases h_2304 : j<2304
    · by_cases h_1792 : j<1792
      · exact sliceWord _ _ _ _ s9_6 (by omega) (by omega)
      · by_cases h_2048 : j<2048
        · exact sliceWord _ _ _ _ s9_7 (by omega) (by omega)
        · exact sliceWord _ _ _ _ s9_8 (by omega) (by omega)
    · by_cases h_2560 : j<2560
      · exact sliceWord _ _ _ _ s9_9 (by omega) (by omega)
      · by_cases h_2816 : j<2816
        · exact sliceWord _ _ _ _ s9_10 (by omega) (by omega)
        · exact sliceWord _ _ _ _ s9_11 (by omega) (by omega)
private theorem stage8 (j : Nat) (h : j<1536) : wordOk 8 j := by
  by_cases h_768 : j<768
  · by_cases h_256 : j<256
    · exact sliceWord _ _ _ _ s8_0 (by omega) (by omega)
    · by_cases h_512 : j<512
      · exact sliceWord _ _ _ _ s8_1 (by omega) (by omega)
      · exact sliceWord _ _ _ _ s8_2 (by omega) (by omega)
  · by_cases h_1024 : j<1024
    · exact sliceWord _ _ _ _ s8_3 (by omega) (by omega)
    · by_cases h_1280 : j<1280
      · exact sliceWord _ _ _ _ s8_4 (by omega) (by omega)
      · exact sliceWord _ _ _ _ s8_5 (by omega) (by omega)
private theorem stage7 (j : Nat) (h : j<768) : wordOk 7 j := by
  by_cases h_256 : j<256
  · exact sliceWord _ _ _ _ s7_0 (by omega) (by omega)
  · by_cases h_512 : j<512
    · exact sliceWord _ _ _ _ s7_1 (by omega) (by omega)
    · exact sliceWord _ _ _ _ s7_2 (by omega) (by omega)
private theorem stage6 (j : Nat) (h : j<384) : wordOk 6 j := by
  by_cases h_256 : j<256
  · exact sliceWord _ _ _ _ s6_0 (by omega) (by omega)
  · exact sliceWord _ _ _ _ s6_1 (by omega) (by omega)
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

theorem setup_regs (s : MachineState) (d : Fin 16) (heap : s.getReg .x9 = 4294971424) :
    let t := (setup d.val).foldl execInstrBr s
    t.getReg .x10 = BitVec.ofNat 64 (4294971424+64*count d.val) ∧
    t.getReg .x12 = BitVec.ofNat 64 (4294971424+32*count d.val) ∧
    (1 < groups d.val → t.getReg .x20 = BitVec.ofNat 64 (groups d.val)) ∧ t.mem=s.mem := by
  have hd := d.isLt
  generalize d.val=n at *
  interval_cases n <;> simp [setup,execInstrBr,TwoPermutationPrototype.Opening.getReg_setReg,MachineState.getReg_setPC,heap,count,groups,width,signExtend12,show s.getReg .x0=0 from rfl] <;> rfl

end CommitGolfCandidate.W64.Upper
