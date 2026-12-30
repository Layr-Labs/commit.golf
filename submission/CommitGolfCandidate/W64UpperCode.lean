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

def entryWord : Nat := 231322
def headWord : Nat := 235841
def exitWord : Nat := 262057
def uWidth : Nat := 4369
def uGroups : Nat := 15
def uTotal : Nat := 65535

def entryImm : BitVec 21 := BitVec.ofNat 21 (4 * (headWord - entryWord))
def backImm : BitVec 21 := BitVec.ofNat 21 (2097152 - 4 * (6 * uWidth + 1))

def body : List Instr := [.ECALL, .LHU .x31 .x12 28, .AND .x31 .x31 .x1, .SW .x12 .x31 28,
    .ADDI .x10 .x10 4032, .ADDI .x12 .x12 4064]
def edge : List Instr := [.BEQ .x10 .x9 8, .JAL .x0 backImm]

def raw (i : Nat) := if h : i < 262068 then Artifact.commitCode.get 32 ⟨i, h⟩ else 0

theorem entry_site : Manifest.decodeBase (raw entryWord) = some (.JAL .x0 entryImm) := by
  decide +kernel

theorem edge_site_0 : Manifest.decodeBase (raw (headWord + 6 * uWidth)) = some (.BEQ .x10 .x9 8) := by
  decide +kernel

theorem edge_site_1 : Manifest.decodeBase (raw (headWord + 6 * uWidth + 1)) = some (.JAL .x0 backImm) := by
  decide +kernel

private def pattern (i : Nat) : BitVec 32 := match i % 6 with
  | 0 => 0x73 | 1 => 0x01c65f83 | 2 => 0x001fffb3 | 3 => 0x01f62e23 | 4 => 0xfc050513 | _ => 0xfe060613

private def checkSlice (first len : Nat) := (List.range len).all fun j =>
  raw (headWord + (first + j)) == pattern (first + j)

private theorem u_0 : checkSlice 0 1024 = true := by decide +kernel
private theorem u_1 : checkSlice 1024 1024 = true := by decide +kernel
private theorem u_2 : checkSlice 2048 1024 = true := by decide +kernel
private theorem u_3 : checkSlice 3072 1024 = true := by decide +kernel
private theorem u_4 : checkSlice 4096 1024 = true := by decide +kernel
private theorem u_5 : checkSlice 5120 1024 = true := by decide +kernel
private theorem u_6 : checkSlice 6144 1024 = true := by decide +kernel
private theorem u_7 : checkSlice 7168 1024 = true := by decide +kernel
private theorem u_8 : checkSlice 8192 1024 = true := by decide +kernel
private theorem u_9 : checkSlice 9216 1024 = true := by decide +kernel
private theorem u_10 : checkSlice 10240 1024 = true := by decide +kernel
private theorem u_11 : checkSlice 11264 1024 = true := by decide +kernel
private theorem u_12 : checkSlice 12288 1024 = true := by decide +kernel
private theorem u_13 : checkSlice 13312 1024 = true := by decide +kernel
private theorem u_14 : checkSlice 14336 1024 = true := by decide +kernel
private theorem u_15 : checkSlice 15360 1024 = true := by decide +kernel
private theorem u_16 : checkSlice 16384 1024 = true := by decide +kernel
private theorem u_17 : checkSlice 17408 1024 = true := by decide +kernel
private theorem u_18 : checkSlice 18432 1024 = true := by decide +kernel
private theorem u_19 : checkSlice 19456 1024 = true := by decide +kernel
private theorem u_20 : checkSlice 20480 1024 = true := by decide +kernel
private theorem u_21 : checkSlice 21504 1024 = true := by decide +kernel
private theorem u_22 : checkSlice 22528 1024 = true := by decide +kernel
private theorem u_23 : checkSlice 23552 1024 = true := by decide +kernel
private theorem u_24 : checkSlice 24576 1024 = true := by decide +kernel
private theorem u_25 : checkSlice 25600 614 = true := by decide +kernel

def wordOk (j : Nat) : Prop := raw (headWord + j) = pattern j

private theorem sliceWord (first len j : Nat) (ok : checkSlice first len = true)
    (lo : first ≤ j) (hi : j < first + len) : wordOk j := by
  simp only [checkSlice, List.all_eq_true, beq_iff_eq] at ok
  have hit := ok (j - first) (List.mem_range.mpr (by omega))
  simpa only [wordOk, show first + (j - first) = j by omega] using hit

theorem body_sites (j : Nat) (hj : j < 6 * uWidth) : wordOk j := by
  have hlen : j < 26214 := by unfold uWidth at hj; omega
  by_cases h13 : j < 13312
  · by_cases h6 : j < 6144
    · by_cases h3 : j < 3072
      · by_cases h1 : j < 1024
        · exact sliceWord _ _ _ u_0 (by omega) (by omega)
        · by_cases h2 : j < 2048
          · exact sliceWord _ _ _ u_1 (by omega) (by omega)
          · exact sliceWord _ _ _ u_2 (by omega) (by omega)
      · by_cases h4 : j < 4096
        · exact sliceWord _ _ _ u_3 (by omega) (by omega)
        · by_cases h5 : j < 5120
          · exact sliceWord _ _ _ u_4 (by omega) (by omega)
          · exact sliceWord _ _ _ u_5 (by omega) (by omega)
    · by_cases h9 : j < 9216
      · by_cases h7 : j < 7168
        · exact sliceWord _ _ _ u_6 (by omega) (by omega)
        · by_cases h8 : j < 8192
          · exact sliceWord _ _ _ u_7 (by omega) (by omega)
          · exact sliceWord _ _ _ u_8 (by omega) (by omega)
      · by_cases h11 : j < 11264
        · by_cases h10 : j < 10240
          · exact sliceWord _ _ _ u_9 (by omega) (by omega)
          · exact sliceWord _ _ _ u_10 (by omega) (by omega)
        · by_cases h12 : j < 12288
          · exact sliceWord _ _ _ u_11 (by omega) (by omega)
          · exact sliceWord _ _ _ u_12 (by omega) (by omega)
  · by_cases h19 : j < 19456
    · by_cases h16 : j < 16384
      · by_cases h14 : j < 14336
        · exact sliceWord _ _ _ u_13 (by omega) (by omega)
        · by_cases h15 : j < 15360
          · exact sliceWord _ _ _ u_14 (by omega) (by omega)
          · exact sliceWord _ _ _ u_15 (by omega) (by omega)
      · by_cases h17 : j < 17408
        · exact sliceWord _ _ _ u_16 (by omega) (by omega)
        · by_cases h18 : j < 18432
          · exact sliceWord _ _ _ u_17 (by omega) (by omega)
          · exact sliceWord _ _ _ u_18 (by omega) (by omega)
    · by_cases h22 : j < 22528
      · by_cases h20 : j < 20480
        · exact sliceWord _ _ _ u_19 (by omega) (by omega)
        · by_cases h21 : j < 21504
          · exact sliceWord _ _ _ u_20 (by omega) (by omega)
          · exact sliceWord _ _ _ u_21 (by omega) (by omega)
      · by_cases h24 : j < 24576
        · by_cases h23 : j < 23552
          · exact sliceWord _ _ _ u_22 (by omega) (by omega)
          · exact sliceWord _ _ _ u_23 (by omega) (by omega)
        · by_cases h25 : j < 25600
          · exact sliceWord _ _ _ u_24 (by omega) (by omega)
          · exact sliceWord _ _ _ u_25 (by omega) (by omega)

end CommitGolfCandidate.W64.Upper
