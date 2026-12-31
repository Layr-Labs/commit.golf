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

/-- Setup falls through directly into the first upper-tree row. -/
def rowWord : Nat := 256443
def rowWidth : Nat := 925
/-- Only the first sweep uses the two leading rows. -/
def headWord : Nat := 256455
def exitWord : Nat := 261995
def uWidth : Nat := 923
def uGroups : Nat := 71
def uTotal : Nat := 65535

def backImm : BitVec 21 := BitVec.ofNat 21 (2097152 - 4 * (6 * uWidth + 1))

def body : List Instr := [.ECALL, .LHU .x31 .x12 28, .AND .x31 .x31 .x1, .SW .x12 .x31 28,
    .ADDI .x10 .x10 4032, .ADDI .x12 .x12 4064]
def edge : List Instr := [.BEQ .x10 .x9 8, .JAL .x0 backImm]

def raw (i : Nat) := if h : i < 262068 then Artifact.commitCode.get 32 ⟨i, h⟩ else 0

theorem edge_site_0 : Manifest.decodeBase (raw (headWord + 6 * uWidth)) = some (.BEQ .x10 .x9 8) := by
  decide +kernel

theorem edge_site_1 : Manifest.decodeBase (raw (headWord + 6 * uWidth + 1)) = some (.JAL .x0 backImm) := by
  decide +kernel

private def pattern (i : Nat) : BitVec 32 := match i % 6 with
  | 0 => 0x73 | 1 => 0x01c65f83 | 2 => 0x001fffb3 | 3 => 0x01f62e23 | 4 => 0xfc050513 | _ => 0xfe060613

private def checkSlice (first len : Nat) := (List.range len).all fun j =>
  raw (rowWord + (first + j)) == pattern (first + j)

private theorem u_0 : checkSlice 0 1024 = true := by decide +kernel
private theorem u_1 : checkSlice 1024 1024 = true := by decide +kernel
private theorem u_2 : checkSlice 2048 1024 = true := by decide +kernel
private theorem u_3 : checkSlice 3072 1024 = true := by decide +kernel
private theorem u_4 : checkSlice 4096 1024 = true := by decide +kernel
private theorem u_5 : checkSlice 5120 430 = true := by decide +kernel

def wordOk (j : Nat) : Prop := raw (rowWord + j) = pattern j

private theorem sliceWord (first len j : Nat) (ok : checkSlice first len = true)
    (lo : first ≤ j) (hi : j < first + len) : wordOk j := by
  simp only [checkSlice, List.all_eq_true, beq_iff_eq] at ok
  have hit := ok (j - first) (List.mem_range.mpr (by omega))
  simpa only [wordOk, show first + (j - first) = j by omega] using hit

theorem body_sites (j : Nat) (hj : j < 6 * rowWidth) : wordOk j := by
  have hlen : j < 5550 := by unfold rowWidth at hj; omega
  by_cases h1 : j < 1024
  · exact sliceWord _ _ _ u_0 (by omega) (by omega)
  by_cases h2 : j < 2048
  · exact sliceWord _ _ _ u_1 (by omega) (by omega)
  by_cases h3 : j < 3072
  · exact sliceWord _ _ _ u_2 (by omega) (by omega)
  by_cases h4 : j < 4096
  · exact sliceWord _ _ _ u_3 (by omega) (by omega)
  by_cases h5 : j < 5120
  · exact sliceWord _ _ _ u_4 (by omega) (by omega)
  exact sliceWord _ _ _ u_5 (by omega) (by omega)

end CommitGolfCandidate.W64.Upper
