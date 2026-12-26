import CommitGolfCandidate.W64Straight
import CommitGolfCandidate.W64GroupRow

namespace CommitGolfCandidate.W64.Block
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Grouped TwoPermutationPrototype.Sampling
open Seg Straight
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 900000
set_option maxRecDepth 8000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode
def constOps : List Cmd := [
  .lui .x8 1, .lui .x19 4, .lui .x23 8, .lui .x25 9,
  .lui .x26 10, .lui .x27 11, .lui .x29 12, .lui .x30 13,
  .lui .x4 14, .lui .x7 15, .lui .x6 16, .lui .x9 17,
  .lui .x18 18, .lui .x20 19, .lui .x21 20, .lui .x22 21,
  .lui .x2 22, .lui .x3 23, .lui .x17 24,
  .addi .x1 .x19 4095, .lui .x16 48, .addi .x11 .x0 64, .addi .x13 .x0 0]

/-- Run once after the leaf loop: derive the first tile's reply cursor from the final
message cursor `x10`, put `x12` one root below the first arena from the bound `x15`,
and load the lane constants. -/
def initOps : List Cmd := [
  .lui .x14 131096, .addi .x14 .x14 2160, .add .x14 .x14 .x10,
  .lui .x12 513, .add .x12 .x12 .x15] ++ constOps

/-- After the 64 lanes of a tile: advance one lane (x6), not a full triple (x16). The arena
cursor `x12` already sits one root below the next tile's first arena. -/
def tailOps : List Cmd := [.add .x14 .x14 .x6]

def upInit : List Cmd := [.addi .x10 .x12 4064, .lui .x20 1048064, .add .x12 .x12 .x20, .add .x8 .x12 .x20, .addi .x9 .x8 32]

private def raw (n : Nat) := if h : n<261375 then Artifact.commitCode.get 32 ⟨n,h⟩ else 0
private def checked (ip : Nat) (cs : List Cmd) := (List.range cs.length).all fun j =>
  Manifest.decodeBase (raw (ip+j)) == (ops cs)[j]?

private theorem decode_sound (w : BitVec 32) (i : Instr) (d : Manifest.decodeBase w=some i) :
    decodeInstruction w=some (.base i) := by
  unfold Manifest.decodeBase at d
  cases e : decodeInstruction w with
  | none => simp [e] at d
  | some op => cases op <;> simp_all

private theorem listed_of (ip : Nat) (cs : List Cmd) (end_ : ip+cs.length≤261375) (ck : checked ip cs=true) :
    Listed (Artifact.submission.image .commit) (wordPC ip) (ops cs) := by
  intro j hj s p
  have small : j<cs.length := by simpa [ops] using hj
  have inside : ip+j<261375 := by omega
  have pc : s.pc=wordPC (ip+j) := by rw [p,wordPC,wordPC,←BitVec.ofNat_add];apply congrArg;omega
  simp only [checked,List.all_eq_true,beq_iff_eq] at ck
  have eq := ck j (List.mem_range.mpr small)
  simp only [raw,dite_eq_left inside,List.getElem?_eq_getElem hj] at eq
  exact (W64.fetched (Artifact.submission.image .commit) Artifact.commitCode rfl s _ inside (by omega) pc).trans
    (decode_sound _ _ eq)

theorem init_site : Listed (Artifact.submission.image .commit) (wordPC 181047) (ops initOps) :=
  listed_of _ _ (by decide) (by decide +kernel)
theorem tail_site : Listed (Artifact.submission.image .commit) (wordPC 193640) (ops tailOps) :=
  listed_of _ _ (by decide) (by decide +kernel)
theorem upInit_site : Listed (Artifact.submission.image .commit) (wordPC 193654) (ops upInit) :=
  listed_of _ _ (by decide) (by decide +kernel)

end CommitGolfCandidate.W64.Block
