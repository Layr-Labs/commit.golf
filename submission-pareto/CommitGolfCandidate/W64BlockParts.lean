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
/-- x2 is -32 pages. Its high fourteen bits supply the mask without a separate LUI. -/
def constOps : List Cmd := [
  .lui .x8 16, .lui .x19 17, .lui .x23 18, .lui .x25 19,
  .lui .x26 20, .lui .x27 21, .lui .x29 22, .lui .x30 23,
  .lui .x4 24, .lui .x7 25, .lui .x6 26, .lui .x9 27,
  .lui .x18 28, .lui .x20 29, .lui .x21 30, .lui .x22 31,
  .lui .x2 1048544, .srli .x1 .x2 50, .lui .x16 64,
  .addi .x11 .x0 64, .addi .x13 .x0 0,
  .lui .x3 35456, .addi .x3 .x3 4064, .lui .x17 36096, .addi .x17 .x17 4064,
  .lui .x28 32896, .lui .x31 33536, .lui .x15 34176, .lui .x24 34816]

/-- Run once after the leaf loop: derive the first tile's reply cursor from the final
message cursor `x10`, put `x12` one root below the first arena from the bound `x15`,
and load the lane constants. -/
def initOps : List Cmd := [
  .lui .x14 131088, .addi .x14 .x14 2160, .add .x14 .x14 .x10,
  .lui .x12 513, .add .x12 .x12 .x15] ++ constOps

/-- Scale the cursor only at the loop edge, keeping x24 free for the odd bank. -/
def tailOps : List Cmd := [.srli .x10 .x14 6]

def upInit : List Cmd := [.addi .x10 .x12 4064, .lui .x20 1048064, .add .x12 .x12 .x20, .add .x8 .x12 .x20, .addi .x9 .x8 32]

private def raw (n : Nat) := if h : n<262068 then Artifact.commitCode.get 32 ⟨n,h⟩ else 0
private def checked (ip : Nat) (cs : List Cmd) := (List.range cs.length).all fun j =>
  Manifest.decodeBase (raw (ip+j)) == (ops cs)[j]?

private theorem decode_sound (w : BitVec 32) (i : Instr) (d : Manifest.decodeBase w=some i) :
    decodeInstruction w=some (.base i) := by
  unfold Manifest.decodeBase at d
  cases e : decodeInstruction w with
  | none => simp [e] at d
  | some op => cases op <;> simp_all

private theorem listed_of (ip : Nat) (cs : List Cmd) (end_ : ip+cs.length≤262068) (ck : checked ip cs=true) :
    Listed (Artifact.submission.image .commit) (wordPC ip) (ops cs) := by
  intro j hj s p
  have small : j<cs.length := by simpa [ops] using hj
  have inside : ip+j<262068 := by omega
  have pc : s.pc=wordPC (ip+j) := by rw [p,wordPC,wordPC,←BitVec.ofNat_add];apply congrArg;omega
  simp only [checked,List.all_eq_true,beq_iff_eq] at ck
  have eq := ck j (List.mem_range.mpr small)
  simp only [raw,dite_eq_left inside,List.getElem?_eq_getElem hj] at eq
  exact (W64.fetched (Artifact.submission.image .commit) Artifact.commitCode rfl s _ inside (by omega) pc).trans
    (decode_sound _ _ eq)

theorem init_site : Listed (Artifact.submission.image .commit) (wordPC 181040) (ops initOps) :=
  listed_of _ _ (by decide) (by decide +kernel)
theorem tail_site : Listed (Artifact.submission.image .commit) (wordPC 231314) (ops tailOps) :=
  listed_of _ _ (by decide) (by decide +kernel)
theorem upInit_site : Listed (Artifact.submission.image .commit) (wordPC 231317) (ops upInit) :=
  listed_of _ _ (by decide) (by decide +kernel)

end CommitGolfCandidate.W64.Block
