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
  .lui .x8 1, .lui .x9 2, .lui .x18 3, .lui .x19 4,
  .lui .x20 5, .lui .x21 6, .lui .x22 7, .lui .x23 8,
  .lui .x25 9, .lui .x26 10, .lui .x27 11, .lui .x29 12,
  .lui .x30 13, .lui .x4 14, .lui .x7 15, .lui .x6 16,
  .addi .x1 .x19 4095, .lui .x16 32, .addi .x11 .x0 64, .addi .x13 .x0 0]

/-- Run once after the leaf loop: keep the final message cursor in `x31`, derive the
first tile's reply/arena cursors from it, load the lane constants, and prepare
the arena step (`x24`) and the arena cursor bound (`x28`). -/
def initOps : List Cmd := [
  .addi .x31 .x10 0, .lui .x14 131089, .addi .x14 .x14 2160, .add .x14 .x14 .x10,
  .lui .x17 512, .addi .x17 .x17 1994, .add .x17 .x17 .x10] ++ constOps ++ [
  .srli .x24 .x16 6, .slli .x28 .x24 10, .add .x28 .x28 .x17]

/-- After the 64 lanes of a tile: advance the reply and arena cursors to the next tile. -/
def tailOps : List Cmd := [.add .x14 .x14 .x16, .add .x17 .x17 .x24]

def upInit : List Cmd := [.addi .x8 .x31 4040, .addi .x9 .x31 4072]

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

theorem init_site : Listed (Artifact.submission.image .commit) (wordPC 181042) (ops initOps) :=
  listed_of _ _ (by decide) (by decide +kernel)
theorem tail_site : Listed (Artifact.submission.image .commit) (wordPC 193647) (ops tailOps) :=
  listed_of _ _ (by decide) (by decide +kernel)
theorem upInit_site : Listed (Artifact.submission.image .commit) (wordPC 193653) (ops upInit) :=
  listed_of _ _ (by decide) (by decide +kernel)

end CommitGolfCandidate.W64.Block
