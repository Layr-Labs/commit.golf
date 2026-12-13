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
def saved : List (Reg × Fin 32) := [(.x10,10)]
def saveOps := saved.map fun (r,i) => Cmd.save r i
def loadOps := saved.map fun (r,i) => Cmd.load r i

def biasOps : List Cmd := [
  .lui .x14 130065, .addi .x14 .x14 2160,
  .add .x14 .x14 .x15, .add .x14 .x14 .x10,
  .srli .x16 .x10 11, .lui .x17 513,
  .add .x17 .x17 .x15, .add .x17 .x17 .x16]

def constOps : List Cmd := [
  .lui .x8 1, .lui .x9 2, .lui .x18 3, .lui .x19 4,
  .lui .x20 5, .lui .x21 6, .lui .x22 7, .lui .x23 8,
  .lui .x25 9, .lui .x26 10, .lui .x27 11, .lui .x29 12,
  .lui .x30 13, .lui .x4 14, .lui .x7 15, .lui .x6 16,
  .addi .x1 .x19 4095, .lui .x16 32, .addi .x11 .x0 64, .addi .x13 .x0 0]

def nextOps : List Cmd := [
  .addi .x11 .x0 200, .addi .x13 .x0 1]

def upInit : List Cmd := [
  .addi .x8 .x10 4040, .addi .x31 .x0 1, .slli .x31 .x31 32,
  .sub .x21 .x24 .x31, .lui .x31 131072, .sub .x9 .x21 .x31,
  .addi .x11 .x0 64, .addi .x13 .x0 0, .lui .x6 4,
  .addi .x6 .x6 4095]

def prologue := saveOps ++ biasOps ++ constOps
def prologueInput (s : MachineState) := s.setPC (wordPC 181089)
def prepared (s : MachineState) := seq (prologueInput s) prologue
def deriveOps : List Cmd := [
  .addi .x20 .x28 112,
  .addi .x23 .x28 3984,
  .addi .x25 .x28 3760,
  .addi .x26 .x28 3536,
  .addi .x27 .x28 224,
  .addi .x8 .x28 2984,
  .addi .x9 .x28 2760,
  .addi .x18 .x28 2536,
  .addi .x19 .x28 2312,
  .addi .x21 .x28 3096,
  .addi .x22 .x28 2872,
  .addi .x29 .x28 3872,
  .addi .x30 .x28 3648,
  .addi .x4 .x28 2648,
  .addi .x7 .x28 2424,
  .addi .x6 .x31 56,
  .addi .x1 .x2 4040]
def restore := loadOps ++ deriveOps ++ nextOps

private def raw (n : Nat) := if h : n<238948 then Artifact.commitCode.get 32 ⟨n,h⟩ else 0
private def checked (ip : Nat) (cs : List Cmd) := (List.range cs.length).all fun j =>
  Manifest.decodeBase (raw (ip+j)) == (ops cs)[j]?

private theorem decode_sound (w : BitVec 32) (i : Instr) (d : Manifest.decodeBase w=some i) :
    decodeInstruction w=some (.base i) := by
  unfold Manifest.decodeBase at d
  cases e : decodeInstruction w with
  | none => simp [e] at d
  | some op => cases op <;> simp_all

private theorem listed_of (ip : Nat) (cs : List Cmd) (end_ : ip+cs.length≤238948) (ck : checked ip cs=true) :
    Listed (Artifact.submission.image .commit) (wordPC ip) (ops cs) := by
  intro j hj s p
  have small : j<cs.length := by simpa [ops] using hj
  have inside : ip+j<238948 := by omega
  have pc : s.pc=wordPC (ip+j) := by rw [p,wordPC,wordPC,←BitVec.ofNat_add];apply congrArg;omega
  simp only [checked,List.all_eq_true,beq_iff_eq] at ck
  have eq := ck j (List.mem_range.mpr small)
  simp only [raw,dite_eq_left inside,List.getElem?_eq_getElem hj] at eq
  exact (W64.fetched (Artifact.submission.image .commit) Artifact.commitCode rfl s _ inside (by omega) pc).trans
    (decode_sound _ _ eq)

theorem prologue_site : Listed (Artifact.submission.image .commit) (wordPC 181089) (ops prologue) :=
  listed_of _ _ (by decide) (by decide +kernel)

/-- Skip the unused words and enter the setup for the paired lanes. -/
theorem prepare_run (s : MachineState) (pc : s.pc = wordPC 181038) :
    Runs (Artifact.submission.image .commit) s (pure (prepared s)) (1 + prologue.length) 0 := by
  let word := Artifact.commitCode.get 32 ⟨181038, by decide⟩
  have code : Manifest.decodeBase word = some (.JAL .x0 204) := by decide +kernel
  have atWord : fetch (Artifact.submission.image .commit) s = decodeInstruction word :=
    W64.fetched (Artifact.submission.image .commit) Artifact.commitCode rfl s 181038
      (by decide) (by decide) pc
  have fetched := atWord.trans (decode_sound word (.JAL .x0 204) code)
  have step : ordinaryStep s (.base (.JAL .x0 204)) = some (prologueInput s) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, pc]
    rfl
  have entry : Runs (Artifact.submission.image .commit) s (pure (prologueInput s)) 1 0 := by
    apply deterministic
    intro fuel
    rw [Nat.add_comm 1 fuel]
    exact execute_ordinary_step _ _ _ _ _ true fetched step
  have joined := compose (next := fun u => pure (seq u prologue)) entry (by
    intro u hit
    simp only [support_pure, Set.mem_singleton_iff] at hit
    subst u
    exact Straight.run _ _ _ prologue_site)
  simpa only [pure_bind, Nat.zero_add, prepared] using joined

theorem restore_site : Listed (Artifact.submission.image .commit) (wordPC 195742) (ops restore) :=
  listed_of _ _ (by decide) (by decide +kernel)
theorem upInit_site : Listed (Artifact.submission.image .commit) (wordPC 195764) (ops upInit) :=
  listed_of _ _ (by decide) (by decide +kernel)

end CommitGolfCandidate.W64.Block
