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
def saved : List (Reg × Fin 32) := [(.x24,24), (.x10,10)]
def saveOps := saved.map fun (r,i) => Cmd.save r i
def loadOps := saved.map fun (r,i) => Cmd.load r i

def biasOps : List Cmd := [
  .lui .x16 1025, .addi .x16 .x16 56, .sub .x16 .x10 .x16,
  .lui .x14 9, .addi .x14 .x14 2168, .add .x14 .x14 .x20,
  .add .x14 .x14 .x16,
  .srli .x16 .x16 11, .lui .x17 256, .addi .x17 .x17 513,
  .slli .x17 .x17 12, .addi .x17 .x17 1056, .add .x17 .x17 .x16]

def constOps : List Cmd := [
  .lui .x8 1, .lui .x18 2, .addi .x9 .x18 2048,
  .lui .x20 3, .addi .x19 .x20 2048, .lui .x21 4, .lui .x22 5,
  .lui .x24 6, .addi .x23 .x24 2048, .lui .x26 7, .addi .x25 .x26 2048,
  .lui .x27 8, .addi .x1 .x21 4095,
  .lui .x16 16, .addi .x11 .x0 64, .addi .x13 .x0 0]

def nextOps : List Cmd := [
  .addi .x11 .x0 200, .addi .x13 .x0 1]

def upInit : List Cmd := [
  .addi .x8 .x10 4040, .addi .x31 .x0 1, .slli .x31 .x31 32,
  .sub .x21 .x24 .x31, .lui .x31 131072, .sub .x9 .x21 .x31,
  .addi .x11 .x0 64, .addi .x13 .x0 0, .lui .x6 4,
  .addi .x6 .x6 4095]

def prologue := saveOps ++ biasOps ++ constOps
def prologueInput (s : MachineState) := s.setPC (wordPC 181058)
def prepared (s : MachineState) := seq (prologueInput s) prologue
/-- The other leaf-phase gaps are fixed offsets from x20's, so they are rebuilt instead of saved. -/
def deriveOps : List Cmd := [.addi .x23 .x20 3872, .addi .x25 .x20 3648, .addi .x26 .x20 3424, .addi .x27 .x20 112, .addi .x8 .x20 2872, .addi .x9 .x20 2648, .addi .x18 .x20 2424, .addi .x19 .x20 2200, .addi .x21 .x20 2984, .addi .x22 .x20 2760]
/-- x20 and x1 are fixed offsets from the stable x28 (aGap 1) and x2 (close). -/
def stableOps : List Cmd := [.addi .x20 .x28 112, .addi .x1 .x2 4040]
def restore := loadOps ++ stableOps ++ deriveOps ++ nextOps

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

theorem prologue_site : Listed (Artifact.submission.image .commit) (wordPC 181058) (ops prologue) :=
  listed_of _ _ (by decide) (by decide +kernel)

/-- Skip the unused words left by the shorter setup and enter the unchanged group body. -/
theorem prepare_run (s : MachineState) (pc : s.pc = wordPC 181038) :
    Runs (Artifact.submission.image .commit) s (pure (prepared s)) (1 + prologue.length) 0 := by
  let word := Artifact.commitCode.get 32 ⟨181038, by decide⟩
  have code : Manifest.decodeBase word = some (.JAL .x0 80) := by decide +kernel
  have atWord : fetch (Artifact.submission.image .commit) s = decodeInstruction word :=
    W64.fetched (Artifact.submission.image .commit) Artifact.commitCode rfl s 181038
      (by decide) (by decide) pc
  have fetched := atWord.trans (decode_sound word (.JAL .x0 80) code)
  have step : ordinaryStep s (.base (.JAL .x0 80)) = some (prologueInput s) := by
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

theorem restore_site : Listed (Artifact.submission.image .commit) (wordPC 195745) (ops restore) :=
  listed_of _ _ (by decide) (by decide +kernel)
theorem upInit_site : Listed (Artifact.submission.image .commit) (wordPC 195764) (ops upInit) :=
  listed_of _ _ (by decide) (by decide +kernel)

end CommitGolfCandidate.W64.Block
