import CommitGolfCandidate.W64CommonCode

namespace CommitGolfCandidate.W64.OpeningCode
open CommitGolf RiscvZkvm.Rv64 CommitGolf.Riscv TwoPermutationPrototype.RV64
open TwoPermutationPrototype.Grouped (wordPC)
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
attribute [local irreducible] ArtifactEncoding.decode
set_option maxHeartbeats 600000

inductive ShiftOp | slli (k : Nat) | srli (k : Nat) | none

def stage (n : Nat) (base : Reg) (sh : ShiftOp) (back : Nat) (last : Bool := false) : List Instr :=
  let shiftOps : List Instr := match sh with
    | .slli k => [.SLLI .x29 .x7 (BitVec.ofNat 6 k), .ADD .x12 base .x29]
    | .srli k => [.SRLI .x29 .x7 (BitVec.ofNat 6 k), .ADD .x12 base .x29]
    | .none => [.ADD .x12 base .x7]
  let setup : List Instr := (if back=0 then [] else [.ADDI .x10 .x12 (BitVec.ofNat 12 (4096-back))]) ++
    shiftOps ++ (if last then [.ADDI .x21 .x21 8] else [])
  let mask : List Instr := if back=0 then [] else [.SH .x12 .x0 30]
  let move : Instr := if back=0 then .ADD .x10 .x10 .x19 else .ADDI .x10 .x10 64
  setup ++ (List.range n).flatMap fun j =>
    [.ECALL] ++ mask ++ (if j+1<n then [move,.ADDI .x12 .x12 32] else [])

def loopOps : List Instr :=
  [.LD .x7 .x21 0,.AND .x7 .x7 .x30,.SLLI .x10 .x7 8,.ADD .x10 .x10 .x28] ++
  stage 32 .x22 (.slli 2) 0 ++ stage 16 .x23 (.slli 1) 992 ++ stage 8 .x24 .none 480 ++
  stage 4 .x25 (.srli 1) 224 ++ stage 2 .x18 (.srli 2) 96 true ++
  [.BNE .x21 .x31 7296]

def deadHead : List Instr := [.BEQ .x16 .x0 1116,.SD .x0 .x10 80]

def prologue : List Instr :=
  [.BEQ .x16 .x0 1108,.ADDI .x9 .x12 0,.ADDI .x8 .x13 0,
   .ADDI .x21 .x13 0,.SLLI .x31 .x16 3,.ADD .x31 .x31 .x21,
   .SRLI .x19 .x10 1,.LUI .x30 4096,.ADDI .x30 .x30 3840,
   .ADDI .x11 .x0 64,.ADDI .x13 .x0 0,
   .LUI .x28 131072,.ADD .x28 .x12 .x28,.ADDI .x28 .x28 136,
   .LUI .x25 1024,.ADD .x18 .x12 .x25,.ADD .x25 .x18 .x25,
   .LUI .x22 15360,.ADD .x22 .x22 .x18,.LUI .x23 7168,.ADD .x23 .x23 .x18,
   .LUI .x24 3072,.ADD .x24 .x24 .x18]

def epilogue : List Instr := [.ADDI .x20 .x15 0,.ADDI .x21 .x15 0,.JAL .x0 2049692]

def pad : List Instr := List.replicate 17 (.ADDI .x0 .x0 0)

def emptyTail : List Instr :=
  [.JAL .x0 2049620,.ADDI .x9 .x0 0,.ADDI .x19 .x0 0,.ADDI .x20 .x0 0,.ADDI .x21 .x0 0,
   .ADDI .x7 .x0 0,.ADDI .x28 .x0 0,.ADDI .x29 .x0 0,.ADDI .x30 .x0 0,
   .ADDI .x20 .x15 0,.JAL .x0 2046720]

abbrev appended := deadHead ++ prologue ++ loopOps ++ epilogue ++ pad ++ emptyTail

theorem shape : deadHead.length=2 ∧ prologue.length=23 ∧ loopOps.length=225 ∧ loopOps.count .ECALL=62 ∧
    epilogue.length=3 ∧ emptyTail.length=11 := by decide +kernel

private theorem table : ∀ j : Fin 281, Manifest.decodeBase
    (Artifact.openingCode.get 32 ⟨12329+j.val,by have := j.isLt;omega⟩) =
      some (appended[j.val]?.getD .EBREAK) := by decide +kernel

theorem fetchAppended (j : Fin 281) (s : MachineState) (pc : s.pc=wordPC (12329+j.val)) :
    fetch (Artifact.submission.image .opening) s = some (.base (appended[j.val]?.getD .EBREAK)) := by
  rw [fetched (Artifact.submission.image .opening) Artifact.openingCode rfl s _ (by have := j.isLt;omega)
    (by have := j.isLt;omega) pc]
  have base := table j
  unfold Manifest.decodeBase at base
  cases eq : decodeInstruction (Artifact.openingCode.get 32 ⟨12329+j.val,by have := j.isLt;omega⟩) with
  | none => simp [eq] at base
  | some instr => cases instr <;> simp_all

end CommitGolfCandidate.W64.OpeningCode
