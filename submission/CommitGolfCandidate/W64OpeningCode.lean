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
  let move : Instr := if back=0 then .ADD .x10 .x10 .x30 else .ADDI .x10 .x10 64
  setup ++ (List.range n).flatMap fun j =>
    [.ECALL] ++ mask ++ (if j+1<n then [move,.ADDI .x12 .x12 32] else [])

def body (c : Nat) : List Instr :=
  [.LD .x7 .x21 (BitVec.ofNat 12 (8*c)),.ANDI .x7 .x7 3840,.SLLI .x10 .x7 8,.ADD .x10 .x10 .x28] ++
  stage 32 .x26 (.slli 2) 0 ++ stage 16 .x27 (.slli 1) 992 ++ stage 8 .x14 .none 480 ++
  stage 4 .x17 (.srli 1) 224 ++ stage 2 .x18 (.srli 2) 96

def loopOps : List Instr :=
  body 0 ++ body 1 ++ body 2 ++ body 3 ++ [.ADDI .x21 .x21 32,.BNE .x21 .x31 4620]

def deadHead : List Instr := [.BEQ .x16 .x0 1116]

def prologue : List Instr :=
  [.BEQ .x16 .x0 3724,.ADDI .x9 .x12 0,.ADDI .x8 .x13 0,
   .ADDI .x21 .x13 0,.SLLI .x25 .x16 3,.ADD .x31 .x25 .x21,
   .SRLI .x30 .x10 1,
   .ADDI .x11 .x0 64,.ADDI .x13 .x0 0,
   .LUI .x6 131072,.ADD .x24 .x12 .x6,.ADDI .x28 .x24 136,
   .SLLI .x6 .x6 3,.ADD .x22 .x24 .x6,.ADDI .x23 .x0 1,
   .LUI .x19 1024,.ADD .x18 .x12 .x19,.ADD .x17 .x18 .x19,
   .LUI .x26 15360,.ADD .x26 .x26 .x18,.LUI .x27 7168,.ADD .x27 .x27 .x18,
   .LUI .x14 3072,.ADD .x14 .x14 .x18]

/-- Batch-size dispatch: a multiple of 4 falls into copy 0; otherwise `oddOps` enters copy `(4 - card%4)%4`
with the index cursor moved back by 8 bytes per skipped copy. -/
def dispatch : List Instr := [.ANDI .x29 .x16 3,.BNE .x29 .x0 3592]

def epilogue : List Instr := [.ADDI .x20 .x15 0,.ADDI .x21 .x15 0,.JAL .x0 2047036]

def oddOps : List Instr :=
  [.ADDI .x7 .x0 3,.ADDI .x21 .x21 4088,.BEQ .x29 .x7 5488,
   .ADDI .x7 .x0 2,.ADDI .x21 .x21 4088,.BEQ .x29 .x7 6368,
   .ADDI .x21 .x21 4088,.JAL .x0 2096212]

def emptyTail : List Instr := [.ADDI .x20 .x15 0,.JAL .x0 2044108]

abbrev appended := deadHead ++ prologue ++ dispatch ++ loopOps ++ epilogue ++ oddOps ++ emptyTail

theorem shape : deadHead.length=1 ∧ prologue.length=24 ∧ dispatch.length=2 ∧ (body 0).length=223 ∧
    loopOps.length=894 ∧ (body 0).count .ECALL=62 ∧ epilogue.length=3 ∧ oddOps.length=8 ∧ emptyTail.length=2 := by
  decide +kernel

private theorem table : ∀ j : Fin 934, Manifest.decodeBase
    (Artifact.openingCode.get 32 ⟨12329+j.val,by have := j.isLt;omega⟩) =
      some (appended[j.val]?.getD .EBREAK) := by decide +kernel

theorem fetchAppended (j : Fin 934) (s : MachineState) (pc : s.pc=wordPC (12329+j.val)) :
    fetch (Artifact.submission.image .opening) s = some (.base (appended[j.val]?.getD .EBREAK)) := by
  rw [fetched (Artifact.submission.image .opening) Artifact.openingCode rfl s _ (by have := j.isLt;omega)
    (by have := j.isLt;omega) pc]
  have base := table j
  unfold Manifest.decodeBase at base
  cases eq : decodeInstruction (Artifact.openingCode.get 32 ⟨12329+j.val,by have := j.isLt;omega⟩) with
  | none => simp [eq] at base
  | some instr => cases instr <;> simp_all

theorem fetchAt (j : Fin 934) (op : Instr) (h : appended[j.val]?=some op) (s : MachineState)
    (pc : s.pc=wordPC (12329+j.val)) : fetch (Artifact.submission.image .opening) s = some (.base op) := by
  rw [fetchAppended j s pc,h];rfl

theorem wpc_succ (a k : Nat) : wordPC a+BitVec.ofNat 64 (4*k)=wordPC (a+k) := by
  simp only [wordPC,Nat.mul_add,←Nat.add_assoc,BitVec.ofNat_add]

end CommitGolfCandidate.W64.OpeningCode
