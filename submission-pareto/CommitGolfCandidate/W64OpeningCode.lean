import CommitGolfCandidate.W64CommonCode

namespace CommitGolfCandidate.W64.OpeningCode
open CommitGolf RiscvZkvm.Rv64 CommitGolf.Riscv TwoPermutationPrototype.RV64
open TwoPermutationPrototype.Grouped (wordPC)
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
attribute [local irreducible] ArtifactEncoding.decode
set_option maxHeartbeats 600000

def stage (n : Nat) (base : Reg) (shift back : Nat) (last : Bool := false) : List Instr :=
  -- the stage's row base is held in register `base` (set once in the prologue); a later stage's source is the
  -- previous stage's first output, `back` bytes below the previous stage's last output pointer
  let setup : List Instr := (if back=0 then [] else [.ADDI .x10 .x12 (BitVec.ofNat 12 (4096-back))]) ++
    [.SLLI .x29 .x7 (BitVec.ofNat 6 shift), .ADD .x12 base .x29] ++ (if last then [.ADDI .x21 .x21 8] else [])
  let mask : List Instr := if back=0 then [] else [.SH .x12 .x0 30]
  let move : Instr := if back=0 then .ADD .x10 .x10 .x19 else .ADDI .x10 .x10 64
  setup ++ (List.range n).flatMap fun j =>
    [.ECALL] ++ mask ++ (if j+1<n then [move,.ADDI .x12 .x12 32] else [])

def loopOps : List Instr :=
  [.LD .x7 .x21 0,.SRLI .x7 .x7 8,.SLLI .x10 .x7 16,.ADD .x10 .x10 .x9] ++
  stage 32 .x22 10 0 ++ stage 16 .x23 9 992 ++ stage 8 .x24 8 480 ++
  stage 4 .x25 7 224 ++ stage 2 .x18 6 96 true ++
  [.BNE .x21 .x31 7292]

/-- Words 12329 and 12330: the first two words of the former entry, no longer reached (word 0 jumps to 12331). -/
def deadHead : List Instr := [.BEQ .x16 .x0 1116,.SD .x0 .x10 80]

/-- Words 12331..12356: the empty-route test, the one live ABI save (`a2` at byte 96), `s0 = a3` for donor row 713,
the replay registers, the five stage bases in `s2` and `s6`..`s9`. -/
def prologue : List Instr :=
  [.BEQ .x16 .x0 1108,.SD .x0 .x12 96,.ADDI .x8 .x13 0,
   .ADDI .x21 .x13 0,.SLLI .x31 .x16 3,.ADD .x31 .x31 .x21,.ADDI .x11 .x0 64,.ADDI .x13 .x0 0,
   .LUI .x9 288,.ADDI .x9 .x9 1,.SLLI .x9 .x9 12,.ADDI .x9 .x9 168,.LUI .x19 1,.ADDI .x19 .x19 2048,
   .LUI .x18 256,.ADDI .x18 .x18 1025,.SLLI .x18 .x18 12,.ADDI .x18 .x18 32,
   .LUI .x22 15360,.ADD .x22 .x22 .x18,.LUI .x23 7168,.ADD .x23 .x23 .x18,
   .LUI .x24 3072,.ADD .x24 .x24 .x18,.LUI .x25 1024,.ADD .x25 .x25 .x18]

/-- Words 12583..12586: `s1 = a2` (donor row 714), `s4 = s5 = a5` (donor rows 0 and 1), then a jump to donor row 716. -/
def epilogue : List Instr := [.LD .x9 .x0 96,.ADDI .x20 .x15 0,.ADDI .x21 .x15 0,.JAL .x0 2049672]

/-- Words 12587..12598: never reached. -/
def pad : List Instr := List.replicate 12 (.ADDI .x0 .x0 0)

/-- Words 12599..12609: 12599..12607 are no longer reached; 12608 and 12609 are the empty route's `s4 = a5` and its
jump to word 1. -/
def emptyTail : List Instr :=
  [.JAL .x0 2049620,.ADDI .x9 .x0 0,.ADDI .x19 .x0 0,.ADDI .x20 .x0 0,.ADDI .x21 .x0 0,
   .ADDI .x7 .x0 0,.ADDI .x28 .x0 0,.ADDI .x29 .x0 0,.ADDI .x30 .x0 0,
   .ADDI .x20 .x15 0,.JAL .x0 2046720]

abbrev appended := deadHead ++ prologue ++ loopOps ++ epilogue ++ pad ++ emptyTail

theorem shape : deadHead.length=2 ∧ prologue.length=26 ∧ loopOps.length=226 ∧ loopOps.count .ECALL=62 ∧
    epilogue.length=4 ∧ emptyTail.length=11 := by decide +kernel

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
