import CommitGolfCandidate.S5PassEntry

set_option Elab.async false

/-! Nineteen straight instructions at `pcAt 120334`. They install `Common` and
leave memory unchanged, so the level-8 tree is still the chain's input.
-/
namespace CommitGolfCandidate.R5
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open S5Machine

def prologueOps : List Instr := [
  .ADDI .x5 .x0 0, .ADDI .x11 .x0 96, .ADDI .x13 .x0 0,
  .LUI .x9 256, .ADDI .x9 .x9 1, .SLLI .x9 .x9 12,
  .LUI .x18 256, .ADDI .x18 .x18 1, .SLLI .x18 .x18 12, .ADDI .x18 .x18 32,
  .LUI .x24 456, .SLLI .x24 .x24 12, .ADDI .x24 .x24 32,
  .LUI .x25 1, .ADDI .x25 .x25 4032,
  .LUI .x26 1, .ADDI .x26 .x26 4032,
  .LUI .x27 1, .ADDI .x27 .x27 4032]

def prologueState (s : MachineState) := prologueOps.foldl execInstrBr s

private theorem prologue_length : prologueOps.length = 19 := by decide

private theorem prologue_setup : prologueOps.all setupOp = true := by decide

private theorem prologue_table : ∀ j : Fin 19,
    decodeInstruction (atWord .commit ⟨120334 + j.val, by change 120334+j.val<121069;omega⟩) =
      some (.base (prologueOps[j.val]'(by rw [prologue_length];exact j.isLt))) := by
  decide +kernel

private def prologueSeed : KnownRegs
  | .x0 => some 0
  | _ => none

private theorem prologue_known :
    let q := prologueOps.foldl knownStep prologueSeed
    q .x5 = some 0 ∧ q .x11 = some 96 ∧ q .x13 = some 0 ∧
      q .x9 = some 4294971392 ∧ q .x18 = some 4294971424 ∧ q .x24 = some 7650410528 ∧
      q .x25 = some 4032 ∧ q .x26 = some 4032 ∧ q .x27 = some 4032 := by
  decide

theorem prologue_run (s : MachineState) (pc : s.pc = pcAt 120334) (fuel : Nat) :
    execute commitImage (fuel + 19) s true =
      (do let r ← execute commitImage fuel (prologueState s) true; return r.charge 19 0) := by
  have law := execute_linear .commit true prologueOps 120334 s fuel pc
    (fun op mem => header_straight op (List.all_eq_true.mp prologue_setup op mem))
    (fun j hj => by
      have f := prologue_table ⟨j, by simpa [prologue_length] using hj⟩
      apply site (by change 120334+j<121069; have := hj; rw [prologue_length] at this;omega)
      exact f)
  simpa only [prologueState, prologue_length] using law

theorem prologue_common (s : MachineState) (pc : s.pc = pcAt 120334) :
    Common (prologueState s) ∧ (prologueState s).mem = s.mem ∧ (prologueState s).pc = pcAt 120353 := by
  have sane : ∀ op ∈ prologueOps, setupOp op :=
    fun op mem => List.all_eq_true.mp prologue_setup op mem
  have agrees : Agrees prologueSeed s := by
    intro r v eq
    cases r <;> simp only [prologueSeed, Option.some.injEq, reduceCtorEq] at eq <;> subst v <;> rfl
  have known := known_header prologueOps prologueSeed s sane agrees
  obtain ⟨mem, ipc⟩ := header_properties prologueOps s sane
  obtain ⟨x5, x11, x13, x9, x18, x24, x25, x26, x27⟩ := prologue_known
  refine ⟨⟨known .x5 _ x5, known .x11 _ x11, known .x13 _ x13, known .x18 _ x18, known .x9 _ x9,
    known .x24 _ x24, known .x25 _ x25, known .x26 _ x26, known .x27 _ x27⟩, mem, ?_⟩
  unfold prologueState
  rw [ipc, pc, prologue_length]
  rfl

end CommitGolfCandidate.R5
