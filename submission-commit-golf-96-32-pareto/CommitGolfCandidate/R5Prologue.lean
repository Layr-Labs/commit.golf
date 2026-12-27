import CommitGolfCandidate.S5PassEntry
import CommitGolfCandidate.D2Machine

set_option Elab.async false

namespace CommitGolfCandidate.R5
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open S5Machine

def prologueOps : List Instr := [
  .LUI .x9 256,
  .ADDI .x9 .x9 1,
  .SLLI .x9 .x9 12,
  .ADDI .x18 .x9 32,
  .LUI .x24 456,
  .SLLI .x24 .x24 12,
  .ADDI .x24 .x24 32,
  .ADDI .x25 .x0 2016,
  .ADD .x25 .x25 .x25,
  .ADDI .x26 .x25 0,
  .ADDI .x27 .x25 0]

def prologueState (s : MachineState) := prologueOps.foldl execInstrBr s

private theorem prologue_length : prologueOps.length = 11 := by decide

private theorem prologue_setup : prologueOps.all setupOp = true := by decide

private theorem prologue_table : ∀ j : Fin 11,
    decodeInstruction (atWord .commit ⟨261027 + j.val, by change 261027+j.val<261754;omega⟩) =
      some (.base (prologueOps[j.val]'(by rw [prologue_length];exact j.isLt))) := by
  decide +kernel

private def prologueSeed : KnownRegs
  | .x0 | .x5 | .x13 => some 0
  | .x11 => some 96
  | _ => none

private theorem prologue_known :
    let q := prologueOps.foldl knownStep prologueSeed
    q .x5 = some 0 ∧ q .x11 = some 96 ∧ q .x13 = some 0 ∧
      q .x9 = some 4294971392 ∧ q .x18 = some 4294971424 ∧ q .x24 = some 7650410528 ∧
      q .x25 = some 4032 ∧ q .x26 = some 4032 ∧ q .x27 = some 4032 := by
  decide

theorem prologue_run (s : MachineState) (pc : s.pc = pcAt 261027) (fuel : Nat) :
    execute commitImage (fuel + 11) s true =
      (do let r ← execute commitImage fuel (prologueState s) true; return r.charge 11 0) := by
  have law := execute_linear .commit true prologueOps 261027 s fuel pc
    (fun op mem => header_straight op (List.all_eq_true.mp prologue_setup op mem))
    (fun j hj => by
      have f := prologue_table ⟨j, by simpa [prologue_length] using hj⟩
      apply site (by change 261027+j<261754; have := hj; rw [prologue_length] at this;omega)
      exact f)
  simpa only [prologueState, prologue_length] using law

theorem prologue_common (s : MachineState) (pc : s.pc = pcAt 261027) (mode : RungD.Stream.Mode s) :
    Common (prologueState s) ∧ (prologueState s).mem = s.mem ∧ (prologueState s).pc = pcAt 261038 := by
  have sane : ∀ op ∈ prologueOps, setupOp op :=
    fun op mem => List.all_eq_true.mp prologue_setup op mem
  have agrees : Agrees prologueSeed s := by
    intro r v eq
    cases r <;> simp only [prologueSeed, Option.some.injEq, reduceCtorEq] at eq <;> subst v
    all_goals first | rfl | exact mode.compress | exact mode.length | exact mode.kind
  have known := known_header prologueOps prologueSeed s sane agrees
  obtain ⟨mem, ipc⟩ := header_properties prologueOps s sane
  obtain ⟨x5, x11, x13, x9, x18, x24, x25, x26, x27⟩ := prologue_known
  refine ⟨⟨known .x5 _ x5, known .x11 _ x11, known .x13 _ x13, known .x18 _ x18, known .x9 _ x9,
    known .x24 _ x24, known .x25 _ x25, known .x26 _ x26, known .x27 _ x27⟩, mem, ?_⟩
  unfold prologueState
  rw [ipc, pc, prologue_length]
  rfl

end CommitGolfCandidate.R5
