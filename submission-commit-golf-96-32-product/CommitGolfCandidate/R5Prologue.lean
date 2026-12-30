import CommitGolfCandidate.S5PassEntry
import CommitGolfCandidate.D2Machine
import CommitGolfCandidate.S5Gates

set_option Elab.async false

namespace CommitGolfCandidate.R5
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open S5Machine

-- Words 261027..261032 (6 contiguous ops), then a JAL at 261033 jumping to 209018.
def prologueOps : List Instr := [
  .LUI .x9 256,
  .ADDI .x9 .x9 1,
  .SLLI .x9 .x9 12,
  .ADDI .x18 .x9 32,
  .ADDI .x25 .x27 0,
  .ADDI .x26 .x27 0]

def prologueState (s : MachineState) := (prologueOps.foldl execInstrBr s).setPC (pcAt 209018)

private theorem prologue_setup : prologueOps.all setupOp = true := by decide

private theorem prologue_table : ∀ j : Fin 6,
    decodeInstruction (atWord .commit ⟨261027 + j.val, by change 261027+j.val<261754;omega⟩) =
      some (.base (prologueOps[j.val]'(j.isLt))) := by
  decide +kernel

private theorem prologue_hop : decoded 261033=some (.base (.JAL .x0 (disp21 261033 209018))) ∧
    pcAt 261033+signExtend21 (disp21 261033 209018)=pcAt 209018 := by decide +kernel

private def prologueSeed : KnownRegs
  | .x0 | .x5 | .x13 => some 0
  | .x11 => some 96
  | .x24 => some 7650410528
  | .x27 => some 4032
  | _ => none

private theorem prologue_known :
    let q := prologueOps.foldl knownStep prologueSeed
    q .x5 = some 0 ∧ q .x11 = some 96 ∧ q .x13 = some 0 ∧
      q .x9 = some 4294971392 ∧ q .x18 = some 4294971424 ∧ q .x24 = some 7650410528 ∧
      q .x25 = some 4032 ∧ q .x26 = some 4032 ∧ q .x27 = some 4032 := by
  decide

theorem prologue_runs (o : Oracle) (s : MachineState) (pc : s.pc = pcAt 261027) :
    Runs .commit true o s (prologueState s) 7 7 0 := by
  have r1 : Runs .commit true o s (prologueOps.foldl execInstrBr s) 6 6 0 :=
    runs_pure (fun fuel => execute_linear .commit true prologueOps 261027 s fuel pc
      (fun op mem => header_straight op (List.all_eq_true.mp prologue_setup op mem))
      (fun j hj => site (by change 261027+j<261754; have : j<6 := hj; omega) (prologue_table ⟨j, hj⟩)))
  let a := prologueOps.foldl execInstrBr s
  obtain ⟨_, ipc⟩ := header_properties prologueOps s (fun op mem => List.all_eq_true.mp prologue_setup op mem)
  have apc : a.pc = pcAt 261033 := by
    change (prologueOps.foldl execInstrBr s).pc = _
    first | (rw [ipc, pc]; rfl) | rw [ipc, pc]
  have found := decoded_site (by decide : 261033<261754) prologue_hop.1 a apc
  have st : ordinaryStep a (.base (.JAL .x0 (disp21 261033 209018)))=some (prologueState s) := by
    change some (a.setPC (a.pc+signExtend21 _))=_
    first | (rw [apc, prologue_hop.2]; rfl) | rw [apc, prologue_hop.2]
  have rj : Runs .commit true o a (prologueState s) 1 1 0 := runs_step found st
  exact runs_comp r1 rj

theorem prologue_common (s : MachineState) (pc : s.pc = pcAt 261027) (mode : RungD.Stream.Mode s)
    (x24 : s.getReg .x24 = 7650410528) (x27 : s.getReg .x27 = 4032) :
    Common (prologueState s) ∧ (prologueState s).mem = s.mem ∧ (prologueState s).pc = pcAt 209018 := by
  have sane : ∀ op ∈ prologueOps, setupOp op :=
    fun op mem => List.all_eq_true.mp prologue_setup op mem
  have agrees : Agrees prologueSeed s := by
    intro r v eq
    cases r <;> simp only [prologueSeed, Option.some.injEq, reduceCtorEq] at eq <;> subst v
    all_goals first | rfl | exact mode.compress | exact mode.length | exact mode.kind | exact x24 | exact x27
  have known1 := known_header prologueOps prologueSeed s sane agrees
  have knownF : Agrees (prologueOps.foldl knownStep prologueSeed) (prologueState s) :=
    fun r v h => known1 r v h
  obtain ⟨mem1, _⟩ := header_properties prologueOps s sane
  obtain ⟨x5, x11, x13, x9, x18, x24', x25, x26, x27'⟩ := prologue_known
  refine ⟨⟨knownF .x5 _ x5, knownF .x11 _ x11, knownF .x13 _ x13, knownF .x18 _ x18, knownF .x9 _ x9,
    knownF .x24 _ x24', knownF .x25 _ x25, knownF .x26 _ x26, knownF .x27 _ x27'⟩, mem1, rfl⟩

end CommitGolfCandidate.R5
