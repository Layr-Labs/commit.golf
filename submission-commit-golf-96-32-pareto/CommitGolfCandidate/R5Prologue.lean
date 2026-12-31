import CommitGolfCandidate.S5PassEntry
import CommitGolfCandidate.D2StageRegs
import CommitGolfCandidate.S5Gates

set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

namespace CommitGolfCandidate.R5
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open S5Machine

/-- The crown uses only three compression arguments, the root pointer,
    the window shift and the stride. The stream already supplied both cursors. -/
structure CrownFrame (s : MachineState) : Prop where
  mode : s.getReg .x5=0
  len : s.getReg .x11=96
  kind : s.getReg .x13=0
  root : s.getReg .x9=4294971392
  shift : s.getReg .x6=4096
  stride : s.getReg .x27=4032

def prologueOps : List Instr := [
  .LUI .x6 1,
  .SLLI .x9 .x6 20,
  .ADD .x9 .x9 .x6]

def prologueState (s : MachineState) := (prologueOps.foldl execInstrBr s).setPC (pcAt 209022)

private theorem prologue_setup : prologueOps.all setupOp = true := by decide

private theorem prologue_table : ∀ j : Fin 3,
    decodeInstruction (atWord .commit ⟨262115 + j.val, by change 262115+j.val<262119;omega⟩) =
      some (.base (prologueOps[j.val]'(j.isLt))) := by
  decide +kernel

private theorem prologue_hop : decoded 262118=some (.base (.JAL .x0 (disp21 262118 209022))) ∧
    pcAt 262118+signExtend21 (disp21 262118 209022)=pcAt 209022 := by decide +kernel

theorem prologue_runs (o : Oracle) (s : MachineState) (pc : s.pc = pcAt 262115) :
    Runs .commit true o s (prologueState s) 4 4 0 := by
  have r1 : Runs .commit true o s (prologueOps.foldl execInstrBr s) 3 3 0 :=
    runs_pure (fun fuel => execute_linear .commit true prologueOps 262115 s fuel pc
      (fun op mem => header_straight op (List.all_eq_true.mp prologue_setup op mem))
      (fun j hj => site (by change 262115+j<262119; have : j<3 := hj; omega) (prologue_table ⟨j, hj⟩)))
  let a := prologueOps.foldl execInstrBr s
  obtain ⟨_, ipc⟩ := header_properties prologueOps s (fun op mem => List.all_eq_true.mp prologue_setup op mem)
  have apc : a.pc = pcAt 262118 := by
    change (prologueOps.foldl execInstrBr s).pc = _
    first | (rw [ipc, pc]; rfl) | rw [ipc, pc]
  have found := decoded_site (by decide : 262118<262119) prologue_hop.1 a apc
  have st : ordinaryStep a (.base (.JAL .x0 (disp21 262118 209022)))=some (prologueState s) := by
    change some (a.setPC (a.pc+signExtend21 _))=_
    first | (rw [apc, prologue_hop.2]; rfl) | rw [apc, prologue_hop.2]
  have rj : Runs .commit true o a (prologueState s) 1 1 0 := runs_step found st
  exact runs_comp r1 rj

private def prologueSeed : KnownRegs
  | .x5 | .x13 => some 0
  | .x11 => some 96
  | .x21 => some 5368699392
  | .x22 => some 5368705696
  | .x27 => some 4032
  | _ => none

theorem prologue_common (s : MachineState) (mode : RungD.Stream.Mode s)
    (x27 : s.getReg .x27 = 4032) (car : RungD.Stream.CarryOut 15 s) :
    CrownFrame (prologueState s) ∧ (prologueState s).getReg .x21=5368699392 ∧
    (prologueState s).getReg .x22=5368705696 ∧ (prologueState s).mem = s.mem ∧
    (prologueState s).pc = pcAt 209022 :=
by
  have x21 : s.getReg .x21=5368699392 := car.src.trans (by decide +kernel)
  have x22 : s.getReg .x22=5368705696 := car.dst.trans (by decide +kernel)
  have agree : Agrees prologueSeed s := by
    intro r v eq
    cases r <;> simp only [prologueSeed,Option.some.injEq,reduceCtorEq] at eq <;> subst v
    all_goals first | exact mode.compress | exact mode.length | exact mode.kind | exact x21 | exact x22 | exact x27
  have valid := List.all_eq_true.mp prologue_setup
  have values : Agrees (prologueOps.foldl knownStep prologueSeed) (prologueState s) :=
    fun r v h => known_header prologueOps prologueSeed s valid agree r v h
  have mem := (header_properties prologueOps s valid).1
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,mem,rfl⟩ <;> exact values _ _ (by decide +kernel)

end CommitGolfCandidate.R5
