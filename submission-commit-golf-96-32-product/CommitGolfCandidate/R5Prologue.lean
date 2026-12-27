import CommitGolfCandidate.S5PassEntry
import CommitGolfCandidate.D2Machine
import CommitGolfCandidate.S5Gates

set_option Elab.async false

namespace CommitGolfCandidate.R5
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open S5Machine

-- Words 261027..261030, then a JAL at 261031 over the scratch-pointer words (x24 is already
-- 7650410528 at the end of the D2 stream), then words 261034..261035 (using x27 = 4032 already
-- live from D2Stream), then a JAL at 261036 to 261038.
def prologueOps1 : List Instr := [
  .LUI .x9 256,
  .ADDI .x9 .x9 1,
  .SLLI .x9 .x9 12,
  .ADDI .x18 .x9 32]
def prologueOps2 : List Instr := [
  .ADDI .x25 .x27 0,
  .ADDI .x26 .x27 0]

def prologueMid (s : MachineState) := (prologueOps1.foldl execInstrBr s).setPC (pcAt 261034)
def prologueState (s : MachineState) := (prologueOps2.foldl execInstrBr (prologueMid s)).setPC (pcAt 261038)

private theorem prologue_setup : prologueOps1.all setupOp = true ∧ prologueOps2.all setupOp = true := by decide

private theorem prologue_table1 : ∀ j : Fin 4,
    decodeInstruction (atWord .commit ⟨261027 + j.val, by change 261027+j.val<261754;omega⟩) =
      some (.base (prologueOps1[j.val]'(j.isLt))) := by
  decide +kernel

private theorem prologue_table2 : ∀ j : Fin 2,
    decodeInstruction (atWord .commit ⟨261034 + j.val, by change 261034+j.val<261754;omega⟩) =
      some (.base (prologueOps2[j.val]'(j.isLt))) := by
  decide +kernel

private theorem prologue_hop : decoded 261031=some (.base (.JAL .x0 (disp21 261031 261034))) ∧
    pcAt 261031+signExtend21 (disp21 261031 261034)=pcAt 261034 := by decide +kernel

private theorem prologue_hop2 : decoded 261036=some (.base (.JAL .x0 (disp21 261036 261038))) ∧
    pcAt 261036+signExtend21 (disp21 261036 261038)=pcAt 261038 := by decide +kernel

private def prologueSeed : KnownRegs
  | .x0 | .x5 | .x13 => some 0
  | .x11 => some 96
  | .x24 => some 7650410528
  | .x27 => some 4032
  | _ => none

private theorem prologue_known :
    let q := prologueOps2.foldl knownStep (prologueOps1.foldl knownStep prologueSeed)
    q .x5 = some 0 ∧ q .x11 = some 96 ∧ q .x13 = some 0 ∧
      q .x9 = some 4294971392 ∧ q .x18 = some 4294971424 ∧ q .x24 = some 7650410528 ∧
      q .x25 = some 4032 ∧ q .x26 = some 4032 ∧ q .x27 = some 4032 := by
  decide

theorem prologue_runs (o : Oracle) (s : MachineState) (pc : s.pc = pcAt 261027) :
    Runs .commit true o s (prologueState s) 8 8 0 := by
  have r1 : Runs .commit true o s (prologueOps1.foldl execInstrBr s) 4 4 0 :=
    runs_pure (fun fuel => execute_linear .commit true prologueOps1 261027 s fuel pc
      (fun op mem => header_straight op (List.all_eq_true.mp prologue_setup.1 op mem))
      (fun j hj => site (by change 261027+j<261754; have : j<4 := hj; omega) (prologue_table1 ⟨j, hj⟩)))
  let a := prologueOps1.foldl execInstrBr s
  obtain ⟨_, ipc⟩ := header_properties prologueOps1 s (fun op mem => List.all_eq_true.mp prologue_setup.1 op mem)
  have apc : a.pc = pcAt 261031 := by
    change (prologueOps1.foldl execInstrBr s).pc = _
    first | (rw [ipc, pc]; rfl) | rw [ipc, pc]
  have found := decoded_site (by decide : 261031<261754) prologue_hop.1 a apc
  have st : ordinaryStep a (.base (.JAL .x0 (disp21 261031 261034)))=some (prologueMid s) := by
    change some (a.setPC (a.pc+signExtend21 _))=_
    first | (rw [apc, prologue_hop.2]; rfl) | rw [apc, prologue_hop.2]
  have rj : Runs .commit true o a (prologueMid s) 1 1 0 := runs_step found st
  let b := prologueOps2.foldl execInstrBr (prologueMid s)
  have r2 : Runs .commit true o (prologueMid s) b 2 2 0 :=
    runs_pure (fun fuel => execute_linear .commit true prologueOps2 261034 (prologueMid s) fuel rfl
      (fun op mem => header_straight op (List.all_eq_true.mp prologue_setup.2 op mem))
      (fun j hj => site (by change 261034+j<261754; have : j<2 := hj; omega) (prologue_table2 ⟨j, hj⟩)))
  obtain ⟨_, ipc2⟩ := header_properties prologueOps2 (prologueMid s) (fun op mem => List.all_eq_true.mp prologue_setup.2 op mem)
  have bpc : b.pc = pcAt 261036 := by
    change (prologueOps2.foldl execInstrBr (prologueMid s)).pc = _
    first | (rw [ipc2]; rfl) | rw [ipc2]
  have found2 := decoded_site (by decide : 261036<261754) prologue_hop2.1 b bpc
  have st2 : ordinaryStep b (.base (.JAL .x0 (disp21 261036 261038)))=some (prologueState s) := by
    change some (b.setPC (b.pc+signExtend21 _))=_
    first | (rw [bpc, prologue_hop2.2]; rfl) | rw [bpc, prologue_hop2.2]
  have rj2 : Runs .commit true o b (prologueState s) 1 1 0 := runs_step found2 st2
  exact runs_comp (runs_comp (runs_comp r1 rj) r2) rj2

theorem prologue_common (s : MachineState) (pc : s.pc = pcAt 261027) (mode : RungD.Stream.Mode s)
    (x24 : s.getReg .x24 = 7650410528) (x27 : s.getReg .x27 = 4032) :
    Common (prologueState s) ∧ (prologueState s).mem = s.mem ∧ (prologueState s).pc = pcAt 261038 := by
  have sane1 : ∀ op ∈ prologueOps1, setupOp op :=
    fun op mem => List.all_eq_true.mp prologue_setup.1 op mem
  have sane2 : ∀ op ∈ prologueOps2, setupOp op :=
    fun op mem => List.all_eq_true.mp prologue_setup.2 op mem
  have agrees : Agrees prologueSeed s := by
    intro r v eq
    cases r <;> simp only [prologueSeed, Option.some.injEq, reduceCtorEq] at eq <;> subst v
    all_goals first | rfl | exact mode.compress | exact mode.length | exact mode.kind | exact x24 | exact x27
  have known1 := known_header prologueOps1 prologueSeed s sane1 agrees
  have knownM : Agrees (prologueOps1.foldl knownStep prologueSeed) (prologueMid s) := fun r v h => known1 r v h
  have known := known_header prologueOps2 _ (prologueMid s) sane2 knownM
  have knownF : Agrees (prologueOps2.foldl knownStep (prologueOps1.foldl knownStep prologueSeed)) (prologueState s) :=
    fun r v h => known r v h
  obtain ⟨mem1, _⟩ := header_properties prologueOps1 s sane1
  obtain ⟨mem2, _⟩ := header_properties prologueOps2 (prologueMid s) sane2
  obtain ⟨x5, x11, x13, x9, x18, x24', x25, x26, x27'⟩ := prologue_known
  refine ⟨⟨knownF .x5 _ x5, knownF .x11 _ x11, knownF .x13 _ x13, knownF .x18 _ x18, knownF .x9 _ x9,
    knownF .x24 _ x24', knownF .x25 _ x25, knownF .x26 _ x26, knownF .x27 _ x27'⟩, mem2.trans mem1, rfl⟩

end CommitGolfCandidate.R5
