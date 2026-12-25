import CommitGolfCandidate.RDPorts
import CommitGolfCandidate.RungAKnown
import CommitGolfCandidate.R4Header
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open Late (pcAt)
open RungA.Setup
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
def opsAt (n k : Nat) := (List.range k).map fun j=>match getOp (n+j) with | some (.base i)=>i | _=>.EBREAK
theorem runSetup (n : Nat) (ops : List Instr) (o : Oracle) (s : MachineState) (pc : s.pc=pcAt n)
    (valid : ops.all setupOp) (encoding : listed n ops) :
    let t:=ops.foldl execInstrBr s
    MRun o s ops.length t ops.length 0 ∧ t.mem=s.mem ∧ t.pc=pcAt (n+ops.length) := by
  have good : ∀ i∈ops,setupOp i:=List.all_eq_true.mp valid
  have prop:=header_properties ops s good
  refine ⟨?_,prop.1,prop.2.trans (by rw [pc,plusPC])⟩
  apply exec_alu_list
  intro i hi
  have part:=header_properties (ops.take i) s (fun x hx=>good _ (List.mem_of_mem_take hx))
  have next:=part.2
  rw [pc,List.length_take_of_le (Nat.le_of_lt hi),plusPC] at next
  refine ⟨listHere encoding i hi _ next,?_⟩
  have val:=good ops[i] (List.getElem_mem hi)
  generalize e : ops[i]=ins at val ⊢
  cases ins <;> simp [setupOp] at val <;> exact ⟨rfl,rfl⟩

def envRegs : KnownRegs
  | .x0 | .x5 | .x13=>some 0
  | .x11=>some 96
  | .x26=>some 4294971392
  | _=>none
theorem envOk {s} (e : Env s) : Agrees envRegs s := by
  intro q v h;cases q <;> simp only [envRegs,Option.some.injEq,reduceCtorEq] at h
  all_goals subst v;first | rfl | exact e.mode | exact e.kind | exact e.width | exact e.root

def regValues (t : Nat) (q : Reg) : Option Word :=
  match origin q with
  | some a=>some (Z (a.atTile t))
  | none=>match q with
    | .x15=>some 24576 | .x16=>some 16384 | .x19=>some 15104
    | .x24=>some (Z (rowRegAddr t 0)) | .x25=>some (Z (rowRegAddr t 1))
    | .x27=>some (Z (rowRegAddr t 2)) | .x2=>some (Z (rowRegAddr t 3))
    | .x28=>some 16383 | .x20=>some (Z (5351936320+2016*4161))
    | .x29=>some (Z (5335159072+4032*(t/42)+2016)) | .x30=>some 4032
    | _=>envRegs q
theorem fixed_of_agrees {s t} (h : Agrees (regValues t) s) : Fixed t s :=
  ⟨⟨h _ _ rfl,h _ _ rfl,h _ _ rfl,h _ _ rfl⟩,
    fun _ _ e=>h _ _ (by simp [regValues,e]),
    h _ _ rfl,h _ _ rfl,h _ _ rfl,h _ _ rfl,h _ _ rfl,h _ _ rfl,h _ _ rfl,h _ _ rfl,h _ _ rfl,h _ _ rfl,h _ _ rfl⟩
theorem agrees_of_fixed {s t} (f : Fixed t s) : Agrees (regValues t) s := by
  intro q v e
  unfold regValues at e
  split at e
  next a ha=>exact Option.some.inj e ▸ f.origin _ _ ha
  next ha=>
    cases q <;> simp only [envRegs,Option.some.injEq,reduceCtorEq] at e
    all_goals subst v;first | rfl | exact f.env.mode | exact f.env.width | exact f.env.kind | exact f.env.root | exact f.stepMsg | exact f.stepRow | exact f.wrapRow | exact f.row24 | exact f.row25 | exact f.row27 | exact f.row2 | exact f.mask | exact f.endPtr | exact f.five | exact f.fiveStep
/-- Straight-line setup now fits before the shorter super-period. x3 starts
    as a page stride, then becomes the fourth message center. -/
def setupOps : List Instr := [
  .LUI .x22 258048,
  .ADDI .x22 .x22 320,
  .ADD .x22 .x22 .x26,
  .LUI .x20 260096,
  .ADDI .x20 .x20 288,
  .ADD .x20 .x20 .x26,
  .LUI .x29 253953,
  .ADDI .x29 .x29 2304,
  .ADD .x29 .x29 .x26,
  .LUI .x24 393217,
  .ADDI .x24 .x24 2080,
  .ADD .x24 .x24 .x26,
  .LUI .x15 6,
  .LUI .x16 4,
  .ADDI .x19 .x16 2816,
  .ADDI .x28 .x16 4095,
  .LUI .x3 1,
  .ADDI .x30 .x3 4032,
  .ADD .x25 .x24 .x3,
  .ADD .x27 .x25 .x3,
  .ADD .x2 .x27 .x3,
  .ADDI .x4 .x3 2128,
  .ADDI .x14 .x3 2224,
  .ADDI .x6 .x3 2384,
  .ADDI .x7 .x3 2480,
  .ADDI .x8 .x3 2640,
  .ADDI .x9 .x3 2736,
  .ADDI .x17 .x3 2896,
  .ADDI .x18 .x3 2992,
  .LUI .x21 2,
  .ADDI .x21 .x21 3056,
  .LUI .x23 3,
  .ADDI .x23 .x23 1008,
  .LUI .x1 5,
  .ADDI .x1 .x1 3056,
  .ADDI .x3 .x15 1008]
private theorem headerSites : setupOps.all setupOp = true ∧ listed 81952 setupOps = true ∧
    setupOps.length = 36 ∧ (∀ q : Reg, setupOps.foldl knownStep envRegs q = regValues 0 q) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> first | decide +kernel | (intro q; cases q <;> decide +kernel)
theorem setup (o : Oracle) (s : MachineState) (pc:s.pc=pcAt 81952) (env:Env s) :
    ∃ u,MRun o s 36 u 36 0 ∧ u.pc=pcAt 81988 ∧ u.mem=s.mem ∧ Fixed 0 u := by
  obtain ⟨legal, code, len, values⟩ := headerSites
  obtain ⟨go, mem, ip⟩ := runSetup 81952 setupOps o s pc legal code
  rw [len] at go ip
  have ag := known_header setupOps envRegs s (List.all_eq_true.mp legal) (envOk env)
  exact ⟨_, go, ip, mem, fixed_of_agrees (fun q v h => ag q v ((values q).trans h))⟩
end CommitGolfCandidate.RungD.Tile
