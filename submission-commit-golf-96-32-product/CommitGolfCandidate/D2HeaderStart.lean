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
    | .x15=>some 24576 | .x16=>some 8832 | .x28=>some 16383 | .x20=>some (Z (5351936320+768*10922))
    | _=>envRegs q
theorem fixed_of_agrees {s t} (h : Agrees (regValues t) s) : Fixed t s :=
  ⟨⟨h _ _ rfl,h _ _ rfl,h _ _ rfl,h _ _ rfl⟩,
    fun _ _ e=>h _ _ (by simp [regValues,e]),h _ _ rfl,h _ _ rfl,h _ _ rfl,h _ _ rfl⟩
theorem agrees_of_fixed {s t} (f : Fixed t s) : Agrees (regValues t) s := by
  intro q v e
  unfold regValues at e
  split at e
  next a ha=>exact Option.some.inj e ▸ f.origin _ _ ha
  next ha=>
    cases q <;> simp only [envRegs,Option.some.injEq,reduceCtorEq] at e
    all_goals subst v;first | rfl | exact f.env.mode | exact f.env.width | exact f.env.kind | exact f.env.root | exact f.stepMsg | exact f.stepRow | exact f.mask | exact f.endPtr
def initOps : List Instr := [
  .ADDI .x5 .x0 0,
  .ADDI .x11 .x0 96,
  .ADDI .x13 .x0 0,
  .LUI .x22 319,
  .ADDI .x22 .x22 1,
  .SLLI .x22 .x22 12,
  .ADDI .x22 .x22 320,
  .LUI .x20 320,
  .ADDI .x20 .x20 2048,
  .SLLI .x20 .x20 12,
  .ADDI .x20 .x20 2047,
  .ADDI .x20 .x20 1857,
  .LUI .x28 4,
  .ADDI .x28 .x28 4095,
  .LUI .x21 2,
  .ADDI .x21 .x21 2048,
  .LUI .x23 3,
  .ADDI .x23 .x23 2048,
  .LUI .x1 4,
  .ADDI .x1 .x1 2048,
  .LUI .x3 5,
  .ADDI .x3 .x3 2048,
  .LUI .x4 6,
  .ADDI .x4 .x4 2048,
  .LUI .x14 7,
  .ADDI .x14 .x14 2048,
  .LUI .x24 352,
  .ADDI .x24 .x24 1,
  .SLLI .x24 .x24 12,
  .ADDI .x24 .x24 1504,
  .LUI .x25 352,
  .ADDI .x25 .x25 2,
  .SLLI .x25 .x25 12,
  .ADDI .x25 .x25 352,
  .LUI .x27 352,
  .ADDI .x27 .x27 2,
  .SLLI .x27 .x27 12,
  .ADDI .x27 .x27 2047,
  .ADDI .x27 .x27 1249,
  .LUI .x15 6,
  .LUI .x16 2,
  .ADDI .x16 .x16 640]
private theorem headerSites : initOps.all setupOp=true ∧ listed 81952 initOps=true ∧ initOps.length=42 ∧
    (∀ q:Reg,initOps.foldl knownStep envRegs q=regValues 0 q) := by
  refine ⟨?_,?_,?_,?_⟩ <;> first | decide +kernel | (intro q;cases q <;> decide +kernel)
theorem setup (o : Oracle) (s : MachineState) (pc:s.pc=pcAt 81952) (env:Env s) :
    ∃ u,MRun o s 42 u 42 0 ∧ u.pc=pcAt 81994 ∧ u.mem=s.mem ∧ Fixed 0 u := by
  obtain ⟨legal,site,len,values⟩:=headerSites
  obtain ⟨run,mem,pos⟩:=runSetup 81952 initOps o s pc legal site
  rw [len] at run pos
  have agree:=known_header _ _ _ (List.all_eq_true.mp legal) (envOk env)
  exact ⟨_,run,pos,mem,fixed_of_agrees (fun q v h=>agree q v ((values q).trans h))⟩
end CommitGolfCandidate.RungD.Tile
