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
def initA : List Instr := [
  .LUI .x22 319,
  .ADDI .x22 .x22 1,
  .SLLI .x22 .x22 12]
def appOps : List Instr := [
  .ADDI .x22 .x22 320,
  .LUI .x29 1044480,
  .ADDI .x29 .x29 1984,
  .ADD .x29 .x29 .x22,
  .LUI .x30 1,
  .ADDI .x30 .x30 4032]
def initB : List Instr := [
  .LUI .x20 320,
  .ADDI .x20 .x20 2049,
  .SLLI .x20 .x20 12,
  .ADDI .x20 .x20 288,
  .LUI .x28 4,
  .ADDI .x28 .x28 4095,
  .LUI .x15 6,
  .LUI .x16 4,
  .LUI .x19 4,
  .ADDI .x19 .x19 2816,
  .LUI .x3 1,
  .LUI .x21 2,
  .ADDI .x21 .x21 2048,
  .ADD .x23 .x21 .x3,
  .ADD .x1 .x23 .x3,
  .ADDI .x4 .x15 2048,
  .ADD .x14 .x4 .x3,
  .LUI .x24 352,
  .ADDI .x24 .x24 2,
  .SLLI .x24 .x24 12,
  .ADDI .x24 .x24 2080,
  .ADD .x25 .x24 .x3,
  .ADD .x27 .x25 .x3,
  .ADD .x2 .x27 .x3,
  .ADD .x3 .x1 .x3]
private theorem headerSites : initA.all setupOp=true ∧ listed 81952 initA=true ∧ initA.length=3 ∧
    appOps.all setupOp=true ∧ listed 210005 appOps=true ∧ appOps.length=6 ∧
    initB.all setupOp=true ∧ listed 81956 initB=true ∧ initB.length=25 ∧
    hasOp 81955 (.JAL .x0 (BitVec.ofInt 21 (4*(210005-81955 : Int)))) ∧
    hasOp 210011 (.JAL .x0 (BitVec.ofInt 21 (4*(81956-210011 : Int)))) ∧
    (∀ q:Reg,initB.foldl knownStep (appOps.foldl knownStep (initA.foldl knownStep envRegs)) q=regValues 0 q) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> first | decide +kernel | (intro q;cases q <;> decide +kernel)
private theorem agreesPC {q x} (p : Word) (a:Agrees q x) : Agrees q (x.setPC p) := fun r v h=>a r v h
theorem setup (o : Oracle) (s : MachineState) (pc:s.pc=pcAt 81952) (env:Env s) :
    ∃ u,MRun o s 36 u 36 0 ∧ u.pc=pcAt 81981 ∧ u.mem=s.mem ∧ Fixed 0 u := by
  obtain ⟨la,sa,lena,lp,sp,lenp,lb,sb,lenb,j1,j2,values⟩:=headerSites
  obtain ⟨runA,memA,posA⟩:=runSetup 81952 initA o s pc la sa
  rw [lena] at runA posA
  let a:=initA.foldl execInstrBr s
  have agA:=known_header _ _ _ (List.all_eq_true.mp la) (envOk env)
  let a':=a.setPC (pcAt 210005)
  have jumpA:MRun o a 1 a' 1 0:=by
    apply DetRun.step1 (hasOp_sound j1 a posA)
    change some (a.setPC (a.pc+_))=some a';rw [posA];rfl
  obtain ⟨runP,memP,posP⟩:=runSetup 210005 appOps o a' rfl lp sp
  rw [lenp] at runP posP
  let b:=appOps.foldl execInstrBr a'
  have agP:=known_header _ _ _ (List.all_eq_true.mp lp) (agreesPC (pcAt 210005) agA)
  let b':=b.setPC (pcAt 81956)
  have jumpB:MRun o b 1 b' 1 0:=by
    apply DetRun.step1 (hasOp_sound j2 b posP)
    change some (b.setPC (b.pc+_))=some b';rw [posP];rfl
  obtain ⟨runB,memB,posB⟩:=runSetup 81956 initB o b' rfl lb sb
  rw [lenb] at runB posB
  have agB:=known_header _ _ _ (List.all_eq_true.mp lb) (agreesPC (pcAt 81956) agP)
  refine ⟨_,(((runA.trans jumpA).trans runP).trans jumpB).trans runB,posB,?_,fixed_of_agrees (fun q v h=>agB q v ((values q).trans h))⟩
  change (initB.foldl execInstrBr b').mem=s.mem
  rw [memB];change b.mem=s.mem;rw [memP];change a.mem=s.mem;exact memA
end CommitGolfCandidate.RungD.Tile
