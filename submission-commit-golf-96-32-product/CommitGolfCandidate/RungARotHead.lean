import CommitGolfCandidate.RungAKnown
import CommitGolfCandidate.RungARotPointers
import CommitGolfCandidate.R4Header
namespace CommitGolfCandidate.RungA.Rot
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

-- Seed the commitment outputs from x26 and the first wheel from the live row base.
def headSeed : KnownRegs
  | .x18=>some (Z C_ROW)
  | r=>envRegs r

private theorem headSeed_ok {s : MachineState} (e : Env s) (row : s.getReg .x18=Z C_ROW) :
    Agrees headSeed s := by
  intro r v h
  cases r <;> first | exact envOk e _ v h | simpa [headSeed] using row.trans (Option.some.inj h)
def headOps := opsAt 131123 13
def headRegs := headOps.foldl knownStep headSeed
private theorem facts : headOps.all setupOp=true ∧ listed 131123 headOps=true ∧ headOps.length=13 ∧
    (∀ w : Wheel,headRegs w.reg=some (Z (wheelAddr 0 ((start 0).get w)))) ∧
    headRegs .x25=some 12144 ∧ headRegs .x22=some (Z (dstBase 0)) ∧ headRegs .x20=some (Z (dstBase 10591)) ∧ headRegs .x29=some 3168 ∧
    headRegs .x5=some 0 ∧ headRegs .x13=some 0 ∧ headRegs .x11=some 96 ∧ headRegs .x26=some 4294971392 ∧
    hasOp 131136 (.JAL .x0 52)=true :=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> first | decide +kernel | (intro w;cases w <;> decide +kernel)

attribute [local irreducible] headOps DetRun execute

theorem header (o : Oracle) (s : MachineState) (pc : s.pc=pcAt 131123) (e : Env s)
    (row : s.getReg .x18=Z C_ROW) :
    ∃ t,MRun o s 14 t 14 0 ∧ t.pc=pcAt 131149 ∧ t.mem=s.mem ∧ Env t ∧ Regs 0 (start 0) t := by
  obtain ⟨v,enc,len,w,stride,dst,stop,strideOut,mode,kind,width,root,jump⟩:=facts
  let u:=headOps.foldl execInstrBr s
  obtain ⟨run,mem,ip⟩:=runSetup _ headOps o s pc v enc
  have reg:=known_header headOps headSeed s (List.all_eq_true.mp v) (headSeed_ok e row)
  rw [len] at run ip
  let t:=u.setPC (pcAt 131149)
  have go : MRun o u 1 t 1 0 := by
    apply DetRun.step1 (hasOp_sound jump u ip)
    change some (u.setPC (u.pc+_))=some t
    rw [show u.pc=pcAt 131136 from ip];rfl
  have full : MRun o s 14 t 14 0 := run.trans go
  refine ⟨t,full,rfl,mem,⟨reg .x5 0 mode,reg .x13 0 kind,reg .x11 96 width,reg .x26 _ root⟩,
      ⟨fun k=>reg k.reg _ (w k),reg .x25 _ stride,reg .x22 _ dst,reg .x20 _ stop,reg .x29 _ strideOut⟩⟩

def finishOps := opsAt 143738 2
private theorem endSites : finishOps.all setupOp=true ∧ listed 143738 finishOps=true ∧ finishOps.length=2 ∧
  (finishOps.foldl knownStep envRegs) .x28=some 16383 ∧
  (∀ q : Reg,q∈([.x5,.x11,.x13,.x26] : List Reg) → (finishOps.foldl knownStep envRegs) q=envRegs q) ∧
  hasOp 143740 (.JAL .x0 (BitVec.ofInt 21 (4*(238455-143740 : Int))))=true :=by decide +kernel

theorem finish (o : Oracle) (s : MachineState) (pc : s.pc=pcAt 143738) (e : Env s) :
    ∃ t,MRun o s 3 t 3 0 ∧ t.pc=pcAt 238455 ∧ t.mem=s.mem ∧ Env t ∧ t.getReg .x28=16383 := by
  obtain ⟨v,enc,len,mask,fields,jump⟩:=endSites
  let u:=finishOps.foldl execInstrBr s
  obtain ⟨run,mem,ip⟩:=runSetup _ finishOps o s pc v enc
  rw [len] at run ip
  have r:=known_header finishOps envRegs s (List.all_eq_true.mp v) (envOk e)
  let t:=u.setPC (pcAt 238455)
  have go : MRun o u 1 t 1 0:=by
    apply DetRun.step1 (hasOp_sound jump u ip)
    change some (u.setPC (u.pc+_))=some t
    rw [show u.pc=pcAt 143740 from ip];rfl
  have endMask : u.getReg .x28=16383:=r .x28 16383 mask
  have eu : Env u := by
    constructor
    · exact r .x5 0 (fields .x5 (by decide))
    · exact r .x13 0 (fields .x13 (by decide))
    · exact r .x11 96 (fields .x11 (by decide))
    · exact r .x26 4294971392 (fields .x26 (by decide))
  exact ⟨t,run.trans go,rfl,mem,⟨eu.mode,eu.kind,eu.width,eu.root⟩,endMask⟩
end CommitGolfCandidate.RungA.Rot
