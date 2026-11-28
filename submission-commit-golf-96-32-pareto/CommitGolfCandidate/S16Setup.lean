import CommitGolfCandidate.S16Pointers
import CommitGolfCandidate.RungAKnown
namespace CommitGolfCandidate.S16.Fusion
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4 RungA.Setup
open Late (pcAt)
set_option Elab.async false
set_option maxHeartbeats 1800000
theorem pcPlus (p k : Nat) : pcAt p+Z (4*k)=pcAt (p+k) := by unfold pcAt;rw [←BitVec.ofNat_add];apply congrArg (BitVec.ofNat 64);omega
def opsAt (n k : Nat) := (List.range k).map fun j=>match getOp (n+j) with | some (.base i)=>i | _=>.EBREAK
theorem runSetup (n : Nat) (ops : List Instr) (o : Oracle) (s : MachineState) (pc : s.pc=pcAt n)
    (valid : ops.all setupOp) (encoding : listed n ops) :
    let t:=ops.foldl execInstrBr s
    MRun o s ops.length t ops.length 0 ∧ t.mem=s.mem ∧ t.pc=pcAt (n+ops.length) := by
  have good : ∀ i∈ops,setupOp i:=List.all_eq_true.mp valid
  have prop:=header_properties ops s good
  refine ⟨?_,prop.1,prop.2.trans (by rw [pc,pcPlus])⟩
  apply exec_alu_list
  intro i hi
  have part:=header_properties (ops.take i) s (fun x hx=>good _ (List.mem_of_mem_take hx))
  have next:=part.2
  rw [pc,List.length_take_of_le (Nat.le_of_lt hi),pcPlus] at next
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

abbrev Form := Nat × Nat
abbrev Book := Reg → Option Form
def evalF (t : Nat) (f : Form) := Z (f.1*t+f.2)
def interp (t : Nat) (b : Book) : KnownRegs := fun r=>(b r).map (evalF t)
def agrees (tile : Nat) (b : Book) (s : MachineState) := Agrees (interp tile b) s
def lastWin (j r : Nat) := r+3*((((27*j-1)/44)-r)/3)
def wheelForm (w : Nat) : Form := (327888,Late.rowBase+4048*w+1984)
def dstForm (seg : Nat) : Form := (4224,5070451840+1920*seg+1024)
def tripLimit := 5070451840+1024+4224*4707

def before (j : Nat) : Book
  | .x21 => some (wheelForm (lastWin j 0))
  | .x24 => some (wheelForm (lastWin j 1))
  | .x27 => some (wheelForm (lastWin j 2))
  | .x22 => some (dstForm ((j-1)/60))
  | .x20 => some (0,tripLimit)
  | .x25 => some (0,12144)
  | .x23 => some (0,1920)
  | .x0 | .x5 | .x13 => some (0,0)
  | .x11 => some (0,96)
  | .x26 => some (0,4294971392)
  | _ => none

theorem keeps {t j s u} (p : agrees t (before j) s) (stable : RungA.Kernel.Stable s u) :
    agrees t (before j) u := by
  intro r v hv
  have ok : RungA.Kernel.stableReg r := by
    cases r <;> first | (unfold RungA.Kernel.stableReg;decide) | contradiction
  exact (stable r ok).trans (p r v hv)

def headOps := opsAt 131123 30
theorem headFacts : headOps.all setupOp=true ∧ listed 131123 headOps=true ∧ headOps.length=30 ∧
    ∀ q : Reg,(interp 0 (before 0) q).isSome →
      headOps.foldl knownStep envRegs q=interp 0 (before 0) q := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals first | decide +kernel | (intro q;cases q <;> decide +kernel)

theorem header (o : Oracle) (s : MachineState) (pc : s.pc=pcAt 131123) (e : Env s) :
    ∃ t,MRun o s 30 t 30 0 ∧ t.pc=pcAt 131153 ∧ t.mem=s.mem ∧ agrees 0 (before 0) t := by
  obtain ⟨valid,enc,len,fields⟩:=headFacts
  obtain ⟨run,mem,ip⟩:=runSetup _ headOps o s pc valid enc
  have facts:=known_header headOps envRegs s (List.all_eq_true.mp valid) (envOk e)
  rw [len] at run ip
  refine ⟨_,run,ip,mem,?_⟩
  intro q v eq
  apply facts;exact (fields q (by rw [eq];rfl)).trans eq

def plus (f g : Form) : Form := (f.1+g.1,f.2+g.2)
theorem eval_add (t : Nat) (f g : Form) : evalF t (plus f g)=evalF t f+evalF t g := by
  change BitVec.ofNat 64 _=BitVec.ofNat 64 _+BitVec.ofNat 64 _
  rw [←BitVec.ofNat_add];apply congrArg Z;dsimp [plus];ring

def addForm (b : Book) (dst a c : Reg) : Book :=
  fun r=>if dst=r then (do return plus (←b a) (←b c)) else b r
def applyForm (b : Book) : Instr → Book
  | .ADD dst a c=>addForm b dst a c
  | _=>fun _=>none
def addOnly : Instr → Bool | .ADD dst _ _=>dst != .x0 | _=>false

theorem form_step (t : Nat) (b : Book) (op : Instr) (add : addOnly op=true) :
    knownStep (interp t b) op=interp t (applyForm b op) := by
  cases op <;> simp only [addOnly,Bool.false_eq_true] at add
  case ADD dst a c =>
    funext r;by_cases e : dst=r
    · subst r
      cases x:b a <;> cases y:b c <;> simp [interp,knownStep,recordReg,applyForm,addForm,x,y,eval_add]
    · simp [interp,knownStep,recordReg,applyForm,addForm,e]

theorem form_run (ops : List Instr) (tile : Nat) (b : Book) (all : ops.all addOnly=true) :
    ops.foldl knownStep (interp tile b)=interp tile (ops.foldl applyForm b) := by
  induction ops generalizing b with
  | nil=>rfl
  | cons a xs ih=>
    obtain ⟨h,rest⟩:=Bool.and_eq_true_iff.mp all
    simp only [List.foldl_cons,form_step tile b a h,ih _ rest]

end CommitGolfCandidate.S16.Fusion
