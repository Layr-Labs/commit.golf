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
theorem envOk {s} (e : PreEnv s) : Agrees envRegs s := by
  intro q v h;cases q <;> simp only [envRegs,Option.some.injEq,reduceCtorEq] at h
  all_goals subst v;first | rfl | exact e.mode | exact e.kind | exact e.width | exact e.root

def regStage (t k : Nat) (q : Reg) : Option Word :=
  match origin q with
  | some a=>some (Z (staged t k a))
  | none=>match q with
    | .x28=>some 4294918143
    | .x29=>some (Z (fiveCursor t k))
    | .x24=>some (Z (rowCursor t k))
    | _=>envRegs q
abbrev regValues (t : Nat) := regStage t 0
theorem fixed_of_agrees {s t} (h : Agrees (regValues t) s) : Fixed t s 0 :=
  ⟨⟨h _ _ rfl,h _ _ rfl,h _ _ rfl⟩,
    fun _ _ e=>h _ _ (by simp [regValues,regStage,e]),
    h _ _ rfl,h _ _ rfl,h _ _ rfl⟩
theorem agrees_of_fixed {s t k} (f : Fixed t s k) : Agrees (regStage t k) s := by
  intro q v e
  unfold regStage at e
  split at e
  next a ha=>exact Option.some.inj e ▸ f.origin _ _ ha
  next ha=>
    cases q <;> simp only [envRegs,Option.some.injEq,reduceCtorEq] at e
    all_goals try simp [origin] at ha
    all_goals subst v;first | rfl | exact f.env.mode | exact f.env.width | exact f.env.kind | exact f.mask | exact f.five | exact f.cursor
def envRegs8 : KnownRegs
  | .x8=>some 4096
  | .x18=>some 5905584160
  | q=>envRegs q
theorem envOk8 {s} (e : PreEnv s) (x8 : s.getReg .x8=4096) (x18 : s.getReg .x18=5905584160) : Agrees envRegs8 s := by
  intro q v h;cases q <;> simp only [envRegs8,envRegs,Option.some.injEq,reduceCtorEq] at h
  all_goals subst v;first | rfl | exact x8 | exact x18 | exact e.mode | exact e.kind | exact e.width | exact e.root
/-- The header shares twenty-one invariant distances between the message
    center, long hops on x10, and the outer row stripes. -/
def setupOps : List Instr := [
  .LUI .x22 258049,
  .ADDI .x22 .x22 2288,
  .ADD .x22 .x22 .x26,
  .LUI .x29 253953,
  .ADDI .x29 .x29 2224,
  .ADD .x29 .x29 .x26,
  .LUI .x28 1048563,
  .ADD .x28 .x26 .x28,
  .ADDI .x28 .x28 4095,
  .ADDI .x6 .x8 2816,
  .ADDI .x1 .x8 512,
  .ADDI .x8 .x1 768,
  .ADD .x24 .x18 .x8,
  .ADDI .x24 .x24 648,
  .ADDI .x4 .x8 1536,
  .ADDI .x7 .x4 768,
  .ADDI .x9 .x4 1536,
  .ADDI .x14 .x7 1280,
  .ADDI .x17 .x7 1536,
  .ADDI .x18 .x17 512,
  .ADDI .x20 .x17 1280,
  .ADDI .x21 .x17 1536,
  .ADDI .x25 .x17 1792,
  .ADDI .x27 .x20 768,
  .ADDI .x30 .x20 1024,
  .ADD .x26 .x9 .x17,
  .ADDI .x23 .x26 3392,
  .ADDI .x16 .x26 384,
  .ADD .x3 .x26 .x9,
  .ADD .x15 .x26 .x17,
  .ADD .x31 .x16 .x26,
  .ADDI .x2 .x31 3328,
  .ADD .x19 .x15 .x26,
  .ADDI .x26 .x26 3712]
private theorem headerSites : setupOps.all setupOp = true ∧ listed 81955 setupOps = true ∧
    setupOps.length = 34 ∧ (∀ q : Reg, setupOps.foldl knownStep envRegs8 q = regValues 0 q) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> first | decide +kernel | (intro q; cases q <;> decide +kernel)
theorem setup (o : Oracle) (s : MachineState) (pc:s.pc=pcAt 81955) (x8:s.getReg .x8=4096) (x18:s.getReg .x18=5905584160) (env:PreEnv s) :
    ∃ u,MRun o s 34 u 34 0 ∧ u.pc=pcAt 81989 ∧ u.mem=s.mem ∧ Fixed 0 u 0 := by
  obtain ⟨legal, code, len, values⟩ := headerSites
  obtain ⟨go, mem, ip⟩ := runSetup 81955 setupOps o s pc legal code
  rw [len] at go ip
  have ag := known_header setupOps envRegs8 s (List.all_eq_true.mp legal) (envOk8 env x8 x18)
  exact ⟨_, go, ip, mem, fixed_of_agrees (fun q v h => ag q v ((values q).trans h))⟩
end CommitGolfCandidate.RungD.Tile
