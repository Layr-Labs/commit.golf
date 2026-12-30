import CommitGolfCandidate.RungCWord
import CommitGolfCandidate.S4OpenInput
import CommitGolfCandidate.S4BranchRun
import CommitGolfCandidate.S4Pieces
import CommitGolfCandidate.S4Address
namespace CommitGolfCandidate.S4.Open
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Machine (W Runs proofBase indexBase)
open Late (Trapdoor pcAt)
/-- The prelude selects the writer and leaves the input pointers live.
The batch writer also reuses the index end pointer and the original data base. -/
structure ReadyAtOne (td : Trapdoor) (ps : Positions) (s : MachineState) : Prop where
  pc : s.pc=pcAt (if ps.card=128 then 39456 else 5275)
  regs : ∀ r,r=.x13 ∨ r=.x15 ∨ r=.x16 → s.getReg r=(initial td ps).getReg r
  endptr : ps.card=128 → s.getReg .x9=W (indexBase+1024)
  topPtr : s.getReg .x2=W 68718747648
  bytes : ∀ q,q<2^36 → Machine.byte s q=Machine.byte (initial td ps) q
theorem ReadyAtOne.sources {td ps s} (r : ReadyAtOne td ps s) : Sources td ps s :=
  fun q _ hi=>r.bytes q (by unfold Machine.valueBase at hi;omega)

def setupOps (b : Bool) : List Machine.Sym.Calc :=
  if b then [.addi .x19 .x15 0,.addi .x24 .x0 512,.addi .x25 .x0 1,.addi .x27 .x0 3,.addi .x9 .x0 16]
  else [.addi .x19 .x15 0,.addi .x27 .x0 3,.addi .x20 .x16 0,.addi .x21 .x13 0]
def entrySite (b : Bool) := if b then 16359 else 5275
def entryEnd (b : Bool) := if b then 16364 else 5279
def setup (b : Bool) (s : MachineState) := Machine.Sym.evaluated (setupOps b) s
private theorem sites (b : Bool) : (Machine.Fragment.arithmetic (setupOps b)).valid .opening (entrySite b) (entryEnd b) ∧
    (setupOps b).all (fun c=>c.dst != .x0) ∧ Machine.Sym.requirements Machine.Sym.original (setupOps b)=[] := by cases b <;> decide

theorem entrySetup (b : Bool) (s : MachineState) (pc : s.pc=pcAt (entrySite b)) :
    let t:=setup b s
    Runs .opening s t (if b then 5 else 4) (if b then 5 else 4) ∧ t.pc=pcAt (entryEnd b) ∧ t.mem=s.mem ∧
    t.getReg .x19=s.getReg .x15 ∧ t.getReg .x27=3 ∧ t.getReg .x13=s.getReg .x13 ∧ t.getReg .x15=s.getReg .x15 ∧
    (b=true → t.getReg .x24=512 ∧ t.getReg .x25=1 ∧ t.getReg .x9=16) ∧
    (b=false → t.getReg .x20=s.getReg .x16 ∧ t.getReg .x21=s.getReg .x13) := by
  obtain ⟨good,nz,reads⟩:=sites b
  obtain ⟨run,regs,mem,atEnd⟩:=Machine.evalMath .opening _ _ _ s pc good
    (fun c member=>bne_iff_ne.mp (List.all_eq_true.mp nz c member)) (fun _ m=>by rw [reads] at m;cases m)
  have cost : Machine.Sym.price (setupOps b)=(if b then 5 else 4) ∧ (setupOps b).length=(if b then 5 else 4):=by cases b <;> decide
  rw [cost.1,cost.2] at run
  refine ⟨run,atEnd,mem,?_,?_,?_,?_,?_,?_⟩
  · exact (regs _).trans (by cases b <;> exact BitVec.add_zero _)
  · exact (regs _).trans (by cases b <;> rfl)
  · exact (regs _).trans (by cases b <;> rfl)
  · exact (regs _).trans (by cases b <;> rfl)
  · rintro rfl;exact ⟨(regs _).trans rfl,(regs _).trans rfl,(regs _).trans rfl⟩
  · rintro rfl;exact ⟨(regs _).trans (BitVec.add_zero _),(regs _).trans (BitVec.add_zero _)⟩
end CommitGolfCandidate.S4.Open
