import CommitGolfCandidate.Stage3cCheckRecordInput
set_option Elab.async false
namespace CommitGolfCandidate.Chained.BinaryMachine.Check
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Open (W Outside)
/-- The batch path finishes its salt in a tail appended to the checker: the salt's 160
transmitted bits are read at 235, `jal x1` at 237 enters the tail, which stores the
index-derived tag and leaves through `jal x0` at 2156, so the leaf returns to 238. -/
def saltJump (b : Bool) := if b then 2156 else 1117
def saltReturn (b : Bool) := if b then 238 else 1118
def saltCost (b : Bool) :=if b then 448 else 7
structure SaltGot (o : Oracle) (x : CheckInput) (s t : MachineState) (b : Bool) (r steps : Nat) : Prop where
  run : Flow o s t steps 0
  pc : t.pc=pcAt (saltJump b)
  data : readBuffer t saltBuf 24=(view b x).salt r
  mem : Outside s t saltBuf 32
  cursor : WireCursor b x t (peerBit r 0) (peerOffset r 0)
  keep : ∀ q,peerKeep q→t.getReg q=s.getReg q
  link : b=true → t.getReg .x1=pcAt 238

private theorem relink (z : MachineState) (v : Word) (l : z.getReg .x1=v) : z.setReg .x1 v=z := by
  have l' : z.regs .x1=v := l
  unfold MachineState.setReg
  simp only
  congr 1
  funext r'
  by_cases h : r'=.x1
  · subst h;simpa using l'.symm
  · simp [h]

theorem salt_call (o : Oracle) (z : MachineState) (b : Bool) (pc : z.pc=pcAt (saltJump b))
    (link : b=true → z.getReg .x1=pcAt 238) :
    Flow o z ((z.setReg .x1 (pcAt (saltReturn b))).setPC (pcAt 62)) 1 0 := by
  cases b
  · exact jump o z 1117 62 .x1 (by decide +kernel) pc
  · have j:=jump o z 2156 62 .x0 (by decide +kernel) pc
    have e : z.setReg .x1 (pcAt (saltReturn true))=z.setReg .x0 (pcAt (2156+1)) :=
      (relink z _ (link rfl)).trans rfl
    rw [e];exact j
end CommitGolfCandidate.Chained.BinaryMachine.Check
