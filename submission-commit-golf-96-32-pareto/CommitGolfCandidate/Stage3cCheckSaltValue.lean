import CommitGolfCandidate.Stage3cCheckTag
set_option Elab.async false
namespace CommitGolfCandidate.Chained.BinaryMachine.Check
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Open (W Outside)
def saltJump (b : Bool) := if b then 237 else 1117
def saltCost (b : Bool) :=if b then 454 else 7
structure SaltGot (o : Oracle) (x : CheckInput) (s t : MachineState) (b : Bool) (r steps : Nat) : Prop where
  run : Flow o s t steps 0
  pc : t.pc=pcAt (saltJump b)
  data : readBuffer t saltBuf 24=(view b x).salt r
  mem : Outside s t saltBuf 64
  cursor : WireCursor b x t (peerBit r 0) (peerOffset r 0)
  keep : ∀ q,peerKeep q→t.getReg q=s.getReg q
end CommitGolfCandidate.Chained.BinaryMachine.Check
