import CommitGolfCandidate.RungALevels
import CommitGolfCandidate.RungCWord
import CommitGolfCandidate.RungABoundaryFacts
set_option Elab.async false
namespace CommitGolfCandidate.RungA
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open R4b (Agree alu aluGet aluKeep)
open S4.Machine (W indexBase)
open S4.Open (indices)
open Late (pcAt)
def edgePC (k r : Nat) := if r=k then 18165 else 17870
def edgeCost (k r : Nat) := if r+1=k then 1 else 2
end CommitGolfCandidate.RungA
