import CommitGolfCandidate.RungAGroup
import CommitGolfCandidate.S4OpenEntry
namespace CommitGolfCandidate.RungA
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open S4.Machine (W byte indexBase)
open S4.Open (initial indices)
open Late (Trapdoor slice nodeAddress levelCount)
def savedTD (s : MachineState) : Trapdoor:=readBuffer s tdAddress 3355443200
theorem savedSlice (s : MachineState) (a n : Nat) (lo:tdAddress ≤ a) (hi:a+n ≤ indexBase) :
    slice (savedTD s) a n=readBuffer s a n := by
  unfold slice savedTD
  exact (read_buffer_slice s tdAddress 3355443200 (a-tdAddress) n (by unfold tdAddress indexBase at *;omega)).trans
    (congrArg (fun v=>readBuffer s v n) (show tdAddress+(a-tdAddress)=a by omega))

end CommitGolfCandidate.RungA
