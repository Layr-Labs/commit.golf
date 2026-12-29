import CommitGolfCandidate.R4ParentLane
import CommitGolfCandidate.R4Known

set_option Elab.async false
namespace CommitGolfCandidate.R4
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Late (pcAt rowAddress nodeAddress)
theorem plusPC (p k : Nat) : pcAt p+Z (4*k)=pcAt (p+k) := by unfold pcAt;rw [←BitVec.ofNat_add];apply congrArg (BitVec.ofNat 64);omega
end CommitGolfCandidate.R4
