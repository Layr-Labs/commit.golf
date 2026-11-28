import CommitGolfCandidate.R4ParentCode
import CommitGolfCandidate.R4Mask
namespace CommitGolfCandidate.R4
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Late (pcAt pc_succ rowAddress nodeAddress)

structure Env (s : MachineState) : Prop where
  mode : s.getReg .x5=0
  kind : s.getReg .x13=0
  width : s.getReg .x11=96
  root : s.getReg .x26=4294971392

end CommitGolfCandidate.R4
