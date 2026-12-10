import CommitGolfCandidate.F64HashPack
import CommitGolfCandidate.F64Ecall

namespace CommitGolfCandidate.F64
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option Elab.async false
set_option maxHeartbeats 20000
attribute [local irreducible] DetRun writeBits readBuffer
theorem fullHash {img : Image} {s : MachineState} {ip src dst : Nat}
    (o : Oracle) (h : HashInput img s ip src dst) :
    let v := o.compression (readBuffer s src 64)
    HashEffect o img s (writeBits s (W dst) v) 1 dst v :=
  packageHash o img s dst (o.compression (readBuffer s src 64))
    (compressionQuery o img s (readBuffer s src 64) (W dst) (h.code s h.ipOk) h.mode
      (compressionInput s src dst h.source h.output h.bytes h.kind h.srcAlign h.dstAlign h.srcBound h.dstBound)
      h.output)

end CommitGolfCandidate.F64
