import CommitGolfCandidate.F64HashTypes

namespace CommitGolfCandidate.F64
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option Elab.async false
set_option maxHeartbeats 12000
attribute [local irreducible] execute readBuffer writeBits DetRun

theorem writePC {bits : Nat} (s : MachineState) (dst : Word) (v : BitVec bits) :
    (writeBits s dst v).pc=s.pc+4 := by
  unfold writeBits
  exact rfl

theorem packageHash (o : Oracle) (im : Image) (s : MachineState) (dst : Nat) (v : BitVec 256)
    (r : DetRun o im s 1 (writeBits s (W dst) v) 8 1) :
    HashEffect o im s (writeBits s (W dst) v) 1 dst v where
  run := r
  next := writePC s (W dst) v
  stable := fun g _ => writeBits_register s (W dst) v g
  mem := rfl


end CommitGolfCandidate.F64
