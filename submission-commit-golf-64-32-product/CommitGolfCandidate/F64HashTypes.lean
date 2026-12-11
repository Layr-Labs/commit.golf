import CommitGolfCandidate.F64Exec
import CommitGolfCandidate.TwoPermutationPackedParentMask

set_option Elab.async false
namespace CommitGolfCandidate.F64
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 TwoPermutationPrototype.RV64
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
attribute [local irreducible] execute readBuffer writeBits DetRun

abbrev W (n : Nat) := BitVec.ofNat 64 n

def Site (image : Image) (word : Nat) (op : Instr) : Prop :=
  ∀ s : MachineState, s.pc = W (4096+4*word) → fetch image s = some (.base op)

structure HashEffect (o : Oracle) (img : Image) (s t : MachineState) (steps dst : Nat)
    (digest : BitVec 256) : Prop where
  run : DetRun o img s steps t (steps+7) 1
  next : t.pc = s.pc + W (4*steps)
  stable : ∀ r : Reg, r ≠ .x7 → t.getReg r = s.getReg r
  mem : t.mem = (writeBits s (W dst) digest).mem

structure HashInput (img : Image) (s : MachineState) (ip src dst : Nat) : Prop where
  ipOk : s.pc = W (4096+4*ip)
  code : Site img ip .ECALL
  mode : s.getReg .x5 = 0
  bytes : s.getReg .x11 = 64
  kind : s.getReg .x13 = 0
  source : s.getReg .x10 = W src
  output : s.getReg .x12 = W dst
  srcAlign : src % 8 = 0
  dstAlign : dst % 8 = 0
  srcBound : src+64 ≤ MEMORY_BYTES
  dstBound : dst+32 ≤ MEMORY_BYTES

end CommitGolfCandidate.F64
