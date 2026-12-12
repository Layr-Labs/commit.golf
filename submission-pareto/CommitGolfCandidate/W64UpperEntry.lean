import CommitGolfCandidate.W64Outer
import CommitGolfCandidate.W64UpperMeaning

namespace CommitGolfCandidate.W64.Commit
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open Grouped (Key chainSalts wordPC)
open Seg Straight
set_option Elab.async false
set_option autoImplicit false
set_option pp.maxSteps 120
set_option maxRecDepth 1800
set_option maxHeartbeats 30000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode QuartetCommit.physicalHeap

def upperStart (s : MachineState) := seq s Block.upInit
theorem unchanged (s : MachineState) : (upperStart s).mem=s.mem :=
  noStore s Block.upInit (by intro r j;simp [Block.upInit])

theorem upper_regs (s : MachineState) (r : Outer.At s 1024) : Upper.BaseRegs (upperStart s) := by
  have a : s.getReg .x10=4294971448 :=
    r.msg.trans (Block.msg_value 1023)
  have b : s.getReg .x24=9126809632 := r.counter
  have z (q : Reg) (v : Word) (chk : (Sym.sym Block.upInit).reg q=.val v) : (upperStart s).getReg q=v :=
    Sym.reg s _ q (.val v) chk
  have out := Sym.reg s Block.upInit .x8 (.plus (.reg .x10) (.val (signExtend12 4040))) (by decide +kernel)
  have heap := Sym.reg s Block.upInit .x9 (.minus (.minus (.reg .x24) (.val 4294967296)) (.val 536870912)) (by decide +kernel)
  change (upperStart s).getReg .x8=s.getReg .x10+signExtend12 4040 at out
  change (upperStart s).getReg .x9=(s.getReg .x24-4294967296)-536870912 at heap
  rw [a] at out;rw [b] at heap
  exact ⟨(Sym.reg s Block.upInit .x5 (.reg .x5) (by decide +kernel)).trans r.selector,
    z .x11 64 (by decide +kernel),z .x13 0 (by decide +kernel),heap,out,z .x6 16383 (by decide +kernel)⟩

theorem upper_pc (s : MachineState) (r : Outer.At s 1024) : (upperStart s).pc=wordPC 195774 := by
  rw [upperStart,seq_pc,r.pc];rfl

theorem run_init (s : MachineState) (r : Outer.At s 1024) :
    Runs Group.img s (Pure.pure (upperStart s)) 10 0 :=
  Straight.run Group.img s Block.upInit (show Listed Group.img s.pc (ops Block.upInit) from r.pc ▸ Block.upInit_site)

end CommitGolfCandidate.W64.Commit
