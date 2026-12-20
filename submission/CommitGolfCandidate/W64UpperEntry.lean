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
set_option maxHeartbeats 80000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode QuartetCommit.physicalHeap

def upperStart (s : MachineState) := seq s Block.upInit
theorem unchanged (s : MachineState) : (upperStart s).mem=s.mem :=
  noStore s Block.upInit (by intro r j;simp [Block.upInit])

theorem upper_regs (s : MachineState) (r : Block.LAt s 1024) : Upper.BaseRegs (upperStart s) := by
  have a : s.getReg .x31=4294971448 := r.saved
  have z (q : Reg) (v : Word) (chk : (Sym.sym Block.upInit).reg q=.val v) : (upperStart s).getReg q=v :=
    Sym.reg s _ q (.val v) chk
  have same (q : Reg) (chk : (Sym.sym Block.upInit).reg q=.reg q) : (upperStart s).getReg q=s.getReg q :=
    Sym.reg s _ q (.reg q) chk
  have out := Sym.reg s Block.upInit .x8 (.plus (.reg .x31) (.val (signExtend12 4040))) (by decide +kernel)
  have heap := Sym.reg s Block.upInit .x9 (.plus (.reg .x31) (.val (signExtend12 4072))) (by decide +kernel)
  change (upperStart s).getReg .x8=s.getReg .x31+signExtend12 4040 at out
  change (upperStart s).getReg .x9=s.getReg .x31+signExtend12 4072 at heap
  rw [a] at out heap
  exact ⟨(same .x5 (by decide +kernel)).trans r.entry.sel,
    (same .x11 (by decide +kernel)).trans r.entry.width,(same .x13 (by decide +kernel)).trans r.entry.kind,
    heap,out,(same .x1 (by decide +kernel)).trans r.entry.mask⟩

theorem upper_pc (s : MachineState) (r : Block.LAt s 1024) : (upperStart s).pc=wordPC 193655 := by
  rw [upperStart,seq_pc,r.pc];rfl

theorem run_init (s : MachineState) (r : Block.LAt s 1024) :
    Runs Group.img s (Pure.pure (upperStart s)) 2 0 :=
  Straight.run Group.img s Block.upInit (show Listed Group.img s.pc (ops Block.upInit) from r.pc ▸ Block.upInit_site)

end CommitGolfCandidate.W64.Commit
