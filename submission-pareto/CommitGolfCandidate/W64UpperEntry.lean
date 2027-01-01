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

/-- The `lui` constant −2 MiB of the upper setup. -/
private abbrev minus2M : Word := BitVec.ofNat 64 (2^64-2097152)

/-- After the last tile the arena cursor `x12` sits on the last lane root, node 131071. -/
theorem entry_x12 (s : MachineState) (r : Block.LAt s 1024) :
    s.getReg .x12=BitVec.ofNat 64 (4294971424+32*131071) := by
  rw [r.entry.pointers .x12 ⟨.arena,Pointers.lead⟩ rfl]
  decide +kernel

theorem upper_regs (s : MachineState) (r : Block.LAt s 1024) : Upper.BaseRegs (upperStart s) := by
  have x12 := entry_x12 s r
  have same (q : Reg) (chk : (Sym.sym Block.upInit).reg q=.reg q) : (upperStart s).getReg q=s.getReg q :=
    Sym.reg s _ q (.reg q) chk
  have out := Sym.reg s Block.upInit .x8 (.plus (.plus (.reg .x12) (.val minus2M)) (.val minus2M)) (by decide +kernel)
  have heap := Sym.reg s Block.upInit .x9
    (.plus (.plus (.plus (.reg .x12) (.val minus2M)) (.val minus2M)) (.val (signExtend12 32))) (by decide +kernel)
  change (upperStart s).getReg .x8=s.getReg .x12+minus2M+minus2M at out
  change (upperStart s).getReg .x9=s.getReg .x12+minus2M+minus2M+signExtend12 32 at heap
  rw [x12] at out heap
  exact ⟨(same .x5 (by decide +kernel)).trans r.entry.sel,
    (same .x11 (by decide +kernel)).trans r.entry.width,(same .x13 (by decide +kernel)).trans r.entry.kind,
    heap.trans (by decide +kernel),out.trans (by decide +kernel),(same .x1 (by decide +kernel)).trans r.entry.mask⟩

/-- The setup leaves both cursors on node 65535 = 2^16−1, the first node of level 15. -/
theorem upper_cursor (s : MachineState) (r : Block.LAt s 1024) : Upper.Cursor (upperStart s) (2^16-1) := by
  have x12 := entry_x12 s r
  have src := Sym.reg s Block.upInit .x10 (.plus (.reg .x12) (.val (signExtend12 4064))) (by decide +kernel)
  have dst := Sym.reg s Block.upInit .x12 (.plus (.reg .x12) (.val minus2M)) (by decide +kernel)
  change (upperStart s).getReg .x10=s.getReg .x12+signExtend12 4064 at src
  change (upperStart s).getReg .x12=s.getReg .x12+minus2M at dst
  rw [x12] at src dst
  exact ⟨src.trans (by decide +kernel),dst.trans (by decide +kernel)⟩

theorem upper_pc (s : MachineState) (r : Block.LAt s 1024) : (upperStart s).pc=wordPC 193659 := by
  rw [upperStart,seq_pc,r.pc];rfl

theorem run_init (s : MachineState) (r : Block.LAt s 1024) :
    Runs Group.img s (Pure.pure (upperStart s)) 5 0 :=
  Straight.run Group.img s Block.upInit (show Listed Group.img s.pc (ops Block.upInit) from r.pc ▸ Block.upInit_site)

end CommitGolfCandidate.W64.Commit
