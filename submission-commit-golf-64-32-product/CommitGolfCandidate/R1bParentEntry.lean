import CommitGolfCandidate.R1bParentExecution
namespace TwoPermutationPrototype.RV64.R1bParents
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64 OracleComp

set_option maxRecDepth 8192

def setupOps : List Instr := [.LUI .x18 4096,.ADDI .x18 .x18 4064,.ADD .x18 .x9 .x18,.LUI .x6 4,.ADDI .x6 .x6 4095]
def setup (s : MachineState) (k : Nat) := (setupOps.take k).foldl execInstrBr s

/-- Four actual instructions realize the five-instruction reference state used in the tree-content proof. -/
private def shortOps : List Instr := [.LUI .x18 4096, .ADD .x18 .x8 .x18, .LUI .x6 4, .ADDI .x6 .x6 4095]
private def shortSetup (s : MachineState) (k : Nat) := (shortOps.take k).foldl execInstrBr s

private theorem setup_eq (s : MachineState) (pc : s.pc = 4184) (out : s.getReg .x8 = 4294971392)
    (heap : s.getReg .x9 = 4294971424) : shortSetup s 4 = setup (s.setPC 4180) 5 := by
  rcases s with ⟨regs, mem, code, start, committed, publicValues, privateInput, inputBufBase⟩
  change start = 4184 at pc
  simp only [MachineState.getReg] at out heap
  simp only [shortSetup, shortOps, setup, setupOps, List.take, List.foldl, execInstrBr,
    MachineState.setReg, MachineState.setPC, MachineState.getReg, MachineState.mk.injEq, and_true, true_and]
  simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, out, heap]
  constructor
  · funext r
    by_cases h : r = Reg.x6
    · subst r; rfl
    · by_cases k : r = Reg.x18
      · subst r; rfl
      · simp [h, k]
  · rw [pc]; rfl

private theorem short_run (s : MachineState) (pc : s.pc=4184) (fuel : Nat) :
    execute packedWideCommitImage (4+fuel) s true =
      (do let out ← execute packedWideCommitImage fuel (shortSetup s 4) true;return out.charge 4 0) := by
  apply execute_unit_steps (states:=shortSetup s)
  intro j hj
  have dec : ∀ k : Fin 4, Manifest.decodeBase (packed_wideCodeWord (22+k.val))=some (shortOps[k.val]?.getD .EBREAK) := by decide
  have here : (shortSetup s j).pc=BitVec.ofNat 64 (4096+4*(22+j)) := by
    interval_cases j <;> simp [shortSetup,shortOps,List.foldl,execInstrBr,MachineState.setPC,pc]
  refine ⟨.base (shortOps[j]?.getD .EBREAK),packed_wide_fetch_decoded (shortSetup s j) (22+j) (by omega) here _ (dec ⟨j,hj⟩),?_,?_⟩
  · interval_cases j <;> rfl
  · interval_cases j <;> rfl

theorem setupRun (s : MachineState) (pc : s.pc = 4184) (out : s.getReg .x8 = 4294971392)
    (heap : s.getReg .x9 = 4294971424) (fuel : Nat) :
    execute packedWideCommitImage (4+fuel) s true =
      (do let result ← execute packedWideCommitImage fuel (setup (s.setPC 4180) 5) true
          return result.charge 4 0) := by
  rw [short_run s pc, setup_eq s pc out heap]

theorem setupReady (s : MachineState) (pc : s.pc=4180) (regs : ParentRegs s 8388607) :
    Ready (setup s 5) 8388607 := by
  refine ⟨⟨regs.source,regs.target,regs.selector,regs.size,regs.primitive,regs.heap⟩,?_,?_,?_⟩
  · change s.pc+4+4+4+4+4=_
    rw [pc] <;> rfl
  · change s.getReg .x9+(16777216#64+signExtend12 4064)=_
    rw [regs.heap] <;> decide
  · change 16384#64+signExtend12 4095=16383#64
    decide

end TwoPermutationPrototype.RV64.R1bParents
