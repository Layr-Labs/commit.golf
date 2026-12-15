import CommitGolfCandidate.GroupedSeed
import CommitGolfCandidate.TwoPermutationPackedCommitFetch
import CommitGolfCandidate.TwoPermutationPackedZeroLeaves
import CommitGolfCandidate.TwoPermutationMixedParentPhase

/-! The whole P4 commit run: the key prologue, the grouped leaf scan over all 2^24 leaves, ba70281d's leaf truncation
pass (one `sb zero` per leaf), and 04680e02's parent sweep (levels one to three at 240 bits, the rest at 238 bits) and root copy. Exact: every run takes 273,039,548 steps, 636,055,736 cycles
and 51,859,455 oracle calls. (04680e02 `TwoPermutationPackedCommit`, with the chain expansion
and the old leaf loop replaced.) -/

namespace TwoPermutationPrototype.Grouped
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp CommitGolfCandidate TwoPermutationPrototype.RV64

set_option maxRecDepth 60000
set_option maxHeartbeats 1700000
attribute [local irreducible] execute parentSetup rootPrefix

theorem image_eq : image = packedWideCommitImage := rfl

def postLeaves (leaves : MachineState) : OracleComp World MachineState := do
  let parents ← mixedParents (zeroEntry leaves)
  return rootPrefix parents 10

theorem live_end_pc (s : MachineState) (r : Live s N) : s.pc=184608 := by
  have h := r.pc
  simp only [startPC,if_pos rfl] at h
  exact h

theorem post_leaves_run (leaves : MachineState) (r : Live leaves N) (fuel : Nat) :
    execute image (zeroEntryCost+(71310637+(11+fuel))) leaves true =
      (do let result ← postLeaves leaves
          return ⟨.success,result,205660475,16777215⟩) := by
  have pc := live_end_pc leaves r
  have regs := zero_entry_ready leaves pc r.selector r.heapBase r.strideBase r.quartet r.stop
  rw [image_eq,zero_entry_execute leaves pc r.strideBase r.quartet r.stop,mixed_parent_phase _ _ regs.1 regs.2.1]
  simp only [postLeaves,bind_assoc]
  apply bind_congr_of_forall_mem_support
  intro parents reached
  obtain ⟨terms,ppc,out⟩ := mixed_parent_phase_post _ regs.1 regs.2.1 reached
  rw [execute_packed_root parents ppc terms.heap (out.trans (regs.2.2.trans r.out))]
  simp only [bind_assoc,pure_bind,Execution.charge,zeroEntryCost]

theorem S_N : S N=184684544 := by decide
theorem Q_N : Q N=35082240 := by decide
theorem C_N : C N=430260224 := by decide

def scanBody (ready : MachineState) : OracleComp World MachineState := do
  let leaves ← scan N 0 ready
  postLeaves leaves

theorem scan_body_run (ready : MachineState) (r : Live ready 0) (fuel : Nat) :
    execute image (184684544+(zeroEntryCost+(71310637+(11+fuel)))) ready true =
      (do let result ← scanBody ready
          return ⟨.success,result,635920699,51859455⟩) := by
  have scanned := run_scan N 0 ready (by decide) r (zeroEntryCost+(71310637+(11+fuel)))
  rw [show S (0+N)-S 0=184684544 by decide,show C (0+N)-C 0=430260224 by decide,
    show Q (0+N)-Q 0=35082240 by decide] at scanned
  rw [scanned]
  simp only [scanBody,bind_assoc]
  apply bind_congr_of_forall_mem_support
  intro leaves reached
  have live : Live leaves N := by simpa using scan_post N 0 ready leaves (by decide) r reached
  rw [post_leaves_run leaves live fuel]
  simp only [bind_assoc,pure_bind,Execution.charge]

def body (ready : MachineState) : OracleComp World MachineState := scanBody (enter ready)

theorem entry_fetch (ready : MachineState) (pc : ready.pc=wordPC 21) :
    fetch image ready=some (.base (.JAL .x0 237824)) := fetch_decoded ready 21 (by decide) pc _ (by decide +kernel)

theorem entry_jump (ready : MachineState) (pc : ready.pc=wordPC 21) :
    ordinaryStep ready (.base (.JAL .x0 237824))=some (enter ready) := by
  simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,enter,pc,MachineState.setPC,MachineState.setReg] <;> rfl

theorem body_run (ready : MachineState) (pc : ready.pc=wordPC 21) (r : Live (enter ready) 0) (fuel : Nat) :
    execute image (1+(184684544+(zeroEntryCost+(71310637+(11+fuel))))) ready true =
      (do let result ← body ready
          return ⟨.success,result,635920700,51859455⟩) := by
  rw [Nat.add_comm 1,execute_ordinary_step _ _ _ _ _ _ (entry_fetch ready pc) (entry_jump ready pc)]
  rw [scan_body_run _ r fuel]
  simp only [body,bind_assoc,pure_bind,Execution.charge,instructionCycles]

def commitTrace (initial : MachineState) : OracleComp World Execution := do
  let k ← liftM ($ᵗ BitVec 192 : ProbComp (BitVec 192))
  let state ← body (keyReady initial k)
  return ⟨.success,state,635920724,51859455⟩

end TwoPermutationPrototype.Grouped
