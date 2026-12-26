import CommitGolfCandidate.ReconstructedCommitSetup

namespace CommitGolfCandidate.Reconstruction.CommitSetup
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp CommitControl CommitBlocks CommitSlices

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
attribute [local irreducible] ArtifactEncoding.decode

private theorem seedPC (s : MachineState) (pc : s.pc = 4096) :
    (seedState s 7).pc + 4 = addr 8419 := by
  rw [seed_syscall_pc s pc]; rfl

private theorem seedCounter (s : MachineState) :
    (seedState s 7).getReg .x20 = s.getReg .x20 := by
  simp [seedState, seedOps, execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.getReg]

private theorem writePC {n : Nat} (s : MachineState) (a : Word) (v : BitVec n) :
    (writeBits s a v).pc = s.pc+4 := rfl

private theorem lastStep (s : MachineState) (pc : s.pc = addr 8419)
    (counter : s.getReg .x20 = 0) :
    ∀ r ∈ support (execute im 1 s true),
      r.cycles = 1 ∧ r.oracleCalls = 0 ∧ At (addr 8420) 0 r.state := by
  have f := fetch_at 8419 (.base (.ADDI .x5 .x0 0)) (by rfl) s pc
  intro r hr
  rw [execute_ordinary_step im (.base (.ADDI .x5 .x0 0)) s
    (execInstrBr s (.ADDI .x5 .x0 0)) 0 true f rfl] at hr
  simp only [execute,pure_bind,support_pure,Set.mem_singleton_iff] at hr
  subst r
  exact ⟨rfl,rfl,(congrArg (·+4) pc).trans (addr_next 8419).symm,rfl,counter⟩

attribute [local irreducible] execute seedState writeBits

/-- Model: 9f1819fe `boot` (this file): `actual_seed_prefix` (8 steps, 33,554,440 cycles, RANDOM at
word 8418) and the `addi x5,x0,0` at word 8419 (`fetch_at 8419`). -/
theorem boot (initial : MachineState) (pc : initial.pc = 4096) (counter : initial.getReg .x20 = 0) :
    ∀ r ∈ support (execute im 9 initial true),
      r.cycles = 33554441 ∧ r.oracleCalls = 0 ∧ At (addr 8420) 0 r.state := by
  have h := actual_seed_prefix initial pc 1
  intro r hr
  change r ∈ support (execute (Artifact.submission.image .commit) (8+1) initial true) at hr
  rw [h] at hr
  simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hr
  obtain ⟨seed,_,run,runMem,rfl⟩ := hr
  have post := lastStep _ ((writePC _ _ _).trans (seedPC initial pc))
    ((writeBits_register ..).trans ((seedCounter initial).trans counter)) run runMem
  simpa only [Execution.charge,post.1,post.2.1,Nat.zero_add,true_and] using post.2.2

end CommitGolfCandidate.Reconstruction.CommitSetup
