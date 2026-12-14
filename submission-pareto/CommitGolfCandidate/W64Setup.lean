import CommitGolfCandidate.W64CommonCode
import CommitGolfCandidate.GroupedSeed

namespace CommitGolfCandidate.W64.Setup
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype.RV64
open TwoPermutationPrototype.Grouped
open TwoPermutationPrototype.QuartetCommit (qSource qSalt)
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
private abbrev candidate := Artifact.submission.image .commit
attribute [local irreducible] execute writeBits ArtifactEncoding.decode

private theorem fetchSetup (s : MachineState) (i : Fin 38) (pc : s.pc=wordPC (0+i.val)) :
    fetch candidate s=some (.base ((setupOps[i.val]?).getD .EBREAK)) := by
  rw [commitFetch_eq s (0+i.val) (by have := i.isLt;omega) pc]
  exact fetch_setup s i pc

theorem pre_run (s : MachineState) (pc : s.pc=wordPC 0) (fuel : Nat) :
    execute candidate (13+fuel) s true = (do
      let e ← execute candidate fuel (prePrefix s 13) true; return e.charge 13 0) := by
  apply CommitGolfCandidate.execute_unit_steps (states := prePrefix s)
  intro i hi
  refine ⟨.base ((setupOps[i]?).getD .EBREAK),?_,?_,?_⟩
  · have here : (prePrefix s i).pc=wordPC (0+i) := by
      interval_cases i <;> simp only [prePrefix,setupOps,List.drop,List.take,List.foldl,execInstrBr,MachineState.setPC,pc] <;> rfl
    have cell := fetchSetup (prePrefix s i) ⟨0+i,by omega⟩ (by simpa only [Nat.zero_add,Nat.add_assoc] using here)
    interval_cases i <;> exact cell
  · interval_cases i <;> rfl
  · interval_cases i <;> rfl

theorem post_run (s : MachineState) (pc : s.pc=wordPC 14) (fuel : Nat) :
    execute candidate (24+fuel) s true = (do
      let e ← execute candidate fuel (postPrefix s 24) true; return e.charge 24 0) := by
  apply CommitGolfCandidate.execute_unit_steps (states := postPrefix s)
  intro i hi
  refine ⟨.base ((postOps[i]?).getD .EBREAK),?_,?_,?_⟩
  · have here : (postPrefix s i).pc=wordPC (14+i) := by
      interval_cases i <;> simp only [postPrefix,postOps,setupOps,List.drop,List.take,List.foldl,execInstrBr,MachineState.setPC,pc] <;> rfl
    have cell := fetchSetup (postPrefix s i) ⟨14+i,by omega⟩ (by simpa only [Nat.zero_add] using here)
    interval_cases i <;> exact cell
  · interval_cases i <;> rfl
  · interval_cases i <;> rfl

private theorem draw_run (pre : MachineState) (r : SeedRegs pre) (n : Nat) :
    execute candidate (1+n) pre true = (do
      let k ← liftM ($ᵗ Key : ProbComp Key)
      let z ← execute candidate n (writeBits pre (wordAddress (qSalt 0)+8) k) true
      return z.charge 4 0) := by
  have src : pre.getReg .x10=wordAddress (qSalt 0)+8 := r.target
  have valid : randomArgumentsValid pre=true := by rw [randomArgumentsValid,src,r.size];decide
  have cell : fetch candidate pre=some (.base .ECALL) := fetchSetup pre ⟨13,by decide⟩ r.pc
  have raw : execute candidate (1+n) pre true = (do
      let k ← liftM ($ᵗ BitVec (8*(pre.getReg .x11).toNat) : ProbComp (BitVec (8*(pre.getReg .x11).toNat)))
      let z ← execute candidate n (writeBits pre (pre.getReg .x10) k) true
      return z.charge (1+((pre.getReg .x11).toNat+7)/8) 0) := by
    rw [Nat.add_comm 1 n,execute,cell]
    simp only [r.selector,valid];rfl
  rw [r.size,src] at raw;exact raw

attribute [local irreducible] prePrefix postPrefix

theorem setup_run (s : MachineState) (e : CommitEntry s) (fuel : Nat) :
    execute candidate (38+fuel) s true = (do
      let key ← liftM ($ᵗ Key : ProbComp Key)
      let z ← execute candidate fuel (TwoPermutationPrototype.Grouped.readyState s key) true
      return z.charge 41 0) := by
  have r:=seed_registers s e
  rw [show 38+fuel=13+(1+(24+fuel)) by omega,pre_run s e.pc,draw_run _ r]
  simp only [bind_assoc];apply bind_congr;intro k
  rw [post_run _ (by rw [written_pc,r.pc];rfl)]
  simp only [TwoPermutationPrototype.Grouped.readyState,bind_assoc,pure_bind,Execution.charge]
  apply bind_congr;intro z;cases z;simp [Nat.add_assoc] <;> omega

end CommitGolfCandidate.W64.Setup
