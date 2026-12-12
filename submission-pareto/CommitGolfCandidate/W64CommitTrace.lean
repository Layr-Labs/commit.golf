import CommitGolfCandidate.W64CommitBoundary
import CommitGolfCandidate.W64UpperLevels
import CommitGolfCandidate.W64RootCopy

namespace CommitGolfCandidate.W64.Commit
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open Grouped (Key chainSalts wordPC)
open Seg
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 5000
set_option pp.maxSteps 150
set_option maxHeartbeats 202048
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode QuartetCommit.physicalHeap
attribute [local irreducible] Outer.outer Outer.fixedOuter Upper.levels Upper.finalState Grouped.readyState rootPrefix

def phase (s : MachineState) := Upper.levels 16 (upperStart s)
def body (m : Message) (k : Key) : Trace := Outer.outer 0 1024 (start m k) >>= phase
def stage (o : Oracle) (m : Message) (k : Key) := Outer.fixedOuter o 0 1024 (start m k)
def terminal (o : Oracle) (m : Message) (k : Key) := Upper.finalState o 16 (upperStart (stage o m k))
def output (s : MachineState) : Execution := ⟨.success,rootPrefix s 10,505087351,43470847⟩

private theorem phase_run (s : MachineState) (r : Outer.At s 1024) :
    Runs Group.img s (phase s) (10+Upper.stepTotal 16) (Upper.callTotal 16) := by
  have b := Upper.run_all 16 (upperStart s) (by decide) (upper_regs s r) (upper_pc s r)
  have c := compose (next:=Upper.levels 16) (run_init s r) (by
    intro u h;simp only [support_pure,Set.mem_singleton_iff] at h;subst u;exact b)
  simpa only [Nat.zero_add,pure_bind,phase] using c

theorem body_run (m : Message) (k : Key) :
    Runs Group.img (start m k) (body m k) 200791370 43470847 := by
  have a:=Outer.outer_run 0 1024 (start m k) (by decide) (begin_regs m k)
  have b := compose a (fun t h => phase_run t (Outer.outer_post 0 1024 (start m k) t (by decide) (begin_regs m k) h))
  rw [Upper.totals.1,Upper.totals.2,show Outer.steps 0 1024=200397823 by decide] at b
  exact b

theorem body_post (m : Message) (k : Key) (t : MachineState) (hit : t∈support (body m k)) :
    Upper.BaseRegs t ∧ t.pc=wordPC 238937 := by
  rw [body,mem_support_bind_iff] at hit
  obtain ⟨s,hs,h⟩:=hit
  have r:=Outer.outer_post 0 1024 (start m k) s (by decide) (begin_regs m k) hs
  exact Upper.post_all 16 (upperStart s) t (by decide) (upper_regs s r) (upper_pc s r) h

theorem counted_body (o : Oracle) (m : Message) (k : Key) :
    o.run (body m k)=pure (terminal o m k,43470847) := by
  rw [body,oracle_run_bind,Outer.counted_outer _ _ _ _ (by decide),pure_bind]
  dsimp only [phase]
  rw [Upper.counted_all _ _ _ (by decide),pure_bind,Upper.totals.2];rfl

end CommitGolfCandidate.W64.Commit
