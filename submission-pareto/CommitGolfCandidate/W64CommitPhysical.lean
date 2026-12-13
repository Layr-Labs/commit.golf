import CommitGolfCandidate.W64CommitTrace
import CommitGolfCandidate.W64Serialize

namespace CommitGolfCandidate.W64.Commit
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open Grouped (Key chainSalts wordPC)
open Seg
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 5000
set_option pp.maxSteps 150
set_option maxHeartbeats 200000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode QuartetCommit.physicalHeap
attribute [local irreducible] Outer.outer Outer.fixedOuter Upper.levels Upper.finalState Grouped.readyState rootPrefix

theorem physical (o : Oracle) (m : Message) (k : Key) :
    let result := actual.readCommit (output (terminal o m k))
    result.1=root o m k ∧ Retained o m k result.2 := by
  let s:=stage o m k
  have hit : s∈support (Outer.outer 0 1024 (start m k)) := by
    apply writer_support (o.world.withAddCost Oracle.callCost) _ (s,(42388*1024:Nat))
    change (_,_)∈support (o.run (Outer.outer 0 1024 (start m k)));rw [Outer.counted_outer _ _ _ _ (by decide)];simp [s,stage]
  have r:=Outer.outer_post 0 1024 (start m k) s (by decide) (begin_regs m k) hit
  have ⟨good,nodes⟩:=Outer.outer_content o m k 0 1024 (start m k) (by decide) (begin_regs m k) (begin_good o m k) (empty_roots o m k _)
  let upper := upperStart s
  have init : Upper.Retains (QuartetCommit.physicalHeap o m (chainSalts o k)) (memoryView s) 16 upper := by
    constructor
    · intro j lo hi
      exact (read_buffer_memory_congr upper s (unchanged s) _ _).trans (nodes j lo hi)
    · intro w _ _;change upper.mem _=s.mem _;rw [show upper.mem=s.mem from unchanged s]
  have value := Upper.content_all o m (chainSalts o k) (memoryView s) 16 upper (by decide) (upper_regs s r) (upper_pc s r) init
  have termHit : terminal o m k∈support (body m k) := by
    apply writer_support (o.world.withAddCost Oracle.callCost) _ (terminal o m k,(43470847:Nat))
    change (_,_)∈support (o.run (body m k));rw [counted_body];simp
  have endRegs:=(body_post m k _ termHit).1
  apply serialize (terminal o m k) o m k (output (terminal o m k)) rfl endRegs.heap endRegs.out
  · intro n pos hi;exact value.nodes n pos hi
  · exact keep_ready _ _ _ s _ (ready o m k s good) value.high

noncomputable def stash (o : Oracle) (m : Message) (k : Key) : TD := (actual.readCommit (output (terminal o m k))).2

end CommitGolfCandidate.W64.Commit
