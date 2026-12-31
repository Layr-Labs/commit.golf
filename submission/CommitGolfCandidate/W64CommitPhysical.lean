import CommitGolfCandidate.W64CommitTrace
import CommitGolfCandidate.W64Serialize

namespace CommitGolfCandidate.W64.Commit
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open Grouped (Key chainSalts wordPC)
open Seg Straight
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 5000
set_option pp.maxSteps 150
set_option maxHeartbeats 600000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode QuartetCommit.physicalHeap
attribute [local irreducible] Outer.outer Outer.fixedOuter Block.louter Block.fixedLOuter Upper.levels Upper.finalState Grouped.readyState rootPrefix

theorem physical (o : Oracle) (m : Message) (k : Key) :
    let result := actual.readCommit (output (terminal o m k))
    result.1=root o m k ∧ Retained o m k result.2 := by
  let s0:=mid o m k
  have hit0 : s0∈support (Outer.outer 0 1024 (start m k)) := by
    apply writer_support (o.world.withAddCost Oracle.callCost) _ (s0,(38356*1024:Nat))
    change (_,_)∈support (o.run (Outer.outer 0 1024 (start m k)));rw [Outer.counted_outer _ _ _ _ (by decide)];simp [s0,mid]
  have r0:=Outer.outer_post 0 1024 (start m k) s0 (by decide) (begin_regs m k) hit0
  have good0:=Outer.outer_content o m k 0 1024 (start m k) (by decide) (begin_regs m k) (begin_good o m k)
  let s1:=laneStart s0
  have entered (w : Nat) : memoryView s1 w=memoryView (seq s0 Block.initOps) w :=
    MachineState.getMem_setPC
  have r1:=init_lat s0 r0
  have good1 : Grouped.Good o k m s1.getReg (memoryView s1) (Tile.first 1024) :=
    good_after_parents o k m s0.getReg s1.getReg (memoryView s0) (memoryView s1) _ (by decide) (by decide) good0
      (fun w top low _ => (entered w).trans (Straight.outside s0 Block.initOps w low top))
  let s:=stage o m k
  have hit : s∈support (Block.louter 0 1024 s1) := by
    apply writer_support (o.world.withAddCost Oracle.callCost) _ (s,(4032*1024:Nat))
    change (_,_)∈support (o.run (Block.louter 0 1024 s1));rw [Block.counted_louter];simp [s,stage,s1,s0]
  have r:=Block.louter_post 0 1024 s1 s (by decide) r1 hit
  have ⟨good,nodes⟩:=Block.louter_content o m k 0 1024 s1 (by decide) r1 good1 (empty_roots o m k _)
  let upper := upperStart s
  have init : Upper.Retains (QuartetCommit.physicalHeap o m (chainSalts o k)) (memoryView s) 16 upper := by
    constructor
    · intro j lo hi
      apply (read_buffer_memory_congr upper s (unchanged s) _ _).trans
      have eq:=nodes j lo hi 0 (by decide)
      simp [Slots.indexSlot,Slots.indexAt,Slots.localNode] at eq
      exact eq
    · intro w _ _;change upper.mem _=s.mem _;rw [show upper.mem=s.mem from unchanged s]
  have value := Upper.content_all o m (chainSalts o k) (memoryView s) 16 upper (by decide) (upper_regs s r) (fun _ => upper_cursor s r) (upper_pc s r) init
  have termHit : terminal o m k∈support (body m k) := by
    apply writer_support (o.world.withAddCost Oracle.callCost) _ (terminal o m k,(43470847:Nat))
    change (_,_)∈support (o.run (body m k));rw [counted_body];simp
  have endRegs:=(body_post m k _ termHit).1
  apply serialize (terminal o m k) o m k (output (terminal o m k)) rfl endRegs.heap endRegs.out
  · intro n pos hi;exact value.nodes n pos hi
  · intro g lo hi i h
    let n:=g+Slots.indexSlot g i
    have cap : 65536≤n ∧ n<9400000 := by unfold n Slots.indexSlot Slots.stripe Slots.bridge;split_ifs <;> omega
    apply Eq.trans _ (nodes g lo hi i h)
    change readBuffer (terminal o m k) (8*treeWord n) 32 = readBuffer s (8*treeWord n) 32
    apply aligned_buffer_eq _ _ _ (by decide)
    intro j hj
    apply (value.high (treeWord n+j) (by unfold treeWord;omega) (by unfold treeWord;omega)).trans
    have w := read_digest_word s (8*treeWord n) j (by omega) hj
    simpa only [memoryView,wordAddress,Nat.mul_add] using w.symm
  · exact keep_ready _ _ _ s _ (ready o m k s good) (fun w lo hi =>
      value.high w (by unfold Grouped.unitFloor Grouped.cellFirst at lo;omega) hi)

noncomputable def stash (o : Oracle) (m : Message) (k : Key) : TD := (actual.readCommit (output (terminal o m k))).2

end CommitGolfCandidate.W64.Commit
