import CommitGolfCandidate.W64Contract
import CommitGolfCandidate.W64SerializeAux

namespace CommitGolfCandidate.W64
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 TwoPermutationPrototype
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 1800
set_option maxHeartbeats 30000
attribute [local irreducible] readBuffer ArtifactEncoding.decode rootPrefix
attribute [local irreducible] QuartetCommit.physicalHeap

/-- Intermediate heap nodes can contain arbitrary leftovers, even after the final group.
Complete the auxiliary heap with the actual leftovers to reuse the accepted serializer. -/
theorem serialize (parents : MachineState) (o : Oracle) (m : Message) (k : BitVec 192)
    (res : Execution) (state : res.state=rootPrefix parents 10)
    (heapReg : parents.getReg .x9=4294971424) (outReg : parents.getReg .x8=4294971392)
    (lower : ∀ n, 0<n → n<131072 →
      nodeDigest parents n=QuartetCommit.physicalHeap o m (Grouped.chainSalts o k) n)
    (cache : ∀ g, 65536≤g → g<131072 → ∀ i, i<11 →
      nodeDigest parents (g+Slots.indexSlot g i)=
        QuartetCommit.physicalHeap o m (Grouped.chainSalts o k) (Slots.indexAt g (Slots.localNode i)))
    (ready : Grouped.TailReady o (pinnedFullLeafDigests (BiPermutation.equiv Block o.permutation) m
      (Grouped.chainSalts o k)) k (memoryView parents)) :
    (actual.readCommit res).1=root o m k ∧ Retained o m k (actual.readCommit res).2 := by
  let d := pinnedFullLeafDigests (BiPermutation.equiv Block o.permutation) m (Grouped.chainSalts o k)
  have facts := serializeAux parents (QuartetCommit.physicalHeap o m (Grouped.chainSalts o k))
    o d k res state heapReg outReg lower ready
  let out := Grouped.actual.readCommit res
  have node (n : Nat) (pos : 0<n) (hi : n<131072) :
      out.2.extractLsb' (256*n) 256 = QuartetCommit.physicalHeap o m (Grouped.chainSalts o k) n :=
    facts.2.1 n pos hi
  have report : actual.readCommit res = out := by
    let addr : Nat := 4294971392
    let tdAddr : Nat := 4294971424
    change (readBuffer res.state addr DIGEST_BYTES, readBuffer res.state tdAddr 5100273664) =
      (readBuffer res.state addr DIGEST_BYTES, readBuffer res.state tdAddr 5100273664)
    rfl
  refine ⟨(congrArg Prod.fst report).trans facts.1, ?_⟩
  rw [report]
  refine ⟨?_,node,facts.2.2.1,facts.2.2.2⟩
  intro g lo hi i h
  let n:=g+Slots.indexSlot g i
  have bound : n<9400000 := by unfold n Slots.indexSlot Slots.stripe Slots.bridge;split_ifs <;> omega
  have slice := read_buffer_slice (rootPrefix parents 10) 4294971424 Grouped.actual.sizes.trapdoor (32*n) 32
    (by change 32*n+32≤5100273664;omega)
  rw [show 8*(32*n)=256*n by omega,show 4294971424+32*n=8*treeWord n by unfold treeWord;omega] at slice
  simp only [out,Submission.readCommit,state]
  apply slice.trans
  rw [root_preserves_heap_buffer parents outReg _ 32 (by unfold treeWord;omega) (by unfold treeWord;omega) (by decide)]
  exact cache g lo hi i h

end CommitGolfCandidate.W64
