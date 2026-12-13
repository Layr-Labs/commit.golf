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
attribute [local irreducible] QuartetCommit.physicalHeap Grouped.packedOutput Grouped.seededLeaves Grouped.fixedScan

/-- Intermediate heap nodes can contain arbitrary leftovers, even after the final group.
Complete the auxiliary heap with the actual leftovers to reuse the accepted serializer. -/
theorem serialize (parents : MachineState) (o : Oracle) (m : Message) (k : Grouped.Key)
    (res : Execution) (state : res.state=rootPrefix parents 10)
    (heapReg : parents.getReg .x9=4294971424) (outReg : parents.getReg .x8=4294971392)
    (lower : ∀ n, 0<n → n<131072 →
      nodeDigest parents n=QuartetCommit.physicalHeap o m (Grouped.chainSalts o k) n)
    (ready : Grouped.TailReady o (pinnedFullLeafDigests (BiPermutation.equiv Block o.permutation) m
      (Grouped.chainSalts o k)) k (memoryView parents)) :
    (actual.readCommit res).1=root o m k ∧ Retained o m k (actual.readCommit res).2 := by
  let d := pinnedFullLeafDigests (BiPermutation.equiv Block o.permutation) m (Grouped.chainSalts o k)
  have facts := serializeAux parents (QuartetCommit.physicalHeap o m (Grouped.chainSalts o k))
    o d k res state heapReg outReg lower ready
  let out := Grouped.actual.readCommit res
  have original (g : Nat) (hg : g<4194304) :
      Grouped.trapdoorGroupReply (GroupedOpening.Layout2V2.stash o m k) g =
        o.permutation (quartetEncode (Quartet.quartetPayload d g)) :=
    (Grouped.physical_results o m k).2.2.1 g hg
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
  exact (congrArg Prod.snd report).symm ▸
    (show Retained o m k out.2 from ⟨node,fun g hg => (facts.2.2.1 g hg).trans (original g hg).symm,facts.2.2.2⟩)

end CommitGolfCandidate.W64
