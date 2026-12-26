import CommitGolfCandidate.W64Tile
import CommitGolfCandidate.GroupedSeededLeaves
import CommitGolfCandidate.GroupedQMeaning

namespace CommitGolfCandidate.W64.Commit
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open Grouped (Key chainSalts wordPC)
set_option Elab.async false
set_option autoImplicit false
set_option pp.maxSteps 120
set_option maxRecDepth 1800
set_option maxHeartbeats 30000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode

theorem ready (o : Oracle) (m : Message) (k : Key) (s : MachineState)
    (good : Grouped.Good o k m s.getReg (memoryView s) (Tile.first 1024)) :
    Grouped.TailReady o (pinnedFullLeafDigests (BiPermutation.equiv Block o.permutation) m (chainSalts o k)) k (memoryView s) := by
  constructor
  · intro g hg
    rw [Grouped.reply_word_eq,good.cells.replies g (by change 4*g+4≤16777216;omega),Grouped.quartet_reply_model]
  · intro j
    have h := good.msgs.key (1+j.val) (by omega) (by have := j.isLt;omega)
    unfold Grouped.keyWord
    unfold QuartetCommit.qSalt at h
    rw [show 1140851205+j.val=1140851204+2*0+(1+j.val) by omega,h]
    unfold Grouped.keyBlock;congr 1;omega

theorem keep_ready (o : Oracle) (d : DigestTape) (k : Key) (s t : MachineState)
    (initial : Grouped.TailReady o d k (memoryView s))
    (high : ∀ w, Grouped.unitFloor≤w → w<2^33 → memoryView t w=memoryView s w) :
    Grouped.TailReady o d k (memoryView t) := by
  constructor
  · intro g hg
    rw [←initial.replies g hg]
    funext j
    change memoryView t (Grouped.groupReplyWord g+j.val)=memoryView s (Grouped.groupReplyWord g+j.val)
    have hj : j.val<25 := j.isLt
    apply high
    all_goals
      simp only [Grouped.groupReplyWord,Grouped.unitFloor,Grouped.unitBase,Grouped.unitFirst,
        Grouped.unitStride,Grouped.cellFirst]
      split <;> omega
  · intro j
    exact (high _ (by unfold Grouped.keyWord Grouped.unitFloor Grouped.cellFirst;omega)
      (by have:=j.isLt;unfold Grouped.keyWord;omega)).trans (initial.key j)

end CommitGolfCandidate.W64.Commit
