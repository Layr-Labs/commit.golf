import CommitGolfCandidate.GradedFusion.FusionSparseTools
import CommitGolfCandidate.GradedFusion.FusionOpener
import CommitGolfCandidate.F64BLow

namespace GradedFusion.Honest
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open CommitGolfCandidate CommitGolfCandidate.F64 TwoPermutationPrototype
open TwoPermutationPrototype.Sampling
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 20000
attribute [local irreducible] execute readBuffer ArtifactEncoding.decode

/-- The fused low-node proof needs only the permutation replies. The higher
    internal nodes may follow any certified hash construction. -/
theorem lowNodesFromReplies {width : Nat} (o : Oracle) (msg : Message) (salts : CompleteSaltTape)
    (td : BitVec width) (reps : ∀ i : Index, slice td (replyOffset+200*i.val) 200 = reply o msg salts i)
    (h j : Nat) (bound : h≤6) (inside : j<2^(24-h)) :
    node (parent .B o.compression) (rawLeaf td) h j = heap referenceB o msg salts (2^(24-h)+j) := by
  let leaves := c3pFullLeafDigests o.compression (BiPermutation.equiv Block o.permutation) msg salts
  change _ = Hybrid.heap o.compression leaves _
  induction h generalizing j with
  | zero =>
    let i : Index := ⟨j,inside⟩
    have leaf := Hybrid.heap_leaf o.compression leaves i
    have raw : rawLeaf td i.val = c3pDigestWindow i (reply o msg salts i) := by
      unfold rawLeaf; rw [reps i]; rfl
    exact raw.trans leaf.symm
  | succ h ih =>
    have small : h≤5 := by omega
    have pow : 2^(24-h) = 2*2^(24-(h+1)) := by interval_cases h <;> decide
    have pos : 0<2^(24-(h+1))+j := by positivity
    have hi : 2^(24-(h+1))+j < LENGTH := by
      change _ < 16777216
      interval_cases h <;> norm_num at * <;> omega
    rw [node,Hybrid.heap_parent o.compression leaves _ ⟨pos,hi⟩,
      ih (2*j) (by omega) (by omega),ih (2*j+1) (by omega) (by omega),
      lowProjection _ _ _ (by omega) bound inside]
    rw [pow]
    rw [show 2*(2^(24-(h+1))+j) = 2*2^(24-(h+1))+2*j by ring,
      show 2*2^(24-(h+1))+2*j+1 = 2*2^(24-(h+1))+(2*j+1) by omega]

/-- Every internal node observable by the proof encoder contains the intended
    digest after reconstruction, allowing different hashes in the upper tree. -/
theorem readableAfter (o : Oracle) (m : Message) (salts : CompleteSaltTape) (ps : Positions)
    (pre post : MachineState) (fixed : Rebuilt .B (parent .B o.compression) ps pre post)
    (expected : Nat → BitVec 256)
    (high : ∀ n, 0<n → n<2^19 → readBuffer pre (tdBase+32*n) 32 = expected n)
    (low : ∀ n, 2^19≤n → n<LENGTH → heap referenceB o m salts n = expected n)
    (reps : ∀ i : Index, slice (readBuffer pre tdBase tdBytes) (replyOffset+200*i.val) 200 = reply o m salts i) :
    ∀ n, BReader.readable ps n → readBuffer post (tdBase+32*n) 32 = expected n := by
  intro n wanted
  rcases wanted with ⟨pos,hi⟩ | ⟨h,j,sel,rfl⟩
  · rw [GradedSparse.windowFrame (s:=pre) (fun k hk => GradedSparse.keptUpper fixed _ (by omega))]
    exact high n pos hi
  · have hb := selectedBound ps sel
    have loH := sel.1
    have hiH := sel.2.1
    have scale : LENGTH/2^h=2^(24-h) := by interval_cases h <;> decide
    rw [fixed.nodes h j sel,scale,lowNodesFromReplies o m salts _ reps h j (by omega) hb]
    apply low
    · interval_cases h <;> norm_num at * <;> omega
    · change _ < 16777216
      interval_cases h <;> norm_num at * <;> omega

theorem repliesAfter (o : Oracle) (m : Message) (salts : CompleteSaltTape) (ps : Positions)
    (pre post : MachineState) (fixed : Rebuilt .B (parent .B o.compression) ps pre post)
    (reps : ∀ i : Index, readBuffer pre (tdBase+replyOffset+200*i.val) 200 = reply o m salts i) :
    ∀ i : Index, readBuffer post (tdBase+replyOffset+200*i.val) 200 = reply o m salts i := by
  intro i
  have size := i.isLt
  change i.val < 16777216 at size
  rw [GradedSparse.windowFrame (s:=pre) (t:=post) (a:=tdBase+replyOffset+200*i.val) (width:=200) ?_]
  · exact reps i
  · intro k hk
    apply fixed.frame _ (by unfold tdBase replyOffset; omega)
    intro h j sel
    have small := selectedBound ps sel
    obtain ⟨lo,hi,_⟩ := sel
    right
    interval_cases h <;> norm_num [tdBase,LENGTH,LOG_LENGTH,replyOffset] at small ⊢ <;> omega

end GradedFusion.Honest
