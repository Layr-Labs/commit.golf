import CommitGolfCandidate.GradedFusion.FusionUpperContent
import CommitGolfCandidate.GradedFusion.FusionCommitDist

namespace GradedFusion.Honest
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate.F64 GradedParent GradedParent.C9
open GradedParent.C2.T (H)
open GradedTwoPermutation GradedTwoPermutation.RV64
open TwoPermutationPrototype.Sampling (PairWord pairedSaltTape)
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
attribute [local irreducible] execute writeBits List.range List.mapM

theorem cutUpper (o : Oracle) (m : Message) (w : List (List PairWord)) (good : GoodDraws w) :
    let s := upperState o m w
    let X := (checkEvaluation o (upperTrace s)).1
    NC (cutTree o m w) 0 X ∧ Fr8 s X := by
  intro s X
  have tree (i : Nat) (pos : 0 < i) (hi : i < 262144) (lane : i < 256 ∨ 65536 ≤ i) :
      cutTree o m w i = R1bParents.retained i (o.compression (cutTree o m w (2*i+1) ++ cutTree o m w (2*i))) := by
    simp only [cutTree,ite_eq_left (show i<524288 by omega),ite_eq_left (show 2*i<524288 by omega),
      ite_eq_left (show 2*i+1<524288 by omega),realTree]
    exact graded_lane _ _ i pos (by omega) lane
  have par (hh : H) : ParH o.compression (cutTree o m w) hh := by
    intro n low hi
    have := lo_le hh
    simp only [cutTree,ite_eq_left (show n<524288 by omega),ite_eq_left (show 2*n<524288 by omega),
      ite_eq_left (show 2*n+1<524288 by omega),realTree]
    exact graded_par _ _ hh n low hi
  have can : Canon (cutTree o m w) := by
    intro j low hi
    rw [cutTree,ite_eq_left (by omega)]
    exact graded_canon _ _ j low hi
  have z (i : Nat) (hi : i<8) : memoryView s i=0 := scratchAtUpper o m w good i hi
  have pad : PadA (memoryView s) 0 :=
    ⟨z 4 (by decide),z 5 (by decide),z 6 (by decide),by rw [z 7 (by decide)]; rfl⟩
  exact checkedUpperContent o _ s (gradedReady o m w good).1 tree par can (cutContents o m w good) pad

theorem endContents (o : Oracle) (m : Message) (w : List (List PairWord)) (good : GoodDraws w) :
    let R := endState o m w
    readBuffer R rootBase 32 = realTree o m w 1 ∧
    (∀ n, 0<n → n<524288 → readBuffer R (tdBase+32*n) 32=realTree o m w n) ∧
    (∀ i : Index, readBuffer R (tdBase+replyOffset+200*i.val) 200 =
      reply o m (pairedSaltTape w.flatten) i) := by
  intro R
  let s := upperState o m w
  let F := (checkEvaluation o (upperTrace s)).1
  obtain ⟨nodes,frame⟩ := cutUpper o m w good
  change NC (cutTree o m w) 0 F at nodes
  obtain ⟨ready,start8⟩ := gradedReady o m w good
  obtain ⟨regs,_,reg8⟩ := Det.of_step o (gradedUpper s ready)
  have f8 : F.getReg .x8=4294971392 := reg8.trans start8
  have f9 : F.getReg .x9=4294971424 := regs.heap
  have Rdef : R = rootPrefix F 10 := rfl
  refine ⟨?_,?_,?_⟩
  · rw [Rdef,root_copy_output F f9 f8]
    exact nodes 1 (by decide) (by decide)
  · intro n pos hi
    have addr : tdBase+32*n = 8*treeWord n := by unfold tdBase treeWord; omega
    rw [Rdef,addr,root_preserves_heap_buffer F f8 (treeWord n) 32 (by unfold treeWord; omega)
      (by unfold treeWord; omega) (by decide)]
    simpa only [nodeDigest,cutTree,ite_eq_left hi] using nodes n pos (by change n < 16777216; omega)
  · intro i
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,replies,_⟩ := upperEntryContents o m w good
    rw [←replies i]
    have small : i.val < 16777216 := i.isLt
    have addr : tdBase+replyOffset+200*i.val = 8*(C3P.replyW+25*i.val) := by unfold tdBase replyOffset C3P.replyW; omega
    rw [addr,read_permutation_window,read_permutation_window]
    apply congrArg packBuffer
    funext ⟨k,hk⟩
    simp only [window]
    have fit : C3P.replyW+25*i.val+k+8 < 2^33 := by unfold C3P.replyW; omega
    rw [Rdef,root_word9 F f8 _ (by unfold C3P.replyW; omega) fit,frame _ (by omega)
      (Or.inr (by unfold treeWord C3P.replyW; omega))]

end GradedFusion.Honest
