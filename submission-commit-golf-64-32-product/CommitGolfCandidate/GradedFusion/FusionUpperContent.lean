import CommitGolfCandidate.GradedFusion.FusionCommitRun
import CommitGolfCandidate.GradedFusion.FusionLowMeaning
import CommitGolfCandidate.GradedFusion.FusionScratch
import CommitGolfCandidate.GradedReference.C9HUp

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

theorem checkedUpperContent (oracle : Oracle) (heap : Nat → BitVec 256) (s : MachineState)
    (regs : ReadyX s 262143 65536)
    (tree : ∀ i : Nat, 0 < i → i < 262144 → (i < 256 ∨ 65536 ≤ i) →
      heap i = R1bParents.retained i (oracle.compression (heap (2*i+1) ++ heap (2*i))))
    (par : ∀ hh : H, ParH oracle.compression heap hh) (can : Canon heap)
    (prior : NC heap 262143 s) (pd : PadA (memoryView s) 0) :
    Det oracle (upperTrace s) (fun t => NC heap 0 t ∧ Fr8 s t) := by
  have t0 : T0=536871428 := rfl
  unfold upperTrace
  refine Det.bind (Det.mono (trace_content oracle heap 65536 65537 262143 (by decide)
    (fun i h1 h2 => tree i (by omega) (by omega) (Or.inr (by omega))) 196606 262143 s
      (by decide) (by decide) regs prior) (fun c ⟨rc,nc,fc⟩ => ?_))
  refine Det.bind (Det.mono (Det.and (Det.of_step oracle (node_h c rc))
    (lane_then oracle heap c 65537 hC (hC_mem oracle) (by decide) (by decide)
      (tree _ (by decide) (by decide) (Or.inr (by decide))) nc rc.toParentRegs rc.mask))
    (fun d ⟨hd,nd,fd⟩ => ?_))
  have fsd : FrU s d := frU_trans fc fd
  have pdd : PadA (memoryView d) 0 := padA_congr pd (fun X h1 h2 =>
    fsd X (by omega) (by left; rw [tw_T0]; omega))
  refine Det.bind (Det.mono (Det.and (Det.of_step oracle (hphase_runs c d hd))
    (hphase_content oracle heap c d hd par can (tree _ (by decide) (by decide) (Or.inr (by decide))) nd pdd))
    (fun e ⟨⟨re,_⟩,ne,fe⟩ => ?_))
  refine Det.bind (Det.mono (trace_content oracle heap 0 1 255 (by decide)
    (fun i h1 h2 => tree i (by omega) (by omega) (Or.inl (by omega))) 254 255 e (by decide) (by decide) re ne)
    (fun f ⟨rf,nf,ff⟩ => ?_))
  refine Det.mono (lane_then oracle heap f 1 endC (endC_mem oracle) (by decide) (by decide)
    (tree _ (by decide) (by decide) (Or.inl (by decide))) nf rf.toParentRegs rf.mask) (fun t ⟨nt,ft⟩ => ?_)
  exact ⟨nt,fr8_trans (fr8_of fsd) (fr8_trans fe (fr8_of (frU_trans ff ft)))⟩

/-- Nodes beyond the retained level can be scratch. Keep their actual bytes
    in the invariant; upper parents never need them as children. -/
noncomputable def cutTree (o : Oracle) (msg : Message) (w : List (List PairWord)) (n : Nat) :=
  if n<524288 then realTree o msg w n else nodeDigest (upperState o msg w) n

theorem cutContents (o : Oracle) (m : Message) (w : List (List PairWord)) (good : GoodDraws w) :
    NC (cutTree o m w) 262143 (upperState o m w) := by
  intro n lo hi
  by_cases kept : n < 524288
  · have j : n-262144 < 2^18 := by omega
    have h := gradedRootRows o m w good _ j
    rw [show 262144+(n-262144)=n by omega] at h
    rw [cutTree,ite_eq_left kept]
    unfold nodeDigest
    rw [show 8*treeWord n=tdBase+32*n by unfold treeWord tdBase; omega]
    exact h
  · simp only [cutTree,ite_eq_right kept]

end GradedFusion.Honest
