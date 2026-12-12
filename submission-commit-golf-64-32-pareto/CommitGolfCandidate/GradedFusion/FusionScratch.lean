import CommitGolfCandidate.GradedFusion.FusionScratchBlock
import CommitGolfCandidate.GradedFusion.FusionUpperEntry

namespace GradedFusion.Honest
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open CommitGolfCandidate CommitGolfCandidate.F64 TwoPermutationPrototype.RV64
open TwoPermutationPrototype.Sampling
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
attribute [local irreducible] execute readBuffer ArtifactEncoding.decode

private theorem setupMem (s : MachineState) :
    (Entry.runOpsC (s.setPC (TwoPermutationPrototype.RV64.C3P.cpc 10272)) Entry.ops).mem = s.mem := rfl

private theorem initLow (msg : Message) (i : Nat) (low : i < 8) :
    memoryView (BBottom.setupState msg) i = 0 := by
  have mem := setupMem (machineB.initialState .commit msg)
  change (BBottom.setupState msg).mem = (machineB.initialState .commit msg).mem at mem
  rw [C3Leaves.memoryView_congr mem]
  change (machineB.initialState .commit msg).getMem (BitVec.ofNat 64 (8*i)) = _
  rw [initial_input_word machineB .commit msg (8*i) (by omega)]
  have zero (j : Nat) (hj : j < 8) : inputByte machineB .commit msg (8*i+j) = 0 := by
    have outside : ¬ (machineB.layout.message ≤ 8*i+j ∧ 8*i+j < machineB.layout.message+LENGTH*(LEAF_SIZE/8)) := by
      change ¬(4096 ≤ _ ∧ _); omega
    simp only [inputByte,Submission.inputBuffers,List.find?_cons,List.find?_nil,messageBuffer,outside,decide_false]
    split
    · have hlen : (machineB.image .commit).data.length = 0 := by
        change (ArtifactEncoding.decode 8 F64BImage.commitData).length = 0
        simp only [ArtifactEncoding.length_decode]
      rw [List.getElem?_eq_none (by omega)]; rfl
    · rfl
  rw [Finset.sum_eq_zero (fun j hj => by rw [zero j (Finset.mem_range.mp hj)]; simp)]
  rfl

private theorem afterBlocks (o : Oracle) (msg : Message) (ws : List (List PairWord)) (good : GoodDraws ws)
    (i : Nat) (low : i<8) : ∀ m, m ≤ 2048 →
    memoryView (BBottom.macroStates o 0 (BBottom.setupState msg) (ws.take m)) i = 0 := by
  intro m
  induction m with
  | zero => intro _; simpa [BBottom.macroStates] using initLow msg i low
  | succ m ih =>
    intro limit
    have bound : m < ws.length := by rw [good.1]; omega
    have inv := BBottom.memInv_all o msg ws good m (by omega)
    have len : ws[m].length=4096 := good.2 _ (List.getElem_mem bound)
    have take : ws.take (m+1) = ws.take m ++ [ws[m]] := by
      rw [List.take_succ,List.getElem?_eq_getElem bound]; rfl
    rw [take,BBottom.macroStates_append,show 0+(ws.take m).length=m by rw [List.length_take,good.1]; omega]
    exact (BBottom.macroLowFrame o m (by omega) _ inv.regs _ len i low).trans (ih (by omega))

/-- The graded chain scratch at bytes 0–63 remains zero when the lower tree
    hands off, even though its postorder loop writes to other scratch locations. -/
theorem scratchAtUpper (o : Oracle) (msg : Message) (ws : List (List PairWord)) (good : GoodDraws ws)
    (i : Nat) (low : i < 8) : memoryView (upperState o msg ws) i = 0 := by
  have post := bottomContents o msg ws good
  have regs := GradedFusionTrial.handoffRegisters (BBottom.bottomState o msg ws) post.next post.tdPtr
  have mem : (upperState o msg ws).mem = (BBottom.bottomState o msg ws).mem := regs.2.2.2.2.2.1
  rw [C3Leaves.memoryView_congr mem]
  have h := afterBlocks o msg ws good i low 2048 le_rfl
  have full : ws.take 2048 = ws := List.take_of_length_le (by rw [good.1])
  rw [full] at h; exact h

end GradedFusion.Honest
