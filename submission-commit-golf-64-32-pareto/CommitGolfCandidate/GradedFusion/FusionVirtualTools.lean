import CommitGolfCandidate.F64BRebuilt
import CommitGolfCandidate.C3PTranscript

namespace CommitGolfCandidate.F64.GradedMemory
open CommitGolf CommitGolf.Riscv OracleComp RiscvZkvm.Rv64
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.PackedOpening
open TwoPermutationPrototype.PackedOpening.Prepass
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 600000
attribute [local irreducible] readBuffer execute

theorem outsideWord (s : Submission) (layout : Opening.OpeningLayout s)
    (a b : BitVec (8*s.sizes.trapdoor)) (ps : Positions) (w : Nat) (fit : w<2^33)
    (out : 8*w+8 ≤ tdBase ∨ tdBase+tdBytes ≤ 8*w) :
    memoryView (s.initialState .opening (a,ps)) w=memoryView (s.initialState .opening (b,ps)) w := by
  change (s.initialState .opening (a,ps)).getMem (BitVec.ofNat 64 (8*w)) =
    (s.initialState .opening (b,ps)).getMem (BitVec.ofNat 64 (8*w))
  refine (initial_input_word s .opening (a,ps) (8*w) (by omega)).trans
    (Eq.trans ?_ (initial_input_word s .opening (b,ps) (8*w) (by omega)).symm)
  apply congrArg (BitVec.ofNat 64)
  apply Finset.sum_congr rfl;intro j hj
  have small:=Finset.mem_range.mp hj
  suffices eq : inputByte s .opening (a,ps) (8*w+j)=inputByte s .opening (b,ps) (8*w+j) by rw [eq]
  have base : Opening.trapdoorBase=tdBase := rfl
  have size : Opening.trapdoorBytes=tdBytes := rfl
  have off : ¬ (Opening.trapdoorBase≤8*w+j ∧ 8*w+j<Opening.trapdoorBase+(8*Opening.trapdoorBytes+7)/8) := by
    rw [base,size]; omega
  simp only [inputByte,Submission.inputBuffers,List.find?_cons,fixedBuffer,layout.trapdoor,layout.trapdoorSize,
    off,decide_false]

theorem framedWord {q post ps par} (b : Rebuilt .B par ps q post)
    (w : Nat) (bound : w<2^33) (outside : 8*w+8≤tdBase ∨ tdBase+tdBytes≤8*w) :
    memoryView post w=memoryView q w := by
  have bytes : readBuffer post (8*w) 8=readBuffer q (8*w) 8 := by
    unfold readBuffer
    apply congrArg (BitVec.ofNat 64)
    apply Finset.sum_congr rfl;intro k hk
    have small:=Finset.mem_range.mp hk
    have disj (h j : Nat) (sel : selected ps h j) :
        8*w+k<tdBase+32*(LENGTH/2^h+j) ∨ tdBase+32*(LENGTH/2^h+j+1)≤8*w+k := by
      rcases outside with before|after
      · left;omega
      · right
        have jb:=selectedBound ps sel
        obtain ⟨lo,hi,_⟩:=sel
        interval_cases h <;> norm_num [tdBytes,tdBase,LENGTH,LOG_LENGTH] at jb after ⊢ <;> omega
    have fr:=b.frame (8*w+k) (by omega) disj
    exact congrArg (fun x : Byte=>x.toNat*2^(8*k)) fr
  exact (read_one_word post w).symm.trans (bytes.trans (read_one_word q w))

end CommitGolfCandidate.F64.GradedMemory
