import CommitGolfCandidate.F64BRebuilt
import CommitGolfCandidate.C3PTranscript

namespace CommitGolfCandidate.F64
open CommitGolf CommitGolf.Riscv OracleComp RiscvZkvm.Rv64
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.PackedOpening
open TwoPermutationPrototype.PackedOpening.Prepass
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 600000
attribute [local irreducible] readBuffer execute

private theorem outsideWord (s : Submission) (layout : Opening.OpeningLayout s)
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

private theorem afterSetPC (s : MachineState) (p a : Word) :
    (s.setPC p).getByte a=s.getByte a := rfl

private theorem framedWord {q post ps par} (b : Rebuilt .B par ps (q.setPC (pc 12697)) post)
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
    exact congrArg (fun x : Byte=>x.toNat*2^(8*k)) (fr.trans (afterSetPC q _ _))
  exact (read_one_word post w).symm.trans (bytes.trans (read_one_word q w))

theorem virtualMemory (s : Submission) (lay : Opening.OpeningLayout s)
    (td : BitVec (8*s.sizes.trapdoor)) (ps : Positions) (pos : 0<ps.card)
    (par : Nat → BitVec 256 → BitVec 256 → BitVec 256) (post : MachineState)
    (b : Rebuilt .B par ps ((setupPrefix (s.initialState .opening (td,ps)) 12).setPC (pc 12697)) post) :
    let v:=trapdoorOf s post
    ∀ w<2^33, memoryView post w=memoryView (setupPrefix (s.initialState .opening (v,ps)) 12) w := by
  intro v w bounded
  have setup (x : BitVec (8*s.sizes.trapdoor)) :
      memoryView (setupPrefix (s.initialState .opening (x,ps)) 12)=memoryView (s.initialState .opening (x,ps)) := by
    have nonempty : (s.initialState .opening (x,ps)).getReg .x16≠0#64 :=
      (show (s.initialState .opening (x,ps)).getReg .x16=BitVec.ofNat 64 ps.card from rfl) ▸ nonempty_count ps pos
    exact C3Leaves.memoryView_congr (setup12_registers _ nonempty).2.2.2.2.2.2.2.2.2.2.2
  refine Eq.trans ?_ (congrFun (setup v) w).symm
  by_cases isTD : TDw ≤ w ∧ w+1 ≤ TDw+Opening.trapdoorBytes/8
  · exact (opening_input_word s lay post ps w isTD.1 isTD.2).symm
  · have outside : 8*w+8 ≤ tdBase ∨ tdBase+tdBytes ≤ 8*w := by
      change ¬(536871428≤w ∧ w+1≤536871428+3892318208/8) at isTD
      unfold tdBase tdBytes;omega
    exact (framedWord b w bounded outside).trans
      ((congrFun (setup td) w).trans (outsideWord s lay td v ps w bounded outside))

end CommitGolfCandidate.F64
