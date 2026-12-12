import CommitGolfCandidate.GradedReference.C9HLeaf
import CommitGolfCandidate.GradedReference.C3CommitMemory
import CommitGolfCandidate.GradedReference.TwoPermutationCounted

/-! # C9: the leader's lower parent phase, content and frame, against our commit image

Verbatim copies (statements and proofs unchanged; the namespace gains a `C9Lead` suffix) of parts of
the pinned leader's

* `TwoPermutationHybridMeaning.lean`: `LowerContentP`, `full_node_contentP`, `full_range_contentP`,
  `lower_content_setpc`, `hybrid_lower_contentP` (the content of nodes `2^23 … 2^24 - 1`; not the
  leader's upper phase, which our image replaces);
* `C3PParentFrame.lean`: `parent_regs_set_pc`, `tree_word_mono`, `written_frame`, `parents_p_frame`,
  `lower_frame`, `hybrid_start_mem` (not the leader's upper-phase frame).

The leader modules import `TwoPermutationHybridPhase`, which cannot be imported against our artifact
(see `C9CLead`); the copied declarations read none of the changed words. In the `irreducible`
attribute line the leader's upper-phase constants (not importable here) are dropped. Copyright of the
copied text stays with its upstream authors. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

namespace GradedTwoPermutation.RV64.C9Lead
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp GradedTwoPermutation.Sampling
open GradedParent (read_buffer_slice read_buffer_memory_congr checkEvaluation check_evaluation_bind
  check_evaluation_pure check_evaluation_public_bind write_bits_read_outside write_bits_digest)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
attribute [local irreducible] writeBits checkEvaluation readBuffer parentsTraceP hybridLowerForP

structure LowerContentP (s : MachineState) (heap : Nat → BitVec 256) (remaining : Nat) : Prop where
  nodes : ∀ n, remaining < n → n < LENGTH → nodeDigest s n = heap n
  inputs : ∀ n, hybridCut < n → n < LENGTH → parentInputP s n = heap (2*n+1) ++ heap (2*n)

private theorem full_node_contentP (oracle : Oracle) (s : MachineState) (heap : Nat → BitVec 256)
    (n : Nat) (inside : n+1<LENGTH) (above : hybridCut < n+1)
    (tree : heap (n+1)=oracle.compression (heap (2*(n+1)+1) ++ heap (2*(n+1))))
    (prior : LowerContentP s heap (n+1)) :
    LowerContentP (parentAfterP s (n+1) (oracle.compression (parentInputP s (n+1)))) heap n := by
  let cur := n+1
  let reply : BitVec 256 := oracle.compression (parentInputP s cur)
  have intBound : n+1<2^24 := inside
  have writeRange : 8*treeWord cur+32 ≤ 2^64 := by dsimp [treeWord,cur];omega
  constructor
  · intro j larger small
    unfold nodeDigest
    rw [read_buffer_memory_congr _ (parentWritten s cur reply)
      (show (parentAfterP s cur reply).mem=(parentWritten s cur reply).mem from rfl)]
    by_cases last : j=cur
    · subst j
      have written := write_bits_digest (bits := 256) s (8*treeWord cur) 0 reply (by decide) (by decide)
      simp only [Nat.add_zero,Nat.mul_zero,BitVec.extractLsb'_eq_self] at written
      apply written.trans
      unfold reply
      rw [prior.inputs cur above inside, show heap cur=_ from tree]
    · have diff : cur<j := by dsimp [cur] at *;omega
      apply Eq.trans _ (prior.nodes j diff small)
      apply write_bits_read_outside (bits := 256) s reply (8*treeWord cur) (8*treeWord j) 32 writeRange
      · change j<2^24 at small;unfold treeWord;omega
      · right;unfold treeWord;omega
  · intro m lo hi
    apply Eq.trans _ (prior.inputs m lo hi)
    change readBuffer (parentAfterP s cur reply) (8 * pairWord m) 64 = readBuffer s (8 * pairWord m) 64
    rw [read_buffer_memory_congr _ (parentWritten s cur reply)
      (show (parentAfterP s cur reply).mem=(parentWritten s cur reply).mem from rfl)]
    apply write_bits_read_outside (bits := 256) s reply (8*treeWord cur) (8*pairWord m) 64 writeRange
    · change m<2^24 at hi;unfold pairWord;omega
    · right;unfold treeWord pairWord;change cur<2^24 at intBound;unfold hybridCut at lo;omega

private theorem full_range_contentP (oracle : Oracle) (state : MachineState) (heap : Nat → BitVec 256)
    (remaining count : Nat) (inside : remaining+count<LENGTH) (lower : hybridCut ≤ remaining)
    (tree : ∀ node, hybridCut<node → node<LENGTH →
      heap node=oracle.compression (heap (2*node+1) ++ heap (2*node)))
    (prior : LowerContentP state heap (remaining+count))
    (regs : ParentRegsP state (remaining+count)) :
    let result := (checkEvaluation oracle (parentsTraceP remaining count state)).1
    LowerContentP result heap remaining ∧ ParentRegsP result remaining := by
  induction count generalizing state with
  | zero =>
    simpa only [parentsTraceP,check_evaluation_pure,Nat.add_zero] using And.intro prior regs
  | succ count ih =>
    rw [parentsTraceP,check_evaluation_bind]
    have evaluated : checkEvaluation oracle (liftM
        (World.query (.inr (.inl (parentInputP state (remaining+(count+1)))))) : OracleComp World (BitVec 256)) =
          (oracle.compression (parentInputP state (remaining+(count+1))),1) :=
      GradedParent.check_evaluation_public oracle _
    rw [evaluated]
    apply ih _ (by omega)
    · exact full_node_contentP oracle state heap (remaining+count) (by omega) (by omega)
        (tree _ (by omega) (by omega)) prior
    · exact next_parent_regsP state (remaining+count) _ (by unfold hybridCut at lower; omega) regs

theorem lower_content_setpc (s : MachineState) (pc : Word) (heap : Nat → BitVec 256) (r : Nat)
    (prev : LowerContentP s heap r) : LowerContentP (s.setPC pc) heap r := by
  constructor
  · intro n lo hi
    rw [nodeDigest,read_buffer_memory_congr _ s (show (s.setPC pc).mem=s.mem from rfl)]
    exact prev.nodes n lo hi
  · intro n lo hi
    rw [parentInputP,read_buffer_memory_congr _ s (show (s.setPC pc).mem=s.mem from rfl)]
    exact prev.inputs n lo hi

theorem hybrid_lower_contentP (oracle : Oracle) (s : MachineState) (heap : Nat → BitVec 256)
    (span n : Nat) (bound : hybridCut+span*n<LENGTH)
    (tree : ∀ (i : Nat), hybridCut < i → i < LENGTH → heap i=oracle.compression (heap (2*i+1) ++ heap (2*i)))
    (prior : LowerContentP s heap (hybridCut+span*n)) (regs : ParentRegsP s (hybridCut+span*n)) :
    let out := (checkEvaluation oracle (hybridLowerForP span n s)).1
    LowerContentP out heap hybridCut ∧ ParentRegsP out hybridCut := by
  induction n generalizing s with
  | zero => simpa only [hybridLowerForP,check_evaluation_pure,Nat.mul_zero,Nat.add_zero] using And.intro prior regs
  | succ n ih =>
    have amount : hybridCut+span*(n+1)=hybridCut+span*n+span := by rw [Nat.mul_succ,Nat.add_assoc]
    rw [amount] at prior regs bound
    have step := full_range_contentP oracle s heap (hybridCut+span*n) span bound (by omega) tree prior regs
    rw [hybridLowerForP,check_evaluation_bind]
    apply ih _ (by omega)
    · exact lower_content_setpc _ _ _ _ step.1
    · exact ⟨step.2.source,step.2.target,step.2.selector,step.2.size,step.2.primitive,step.2.heap⟩
end GradedTwoPermutation.RV64.C9Lead

namespace GradedTwoPermutation.RV64.C9Lead
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open GradedTwoPermutation.RV64.C3Leaves (compression_write_memory memoryView_congr addi_mem)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
theorem parent_regs_set_pc {s : MachineState} {n : Nat} (regs : ParentRegs s n) (pc : Word) :
    ParentRegs (s.setPC pc) n := ⟨regs.source, regs.target, regs.selector, regs.size, regs.primitive, regs.heap⟩

theorem tree_word_mono {a b : Nat} (h : a ≤ b) : treeWord a ≤ treeWord b := by unfold treeWord; omega

theorem written_frame (s : MachineState) (n : Nat) (reply : BitVec 256) (hn : n < 2 ^ 24) :
    ∀ w < 2 ^ 33, treeWord (n + 1) ≤ w → memoryView (parentWritten s n reply) w = memoryView s w := by
  intro w wb above
  rw [parentWritten, compression_write_memory _ _ _ _ (by unfold treeWord; omega) wb]
  simp only [writeWindow]
  split
  · rename_i h; exfalso; unfold treeWord at above h; omega
  · rfl

theorem parents_p_frame (remaining : Nat) : ∀ count (s : MachineState), remaining + count < 2 ^ 24 →
    ∀ out ∈ support (parentsTraceP remaining count s), ∀ w < 2 ^ 33, treeWord (remaining + count + 1) ≤ w →
      memoryView out w = memoryView s w := by
  intro count
  induction count with
  | zero =>
    intro s _ out hit w _ _
    simp only [parentsTraceP, support_pure, Set.mem_singleton_iff] at hit
    subst hit; rfl
  | succ k ih =>
    intro s bound out hit w wb above
    simp only [parentsTraceP, mem_support_bind_iff] at hit
    obtain ⟨answer, _, rest⟩ := hit
    rw [ih _ (by omega) out rest w wb (le_trans (tree_word_mono (by omega)) above)]
    have m : (parentAfterP s (remaining + (k + 1)) answer).mem = (parentWritten s (remaining + (k + 1)) answer).mem := by
      simp only [parentAfterP, addi_mem]
    rw [memoryView_congr m, written_frame s (remaining + (k + 1)) answer (by omega) w wb (le_trans (tree_word_mono (by omega)) above)]

theorem lower_frame (span : Nat) : ∀ n (s : MachineState), hybridCut + span * n < 2 ^ 24 →
    ∀ out ∈ support (hybridLowerForP span n s), ∀ w < 2 ^ 33, treeWord (hybridCut + span * n + 1) ≤ w →
      memoryView out w = memoryView s w := by
  intro n
  induction n with
  | zero =>
    intro s _ out hit w _ _
    simp only [hybridLowerForP, support_pure, Set.mem_singleton_iff] at hit
    subst hit; rfl
  | succ n ih =>
    intro s bound out hit w wb above
    simp only [hybridLowerForP, mem_support_bind_iff] at hit
    obtain ⟨mid, path, rest⟩ := hit
    have b1 : hybridCut + span * n + span < 2 ^ 24 := by rw [Nat.mul_succ] at bound; omega
    rw [ih _ (by omega) out rest w wb (le_trans (tree_word_mono (by simp only [Nat.mul_succ]; omega)) above)]
    rw [show memoryView (mid.setPC (lowerNext (span * n))) = memoryView mid from memoryView_congr rfl]
    exact parents_p_frame _ span s b1 mid path w wb (le_trans (tree_word_mono (by simp only [Nat.mul_succ]; omega)) above)

theorem hybrid_start_mem (s : MachineState) : (hybridStart s).mem = s.mem := by
  unfold hybridStart
  show (execInstrBr (execInstrBr s (.LUI .x18 65536)) (.ADD .x18 .x18 .x8)).mem = s.mem
  rfl

end GradedTwoPermutation.RV64.C9Lead
