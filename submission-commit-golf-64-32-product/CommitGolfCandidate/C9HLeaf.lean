import CommitGolfCandidate.C9CLead
import CommitGolfCandidate.C3PLeafModel
import CommitGolfCandidate.PairedSaltDraws
import CommitGolfCandidate.TwoPermutationInputWords

/-! # C9: the leader's leaf-phase memory theorems, against our commit image

Verbatim copies (statements and proofs unchanged) of the pinned leader's `C3PCommitMeaning.lean`,
`C3PCommitMeaning2.lean`, `C3PCommitMeaning3.lean` and `C3PCommitMeaning4.lean`, with only these
changes:

* the namespace gains a `C9Lead` suffix, so that `leafPhaseP`, `firstState`, `exitState`,
  `LoopRegs` and `latchPC` resolve to the verbatim copies in `C9CLead` (the leader's
  `C3PCommitRun`, which cannot be imported against our artifact; see `C9CLead`);
* the imports are this file's, and the four files are concatenated;
* `commit_fixed` (the whole leader commit, including the leader's parent phase) is dropped; its
  counterpart for our image is `C9HCommit.commit_fixed9`.

The leaf phase of our commit image is the leader's, word for word (`C9CLead`). Copyright of the
copied text stays with its upstream authors. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false


-- ===== from C3PCommitMeaning.lean =====

/-! # The paired commit under a fixed oracle: memory of one pair

`p1Det C s E` is pass 1 of the pair at message word `E` with the honest compression answers; its
memory is `p1Mem C (memoryView s) E`, the pair's original words with
`z_e, r_e` at `E + 24 .. E + 32` and `q_o, z_o` at `E + 32 .. E + 40`, every answer computed from the
pair's original words. -/
namespace TwoPermutationPrototype.RV64.C3P.C9Lead
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype.Sampling
open TwoPermutationPrototype.RV64.C3Leaves (c3_read_compression compression_write_memory memoryView_congr
  addi_mem)
open CommitGolfCandidate (fixedOracleRun fixed_oracle_run_public fixed_oracle_run_pure checkEvaluation)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option autoImplicit false
set_option pp.maxSteps 4000

/-! ### Window algebra -/

theorem window_write_apart {n m : Nat} (M : Memory) (d s : Nat) (ws : Words n)
    (apart : s + m ≤ d ∨ d + n ≤ s) : (window (writeWindow M d ws) s : Words m) = window M s := by
  funext k
  have hk := k.isLt
  simp only [window, writeWindow]
  rw [dif_neg (by omega)]

theorem write_window_at {n : Nat} (M : Memory) (d w : Nat) (ws : Words n) (h : d ≤ w ∧ w < d + n) :
    writeWindow M d ws w = ws ⟨w - d, by omega⟩ := by
  simp only [writeWindow]; rw [dif_pos h]

theorem write_window_off {n : Nat} (M : Memory) (d w : Nat) (ws : Words n) (h : ¬ (d ≤ w ∧ w < d + n)) :
    writeWindow M d ws w = M w := by
  simp only [writeWindow]; rw [dif_neg h]

/-- The `z` input read back from the two 32-byte halves just written. -/
theorem cw_mem (state : MachineState) (dst word : Nat) (reply : BitVec COMPRESSION_OUTPUT_LENGTH)
    (dstBound : dst + 4 ≤ 2 ^ 33) (wordBound : word < 2 ^ 33) :
    memoryView (writeBits state (wordAddress dst) reply) word =
      writeWindow (memoryView state) dst (digestWords reply) word :=
  compression_write_memory state dst word reply dstBound wordBound

theorem window_two_digests (M : Memory) (d : Nat) (lo hi : BitVec COMPRESSION_OUTPUT_LENGTH) :
    (window (writeWindow (writeWindow M (d + 4) (digestWords hi)) d (digestWords lo)) d : Words 8) =
      c3pZWords (digestWords lo) (digestWords hi) := by
  funext k
  have hk := k.isLt
  simp only [window, c3pZWords, writeWindow]
  by_cases low : k.val < 4
  · rw [dif_pos (by omega), dif_pos low]
    congr 1; apply Fin.ext; simp
  · rw [dif_neg (by omega), dif_pos (by omega), dif_neg low]
    congr 1; apply Fin.ext; simp; omega

/-! ### Pass 1 of one pair -/

/-- The six honest pass-1 answers from the pair's original memory `M`. -/
def rE (C : Compression) (M : Memory) (E : Nat) : BitVec COMPRESSION_OUTPUT_LENGTH := C (packWords8 (window M (E + 24)))
def qE (C : Compression) (M : Memory) (E : Nat) : BitVec COMPRESSION_OUTPUT_LENGTH := C (packWords8 (window M E))
def zE (C : Compression) (M : Memory) (E : Nat) : BitVec COMPRESSION_OUTPUT_LENGTH :=
  C (packWords8 (c3pZWords (digestWords (qE C M E)) (digestWords (rE C M E))))
def qO (C : Compression) (M : Memory) (E : Nat) : BitVec COMPRESSION_OUTPUT_LENGTH := C (packWords8 (window M (E + 32)))
def rO (C : Compression) (M : Memory) (E : Nat) : BitVec COMPRESSION_OUTPUT_LENGTH := C (packWords8 (window M (E + 56)))
def zO (C : Compression) (M : Memory) (E : Nat) : BitVec COMPRESSION_OUTPUT_LENGTH :=
  C (packWords8 (c3pZWords (digestWords (qO C M E)) (digestWords (rO C M E))))

/-- The pair's memory after pass 1. -/
def p1Mem (C : Compression) (M : Memory) (E : Nat) : Memory :=
  writeWindow (writeWindow (writeWindow (writeWindow M (E + 28) (digestWords (rE C M E))) (E + 24)
    (digestWords (zE C M E))) (E + 32) (digestWords (qO C M E))) (E + 36) (digestWords (zO C M E))

/-- Pass 1 of one pair with the answers of the fixed compression `C`. -/
def p1Det (C : Compression) (s : MachineState) (E : Nat) : MachineState :=
  let a1 := C (readBuffer (p1s1 s) (8 * (E + 24)) 64)
  let a2 := C (readBuffer (p1s2 s E a1) (8 * E) 64)
  let a3 := C (readBuffer (p1s3 s E a1 a2) (8 * (E + 24)) 64)
  let a4 := C (readBuffer (p1s4 s E a1 a2 a3) (8 * (E + 32)) 64)
  let a5 := C (readBuffer (p1s5 s E a1 a2 a3 a4) (8 * (E + 56)) 64)
  let a6 := C (readBuffer (p1s6 s E a1 a2 a3 a4 a5) (8 * (E + 32)) 64)
  p1w6 s E a1 a2 a3 a4 a5 a6

theorem p1_det_memory (C : Compression) (s : MachineState) (E : Nat) (bound : E + 64 ≤ 2 ^ 33) :
    ∀ w < 2 ^ 33, memoryView (p1Det C s E) w = p1Mem C (memoryView s) E w := by
  let M := memoryView s
  let a1 := C (readBuffer (p1s1 s) (8 * (E + 24)) 64)
  have v1 : memoryView (p1s1 s) = M := memoryView_congr (seg2_facts s 448 32).2.2.1
  have e1 : a1 = rE C M E := by
    show C (readBuffer (p1s1 s) (8 * (E + 24)) 64) = _
    rw [c3_read_compression, v1]; rfl
  let W1 := p1w1 s E a1
  have m1 : ∀ w < 2 ^ 33, memoryView W1 w = writeWindow M (E + 28) (digestWords a1) w := by
    intro w hw
    rw [show W1 = writeBits (p1s1 s) (wordAddress (E + 28)) a1 from rfl,
      cw_mem _ _ _ _ (by omega) hw, v1]
  let a2 := C (readBuffer (p1s2 s E a1) (8 * E) 64)
  have v2 : memoryView (p1s2 s E a1) = memoryView W1 := memoryView_congr (seg2_facts W1 3904 192).2.2.1
  have e2 : a2 = qE C M E := by
    show C (readBuffer (p1s2 s E a1) (8 * E) 64) = _
    rw [c3_read_compression, v2]
    congr 2
    funext k; have hk := k.isLt
    simp only [window]
    rw [m1 _ (by omega), write_window_off _ _ _ _ (by omega)]
  let W2 := p1w2 s E a1 a2
  have m2 : ∀ w < 2 ^ 33, memoryView W2 w =
      writeWindow (writeWindow M (E + 28) (digestWords a1)) (E + 24) (digestWords a2) w := by
    intro w hw
    rw [show W2 = writeBits (p1s2 s E a1) (wordAddress (E + 24)) a2 from rfl,
      cw_mem _ _ _ _ (by omega) hw, v2]
    by_cases inside : E + 24 ≤ w ∧ w < E + 24 + 4
    · rw [write_window_at _ _ _ _ inside, write_window_at _ _ _ _ inside]
    · rw [write_window_off _ _ _ _ inside, write_window_off _ _ _ _ inside, m1 w hw]
  let a3 := C (readBuffer (p1s3 s E a1 a2) (8 * (E + 24)) 64)
  have v3 : memoryView (p1s3 s E a1 a2) = memoryView W2 := memoryView_congr (seg1_facts W2 192).2.1
  have e3 : a3 = zE C M E := by
    show C (readBuffer (p1s3 s E a1 a2) (8 * (E + 24)) 64) = _
    rw [c3_read_compression, v3]
    have w2 : (window (memoryView W2) (E + 24) : Words 8) =
        (window (writeWindow (writeWindow M (E + 28) (digestWords a1)) (E + 24) (digestWords a2)) (E + 24) : Words 8) := by
      funext k; have hk := k.isLt; simp only [window]; rw [m2 _ (by omega)]
    rw [w2, show E + 28 = E + 24 + 4 by omega, window_two_digests, e1, e2]
    rfl
  let W3 := p1w3 s E a1 a2 a3
  have m3 : ∀ w < 2 ^ 33, memoryView W3 w =
      writeWindow (writeWindow (writeWindow M (E + 28) (digestWords a1)) (E + 24) (digestWords a2)) (E + 24)
        (digestWords a3) w := by
    intro w hw
    rw [show W3 = writeBits (p1s3 s E a1 a2) (wordAddress (E + 24)) a3 from rfl, cw_mem _ _ _ _ (by omega) hw, v3]
    by_cases inside : E + 24 ≤ w ∧ w < E + 24 + 4
    · rw [write_window_at _ _ _ _ inside, write_window_at _ _ _ _ inside]
    · rw [write_window_off _ _ _ _ inside, write_window_off _ _ _ _ inside, m2 w hw]
  let a4 := C (readBuffer (p1s4 s E a1 a2 a3) (8 * (E + 32)) 64)
  have v4 : memoryView (p1s4 s E a1 a2 a3) = memoryView W3 := memoryView_congr (seg2_facts W3 64 0).2.2.1
  have e4 : a4 = qO C M E := by
    show C (readBuffer (p1s4 s E a1 a2 a3) (8 * (E + 32)) 64) = _
    rw [c3_read_compression, v4]
    congr 2
    funext k; have hk := k.isLt
    simp only [window]
    rw [m3 _ (by omega), write_window_off _ _ _ _ (by omega), write_window_off _ _ _ _ (by omega),
      write_window_off _ _ _ _ (by omega)]
  let W4 := p1w4 s E a1 a2 a3 a4
  have m4 : ∀ w < 2 ^ 33, memoryView W4 w = writeWindow (memoryView W3) (E + 32) (digestWords a4) w := by
    intro w hw
    rw [show W4 = writeBits (p1s4 s E a1 a2 a3) (wordAddress (E + 32)) a4 from rfl, cw_mem _ _ _ _ (by omega) hw, v4]
  let a5 := C (readBuffer (p1s5 s E a1 a2 a3 a4) (8 * (E + 56)) 64)
  have v5 : memoryView (p1s5 s E a1 a2 a3 a4) = memoryView W4 := memoryView_congr (seg2_facts W4 192 3936).2.2.1
  have e5 : a5 = rO C M E := by
    show C (readBuffer (p1s5 s E a1 a2 a3 a4) (8 * (E + 56)) 64) = _
    rw [c3_read_compression, v5]
    congr 2
    funext k; have hk := k.isLt
    simp only [window]
    rw [m4 _ (by omega), write_window_off _ _ _ _ (by omega), m3 _ (by omega), write_window_off _ _ _ _ (by omega),
      write_window_off _ _ _ _ (by omega), write_window_off _ _ _ _ (by omega)]
  let W5 := p1w5 s E a1 a2 a3 a4 a5
  have m5 : ∀ w < 2 ^ 33, memoryView W5 w = writeWindow (memoryView W4) (E + 36) (digestWords a5) w := by
    intro w hw
    rw [show W5 = writeBits (p1s5 s E a1 a2 a3 a4) (wordAddress (E + 36)) a5 from rfl,
      cw_mem _ _ _ _ (by omega) hw, v5]
  let a6 := C (readBuffer (p1s6 s E a1 a2 a3 a4 a5) (8 * (E + 32)) 64)
  have v6 : memoryView (p1s6 s E a1 a2 a3 a4 a5) = memoryView W5 := memoryView_congr (seg1_facts W5 3904).2.1
  have e6 : a6 = zO C M E := by
    show C (readBuffer (p1s6 s E a1 a2 a3 a4 a5) (8 * (E + 32)) 64) = _
    rw [c3_read_compression, v6]
    have w5 : (window (memoryView W5) (E + 32) : Words 8) =
        (window (writeWindow (writeWindow M (E + 32 + 4) (digestWords a5)) (E + 32) (digestWords a4)) (E + 32) :
          Words 8) := by
      funext k; have hk := k.isLt
      simp only [window]
      rw [m5 _ (by omega)]
      by_cases hi : E + 36 ≤ E + 32 + k.val ∧ E + 32 + k.val < E + 36 + 4
      · rw [write_window_at _ _ _ _ hi, write_window_off _ _ _ _ (by omega), write_window_at _ _ _ _ (by omega)]
      · rw [write_window_off _ _ _ _ hi, m4 _ (by omega), write_window_at _ _ _ _ (by omega),
          write_window_at _ _ _ _ (by omega)]
    rw [w5, window_two_digests, e4, e5]
    rfl
  intro w hw
  show memoryView (writeBits (p1s6 s E a1 a2 a3 a4 a5) (wordAddress (E + 36)) a6) w = _
  rw [cw_mem _ _ _ _ (by omega) hw, v6]
  unfold p1Mem
  by_cases h36 : E + 36 ≤ w ∧ w < E + 36 + 4
  · rw [write_window_at _ _ _ _ h36, write_window_at _ _ _ _ h36, e6]
  · rw [write_window_off _ _ _ _ h36, write_window_off _ _ _ _ h36, m5 w hw, write_window_off _ _ _ _ h36, m4 w hw]
    by_cases h32 : E + 32 ≤ w ∧ w < E + 32 + 4
    · rw [write_window_at _ _ _ _ h32, write_window_at _ _ _ _ h32, e4]
    · rw [write_window_off _ _ _ _ h32, write_window_off _ _ _ _ h32, m3 w hw]
      by_cases h24 : E + 24 ≤ w ∧ w < E + 24 + 4
      · rw [write_window_at _ _ _ _ h24, write_window_at _ _ _ _ h24, e3]
      · rw [write_window_off _ _ _ _ h24, write_window_off _ _ _ _ h24, write_window_off _ _ _ _ h24]
        by_cases h28 : E + 28 ≤ w ∧ w < E + 28 + 4
        · rw [write_window_at _ _ _ _ h28, write_window_at _ _ _ _ h28, e1]
        · rw [write_window_off _ _ _ _ h28, write_window_off _ _ _ _ h28]

/-! ### The leaf phase under a fixed oracle -/

/-- A per-ordinal deterministic step, iterated (generic, so no heavy equation lemmas). -/
def iterC (f : Nat → MachineState → MachineState) : Nat → Nat → MachineState → MachineState
  | 0, _, s => s
  | n + 1, p, s => iterC f n (p + 1) (f p s)

theorem iter_c_zero (f : Nat → MachineState → MachineState) (p : Nat) (s : MachineState) : iterC f 0 p s = s := rfl
theorem iter_c_succ (f : Nat → MachineState → MachineState) (n p : Nat) (s : MachineState) :
    iterC f (n + 1) p s = iterC f n (p + 1) (f p s) := rfl

/-- A per-ordinal step with one draw each, folded over a list of draws. -/
def foldC (f : Nat → MachineState → BitVec 256 → MachineState) : List (BitVec 256) → Nat → MachineState → MachineState
  | [], _, s => s
  | w :: ws, p, s => foldC f ws (p + 1) (f p s w)

theorem fold_c_nil (f : Nat → MachineState → BitVec 256 → MachineState) (p : Nat) (s : MachineState) :
    foldC f [] p s = s := rfl
theorem fold_c_cons (f : Nat → MachineState → BitVec 256 → MachineState) (w : BitVec 256) (ws : List (BitVec 256))
    (p : Nat) (s : MachineState) : foldC f (w :: ws) p s = foldC f ws (p + 1) (f p s w) := rfl

theorem p1_fixed (oracle : Oracle) {α : Type} (s : MachineState) (E : Nat) (k : MachineState → OracleComp World α) :
    fixedOracleRun oracle (p1PairTrace s E >>= k) = fixedOracleRun oracle (k (p1Det oracle.compression s E)) := by
  simp only [p1PairTrace, bind_assoc, pure_bind]
  rw [fixed_oracle_run_public, fixed_oracle_run_public, fixed_oracle_run_public, fixed_oracle_run_public,
    fixed_oracle_run_public, fixed_oracle_run_public]
  rfl

def p3Det (P : Sampling.Block → Sampling.Block) (s : MachineState) (E D : Nat) : MachineState :=
  let y1 := P (packBuffer (window (memoryView (p3a s)) (E + 7)))
  let y2 := P (packBuffer (window (memoryView (p3b s D y1)) (E + 32)))
  p3w2 s D y1 y2

theorem p3_fixed (oracle : Oracle) {α : Type} (s : MachineState) (E D : Nat) (k : MachineState → OracleComp World α) :
    fixedOracleRun oracle (p3PairTrace s E D >>= k) =
      fixedOracleRun oracle (k (p3Det (fun x => oracle.permutation x) s E D)) := by
  simp only [p3PairTrace, bind_assoc, pure_bind]
  rw [fixed_oracle_run_public, fixed_oracle_run_public]
  rfl

def pass1Det (C : Compression) (E : Nat) : Nat → Nat → MachineState → MachineState :=
  iterC (fun p s => p1Det C s (E + 64 * p))

def pass2Det (E : Nat) : List (BitVec 256) → Nat → MachineState → MachineState :=
  foldC (fun p s w => p2After s (E + 64 * p) w)

def pass3Det (P : Sampling.Block → Sampling.Block) (E D : Nat) : Nat → Nat → MachineState → MachineState :=
  iterC (fun p s => p3Det P s (E + 64 * p) (D + 50 * p))

theorem pass1_fixed (oracle : Oracle) {α : Type} (E : Nat) :
    ∀ n p s (k : MachineState → OracleComp World α),
      fixedOracleRun oracle (pass1Loop E n p s >>= k) = fixedOracleRun oracle (k (pass1Det oracle.compression E n p s)) := by
  intro n
  induction n with
  | zero => intro p s k; simp only [pass1Loop, pure_bind, pass1Det, iter_c_zero]
  | succ n ih =>
    intro p s k
    simp only [pass1Loop, bind_assoc]
    rw [p1_fixed, ih]
    rfl

theorem pass3_fixed (oracle : Oracle) {α : Type} (E D : Nat) :
    ∀ n p s (k : MachineState → OracleComp World α),
      fixedOracleRun oracle (pass3Loop E D n p s >>= k) =
        fixedOracleRun oracle (k (pass3Det (fun x => oracle.permutation x) E D n p s)) := by
  intro n
  induction n with
  | zero => intro p s k; simp only [pass3Loop, pure_bind, pass3Det, iter_c_zero]
  | succ n ih =>
    intro p s k
    simp only [pass3Loop, bind_assoc]
    rw [p3_fixed, ih]
    rfl

/-- `n` draws of 32 bytes. -/
def drawsN (n : Nat) : ProbComp (List (BitVec 256)) := (List.range n).mapM (fun _ => ($ᵗ BitVec 256 : ProbComp (BitVec 256)))

theorem pass2_fixed (oracle : Oracle) {α : Type} (E : Nat) :
    ∀ n p s (k : MachineState → OracleComp World α),
      fixedOracleRun oracle (pass2Loop E n p s >>= k) =
        ((List.range n).mapM (fun _ => ($ᵗ BitVec 256 : ProbComp (BitVec 256))) >>= fun ws =>
          fixedOracleRun oracle (k (pass2Det E ws p s))) := by
  intro n
  induction n with
  | zero => intro p s k; simp [pass2Loop, pass2Det, fold_c_nil]
  | succ n ih =>
    intro p s k
    simp only [pass2Loop, bind_assoc]
    rw [fixed_oracle_run_coins_bind]
    simp only [ih]
    rw [List.range_succ_eq_map, List.mapM_cons]
    simp only [bind_assoc, List.mapM_map, Function.comp_def]
    apply bind_congr
    intro w
    apply bind_congr
    intro ws
    simp only [pure_bind, pass2Det, fold_c_cons]

/-- One block under a fixed oracle, given its 1,024 draws. -/
def blockDet (oracle : Oracle) (g : Nat) (s : MachineState) (ws : List (BitVec 256)) : MachineState :=
  runOpsC (pass3Det (fun x => oracle.permutation x) (E0 g) (D0 g) 4096 0
    (p3Entry g (pass2Det (E0 g) ws 0
      (p2Entry g (pass1Det oracle.compression (E0 g) 4096 0 (runOpsC s prologueOps))))))
    epilogueOps

theorem block_fixed (oracle : Oracle) {α : Type} (g : Nat) (s : MachineState) (k : MachineState → OracleComp World α) :
    fixedOracleRun oracle (blockTrace g s >>= k) =
      ((List.range 4096).mapM (fun _ => ($ᵗ BitVec 256 : ProbComp (BitVec 256))) >>= fun ws =>
        fixedOracleRun oracle (k (blockDet oracle g s ws))) := by
  simp only [blockTrace, bind_assoc, pure_bind]
  rw [pass1_fixed, pass2_fixed]
  apply bind_congr
  intro ws
  rw [pass3_fixed]
  rfl

/-- Blocks folded over their draws (generic over the per-block step). -/
def foldB (f : Nat → MachineState → List (BitVec 256) → MachineState) :
    List (List (BitVec 256)) → Nat → MachineState → MachineState
  | [], _, s => s
  | ws :: wss, g, s => foldB f wss (g + 1) (f g s ws)

theorem fold_b_nil (f : Nat → MachineState → List (BitVec 256) → MachineState) (g : Nat) (s : MachineState) :
    foldB f [] g s = s := rfl
theorem fold_b_cons (f : Nat → MachineState → List (BitVec 256) → MachineState) (ws : List (BitVec 256))
    (wss : List (List (BitVec 256))) (g : Nat) (s : MachineState) :
    foldB f (ws :: wss) g s = foldB f wss (g + 1) (f g s ws) := rfl

def leafDet (oracle : Oracle) : List (List (BitVec 256)) → Nat → MachineState → MachineState :=
  foldB (fun g s ws => (blockDet oracle g s ws).setPC (latchPC g))

theorem leaf_fixed (oracle : Oracle) {α : Type} :
    ∀ n g s (k : MachineState → OracleComp World α),
      fixedOracleRun oracle (leafPhaseP n g s >>= k) =
        ((List.range n).mapM (fun _ => (List.range 4096).mapM (fun _ => ($ᵗ BitVec 256 : ProbComp (BitVec 256)))) >>=
          fun wss => fixedOracleRun oracle (k (leafDet oracle wss g s))) := by
  intro n
  induction n with
  | zero => intro g s k; simp [leafPhaseP, leafDet, fold_b_nil]
  | succ n ih =>
    intro g s k
    simp only [leafPhaseP, bind_assoc]
    rw [block_fixed]
    simp only [ih]
    rw [List.range_succ_eq_map (n := n), List.mapM_cons]
    simp only [bind_assoc, List.mapM_map, Function.comp_def]
    apply bind_congr
    intro ws
    apply bind_congr
    intro wss
    simp only [pure_bind, leafDet, fold_b_cons]

theorem fixed_public_bind (oracle : Oracle) {α β : Type} (p : OracleComp World α) (c : Nat)
    (hpub : RunPublic oracle p c) (k : α → OracleComp World β) :
    fixedOracleRun oracle (p >>= k) = fixedOracleRun oracle (k (checkEvaluation oracle p).1) := by
  rw [CommitGolfCandidate.fixed_oracle_run_bind]
  have h : fixedOracleRun oracle p = pure (checkEvaluation oracle p).1 := by
    unfold fixedOracleRun RunPublic at *
    rw [hpub]; rfl
  rw [h, pure_bind]

end TwoPermutationPrototype.RV64.C3P.C9Lead


-- ===== from C3PCommitMeaning2.lean =====

/-! # The paired commit under a fixed oracle: memory of the passes

Each pair touches only its own 64 message words (and, in pass 3, its two 25-word replies). A generic
fold lemma (`fold_memory`) turns a per-pair memory function that is local to its region and the
identity outside it into the memory after a whole pass. -/
namespace TwoPermutationPrototype.RV64.C3P.C9Lead
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype.Sampling
open TwoPermutationPrototype.RV64.C3Leaves (compression_write_memory memoryView_congr addi_mem address_up
  view_store)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option autoImplicit false
set_option pp.maxSteps 4000

/-! ### Agreement on a region -/

def AgreeOn (R : Nat → Prop) (A B : Memory) : Prop := ∀ u, R u → A u = B u

theorem write_window_pt {n : Nat} {A B : Memory} {w : Nat} (d : Nat) (ws : Words n) (h : A w = B w) :
    writeWindow A d ws w = writeWindow B d ws w := by
  simp only [writeWindow]; split
  · rfl
  · exact h

theorem write_word_pt {A B : Memory} {w : Nat} (a : Nat) (v : Word) (h : A w = B w) :
    writeWord A a v w = writeWord B a v w := by
  simp only [writeWord]; split
  · rfl
  · exact h

theorem agree_write_window {R : Nat → Prop} {A B : Memory} {n : Nat} (d : Nat) (ws : Words n)
    (h : AgreeOn R A B) : AgreeOn R (writeWindow A d ws) (writeWindow B d ws) :=
  fun u hu => write_window_pt d ws (h u hu)

theorem agree_write_word {R : Nat → Prop} {A B : Memory} (a : Nat) (v : Word) (h : AgreeOn R A B) :
    AgreeOn R (writeWord A a v) (writeWord B a v) :=
  fun u hu => write_word_pt a v (h u hu)

theorem window_agree {R : Nat → Prop} {A B : Memory} {n : Nat} (s : Nat) (h : AgreeOn R A B)
    (inside : ∀ k < n, R (s + k)) : (window A s : Words n) = window B s := by
  funext k; exact h _ (inside k.val k.isLt)

theorem write_word_off (M : Memory) (a w : Nat) (v : Word) (h : w ≠ a) : writeWord M a v w = M w := by
  simp only [writeWord]; rw [if_neg h]

theorem write_word_at (M : Memory) (a : Nat) (v : Word) : writeWord M a v a = v := by
  simp [writeWord]

/-! ### A generic pair loop -/

def foldG {α : Type} (f : Nat → MachineState → α → MachineState) : List α → Nat → MachineState → MachineState
  | [], _, s => s
  | a :: as, p, s => foldG f as (p + 1) (f p s a)

theorem fold_g_cons {α : Type} (f : Nat → MachineState → α → MachineState) (a : α) (as : List α) (p : Nat)
    (s : MachineState) : foldG f (a :: as) p s = foldG f as (p + 1) (f p s a) := rfl

theorem iter_c_fold (f : Nat → MachineState → MachineState) :
    ∀ n p s, iterC f n p s = foldG (fun p s (_ : Unit) => f p s) (List.replicate n ()) p s := by
  intro n
  induction n with
  | zero => intro p s; rfl
  | succ n ih => intro p s; rw [iter_c_succ, ih]; rfl

theorem fold_c_fold (f : Nat → MachineState → BitVec 256 → MachineState) :
    ∀ ws p s, foldC f ws p s = foldG f ws p s := by
  intro ws
  induction ws with
  | nil => intro p s; rfl
  | cons w ws ih => intro p s; rw [fold_c_cons, ih]; rfl

/-- **Memory of a loop over disjoint regions.** Step `p` changes only region `R p`, and what it
writes there depends only on region `R p`. -/
theorem fold_memory {α : Type} (f : Nat → MachineState → α → MachineState) (F : Nat → α → Memory → Memory)
    (R : Nat → Nat → Prop) (Inv : Nat → MachineState → Prop) (top : Nat) (good : α → Prop)
    (inv_step : ∀ p a S, p < top → good a → Inv p S → Inv (p + 1) (f p S a))
    (mem_step : ∀ p a S, p < top → good a → Inv p S → ∀ w < 2 ^ 33,
      memoryView (f p S a) w = F p a (memoryView S) w)
    (loc : ∀ p a M M', p < top → AgreeOn (R p) M M' → AgreeOn (R p) (F p a M) (F p a M'))
    (frame : ∀ p a M w, p < top → ¬ R p w → F p a M w = M w)
    (bound : ∀ p u, p < top → R p u → u < 2 ^ 33)
    (disj : ∀ p q w, p < top → q < top → R p w → R q w → p = q) :
    ∀ (xs : List α) p S, p + xs.length ≤ top → (∀ a ∈ xs, good a) → Inv p S →
      Inv (p + xs.length) (foldG f xs p S) ∧
      (∀ k (hk : k < xs.length) w, R (p + k) w →
        memoryView (foldG f xs p S) w = F (p + k) xs[k] (memoryView S) w) ∧
      (∀ w < 2 ^ 33, (∀ k < xs.length, ¬ R (p + k) w) → memoryView (foldG f xs p S) w = memoryView S w) := by
  intro xs
  induction xs with
  | nil => intro p S _ _ inv; exact ⟨inv, fun k hk => absurd hk (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
  | cons a xs ih =>
    intro p S total goods inv
    simp only [List.length_cons] at total
    have hp : p < top := by omega
    have ga : good a := goods a (List.mem_cons_self ..)
    obtain ⟨inv', mem', out'⟩ := ih (p + 1) (f p S a) (by omega) (fun b hb => goods b (List.mem_cons_of_mem _ hb))
      (inv_step p a S hp ga inv)
    have step := mem_step p a S hp ga inv
    refine ⟨?_, ?_, ?_⟩
    · rw [fold_g_cons, List.length_cons, show p + (xs.length + 1) = p + 1 + xs.length by omega]; exact inv'
    · intro k hk w hw
      simp only [List.length_cons] at hk
      have wb := bound (p + k) w (by omega) hw
      rw [fold_g_cons]
      cases k with
      | zero =>
        rw [Nat.add_zero] at hw
        rw [out' w wb (fun j hj hR => by
          have := disj p (p + 1 + j) w hp (by omega) hw hR; omega), step w wb]
        rfl
      | succ k =>
        have hk' : k < xs.length := by omega
        rw [show p + (k + 1) = p + 1 + k by omega] at hw ⊢
        rw [mem' k hk' w hw, List.getElem_cons_succ]
        apply loc (p + 1 + k) xs[k] _ _ (by omega) _ w hw
        intro u hu
        have ub := bound _ u (by omega) hu
        rw [step u ub, frame p a _ u hp (fun hR => by
          have := disj p (p + 1 + k) u hp (by omega) hR hu; omega)]
    · intro w wb outside
      simp only [List.length_cons] at outside
      rw [fold_g_cons, out' w wb (fun j hj hR => outside (j + 1) (by omega)
          (by rw [show p + (j + 1) = p + 1 + j by omega]; exact hR)),
        step w wb, frame p a _ w hp (fun hR => outside 0 (by omega) (by rw [Nat.add_zero]; exact hR))]

/-! ### Regions -/

def msgR (E u : Nat) : Prop := E ≤ u ∧ u < E + 64

def pairR (E D u : Nat) : Prop := msgR E u ∨ (D ≤ u ∧ u < D + 50)

/-! ### Pass 1 -/

theorem p1_mem_frame (C : Compression) (M : Memory) (E w : Nat) (h : ¬ (E + 24 ≤ w ∧ w < E + 40)) :
    p1Mem C M E w = M w := by
  unfold p1Mem
  rw [write_window_off _ _ _ _ (by omega), write_window_off _ _ _ _ (by omega),
    write_window_off _ _ _ _ (by omega), write_window_off _ _ _ _ (by omega)]

theorem p1_mem_local (C : Compression) (M M' : Memory) (E : Nat) (h : AgreeOn (msgR E) M M') :
    AgreeOn (msgR E) (p1Mem C M E) (p1Mem C M' E) := by
  have inside (s n : Nat) (hs : E ≤ s) (hn : s + n ≤ E + 64) : ∀ k < n, msgR E (s + k) :=
    fun k hk => ⟨by omega, by omega⟩
  have hr : rE C M E = rE C M' E := by
    unfold rE; rw [window_agree (E + 24) h (inside _ 8 (by omega) (by omega))]
  have hq : qE C M E = qE C M' E := by
    unfold qE; rw [window_agree E h (inside _ 8 (by omega) (by omega))]
  have hz : zE C M E = zE C M' E := by unfold zE; rw [hr, hq]
  have hqo : qO C M E = qO C M' E := by
    unfold qO; rw [window_agree (E + 32) h (inside _ 8 (by omega) (by omega))]
  have hro : rO C M E = rO C M' E := by
    unfold rO; rw [window_agree (E + 56) h (inside _ 8 (by omega) (by omega))]
  have hzo : zO C M E = zO C M' E := by unfold zO; rw [hqo, hro]
  intro u hu
  unfold p1Mem
  rw [hr, hz, hqo, hzo]
  exact write_window_pt _ _ (write_window_pt _ _ (write_window_pt _ _ (write_window_pt _ _ (h u hu))))

theorem loop1_next (s : MachineState) (E p : Nat) (inv : Loop1 s E p) (hp : p < 4096)
    (a1 a2 a3 a4 a5 a6 : BitVec COMPRESSION_OUTPUT_LENGTH) :
    Loop1 (p1w6 s (E + 64 * p) a1 a2 a3 a4 a5 a6) E (p + 1) ∧
      (∀ g, g ≠ .x10 → g ≠ .x12 → (p1w6 s (E + 64 * p) a1 a2 a3 a4 a5 a6).getReg g = s.getReg g) := by
  have ready : P1PairReady s p (E + 64 * p) :=
    ⟨inv.pc, inv.source, by have := inv.low; omega, by have := inv.bound; omega, inv.selector, inv.size,
      inv.primitive, hp⟩
  have R := p1_pair_regs s p (E + 64 * p) ready a1 a2 a3 a4 a5 a6
  refine ⟨⟨R.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, ?_, inv.low, inv.bound, ?_, ?_, ?_⟩,
    fun g h10 h12 => (R.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g h10 h12).2.2.2.2.2.2⟩
  · rw [R.2.2.2.2.2.2.2.2.2.2.2.2.1]; congr 1 <;> omega
  · exact ((R.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .x5 (by decide) (by decide)).2.2.2.2.2.2).trans inv.selector
  · exact ((R.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .x11 (by decide) (by decide)).2.2.2.2.2.2).trans inv.size
  · exact ((R.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .x13 (by decide) (by decide)).2.2.2.2.2.2).trans inv.primitive

/-- Pass 1 of a block: every pair's words are `p1Mem` of its original words; the rest is unchanged. -/
theorem pass1_memory (C : Compression) (E : Nat) (S : MachineState) (inv : Loop1 S E 0) :
    let T := pass1Det C E 4096 0 S
    Loop1 T E 4096 ∧ (∀ g, g ≠ .x10 → g ≠ .x12 → T.getReg g = S.getReg g) ∧
      (∀ p < 4096, ∀ w, msgR (E + 64 * p) w → memoryView T w = p1Mem C (memoryView S) (E + 64 * p) w) ∧
      (∀ w < 2 ^ 33, (∀ p < 4096, ¬ msgR (E + 64 * p) w) → memoryView T w = memoryView S w) := by
  intro T
  have b := inv.bound
  have L := fold_memory (fun p s (_ : Unit) => p1Det C s (E + 64 * p)) (fun p _ M => p1Mem C M (E + 64 * p))
    (fun p u => msgR (E + 64 * p) u)
    (fun p t => Loop1 t E p ∧ ∀ g, g ≠ .x10 → g ≠ .x12 → t.getReg g = S.getReg g) 4096 (fun _ => True)
    (fun p _ t hp _ i => by
      obtain ⟨n1, n2⟩ : Loop1 (p1Det C t (E + 64 * p)) E (p + 1) ∧
          (∀ g : Reg, g ≠ Reg.x10 → g ≠ Reg.x12 → (p1Det C t (E + 64 * p)).getReg g = t.getReg g) := by
        simp only [p1Det]; exact loop1_next t E p i.1 hp _ _ _ _ _ _
      exact ⟨n1, fun g a b => (n2 g a b).trans (i.2 g a b)⟩)
    (fun p _ t hp _ _ w hw => p1_det_memory C t (E + 64 * p) (by omega) w hw)
    (fun p _ M M' _ h => p1_mem_local C M M' (E + 64 * p) h)
    (fun p _ M w _ h => p1_mem_frame C M (E + 64 * p) w (fun ⟨x, y⟩ => h ⟨by omega, by omega⟩))
    (fun p u hp h => by unfold msgR at h; omega)
    (fun p q w _ _ hp hq => by unfold msgR at hp hq; omega)
    (List.replicate 4096 ()) 0 S (Nat.le_of_eq ((Nat.zero_add _).trans (List.length_replicate ..)))
    (fun _ _ => trivial) ⟨inv, fun _ _ _ => rfl⟩
  simp only [List.length_replicate, Nat.zero_add] at L
  have e : T = foldG (fun p s (_ : Unit) => p1Det C s (E + 64 * p)) (List.replicate 4096 ()) 0 S :=
    iter_c_fold _ 4096 0 S
  rw [e]
  exact ⟨L.1.1, L.1.2, fun p hp w hw => L.2.1 p (by simpa using hp) w hw, L.2.2⟩

/-! ### Pass 2 -/

theorem p2_after_memory (s : MachineState) (E : Nat) (a : BitVec 256) (bound : E + 64 ≤ 2 ^ 33) :
    ∀ w < 2 ^ 33, memoryView (p2After s E a) w = writeWindow (memoryView s) (E + 30) (digestWords a) w := by
  intro w hw
  rw [show p2After s E a = writeBits (p2Draw s) (wordAddress (E + 30)) a from rfl,
    compression_write_memory _ _ _ _ (by omega) hw,
    show memoryView (p2Draw s) = memoryView s from memoryView_congr (seg1_facts s 512).2.1]

theorem pass2_memory (E : Nat) (ws : List (BitVec 256)) (len : ws.length = 4096) (S : MachineState)
    (inv : Loop2 S E 0) :
    let T := pass2Det E ws 0 S
    Loop2 T E 4096 ∧ (∀ g, g ≠ .x10 → T.getReg g = S.getReg g) ∧
      (∀ p (hp : p < 4096), ∀ w, msgR (E + 64 * p) w →
        memoryView T w = writeWindow (memoryView S) (E + 64 * p + 30) (digestWords ws[p]) w) ∧
      (∀ w < 2 ^ 33, (∀ p < 4096, ¬ msgR (E + 64 * p) w) → memoryView T w = memoryView S w) := by
  intro T
  have b := inv.bound
  have L := fold_memory (fun p s w => p2After s (E + 64 * p) w)
    (fun p a M => writeWindow M (E + 64 * p + 30) (digestWords a))
    (fun p u => msgR (E + 64 * p) u)
    (fun p t => Loop2 t E p ∧ ∀ g, g ≠ .x10 → t.getReg g = S.getReg g) 4096 (fun _ => True)
    (fun p a t hp _ i => by
      have n := loop2_next t E p i.1 hp a
      exact ⟨n.1, fun g h => (n.2 g h).trans (i.2 g h)⟩)
    (fun p a t hp _ _ w hw => p2_after_memory t (E + 64 * p) a (by omega) w hw)
    (fun p a M M' _ h => agree_write_window _ _ h)
    (fun p a M w _ h => write_window_off _ _ _ _ (fun ⟨x, y⟩ => h ⟨by omega, by omega⟩))
    (fun p u hp h => by unfold msgR at h; omega)
    (fun p q w _ _ hp hq => by unfold msgR at hp hq; omega)
    ws 0 S (by omega) (fun _ _ => trivial) ⟨inv, fun _ _ => rfl⟩
  simp only [len, Nat.zero_add] at L
  have e : T = foldG (fun p s w => p2After s (E + 64 * p) w) ws 0 S := fold_c_fold _ ws 0 S
  rw [e]
  exact ⟨L.1.1, L.1.2, fun p hp w hw => L.2.1 p (by omega) w hw, L.2.2⟩

/-! ### Pass 3 -/

def p3M1 (M : Memory) (E : Nat) : Memory := writeWord M (E + 28) (wordAddress (E + 7))
def p3Y1 (P : Sampling.Block → Sampling.Block) (M : Memory) (E : Nat) : Sampling.Block :=
  P (packBuffer (window (p3M1 M E) (E + 7)))
def p3M2 (P : Sampling.Block → Sampling.Block) (M : Memory) (E D : Nat) : Memory :=
  writeWindow (p3M1 M E) D (replyWords (p3Y1 P M E))
def p3M3 (P : Sampling.Block → Sampling.Block) (M : Memory) (E D : Nat) : Memory :=
  writeWord (p3M2 P M E D) (E + 34) (wordAddress (E + 32))
def p3Y2 (P : Sampling.Block → Sampling.Block) (M : Memory) (E D : Nat) : Sampling.Block :=
  P (packBuffer (window (p3M3 P M E D) (E + 32)))
/-- The pair's memory after pass 3: two tags, two replies. -/
def p3Mem (P : Sampling.Block → Sampling.Block) (M : Memory) (E D : Nat) : Memory :=
  writeWindow (p3M3 P M E D) (D + 25) (replyWords (p3Y2 P M E D))

private theorem imm168 : signExtend12 (168 : BitVec 12) = BitVec.ofNat 64 (8 * 21) := by decide
private theorem imm16 : signExtend12 (16 : BitVec 12) = BitVec.ofNat 64 (8 * 2) := by decide

theorem p3_det_memory (P : Sampling.Block → Sampling.Block) (s : MachineState) (p E D : Nat)
    (r : P3PairReady s p E D) : ∀ w < 2 ^ 33, memoryView (p3Det P s E D) w = p3Mem P (memoryView s) E D w := by
  have b := r.bound
  have bD := r.boundD
  let M := memoryView s
  let y1 := P (packBuffer (window (memoryView (p3a s)) (E + 7)))
  let y2 := P (packBuffer (window (memoryView (p3b s D y1)) (E + 32)))
  have F := p3_facts s p E D r y1 y2
  have hA : ∀ w < 2 ^ 33, memoryView (p3a s) w = p3M1 M E w := by
    intro w hw
    have m : (p3a s).mem = ((seg1 s 312).setMem ((seg1 s 312).getReg .x10 + signExtend12 168)
        ((seg1 s 312).getReg .x10)).mem := (tag_facts (seg1 s 312) 168).2.2.2.2
    rw [memoryView_congr m, F.2.2.2.2.2.2.2.2.2.2.1, imm168, address_up,
      view_store _ _ _ _ (by omega) (by omega), memoryView_congr (seg1_facts s 312).2.1]
    rfl
  have e1 : y1 = p3Y1 P M E := by
    show P (packBuffer (window (memoryView (p3a s)) (E + 7))) = P (packBuffer (window (p3M1 M E) (E + 7)))
    congr 2; funext k; exact hA _ (by have := k.isLt; omega)
  have hW : ∀ w < 2 ^ 33, memoryView (p3w1 s D y1) w = p3M2 P M E D w := by
    intro w hw
    rw [show p3w1 s D y1 = writeBits (p3a s) (wordAddress D) y1 from rfl]
    erw [permutation_write_memory _ _ _ _ (by omega) hw]
    unfold p3M2; rw [← e1]
    exact write_window_pt _ _ (hA w hw)
  have hB : ∀ w < 2 ^ 33, memoryView (p3b s D y1) w = p3M3 P M E D w := by
    intro w hw
    have m : (p3b s D y1).mem = ((seg1 (p3w1 s D y1) 200).setMem ((seg1 (p3w1 s D y1) 200).getReg .x10 +
        signExtend12 16) ((seg1 (p3w1 s D y1) 200).getReg .x10)).mem :=
      (tag_facts (seg1 (p3w1 s D y1) 200) 16).2.2.2.2
    rw [memoryView_congr m, F.2.2.2.2.2.2.2.2.2.2.2, imm16, address_up,
      view_store _ _ _ _ (by omega) (by omega), memoryView_congr (seg1_facts (p3w1 s D y1) 200).2.1]
    unfold p3M3
    exact write_word_pt _ _ (hW w hw)
  have e2 : y2 = p3Y2 P M E D := by
    show P (packBuffer (window (memoryView (p3b s D y1)) (E + 32))) = P (packBuffer (window (p3M3 P M E D) (E + 32)))
    congr 2; funext k; exact hB _ (by have := k.isLt; omega)
  intro w hw
  rw [show p3Det P s E D = writeBits (p3b s D y1) (wordAddress (D + 25)) y2 from rfl]
  erw [permutation_write_memory _ _ _ _ (by omega) hw]
  unfold p3Mem; rw [← e2]
  exact write_window_pt _ _ (hB w hw)

theorem p3_mem_local (P : Sampling.Block → Sampling.Block) (M M' : Memory) (E D : Nat)
    (h : AgreeOn (pairR E D) M M') : AgreeOn (pairR E D) (p3Mem P M E D) (p3Mem P M' E D) := by
  have h1 : AgreeOn (pairR E D) (p3M1 M E) (p3M1 M' E) := agree_write_word _ _ h
  have y1 : p3Y1 P M E = p3Y1 P M' E := by
    unfold p3Y1; rw [window_agree (E + 7) h1 (fun k hk => Or.inl ⟨by omega, by omega⟩)]
  have h2 : AgreeOn (pairR E D) (p3M2 P M E D) (p3M2 P M' E D) := by
    unfold p3M2; rw [y1]; exact agree_write_window _ _ h1
  have h3 : AgreeOn (pairR E D) (p3M3 P M E D) (p3M3 P M' E D) := agree_write_word _ _ h2
  have y2 : p3Y2 P M E D = p3Y2 P M' E D := by
    unfold p3Y2; rw [window_agree (E + 32) h3 (fun k hk => Or.inl ⟨by omega, by omega⟩)]
  unfold p3Mem; rw [y2]; exact agree_write_window _ _ h3

theorem p3_mem_frame (P : Sampling.Block → Sampling.Block) (M : Memory) (E D w : Nat) (h : ¬ pairR E D w) :
    p3Mem P M E D w = M w := by
  unfold pairR msgR at h
  unfold p3Mem p3M3 p3M2 p3M1
  rw [write_window_off _ _ _ _ (by omega), write_word_off _ _ _ _ (by omega), write_window_off _ _ _ _ (by omega),
    write_word_off _ _ _ _ (by omega)]

theorem pass3_memory (P : Sampling.Block → Sampling.Block) (E D : Nat) (S : MachineState) (inv : Loop3 S E D 0)
    (sep : E + 262144 ≤ D) :
    let T := pass3Det P E D 4096 0 S
    Loop3 T E D 4096 ∧ (∀ g, g ≠ .x10 → g ≠ .x12 → T.getReg g = S.getReg g) ∧
      (∀ p < 4096, ∀ w, pairR (E + 64 * p) (D + 50 * p) w →
        memoryView T w = p3Mem P (memoryView S) (E + 64 * p) (D + 50 * p) w) ∧
      (∀ w < 2 ^ 33, (∀ p < 4096, ¬ pairR (E + 64 * p) (D + 50 * p) w) → memoryView T w = memoryView S w) := by
  intro T
  have b := inv.bound
  have bD := inv.boundD
  have L := fold_memory (fun p s (_ : Unit) => p3Det P s (E + 64 * p) (D + 50 * p))
    (fun p _ M => p3Mem P M (E + 64 * p) (D + 50 * p))
    (fun p u => pairR (E + 64 * p) (D + 50 * p) u)
    (fun p t => Loop3 t E D p ∧ ∀ g, g ≠ .x10 → g ≠ .x12 → t.getReg g = S.getReg g) 4096 (fun _ => True)
    (fun p _ t hp _ i => by
      obtain ⟨n1, n2⟩ : Loop3 (p3Det P t (E + 64 * p) (D + 50 * p)) E D (p + 1) ∧
          (∀ g : Reg, g ≠ Reg.x10 → g ≠ Reg.x12 → (p3Det P t (E + 64 * p) (D + 50 * p)).getReg g = t.getReg g) := by
        simp only [p3Det]; exact loop3_next t E D p i.1 hp _ _
      exact ⟨n1, fun g a b => (n2 g a b).trans (i.2 g a b)⟩)
    (fun p _ t hp _ i w hw => by
      have inv := i.1
      have ready : P3PairReady t p (E + 64 * p) (D + 50 * p) :=
        ⟨inv.pc, inv.source, inv.target, by have := inv.low; omega, by have := inv.lowD; omega,
          by have := inv.bound; omega, by have := inv.boundD; omega, inv.selector, inv.size, inv.primitive, hp⟩
      exact p3_det_memory P t p _ _ ready w hw)
    (fun p _ M M' _ h => p3_mem_local P M M' _ _ h)
    (fun p _ M w _ h => p3_mem_frame P M _ _ w h)
    (fun p u hp h => by unfold pairR msgR at h; omega)
    (fun p q w hp hq a c => by unfold pairR msgR at a c; omega)
    (List.replicate 4096 ()) 0 S (Nat.le_of_eq ((Nat.zero_add _).trans (List.length_replicate ..)))
    (fun _ _ => trivial) ⟨inv, fun _ _ _ => rfl⟩
  simp only [List.length_replicate, Nat.zero_add] at L
  have e : T = foldG (fun p s (_ : Unit) => p3Det P s (E + 64 * p) (D + 50 * p)) (List.replicate 4096 ()) 0 S :=
    iter_c_fold _ 4096 0 S
  rw [e]
  exact ⟨L.1.1, L.1.2, fun p hp w hw => L.2.1 p (by simpa using hp) w hw, L.2.2⟩

end TwoPermutationPrototype.RV64.C3P.C9Lead


-- ===== from C3PCommitMeaning3.lean =====

/-! # The paired commit under a fixed oracle: memory of a block and of the leaf phase -/
namespace TwoPermutationPrototype.RV64.C3P.C9Lead
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype.Sampling
open TwoPermutationPrototype.RV64.C3Leaves (memoryView_congr addi_mem address_up address_down)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option autoImplicit false
set_option pp.maxSteps 4000

/-- One pair through passes 1-3: `p1Mem`, the 32-byte draw at `E + 30`, then tags and replies. -/
def pairMem (C : Compression) (P : Sampling.Block → Sampling.Block) (E D : Nat) (a : BitVec 256) (M : Memory) :
    Memory :=
  p3Mem P (writeWindow (p1Mem C M E) (E + 30) (digestWords a)) E D

theorem pair_mem_local (C : Compression) (P : Sampling.Block → Sampling.Block) (E D : Nat) (a : BitVec 256)
    (M M' : Memory) (sep : E + 64 ≤ D) (h : AgreeOn (pairR E D) M M') :
    AgreeOn (pairR E D) (pairMem C P E D a M) (pairMem C P E D a M') := by
  apply p3_mem_local
  intro u hu
  apply write_window_pt
  rcases hu with hm | hd
  · exact p1_mem_local C M M' E (fun v hv => h v (Or.inl hv)) u hm
  · rw [p1_mem_frame _ _ _ _ (by omega), p1_mem_frame _ _ _ _ (by omega)]
    exact h u (Or.inr hd)

theorem pair_mem_frame (C : Compression) (P : Sampling.Block → Sampling.Block) (E D : Nat) (a : BitVec 256)
    (M : Memory) (w : Nat) (h : ¬ pairR E D w) : pairMem C P E D a M w = M w := by
  unfold pairMem
  rw [p3_mem_frame _ _ _ _ _ h]
  unfold pairR msgR at h
  rw [write_window_off _ _ _ _ (by omega), p1_mem_frame _ _ _ _ (by omega)]

theorem prologue_mem (s : MachineState) : (runOpsC s prologueOps).mem = s.mem := by
  simp only [runOpsC, prologueOps, List.foldl, addi_mem]
theorem p2_setup_mem (s : MachineState) : (runOpsC s p2SetupOps).mem = s.mem := by
  simp only [runOpsC, p2SetupOps, List.foldl, addi_mem, execInstrBr, MachineState.setReg, MachineState.setPC]
theorem p3_setup_mem (s : MachineState) : (runOpsC s p3SetupOps).mem = s.mem := by
  simp only [runOpsC, p3SetupOps, List.foldl, addi_mem, execInstrBr, MachineState.setReg, MachineState.setPC]
theorem epilogue_mem (s : MachineState) : (runOpsC s epilogueOps).mem = s.mem := by
  simp only [runOpsC, epilogueOps, List.foldl, addi_mem]

private theorem bimm256 : signExtend12 (3840 : BitVec 12) = BitVec.ofNat 64 (2 ^ 64 - 8 * 32) := by decide
private theorem bimm272 : signExtend12 (3824 : BitVec 12) = BitVec.ofNat 64 (2 ^ 64 - 8 * 34) := by decide

theorem block_sep (g : Nat) (hg : g < 2048) : E0 g + 262144 ≤ D0 g := by unfold E0 D0 replyW; omega

/-- **One block under a fixed oracle**: registers as `block_post`, every pair's words are `pairMem` of
the block's starting memory, the rest is unchanged. -/
theorem block_det (oracle : Oracle) (g : Nat) (s : MachineState) (r : BlockRegsP s g) (ws : List (BitVec 256))
    (len : ws.length = 4096) :
    let T := blockDet oracle g s ws
    (T.pc = cpc 258569 ∧ T.getReg .x10 = wordAddress (E0 (g + 1) - 32) ∧ T.getReg .x20 = wordAddress (D0 (g + 1) - 25) ∧
      T.getReg .x5 = 0 ∧ ∀ reg, reg ≠ .x5 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x18 →
        reg ≠ .x20 → T.getReg reg = s.getReg reg) ∧
    (∀ p (hp : p < 4096), ∀ w, pairR (E0 g + 64 * p) (D0 g + 50 * p) w →
      memoryView T w = pairMem oracle.compression (fun x => oracle.permutation x) (E0 g + 64 * p) (D0 g + 50 * p)
        ws[p] (memoryView s) w) ∧
    (∀ w < 2 ^ 33, (∀ p < 4096, ¬ pairR (E0 g + 64 * p) (D0 g + 50 * p) w) → memoryView T w = memoryView s w) := by
  intro T
  have eb := e0_bounds g r.block
  have db := d0_bounds g r.block
  have sep := block_sep g r.block
  obtain ⟨_, inv0, keep0⟩ := block_steps s g r
  have m0 : memoryView (runOpsC s prologueOps) = memoryView s := memoryView_congr (prologue_mem s)
  obtain ⟨inv1, keep1, in1, out1⟩ := pass1_memory oracle.compression (E0 g) _ inv0
  let t1 := pass1Det oracle.compression (E0 g) 4096 0 (runOpsC s prologueOps)
  obtain ⟨_, _, _, _, qm, qk⟩ := p2_entry_facts g t1
  have inv2 : Loop2 (p2Entry g t1) (E0 g) 0 := p2_entry_loop g t1 r.block inv1.pc
  have m2 : memoryView (p2Entry g t1) = memoryView t1 := memoryView_congr (qm.trans (p2_setup_mem t1))
  obtain ⟨inv2', keep2, in2, out2⟩ := pass2_memory (E0 g) ws len _ inv2
  let t2 := pass2Det (E0 g) ws 0 (p2Entry g t1)
  obtain ⟨_, _, _, _, _, _, um, uk⟩ := p3_entry_facts g t2
  have inv3 : Loop3 (p3Entry g t2) (E0 g) (D0 g) 0 := p3_entry_loop g t2 r.block inv2'.pc
  have m3 : memoryView (p3Entry g t2) = memoryView t2 := memoryView_congr (um.trans (p3_setup_mem t2))
  obtain ⟨inv3', keep3, in3, out3⟩ := pass3_memory (fun x => oracle.permutation x) (E0 g) (D0 g) _ inv3 sep
  let t3 := pass3Det (fun x => oracle.permutation x) (E0 g) (D0 g) 4096 0 (p3Entry g t2)
  obtain ⟨e20, e10, epc, ek⟩ := epilogue_facts t3
  have mT : memoryView T = memoryView t3 := memoryView_congr (epilogue_mem t3)
  have eT : T = runOpsC t3 epilogueOps := rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [eT, epc, inv3'.pc, cpc_next]; rfl
  · rw [eT, e10, inv3'.source, eb.2.2]
  · rw [eT, e20, inv3'.target, show signExtend12 (0 : BitVec 12) = 0#64 by decide, BitVec.add_zero, db.2.2]
    all_goals (congr 1 <;> omega)
  · rw [eT, ek .x5 (by decide) (by decide)]; exact inv3'.selector
  · intro reg h5 h10 h11 h12 h13 h18 h20
    rw [eT, ek reg h20 h10, keep3 reg h10 h12, uk reg h5 h11 h13 h10 h12, keep2 reg h10, qk reg h5 h11 h10,
      keep1 reg h10 h12, keep0 reg h18 h5 h11 h13 h10]
  · intro p hp w hw
    rw [mT, in3 p hp w hw]
    apply p3_mem_local _ _ _ _ _ _ w hw
    intro u hu
    have ub : u < 2 ^ 33 := by unfold pairR msgR at hu; omega
    rw [m3]
    rcases hu with hm | hd
    · rw [in2 p hp u hm, m2]
      exact write_window_pt _ _ (by rw [in1 p hp u hm, m0])
    · have notmsg : ∀ q < 4096, ¬ msgR (E0 g + 64 * q) u := by intro q hq h; unfold msgR at h; omega
      rw [out2 u ub notmsg, m2, out1 u ub notmsg, m0, write_window_off _ _ _ _ (by omega),
        p1_mem_frame _ _ _ _ (by omega)]
  · intro w wb outside
    have notmsg : ∀ q < 4096, ¬ msgR (E0 g + 64 * q) w := fun q hq h => outside q hq (Or.inl h)
    rw [mT, out3 w wb outside, m3, out2 w wb notmsg, m2, out1 w wb notmsg, m0]

/-! ### A block's memory as one function -/

def blockR (g w : Nat) : Prop := (E0 g ≤ w ∧ w < E0 g + 262144) ∨ (D0 g ≤ w ∧ w < D0 g + 204800)

def blockMem (C : Compression) (P : Sampling.Block → Sampling.Block) (g : Nat) (ws : List (BitVec 256))
    (M : Memory) : Memory := fun w =>
  if E0 g ≤ w ∧ w < E0 g + 262144 then
    pairMem C P (E0 g + 64 * ((w - E0 g) / 64)) (D0 g + 50 * ((w - E0 g) / 64)) (ws[(w - E0 g) / 64]?.getD 0) M w
  else if D0 g ≤ w ∧ w < D0 g + 204800 then
    pairMem C P (E0 g + 64 * ((w - D0 g) / 50)) (D0 g + 50 * ((w - D0 g) / 50)) (ws[(w - D0 g) / 50]?.getD 0) M w
  else M w

theorem block_mem_pair (C : Compression) (P : Sampling.Block → Sampling.Block) (g : Nat) (ws : List (BitVec 256))
    (M : Memory) (p w : Nat) (hg : g < 2048) (hp : p < 4096) (hw : pairR (E0 g + 64 * p) (D0 g + 50 * p) w) :
    blockMem C P g ws M w = pairMem C P (E0 g + 64 * p) (D0 g + 50 * p) (ws[p]?.getD 0) M w := by
  have sep := block_sep g hg
  unfold pairR msgR at hw
  unfold blockMem
  rcases hw with h | h
  · have q : (w - E0 g) / 64 = p := by omega
    rw [if_pos (by omega), q]
  · have q : (w - D0 g) / 50 = p := by omega
    rw [if_neg (by omega), if_pos (by omega), q]

theorem block_pair_of (g w : Nat) (h : blockR g w) :
    ∃ p < 4096, pairR (E0 g + 64 * p) (D0 g + 50 * p) w := by
  unfold blockR at h
  rcases h with h | h
  · exact ⟨(w - E0 g) / 64, by omega, Or.inl ⟨by omega, by omega⟩⟩
  · exact ⟨(w - D0 g) / 50, by omega, Or.inr ⟨by omega, by omega⟩⟩

theorem pair_in_block (g p w : Nat) (hp : p < 4096) (h : pairR (E0 g + 64 * p) (D0 g + 50 * p) w) : blockR g w := by
  unfold pairR msgR at h; unfold blockR; omega

theorem block_mem_local (C : Compression) (P : Sampling.Block → Sampling.Block) (g : Nat) (ws : List (BitVec 256))
    (M M' : Memory) (hg : g < 2048) (h : AgreeOn (blockR g) M M') :
    AgreeOn (blockR g) (blockMem C P g ws M) (blockMem C P g ws M') := by
  intro u hu
  obtain ⟨p, hp, hw⟩ := block_pair_of g u hu
  rw [block_mem_pair C P g ws M p u hg hp hw, block_mem_pair C P g ws M' p u hg hp hw]
  exact pair_mem_local C P _ _ _ M M' (by have := block_sep g hg; omega)
    (fun v hv => h v (pair_in_block g p v hp hv)) u hw

theorem block_mem_frame (C : Compression) (P : Sampling.Block → Sampling.Block) (g : Nat) (ws : List (BitVec 256))
    (M : Memory) (w : Nat) (h : ¬ blockR g w) : blockMem C P g ws M w = M w := by
  unfold blockR at h
  unfold blockMem
  rw [if_neg (by omega), if_neg (by omega)]

theorem block_det_memory (oracle : Oracle) (g : Nat) (s : MachineState) (r : BlockRegsP s g) (ws : List (BitVec 256))
    (len : ws.length = 4096) : ∀ w < 2 ^ 33, memoryView (blockDet oracle g s ws) w =
      blockMem oracle.compression (fun x => oracle.permutation x) g ws (memoryView s) w := by
  intro w wb
  obtain ⟨_, inside, outside⟩ := block_det oracle g s r ws len
  by_cases hw : blockR g w
  · obtain ⟨p, hp, hpw⟩ := block_pair_of g w hw
    rw [block_mem_pair _ _ g ws _ p w r.block hp hpw, inside p hp w hpw, List.getElem?_eq_getElem (by omega),
      Option.getD_some]
  · rw [block_mem_frame _ _ g ws _ w hw]
    exact outside w wb (fun p hp hpw => hw (pair_in_block g p w hp hpw))

/-! ### The leaf phase -/

theorem set_pc_mem_c (t : MachineState) (pc : Word) : (t.setPC pc).mem = t.mem := rfl

theorem fold_b_fold (f : Nat → MachineState → List (BitVec 256) → MachineState) :
    ∀ wss g s, foldB f wss g s = foldG f wss g s := by
  intro wss
  induction wss with
  | nil => intro g s; rfl
  | cons ws wss ih => intro g s; rw [fold_b_cons, ih]; rfl

structure LeafEnd (t : MachineState) (x8 x9 x19 : Word) : Prop where
  pc : t.pc = cpc 258571
  x5 : t.getReg .x5 = 0
  stop : t.getReg .x21 = wordAddress (D0 2048 - 25)
  out : t.getReg .x8 = x8
  heap : t.getReg .x9 = x9
  stride : t.getReg .x19 = x19

def LeafInv (x8 x9 x19 : Word) (g : Nat) (t : MachineState) : Prop :=
  (g < 2048 → LoopRegs t g x8 x9 x19) ∧ (g = 2048 → LeafEnd t x8 x9 x19)

theorem leaf_inv_step (oracle : Oracle) (x8 x9 x19 : Word) (g : Nat) (ws : List (BitVec 256)) (t : MachineState)
    (hg : g < 2048) (len : ws.length = 4096) (inv : LeafInv x8 x9 x19 g t) :
    LeafInv x8 x9 x19 (g + 1) ((blockDet oracle g t ws).setPC (latchPC g)) := by
  have I := inv.1 hg
  obtain ⟨⟨upc, u10, u20, u5, uk⟩, _, _⟩ := block_det oracle g t I.regs ws len
  have k (reg : Reg) (a : reg ≠ .x5) (b : reg ≠ .x10) (c : reg ≠ .x11) (d : reg ≠ .x12) (e : reg ≠ .x13)
      (f : reg ≠ .x18) (h : reg ≠ .x20) : ((blockDet oracle g t ws).setPC (latchPC g)).getReg reg = t.getReg reg := by
    simp only [MachineState.getReg_setPC]; exact uk reg a b c d e f h
  constructor
  · intro next
    have np : latchPC g = cpc blockStart := by unfold latchPC; rw [if_neg (by omega)]
    exact ⟨⟨by rw [np]; rfl, by simpa using u10, by simpa using u20, next, by simpa using u5,
          (k .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans I.regs.rewind1,
          (k .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans I.regs.rewind2⟩,
      (k .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans I.stop,
      (k .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans I.out,
      (k .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans I.heap,
      (k .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans I.stride⟩
  · intro last
    have np : latchPC g = cpc 258571 := by unfold latchPC; rw [if_pos (by omega)]
    exact ⟨by rw [np]; rfl, by simpa using u5,
      (k .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans I.stop,
      (k .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans I.out,
      (k .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans I.heap,
      (k .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans I.stride⟩

/-- **The leaf phase under a fixed oracle**: the end registers, and every block's words are
`blockMem` of the starting memory. -/
theorem leaf_det (oracle : Oracle) (x8 x9 x19 : Word) (wss : List (List (BitVec 256))) (S : MachineState)
    (len : wss.length = 2048) (lens : ∀ ws ∈ wss, ws.length = 4096) (inv : LoopRegs S 0 x8 x9 x19) :
    let L := leafDet oracle wss 0 S
    LeafEnd L x8 x9 x19 ∧
      (∀ g (hg : g < 2048), ∀ w, blockR g w →
        memoryView L w = blockMem oracle.compression (fun x => oracle.permutation x) g wss[g] (memoryView S) w) ∧
      (∀ w < 2 ^ 33, (∀ g < 2048, ¬ blockR g w) → memoryView L w = memoryView S w) := by
  intro L
  have F := fold_memory (fun g s ws => (blockDet oracle g s ws).setPC (latchPC g))
    (fun g ws M => blockMem oracle.compression (fun x => oracle.permutation x) g ws M)
    blockR (LeafInv x8 x9 x19) 2048 (fun ws => ws.length = 4096)
    (fun g ws t hg good i => leaf_inv_step oracle x8 x9 x19 g ws t hg good i)
    (fun g ws t hg good i w wb => by
      rw [show memoryView ((blockDet oracle g t ws).setPC (latchPC g)) = memoryView (blockDet oracle g t ws) from
        memoryView_congr (set_pc_mem_c _ _)]
      exact block_det_memory oracle g t (i.1 hg).regs ws good w wb)
    (fun g ws M M' hg h => block_mem_local _ _ g ws M M' hg h)
    (fun g ws M w _ h => block_mem_frame _ _ g ws M w h)
    (fun g u hg h => by unfold blockR E0 D0 replyW at h; omega)
    (fun g q w hg hq a c => by unfold blockR E0 D0 replyW at a c; omega)
    wss 0 S (by omega) lens ⟨fun _ => inv, fun h => absurd h (by decide)⟩
  simp only [len, Nat.zero_add] at F
  have e : L = foldG (fun g s ws => (blockDet oracle g s ws).setPC (latchPC g)) wss 0 S := fold_b_fold _ wss 0 S
  rw [e]
  exact ⟨F.1.2 rfl, fun g hg w hw => F.2.1 g (by omega) w hw, F.2.2⟩

end TwoPermutationPrototype.RV64.C3P.C9Lead


-- ===== from C3PCommitMeaning4.lean =====

/-! # The paired commit under a fixed oracle: what each pair computes

A pair's two permutation inputs are `c3pPermInput` of its two leaves' original words and the two
halves of its draw; its two replies sit at `replyW + 50 k`. With the message words of the initial
state this gives every leaf's reply in the reply area. -/
namespace TwoPermutationPrototype.RV64.C3P.C9Lead
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype.Sampling
open TwoPermutationPrototype.RV64.C3Leaves (memoryView_congr addi_mem)
open CommitGolfCandidate (read_serialized_slice initial_input_byte inputByte)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option autoImplicit false
set_option pp.maxSteps 4000

/-! ### Pass-1 words -/

theorem p1_mem_ze (C : Compression) (M : Memory) (E w : Nat) (h : E + 24 ≤ w ∧ w < E + 28) :
    p1Mem C M E w = digestWords (zE C M E) ⟨w - (E + 24), by omega⟩ := by
  unfold p1Mem
  rw [write_window_off _ _ _ _ (by omega), write_window_off _ _ _ _ (by omega), write_window_at _ _ _ _ (by omega)]

theorem p1_mem_re (C : Compression) (M : Memory) (E w : Nat) (h : E + 28 ≤ w ∧ w < E + 32) :
    p1Mem C M E w = digestWords (rE C M E) ⟨w - (E + 28), by omega⟩ := by
  unfold p1Mem
  rw [write_window_off _ _ _ _ (by omega), write_window_off _ _ _ _ (by omega), write_window_off _ _ _ _ (by omega),
    write_window_at _ _ _ _ (by omega)]

theorem p1_mem_qo (C : Compression) (M : Memory) (E w : Nat) (h : E + 32 ≤ w ∧ w < E + 36) :
    p1Mem C M E w = digestWords (qO C M E) ⟨w - (E + 32), by omega⟩ := by
  unfold p1Mem
  rw [write_window_off _ _ _ _ (by omega), write_window_at _ _ _ _ (by omega)]

theorem p1_mem_zo (C : Compression) (M : Memory) (E w : Nat) (h : E + 36 ≤ w ∧ w < E + 40) :
    p1Mem C M E w = digestWords (zO C M E) ⟨w - (E + 36), by omega⟩ := by
  unfold p1Mem
  rw [write_window_at _ _ _ _ (by omega)]

/-! ### The honest answers are the model's -/

theorem qE_model (C : Compression) (M : Memory) (E : Nat) : qE C M E = c3pQ C (window M E) := by
  unfold qE c3pQ c3pQInput; congr 2

theorem rE_model (C : Compression) (M : Memory) (E : Nat) : rE C M E = c3pR C (window M E) := by
  unfold rE c3pR c3pRInput; congr 2; funext k; simp only [window, c3pRWords]; congr 1; omega

theorem zE_model (C : Compression) (M : Memory) (E : Nat) : zE C M E = c3pZ C (window M E) := by
  unfold zE c3pZ c3pZInput; rw [qE_model, rE_model]

theorem qO_model (C : Compression) (M : Memory) (E : Nat) : qO C M E = c3pQ C (window M (E + 32)) := by
  unfold qO c3pQ c3pQInput; congr 2

theorem rO_model (C : Compression) (M : Memory) (E : Nat) : rO C M E = c3pR C (window M (E + 32)) := by
  unfold rO c3pR c3pRInput; congr 2; funext k; simp only [window, c3pRWords]; congr 1; omega

theorem zO_model (C : Compression) (M : Memory) (E : Nat) : zO C M E = c3pZ C (window M (E + 32)) := by
  unfold zO c3pZ c3pZInput; rw [qO_model, rO_model]

/-! ### Salt halves -/

theorem salt_lo (a : BitVec 256) (t : Fin 2) : saltWords (pairSalt a false) t = digestWords a ⟨t.val, by omega⟩ := by
  have ht := t.isLt
  unfold saltWords pairSalt digestWords
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact BitVec.extractLsb'_extractLsb'_of_le (by omega)

theorem salt_hi (a : BitVec 256) (t : Fin 2) :
    saltWords (pairSalt a true) t = digestWords a ⟨2 + t.val, by omega⟩ := by
  have ht := t.isLt
  unfold saltWords pairSalt digestWords
  simp only [↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq
  intro bit inside
  simp only [BitVec.getLsbD_extractLsb', true_and_of inside, true_and_of (show 64 * t.val + bit < 128 by omega)]
  congr 1; omega

/-! ### The two permutation windows of a pair -/

theorem even_window (C : Compression) (a : BitVec 256) (M : Memory) (E j : Nat) (hj : j < 2 ^ 24)
    (hE : E = 512 + 32 * j) (ev : j % 2 = 0) :
    (window (p3M1 (writeWindow (p1Mem C M E) (E + 30) (digestWords a)) E) (E + 7) : Words 25) =
      c3pPermWords C ⟨j, hj⟩ (saltWords (pairSalt a false)) (window M E) := by
  have even : c3pEven ⟨j, hj⟩ := ev
  unfold c3pPermWords
  rw [if_pos even, ← zE_model, ← rE_model]
  funext ⟨k, hk⟩
  simp only [window, c3pEvenWords, p3M1]
  by_cases h1 : k < 17
  · rw [dif_pos h1, write_word_off _ _ _ _ (by omega), write_window_off _ _ _ _ (by omega),
      p1_mem_frame _ _ _ _ (by omega)]
    congr 1; omega
  · rw [dif_neg h1]
    by_cases h2 : k < 21
    · rw [dif_pos h2, write_word_off _ _ _ _ (by omega), write_window_off _ _ _ _ (by omega),
        p1_mem_ze _ _ _ _ (by omega)]
      congr 1; apply Fin.ext; simp only; omega
    · rw [dif_neg h2]
      by_cases h3 : k = 21
      · rw [if_pos h3, show E + 7 + k = E + 28 by omega, write_word_at]
        unfold c3pTag; rw [if_pos even]; unfold wordAddress; congr 1; simp only; omega
      · rw [if_neg h3]
        by_cases h4 : k = 22
        · rw [if_pos h4, write_word_off _ _ _ _ (by omega), write_window_off _ _ _ _ (by omega),
            p1_mem_re _ _ _ _ (by omega)]
          congr 1; apply Fin.ext; simp only; omega
        · rw [if_neg h4, write_word_off _ _ _ _ (by omega), write_window_at _ _ _ _ (by omega), salt_lo]
          congr 1; apply Fin.ext; simp only; omega

theorem odd_window (C : Compression) (P : Sampling.Block → Sampling.Block) (a : BitVec 256) (M : Memory)
    (E D j : Nat) (hj : j < 2 ^ 24) (hE : E + 32 = 512 + 32 * j) (od : j % 2 = 1) (sep : E + 64 ≤ D) :
    (window (p3M3 P (writeWindow (p1Mem C M E) (E + 30) (digestWords a)) E D) (E + 32) : Words 25) =
      c3pPermWords C ⟨j, hj⟩ (saltWords (pairSalt a true)) (window M (E + 32)) := by
  have odd : ¬ c3pEven ⟨j, hj⟩ := by unfold c3pEven; simp only; omega
  unfold c3pPermWords
  rw [if_neg odd, ← zO_model, ← qO_model]
  funext ⟨k, hk⟩
  simp only [window, c3pOddWords, p3M3, p3M2, p3M1]
  by_cases h1 : k < 2
  · rw [dif_pos h1, write_word_off _ _ _ _ (by omega), write_window_off _ _ _ _ (by omega),
      write_word_off _ _ _ _ (by omega), write_window_at _ _ _ _ (by omega), salt_hi]
    congr 1; apply Fin.ext; simp only; omega
  · rw [dif_neg h1]
    by_cases h2 : k = 2
    · rw [if_pos h2, show E + 32 + k = E + 34 by omega, write_word_at]
      unfold c3pTag; rw [if_neg odd]; unfold wordAddress; congr 1; simp only; omega
    · rw [if_neg h2]
      by_cases h3 : k = 3
      · rw [if_pos h3, write_word_off _ _ _ _ (by omega), write_window_off _ _ _ _ (by omega),
          write_word_off _ _ _ _ (by omega), write_window_off _ _ _ _ (by omega), p1_mem_qo _ _ _ _ (by omega)]
        congr 1; apply Fin.ext; simp only; omega
      · rw [if_neg h3]
        by_cases h4 : k < 8
        · rw [dif_pos h4, write_word_off _ _ _ _ (by omega), write_window_off _ _ _ _ (by omega),
            write_word_off _ _ _ _ (by omega), write_window_off _ _ _ _ (by omega), p1_mem_zo _ _ _ _ (by omega)]
          congr 1; apply Fin.ext; simp only; omega
        · rw [dif_neg h4, write_word_off _ _ _ _ (by omega), write_window_off _ _ _ _ (by omega),
            write_word_off _ _ _ _ (by omega), write_window_off _ _ _ _ (by omega), p1_mem_frame _ _ _ _ (by omega)]

/-! ### The two replies of a pair -/

theorem pair_reply_even (C : Compression) (P : Sampling.Block → Sampling.Block) (a : BitVec 256) (M : Memory)
    (E D j : Nat) (hj : j < 2 ^ 24) (hE : E = 512 + 32 * j) (ev : j % 2 = 0) (sep : E + 64 ≤ D) :
    (window (pairMem C P E D a M) D : Words 25) =
      replyWords (P (c3pPermInput C ⟨j, hj⟩ (saltWords (pairSalt a false)) (window M E))) := by
  funext ⟨k, hk⟩
  simp only [window]
  unfold pairMem p3Mem p3M3 p3M2
  rw [write_window_off _ _ _ _ (by omega), write_word_off _ _ _ _ (by omega), write_window_at _ _ _ _ (by omega)]
  unfold p3Y1 c3pPermInput
  rw [even_window C a M E j hj hE ev]
  congr 1; apply Fin.ext; simp only; omega

theorem pair_reply_odd (C : Compression) (P : Sampling.Block → Sampling.Block) (a : BitVec 256) (M : Memory)
    (E D j : Nat) (hj : j < 2 ^ 24) (hE : E + 32 = 512 + 32 * j) (od : j % 2 = 1) (sep : E + 64 ≤ D) :
    (window (pairMem C P E D a M) (D + 25) : Words 25) =
      replyWords (P (c3pPermInput C ⟨j, hj⟩ (saltWords (pairSalt a true)) (window M (E + 32)))) := by
  funext ⟨k, hk⟩
  simp only [window]
  unfold pairMem p3Mem
  rw [write_window_at _ _ _ _ (by omega)]
  unfold p3Y2 c3pPermInput
  rw [odd_window C P a M E D j hj hE od sep]
  congr 1; apply Fin.ext; simp only; omega

/-! ### Every leaf's reply -/

theorem flatten_get {α : Type} (n : Nat) : ∀ (wss : List (List α)) (g p : Nat), (∀ ws ∈ wss, ws.length = n) →
    p < n → wss.flatten[n * g + p]? = (wss[g]?.getD [])[p]? := by
  intro wss
  induction wss with
  | nil => intro g p _ _; simp
  | cons ws rest ih =>
    intro g p lens hp
    have hws : ws.length = n := lens ws (List.mem_cons_self ..)
    rw [List.flatten_cons]
    cases g with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (by omega)]
      rfl
    | succ g =>
      have le : ws.length ≤ n * (g + 1) + p := by rw [hws, Nat.mul_succ]; omega
      rw [List.getElem?_append_right le, hws, show n * (g + 1) + p - n = n * g + p by rw [Nat.mul_succ]; omega,
        ih g p (fun w hw => lens w (List.mem_cons_of_mem _ hw)) hp]
      rfl

theorem paired_salt_at (wss : List (List (BitVec 256))) (len : wss.length = 2048) (lens : ∀ ws ∈ wss, ws.length = 4096)
    (j : Nat) (hj : j < 2 ^ 24) :
    pairedSaltTape wss.flatten ⟨j, hj⟩ =
      pairSalt ((wss[j / 2 / 4096]'(by omega))[j / 2 % 4096]?.getD 0) (j.testBit 0) := by
  have e := flatten_get 4096 wss (j / 2 / 4096) (j / 2 % 4096) lens (by omega)
  rw [show 4096 * (j / 2 / 4096) + j / 2 % 4096 = j / 2 by omega,
    List.getElem?_eq_getElem (show j / 2 / 4096 < wss.length by omega), Option.getD_some] at e
  unfold pairedSaltTape
  simp only
  rw [e]

/-- **Every leaf's reply** after the leaf phase, under a fixed oracle and given draws. -/
theorem leaf_reply (oracle : Oracle) (x8 x9 x19 : Word) (wss : List (List (BitVec 256))) (S : MachineState)
    (len : wss.length = 2048) (lens : ∀ ws ∈ wss, ws.length = 4096) (inv : LoopRegs S 0 x8 x9 x19)
    (j : Nat) (hj : j < 2 ^ 24) :
    (window (memoryView (leafDet oracle wss 0 S)) (replyW + 25 * j) : Words 25) =
      replyWords (oracle.permutation (c3pPermInput oracle.compression ⟨j, hj⟩
        (saltWords (pairedSaltTape wss.flatten ⟨j, hj⟩)) (window (memoryView S) (512 + 32 * j)))) := by
  obtain ⟨_, inside, _⟩ := leaf_det oracle x8 x9 x19 wss S len lens inv
  have hg : j / 2 / 4096 < 2048 := by omega
  have hp : j / 2 % 4096 < 4096 := by omega
  let g := j / 2 / 4096
  let p := j / 2 % 4096
  let a := (wss[g]'(by omega))[p]?.getD 0
  have hkg : 4096 * g + p = j / 2 := by omega
  have hEk : E0 g + 64 * p = 512 + 64 * (j / 2) := by unfold E0; omega
  have hDk : D0 g + 50 * p = replyW + 50 * (j / 2) := by unfold D0; omega
  have sep : E0 g + 64 * p + 64 ≤ D0 g + 50 * p := by rw [hEk, hDk]; unfold replyW; omega
  have pt : ∀ k < 25, memoryView (leafDet oracle wss 0 S) (replyW + 25 * j + k) =
      pairMem oracle.compression (fun x => oracle.permutation x) (E0 g + 64 * p) (D0 g + 50 * p) a
        (memoryView S) (replyW + 25 * j + k) := by
    intro k hk
    have mem : pairR (E0 g + 64 * p) (D0 g + 50 * p) (replyW + 25 * j + k) := Or.inr ⟨by omega, by omega⟩
    rw [inside g hg _ (pair_in_block g p _ hp mem), block_mem_pair _ _ g _ _ p _ hg hp mem]
  rw [paired_salt_at wss len lens j hj]
  by_cases ev : j % 2 = 0
  · have tb : j.testBit 0 = false := by rw [Nat.testBit_zero]; simp [ev]
    have hE : E0 g + 64 * p = 512 + 32 * j := by omega
    have pr := pair_reply_even oracle.compression (fun x => oracle.permutation x) a (memoryView S)
      (E0 g + 64 * p) (D0 g + 50 * p) j hj hE ev sep
    have wq : (window (memoryView (leafDet oracle wss 0 S)) (replyW + 25 * j) : Words 25) =
        window (pairMem oracle.compression (fun x => oracle.permutation x) (E0 g + 64 * p) (D0 g + 50 * p) a
          (memoryView S)) (D0 g + 50 * p) := by
      funext ⟨k, hk⟩
      simp only [window]
      rw [show D0 g + 50 * p + k = replyW + 25 * j + k by omega]
      exact pt k hk
    rw [wq, pr, tb, ← hE]
  · have tb : j.testBit 0 = true := by rw [Nat.testBit_zero]; simp; omega
    have od : j % 2 = 1 := by omega
    have hE : E0 g + 64 * p + 32 = 512 + 32 * j := by omega
    have pr := pair_reply_odd oracle.compression (fun x => oracle.permutation x) a (memoryView S)
      (E0 g + 64 * p) (D0 g + 50 * p) j hj hE od sep
    have wq : (window (memoryView (leafDet oracle wss 0 S)) (replyW + 25 * j) : Words 25) =
        window (pairMem oracle.compression (fun x => oracle.permutation x) (E0 g + 64 * p) (D0 g + 50 * p) a
          (memoryView S)) (D0 g + 50 * p + 25) := by
      funext ⟨k, hk⟩
      simp only [window]
      rw [show D0 g + 50 * p + 25 + k = replyW + 25 * j + k by omega]
      exact pt k hk
    rw [wq, pr, tb, ← hE]

/-! ### Memory of the setup and exit words -/

theorem lui_mem (s : MachineState) (rd : Reg) (imm : BitVec 20) : (execInstrBr s (.LUI rd imm)).mem = s.mem := by
  cases rd <;> rfl
theorem add_mem (s : MachineState) (rd a b : Reg) : (execInstrBr s (.ADD rd a b)).mem = s.mem := by
  cases rd <;> rfl
theorem slli_mem (s : MachineState) (rd a : Reg) (sh : BitVec 6) : (execInstrBr s (.SLLI rd a sh)).mem = s.mem := by
  cases rd <;> rfl

theorem first_state_mem (s : MachineState) : memoryView (firstState s) = memoryView s := by
  apply memoryView_congr
  rw [show firstState s = (runOpsC s setupOps).setPC (cpc blockStart) from rfl, set_pc_mem_c]
  simp only [runOpsC, setupOps, List.foldl, addi_mem, lui_mem, add_mem, slli_mem]

theorem exit_state_mem (t : MachineState) : memoryView (exitState t) = memoryView t := by
  apply memoryView_congr
  rw [show exitState t = (runOpsC t exitOps).setPC 217572 from rfl, set_pc_mem_c]
  simp only [runOpsC, exitOps, List.foldl, addi_mem, add_mem]

/-! ### Message words of the initial state -/

theorem paired_message_byte (s : Submission) (messageBase : s.layout.message = 4096) (msg : Message) (i : Index)
    (j : Nat) (hj : j < 256) :
    (s.initialState .commit msg).getByte (BitVec.ofNat 64 (4096 + 256 * i.val + j)) = (msg i).extractLsb' (8 * j) 8 := by
  have n : i.val < 2 ^ 24 := i.isLt
  rw [initial_input_byte s .commit msg _ (by omega)]
  have selected : 4096 ≤ 4096 + 256 * i.val + j ∧ 4096 + 256 * i.val + j < 4096 + LENGTH * (LEAF_SIZE / 8) := by
    change _ ∧ _ < 4096 + 16777216 * 256; omega
  simp only [inputByte, Submission.inputBuffers, List.find?_cons, messageBuffer, messageBase,
    selected, and_self, decide_true]
  have quotient : (4096 + 256 * i.val + j - 4096) / (LEAF_SIZE / 8) = i.val := by change _ / 256 = _; omega
  have remainder : (4096 + 256 * i.val + j - 4096) % (LEAF_SIZE / 8) = j := by change _ % 256 = _; omega
  simp only [quotient, remainder, i.isLt, dite_true]

theorem message_window (s : Submission) (messageBase : s.layout.message = 4096) (msg : Message) (j : Nat)
    (hj : j < 2 ^ 24) :
    (window (memoryView (s.initialState .commit msg)) (512 + 32 * j) : Words 32) = messageWords msg ⟨j, hj⟩ := by
  funext ⟨k, hk⟩
  simp only [window]
  rw [← read_word]
  have slice := read_serialized_slice (s.initialState .commit msg) (msg ⟨j, hj⟩) (8 * (512 + 32 * j + k)) (8 * k) 8
    (by
      intro t ht
      rw [show 8 * (512 + 32 * j + k) + t = 4096 + 256 * j + (8 * k + t) by omega]
      exact paired_message_byte s messageBase msg ⟨j, hj⟩ (8 * k + t) (by omega))
  rw [slice]
  simp only [messageWords]
  congr 1; omega

/-! ### Digests in the reply area -/

theorem slice_digest (x : BitVec 1600) (s : Nat) (h : s + 4 ≤ 25) :
    x.extractLsb' (64 * s) 256 = packDigestWords (fun k => replyWords x ⟨s + k.val, by omega⟩) := by
  apply digest_words_injective
  rw [digest_words_pack]
  funext k
  have hk := k.isLt
  apply BitVec.eq_of_getLsbD_eq
  intro bit inside
  simp only [digestWords, replyWords, BitVec.getLsbD_extractLsb', true_and_of inside,
    true_and_of (show 64 * k.val + bit < 256 by omega)]
  congr 1; omega

/-- The parent input read at a pair's digests: the odd leaf's first 32 bytes above the even leaf's last
32 bytes. -/
theorem pair_parent_input (M : Memory) (D : Nat) (r0 r1 : BitVec 1600)
    (h0 : (window M D : Words 25) = replyWords r0) (h1 : (window M (D + 25) : Words 25) = replyWords r1) :
    packWords8 (window M (D + 21) : Words 8) = outputDigest r1 ++ c3pEvenDigest r0 := by
  unfold packWords8 outputDigest c3pEvenDigest
  congr 1
  · rw [show (0 : Nat) = 64 * 0 from rfl]
    erw [slice_digest r1 0 (by decide)]
    congr 1; funext k
    have e := congrFun h1 ⟨k.val, by omega⟩
    simp only [window] at e ⊢
    rw [show D + 21 + (k.val + 4) = D + 25 + k.val by omega, e]
    congr 1; apply Fin.ext; simp
  · erw [show (1344 : Nat) = 64 * 21 from rfl, slice_digest r0 21 (by decide)]
    congr 1; funext k
    have e := congrFun h0 ⟨21 + k.val, by omega⟩
    simp only [window] at e ⊢
    rw [show D + 21 + k.val = D + (21 + k.val) by omega, e]

end TwoPermutationPrototype.RV64.C3P.C9Lead
