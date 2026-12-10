import CommitGolfCandidate.C9HHard
import CommitGolfCandidate.C9CUpper

/-! # C9 premise 5 (H1): the upper parent phase of the commit, with its content

Under a fixed oracle `upper9` stores every internal node `1 … 2^23 - 1`: the narrow and wide lanes
(nodes `2^23 - 1 … 65537`, `255 … 1`) store `retained n` of the compression of the two children (the
leader's lane semantics, `R1bParents.retained`), node 65,536 likewise at `H`, and the hardened phase
(`hard_det`) the hardened parents `65535 … 256`. Words at or above `treeWord (2^24)` (the reply area)
and the words `8 … T0 - 1` are unchanged.

The frame lemmas `written_out`, `parents_p_out`, `lower_out` (namespace `C9Lead`) are the leader's
`written_frame`, `parents_p_frame`, `lower_frame` with the region below the tree added. -/

namespace TwoPermutationPrototype.RV64.C9Lead
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype.Sampling
open TwoPermutationPrototype.RV64.C3Leaves (memoryView_congr addi_mem)
set_option autoImplicit false

/-- Outside the internal-node slots. -/
def OutTree (w : Nat) : Prop := w < treeWord 0 ∨ treeWord (2 ^ 24) ≤ w

theorem written_out (s : MachineState) (n : Nat) (reply : BitVec 256) (hn : n < 2 ^ 24) :
    ∀ w < 2 ^ 33, (w < treeWord n ∨ treeWord (n + 1) ≤ w) →
      memoryView (parentWritten s n reply) w = memoryView s w := by
  intro w wb out
  rw [parentWritten, TwoPermutationPrototype.RV64.C3Leaves.compression_write_memory _ _ _ _
    (by unfold treeWord; omega) wb]
  simp only [writeWindow]
  split
  · rename_i h; exfalso; unfold treeWord at out h; omega
  · rfl

theorem out_node {w n : Nat} (h : OutTree w) (hn : n < 2 ^ 24) : w < treeWord n ∨ treeWord (n + 1) ≤ w := by
  unfold OutTree treeWord at *; omega

theorem parents_p_out (remaining : Nat) : ∀ count (s : MachineState), remaining + count < 2 ^ 24 →
    ∀ out ∈ support (parentsTraceP remaining count s), ∀ w < 2 ^ 33, OutTree w →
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
    rw [ih _ (by omega) out rest w wb above]
    have m : (parentAfterP s (remaining + (k + 1)) answer).mem =
        (parentWritten s (remaining + (k + 1)) answer).mem := by
      simp only [parentAfterP, addi_mem]
    rw [memoryView_congr m, written_out s (remaining + (k + 1)) answer (by omega) w wb (out_node above (by omega))]

theorem lower_out (span : Nat) : ∀ n (s : MachineState), hybridCut + span * n < 2 ^ 24 →
    ∀ out ∈ support (hybridLowerForP span n s), ∀ w < 2 ^ 33, OutTree w →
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
    rw [ih _ (by omega) out rest w wb above]
    rw [show memoryView (mid.setPC (lowerNext (span * n))) = memoryView mid from memoryView_congr rfl]
    exact parents_p_out _ span s b1 mid path w wb above

end TwoPermutationPrototype.RV64.C9Lead

namespace CommitGolfCandidate.C9
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.RV64
open TwoPermutationPrototype.Sampling
open TwoPermutationPrototype.RV64.R1bParents (ip site width nodeIP laneState nextState laneKeeps narrowRegs
  suffixState suffixPC suffixKeeps)
open TwoPermutationPrototype.RV64.C3Leaves (memoryView_congr addi_mem)
open TwoPermutationPrototype.RV64.C9Lead (OutTree written_out out_node)
open CommitGolfCandidate (read_buffer_memory_congr write_bits_read_outside write_bits_digest)
open CommitGolfCandidate.C7 (AS Sim W4 W4_congr arun astep AValid)
open CommitGolfCandidate.C2.T

set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

/-! ### Node content and frames -/

/-- The internal nodes above `n` hold their `heap` values. -/
def NC (heap : Nat → BitVec 256) (n : Nat) (s : MachineState) : Prop :=
  ∀ j, n < j → j < LENGTH → nodeDigest s j = heap j

theorem nc_congr {heap : Nat → BitVec 256} {n : Nat} {s t : MachineState} (e : t.mem = s.mem)
    (h : NC heap n s) : NC heap n t := fun j h1 h2 => by
  unfold nodeDigest; rw [read_buffer_memory_congr _ s e]; exact h j h1 h2

/-- Nothing outside the internal-node slots changes. -/
def FrU (s t : MachineState) : Prop := ∀ w < 2 ^ 33, OutTree w → memoryView t w = memoryView s w

/-- Nothing in `8 … T0 - 1` or at or above `treeWord (2^24)` changes. -/
def Fr8 (s t : MachineState) : Prop :=
  ∀ w < 2 ^ 33, (8 ≤ w ∧ w < T0 ∨ treeWord (2 ^ 24) ≤ w) → memoryView t w = memoryView s w

theorem frU_trans {s t u : MachineState} (h1 : FrU s t) (h2 : FrU t u) : FrU s u :=
  fun w wb o => (h2 w wb o).trans (h1 w wb o)

theorem frU_mem {s t : MachineState} (e : t.mem = s.mem) : FrU s t :=
  fun w _ _ => by rw [memoryView_congr e]

theorem fr8_of {s t : MachineState} (h : FrU s t) : Fr8 s t := by
  intro w wb o
  have t0 : T0 = 536871428 := rfl
  apply h w wb
  unfold OutTree treeWord; unfold treeWord at o; omega

theorem fr8_trans {s t u : MachineState} (h1 : Fr8 s t) (h2 : Fr8 t u) : Fr8 s u :=
  fun w wb o => (h2 w wb o).trans (h1 w wb o)

theorem tw_T0 (j : Nat) : treeWord j = T0 + 4 * j := by unfold treeWord; rfl

theorem digest_W4 (s : MachineState) (j : Nat) : nodeDigest s j = W4 (memoryView s) (T0 + 4 * j) := by
  unfold nodeDigest; rw [TwoPermutationPrototype.RV64.C3Leaves.c3_read_digest, tw_T0]; rfl

/-! ### One lane step -/

theorem lane_mem (s : MachineState) (n : Nat) (v : BitVec 256) (regs : ParentRegs s n)
    (mask : s.getReg .x6 = 16383) (inside : n < 8388608) :
    (laneState s n v).mem = (parentWritten s n (R1bParents.retained n v)).mem := by
  unfold laneState R1bParents.retained
  by_cases lo : n < 524288
  · simp only [lo, ↓reduceIte]
    exact R1bParents.narrowed_mem s n v inside regs mask
  · simp only [lo, ↓reduceIte]
    exact packed_parent_memory s n v regs (by change n < 16777216; omega)

theorem lane_frame (s : MachineState) (n : Nat) (v : BitVec 256) (regs : ParentRegs s n)
    (mask : s.getReg .x6 = 16383) (inside : n < 8388608) : FrU s (nextState s n v) := by
  intro w wb o
  rw [show memoryView (nextState s n v) = memoryView (parentWritten s n (R1bParents.retained n v)) from
    memoryView_congr (lane_mem s n v regs mask inside)]
  exact written_out s n _ (by omega) w wb (out_node o (by omega))

theorem lane_content (oracle : Oracle) (s : MachineState) (heap : Nat → BitVec 256) (n : Nat)
    (h1 : 0 < n) (h2 : n < 8388608)
    (tree : heap n = R1bParents.retained n (oracle.compression (heap (2 * n + 1) ++ heap (2 * n))))
    (prior : NC heap n s) (regs : ParentRegs s n) (mask : s.getReg .x6 = 16383) :
    NC heap (n - 1) (laneState s n (oracle.compression (parentInput s n))) := by
  have m := lane_mem s n (oracle.compression (parentInput s n)) regs mask h2
  have writeRange : 8 * treeWord n + 32 ≤ 2 ^ 64 := by unfold treeWord; omega
  intro j hj1 hj2
  unfold nodeDigest
  rw [read_buffer_memory_congr _ _ m]
  by_cases last : j = n
  · subst last
    have written := write_bits_digest (bits := 256) s (8 * treeWord j) 0
      (R1bParents.retained j (oracle.compression (parentInput s j))) (by decide) (by decide)
    simp only [Nat.add_zero, Nat.mul_zero, BitVec.extractLsb'_eq_self] at written
    apply written.trans
    rw [child_pair, prior (2 * j + 1) (by omega) (by change _ < 2 ^ 24; omega),
      prior (2 * j) (by omega) (by change _ < 2 ^ 24; omega), tree]
  · apply Eq.trans _ (prior j (by omega) hj2)
    apply write_bits_read_outside (bits := 256) s _ (8 * treeWord n) (8 * treeWord j) 32 writeRange
    · change j < 2 ^ 24 at hj2; unfold treeWord; omega
    · right; unfold treeWord; omega

theorem trace_content (oracle : Oracle) (heap : Nat → BitVec 256) (x lo hi : Nat) (hhi : hi < 8388608)
    (tree : ∀ i, lo < i → i ≤ hi →
      heap i = R1bParents.retained i (oracle.compression (heap (2 * i + 1) ++ heap (2 * i)))) :
    ∀ (c n : Nat) (s : MachineState), lo + c ≤ n → n ≤ hi → ReadyX s n x → NC heap n s →
      Det oracle (traceC c n s) (fun t => ReadyX t (n - c) x ∧ NC heap (n - c) t ∧ FrU s t) := by
  intro c
  induction c with
  | zero =>
    intro n s _ _ r h
    exact Det.pure oracle ⟨by simpa using r, by simpa using h, fun _ _ _ => rfl⟩
  | succ c ih =>
    intro n s hc hn r h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    show Det oracle ((liftM (World.query (.inr (.inl (parentInput s (m + 1))))) : OracleComp World (BitVec 256)) >>=
      fun v => traceC c m (nextState s (m + 1) v)) _
    refine det_query oracle _ _ _ ?_
    have hc' : NC heap m (laneState s (m + 1) (oracle.compression (parentInput s (m + 1)))) :=
      lane_content oracle s heap (m + 1) (by omega) (by omega) (tree _ (by omega) hn) h r.toParentRegs r.mask
    have nr := next_regsX (oracle.compression (parentInput s (m + 1))) r
    have fr1 := lane_frame s (m + 1) (oracle.compression (parentInput s (m + 1))) r.toParentRegs r.mask
      (by omega)
    refine Det.mono (ih m _ (by omega) (by omega) nr (nc_congr rfl hc')) (fun t ⟨rt, ht, ft⟩ => ⟨?_, ?_,
      frU_trans fr1 ft⟩)
    · rw [show m + 1 - (c + 1) = m - c by omega]; exact rt
    · rw [show m + 1 - (c + 1) = m - c by omega]; exact ht

theorem laneC_content (oracle : Oracle) (heap : Nat → BitVec 256) (s : MachineState) (n : Nat)
    (h1 : 0 < n) (h2 : n < 8388608)
    (tree : heap n = R1bParents.retained n (oracle.compression (heap (2 * n + 1) ++ heap (2 * n))))
    (prior : NC heap n s) (regs : ParentRegs s n) (mask : s.getReg .x6 = 16383) :
    Det oracle (laneC s n) (fun z => NC heap (n - 1) z ∧ FrU s z) := by
  unfold laneC
  refine det_query oracle _ _ _ (Det.pure oracle ⟨lane_content oracle s heap n h1 h2 tree prior regs mask, ?_⟩)
  have fr := lane_frame s n (oracle.compression (parentInput s n)) regs mask h2
  exact fun w wb o => fr w wb o

/-! ### Branches and jumps keep the memory -/

theorem mem_beq (s : MachineState) (a b : Reg) (o : BitVec 13) : (execInstrBr s (.BEQ a b o)).mem = s.mem := by
  simp only [execInstrBr]; split <;> rfl
theorem mem_bne (s : MachineState) (a b : Reg) (o : BitVec 13) : (execInstrBr s (.BNE a b o)).mem = s.mem := by
  simp only [execInstrBr]; split <;> rfl
theorem mem_jal (s : MachineState) (rd : Reg) (o : BitVec 21) : (execInstrBr s (.JAL rd o)).mem = s.mem := by
  cases rd <;> rfl
theorem mem_lui (s : MachineState) (rd : Reg) (imm : BitVec 20) : (execInstrBr s (.LUI rd imm)).mem = s.mem := by
  cases rd <;> rfl
theorem mem_add (s : MachineState) (rd a b : Reg) : (execInstrBr s (.ADD rd a b)).mem = s.mem := by
  cases rd <;> rfl

theorem t1_mem (oracle : Oracle) (z : MachineState) : Det oracle (t1C z) (fun t => t.mem = z.mem) := by
  unfold t1C
  simp only [pure_bind]
  apply Det.pure
  simp only [t1Ops, jal40988, jal258578, List.foldl_cons, List.foldl_nil, mem_beq, mem_jal, mem_lui, mem_add]

theorem hC_mem (oracle : Oracle) (z : MachineState) : Det oracle (hC z) (fun t => t.mem = z.mem) := by
  unfold hC
  simp only [pure_bind]
  apply Det.pure
  simp only [jal53279, mem_beq, mem_jal, mem_bne]

theorem endC_mem (oracle : Oracle) (z : MachineState) : Det oracle (endC z) (fun t => t.mem = z.mem) := by
  unfold endC
  simp only [pure_bind]
  apply Det.pure
  simp only [jal53279, jal258580, mem_beq, mem_jal, mem_bne]

/-- A lane node followed by memory-keeping control code. -/
theorem lane_then (oracle : Oracle) (heap : Nat → BitVec 256) (s : MachineState) (n : Nat)
    (k : MachineState → OracleComp World MachineState) (km : ∀ z, Det oracle (k z) (fun t => t.mem = z.mem))
    (h1 : 0 < n) (h2 : n < 8388608)
    (tree : heap n = R1bParents.retained n (oracle.compression (heap (2 * n + 1) ++ heap (2 * n))))
    (prior : NC heap n s) (regs : ParentRegs s n) (mask : s.getReg .x6 = 16383) :
    Det oracle (laneC s n >>= k) (fun t => NC heap (n - 1) t ∧ FrU s t) :=
  Det.bind (Det.mono (laneC_content oracle heap s n h1 h2 tree prior regs mask) (fun z ⟨nz, fz⟩ =>
    Det.mono (km z) (fun _ ht => ⟨nc_congr ht nz, frU_trans fz (frU_mem ht)⟩)))

/-! ### Node 65,536 at `H` and the hardened phase -/

theorem mem_addi (s : MachineState) (rd a : Reg) (imm : BitVec 12) :
    (execInstrBr s (.ADDI rd a imm)).mem = s.mem := by cases rd <;> rfl

theorem lane_frameL (s : MachineState) (n : Nat) (v : BitVec 256) (regs : ParentRegs s n)
    (mask : s.getReg .x6 = 16383) (inside : n < 8388608) : FrU s (laneState s n v) := fun w wb o => by
  rw [← show memoryView (nextState s n v) = memoryView (laneState s n v) from memoryView_congr rfl]
  exact lane_frame s n v regs mask inside w wb o

theorem hphase_content (oracle : Oracle) (heap : Nat → BitVec 256) (s0 d : MachineState) (h : AtH d s0)
    (par : ∀ hh : H, ParH oracle.compression heap hh) (can : Canon heap)
    (tree : heap 65536 = R1bParents.retained 65536 (oracle.compression (heap (2 * 65536 + 1) ++ heap (2 * 65536))))
    (prior : NC heap 65536 d) (pd : PadA (memoryView d) 0) :
    Det oracle (hPhase d) (fun e => NC heap 255 e ∧ Fr8 d e) := by
  have t0 : T0 = 536871428 := rfl
  unfold hPhase hLane
  rw [bind_assoc]
  refine det_query oracle _ _ _ ?_
  simp only [pure_bind]
  obtain ⟨z, hz⟩ : ∃ z, z = suffixState (parentWritten d 65536 (oracle.compression (parentInput d 65536))) 5 :=
    ⟨_, rfl⟩
  rw [← hz]
  have zl : z = laneState d 65536 (oracle.compression (parentInput d 65536)) := by
    rw [hz]; unfold laneState; rw [ite_eq_left (by decide)]
  have nz : NC heap 65535 z := by
    rw [zl]; exact lane_content oracle d heap 65536 (by decide) (by decide) tree prior h.regs h.mask
  have fz : FrU d z := by rw [zl]; exact lane_frameL d 65536 _ h.regs h.mask (by decide)
  have zr : ParentRegs z 65535 := by rw [hz]; exact narrowRegs d 65535 _ h.regs
  have zpc : z.pc = ip 258587 := by
    rw [hz, suffixPC, show (parentWritten d 65536 (oracle.compression (parentInput d 65536))).pc = d.pc + 4 from
      written_pc .., h.pc]
    decide +kernel
  have a0 := sim_absOf z
  obtain ⟨hsy, pcy⟩ := (step_ops copyOps z (absOf z) 258587 a0 ⟨trivial, trivial, trivial⟩ rfl copycode
    (by decide) zpc).2 (copyOps.foldl execInstrBr z) (by simp only [support_pure, Set.mem_singleton_iff])
  have g : ∀ r : Reg, (arun (absOf z) copyOps).get r =
      if r = .x26 then z.getReg .x12 else if r = .x25 then z.getReg .x10 else z.getReg r := by
    intro r
    simp only [arun, copyOps, List.foldl_cons, List.foldl_nil, astep, AS.get_set, absOf_get, se_c0]
    by_cases e26 : r = .x26
    · subst e26; simp
    · by_cases e25 : r = .x25
      · subst e25; simp
      · simp [e26, e25]
  have keep (r : Reg) (h1 : r ≠ .x26) (h2 : r ≠ .x25) : (arun (absOf z) copyOps).get r = z.getReg r := by
    rw [g, ite_eq_right h1, ite_eq_right h2]
  have low : LowH heap (memoryView z) := fun j h1 h2 => by
    rw [← digest_W4]; exact nz j (by omega) (by change j < 2 ^ 24; omega)
  have pdz : PadA (memoryView z) 0 :=
    padA_congr pd (fun X h1 h2 => fz X (by omega) (by left; rw [tw_T0]; omega))
  refine Det.mono (hard_det oracle heap (memoryView z) par can low _ (arun (absOf z) copyOps) hsy pcy
    (by rw [g, ite_eq_right (by decide), ite_eq_left rfl, zr.source, tw2])
    (by rw [g, ite_eq_left rfl, zr.target, tw1])
    (by rw [keep _ (by decide) (by decide)]; exact zr.selector)
    (by rw [keep _ (by decide) (by decide)]; exact zr.size)
    (by rw [keep _ (by decide) (by decide)]; exact zr.primitive)
    (by rw [keep _ (by decide) (by decide), zr.heap]; rfl)
    pdz (hinv_start heap _)) (fun e ⟨a', hse, hi⟩ => ?_)
  have mv : ∀ X, X < 2 ^ 33 → memoryView e X = a'.m X := hse.2
  refine ⟨fun j h1 h2 => ?_, fun w wb o => ?_⟩
  · change j < 2 ^ 24 at h2
    rw [digest_W4]
    by_cases hj : j < 65536
    · exact (W4_congr (m' := memoryView e) (m := a'.m) (st := T0 + 4 * j)
        (fun i hi4 => mv _ (by omega))).trans (hi.done j h1 hj)
    · rw [W4_congr (m' := memoryView e) (m := memoryView z) (st := T0 + 4 * j)
        (fun i hi4 => (mv _ (by omega)).trans (hi.frame _ (by omega) (Or.inr (by omega)))), ← digest_W4]
      exact nz j (by omega) h2
  · unfold treeWord at o
    rw [mv w wb, hi.frame w (by omega) (by omega)]
    exact fz w wb (by unfold OutTree treeWord; omega)

/-! ### The whole upper phase -/

theorem setup_mem (s : MachineState) : (R1bParents.C9Lead.setup s 5).mem = s.mem := by
  simp only [R1bParents.C9Lead.setup, R1bParents.C9Lead.setupOps, List.take, List.foldl, mem_addi, mem_lui,
    mem_add]

theorem fr8_mem {s t : MachineState} (e : t.mem = s.mem) : Fr8 s t := fr8_of (frU_mem e)

/-- Content of the upper phase: every internal node `1 … 2^23 - 1` is stored, given the lane nodes'
retained values (`tree`), the hardened parents (`par`) and the canonical lower values (`can`). -/
theorem upper_content (oracle : Oracle) (heap : Nat → BitVec 256) (s : MachineState) (pc : s.pc = 4180)
    (regs : ParentRegs s 8388607)
    (tree : ∀ i, 0 < i → i < 8388608 → (i < 256 ∨ 65536 ≤ i) →
      heap i = R1bParents.retained i (oracle.compression (heap (2 * i + 1) ++ heap (2 * i))))
    (par : ∀ hh : H, ParH oracle.compression heap hh) (can : Canon heap)
    (prior : NC heap 8388607 s) (pd : PadA (memoryView s) 0) :
    Det oracle (upper9 s) (fun t => NC heap 0 t ∧ Fr8 s t) := by
  have t0 : T0 = 536871428 := rfl
  unfold upper9
  simp only [pure_bind]
  have r0 := ((setup_step s pc regs).2 (R1bParents.C9Lead.setup s 5)
    (by simp only [support_pure, Set.mem_singleton_iff])).1
  have m0 := setup_mem s
  refine Det.bind (Det.mono (trace_content oracle heap 524287 524288 8388607 (by decide)
    (fun i h1 h2 => tree i (by omega) (by omega) (Or.inr (by omega))) 7864319 8388607 _ (by decide) (by decide)
    r0 (nc_congr m0 prior)) (fun a ⟨ra, na, fa⟩ => ?_))
  refine Det.bind (Det.mono (Det.and (Det.of_step oracle (node_t1 a ra))
    (lane_then oracle heap a 524288 t1C (t1_mem oracle) (by decide) (by decide)
      (tree _ (by decide) (by decide) (Or.inr (by decide))) na ra.toParentRegs ra.mask))
    (fun b ⟨⟨rb, _⟩, nb, fb⟩ => ?_))
  refine Det.bind (Det.mono (trace_content oracle heap 65536 65537 524287 (by decide)
    (fun i h1 h2 => tree i (by omega) (by omega) (Or.inr (by omega))) 458750 524287 _ (by decide) (by decide)
    rb nb) (fun c ⟨rc, nc, fc⟩ => ?_))
  refine Det.bind (Det.mono (Det.and (Det.of_step oracle (node_h c rc))
    (lane_then oracle heap c 65537 hC (hC_mem oracle) (by decide) (by decide)
      (tree _ (by decide) (by decide) (Or.inr (by decide))) nc rc.toParentRegs rc.mask))
    (fun d ⟨hd, nd, fd⟩ => ?_))
  have fsd : FrU (R1bParents.C9Lead.setup s 5) d := frU_trans fa (frU_trans fb (frU_trans fc fd))
  have pdd : PadA (memoryView d) 0 := padA_congr pd (fun X h1 h2 => by
    rw [fsd X (by omega) (by left; rw [tw_T0]; omega)]
    exact congrFun (memoryView_congr m0) X)
  refine Det.bind (Det.mono (Det.and (Det.of_step oracle (hphase_runs c d hd))
    (hphase_content oracle heap c d hd par can (tree _ (by decide) (by decide) (Or.inr (by decide))) nd pdd))
    (fun e ⟨⟨re, _⟩, ne, fe⟩ => ?_))
  refine Det.bind (Det.mono (trace_content oracle heap 0 1 255 (by decide)
    (fun i h1 h2 => tree i (by omega) (by omega) (Or.inl (by omega))) 254 255 _ (by decide) (by decide)
    re ne) (fun f ⟨rf, nf, ff⟩ => ?_))
  refine Det.mono (lane_then oracle heap f 1 endC (endC_mem oracle) (by decide) (by decide)
    (tree _ (by decide) (by decide) (Or.inl (by decide))) nf rf.toParentRegs rf.mask) (fun t ⟨nt, ft⟩ => ?_)
  exact ⟨nt, fr8_trans (fr8_trans (fr8_mem m0) (fr8_of fsd)) (fr8_trans fe (fr8_of (frU_trans ff ft)))⟩

end CommitGolfCandidate.C9
