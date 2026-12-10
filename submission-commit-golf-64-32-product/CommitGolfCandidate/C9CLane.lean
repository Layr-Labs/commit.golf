import CommitGolfCandidate.C9CHard
import CommitGolfCandidate.C9CLead

/-! # C9: the leader's parent lanes with our dispatch

Our commit image reuses the leader's narrow and wide parent lanes unchanged; it changes three dispatch
words, so the second latch compares the output pointer `a2` with `s2` (not `s1`), and `s2` holds a
different stop slot in each of the three lane segments. `ReadyX s n x` is the leader's `Ready s n`
with stop slot `x` in place of 524,287. `dispatchX` is the leader's `dispatch` for every node whose
latch is not taken (the stop slot is not the next node); `node_stdX` composes it with the leader's
lane step; `seg_run` runs `c` consecutive such nodes. -/

namespace CommitGolfCandidate.C9
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.RV64
open TwoPermutationPrototype.RV64.R1bParents (ip site width controlSteps remainingSteps stepCount nodeIP
  laneState nextState laneKeeps narrowRegs)
open CommitGolfCandidate.C7 (AS Sim)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
attribute [local irreducible] execute writeBits

/-- The leader's `Ready`, with stop slot `x` in `s2`. -/
structure ReadyX (s : MachineState) (n x : Nat) : Prop extends ParentRegs s n where
  pc : s.pc = nodeIP n
  stop : s.getReg .x18 = wordAddress (treeWord x)
  mask : s.getReg .x6 = 16383

/-- The leader's `next_regs`, for any stop slot. -/
theorem next_regsX {s : MachineState} {n x : Nat} (v : BitVec 256) (r : ReadyX s (n + 1) x) :
    ReadyX (nextState s (n + 1) v) n x := by
  have t : ParentRegs (laneState s (n + 1) v) n := by
    unfold laneState; split
    · exact narrowRegs s n v r.toParentRegs
    · exact packed_next_parent_regs s n v r.toParentRegs
  refine ⟨⟨t.source, t.target, t.selector, t.size, t.primitive, t.heap⟩, rfl, ?_, ?_⟩
  · exact (laneKeeps s (n + 1) v .x18 (by decide) (by decide) (by decide)).trans r.stop
  · exact (laneKeeps s (n + 1) v .x6 (by decide) (by decide) (by decide)).trans r.mask

/-- The leader's (private) `latch`, verbatim. -/
theorem latchL (s : MachineState) (r : Reg) (branch jumpAt dest : Nat) (o : BitVec 21)
    (pc : s.pc = ip branch) (b : branch < 262071) (j : jumpAt < 262071)
    (test : At branch (.BEQ .x12 r 8))
    (eq : ip jumpAt = if s.getReg .x12 = s.getReg r then ip branch + 8 else ip branch + 4)
    (jump : At jumpAt (.JAL .x0 o)) (endPC : ip jumpAt + signExtend21 o = ip dest) (fuel : Nat) :
    execute img (2 + fuel) s true =
      (do let out ← execute img fuel (s.setPC (ip dest)) true
          return out.charge 2 0) := by
  have branchStep : ordinaryStep s (.base (.BEQ .x12 r 8)) = some (s.setPC (ip jumpAt)) := by
    by_cases same : s.getReg .x12 = s.getReg r <;>
      simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, pc, eq, same, signExtend13]
  have jumpStep : ordinaryStep (s.setPC (ip jumpAt)) (.base (.JAL .x0 o)) = some (s.setPC (ip dest)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, MachineState.setPC,
      endPC]
  rw [show 2 + fuel = (fuel + 1) + 1 by omega,
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ (fetch_at _ _ _ b pc test) branchStep,
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ (fetch_at _ _ _ j rfl jump) jumpStep]
  simp [Execution.charge, instructionCycles, ← Nat.add_assoc]

theorem ptrEq {n m : Nat} (hn : n < 8388608) (hm : m < 8388608) :
    wordAddress (treeWord n) = wordAddress (treeWord m) ↔ n = m := by
  constructor
  · intro e
    have atWord := wordAddress_injective_of_bound (a := treeWord n) (b := treeWord m) (by unfold treeWord; omega)
      (by unfold treeWord; omega) e
    unfold treeWord at atWord; omega
  · rintro rfl; rfl

/-- The leader's `dispatch` on our image, for a node whose latch (if any) is not taken. -/
theorem dispatchX (x : Nat) (hx : x < 8388608) (s : MachineState) (n fuel : Nat) (hn : 1 < n)
    (bound : n ≤ 8388607) (pc : s.pc = ip (site n + width n)) (regs : ParentRegs s (n - 1))
    (stop : s.getReg .x18 = wordAddress (treeWord x)) (hne : n - 1 ≠ x) (hw : n ≠ 524288) :
    execute img (controlSteps n + fuel) s true =
      (do let out ← execute img fuel (s.setPC (nodeIP (n - 1))) true
          return out.charge (controlSteps n) 0) := by
  have noop (same : s.pc = nodeIP (n - 1)) : s.setPC (nodeIP (n - 1)) = s := by rw [← same]; cases s; rfl
  have cmp : s.getReg .x12 = s.getReg .x18 ↔ n - 1 = x := by
    rw [regs.target, stop, ptrEq (by omega) hx]
  by_cases low : n < 524288
  · by_cases edge : n % 2048 = 1
    · have here : s.pc = ip 53277 := by
        rw [pc]; unfold site width; rw [ite_eq_left low, ite_eq_left low, edge]
      rw [controlSteps, ite_eq_left low, ite_eq_left edge]
      have next : nodeIP (n - 1) = ip 40989 := by
        unfold nodeIP site
        rw [ite_eq_right (by omega), ite_eq_left (by omega), show (n - 1) % 2048 = 0 by omega]
      rw [next]
      exact latchL s .x18 53277 53278 40989 (BitVec.ofInt 21 (-49156)) here (by decide) (by decide)
        patch53277 (by rw [ite_eq_right (mt cmp.mp hne)]; rfl) back53278 (by decide) fuel
    · have same : s.pc = nodeIP (n - 1) := by
        rw [pc]; unfold nodeIP; apply congrArg ip
        unfold site width; split_ifs <;> omega
      rw [controlSteps, ite_eq_left low, ite_eq_right edge, noop same]
      simp [Execution.charge]
  · by_cases edge : (n + 8192) % 10240 = 0
    · have here : s.pc = ip 40986 := by
        rw [pc]; unfold site width; rw [ite_eq_right low, ite_eq_right low, edge]
      rw [controlSteps, ite_eq_right low, ite_eq_left edge]
      have next : nodeIP (n - 1) = ip 26 := by
        unfold nodeIP site
        rw [ite_eq_right (by omega), ite_eq_right (by omega), show (n - 1 + 8192) % 10240 = 10239 by omega]
      rw [next]
      exact latchL s .x18 40986 40987 26 (BitVec.ofInt 21 (-163844)) here (by decide) (by decide)
        latch40986 (by rw [ite_eq_right (mt cmp.mp hne)]; rfl) back40987 (by decide) fuel
    · have same : s.pc = nodeIP (n - 1) := by
        rw [pc]; unfold nodeIP; apply congrArg ip
        unfold site width; split_ifs <;> omega
      rw [controlSteps, ite_eq_right low, ite_eq_right edge, noop same]
      simp [Execution.charge]

/-- One lane node with a not-taken latch: the leader's `node_execution`, for stop slot `x`. -/
theorem node_stdX (x : Nat) (hx : x < 8388608) (s : MachineState) (n fuel : Nat) (bound : n < 8388607)
    (ready : ReadyX s (n + 1) x) (hne : n ≠ x) (h1 : 0 < n) (hw : n + 1 ≠ 524288) :
    execute img (width (n + 1) + controlSteps (n + 1) + fuel) s true =
      (do let v ← (liftM (World.query (.inr (.inl (parentInput s (n + 1))))) : OracleComp World (BitVec 256))
          let out ← execute img fuel (nextState s (n + 1) v) true
          return out.charge (width (n + 1) + controlSteps (n + 1) + 7) 1) := by
  rw [Nat.add_assoc, R1bParents.C9Lead.laneRun s n (controlSteps (n + 1) + fuel) bound ready.toParentRegs
    ready.pc]
  apply bind_congr_of_forall_mem_support
  intro v _
  have next := next_regsX v ready
  let z := laneState s (n + 1) v
  have regs : ParentRegs z n := ⟨next.source, next.target, next.selector, next.size, next.primitive, next.heap⟩
  have go := dispatchX x hx z (n + 1) fuel (by omega) (by omega)
    (R1bParents.C9Lead.laneEnd s (n + 1) v ready.pc) regs next.stop (by simpa using hne) hw
  have same : z.setPC (nodeIP (n + 1 - 1)) = nextState s (n + 1) v := by rfl
  rw [same] at go
  rw [show execute img (controlSteps (n + 1) + fuel) (laneState s (n + 1) v) true = _ from go]
  simp [Execution.charge, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-! ### Segments of lane nodes -/

/-- `c` consecutive parents `n, n-1, …, n-c+1`. -/
def traceC : Nat → Nat → MachineState → OracleComp World MachineState
  | 0, _, s => pure s
  | c + 1, n, s => do
    let v ← (liftM (World.query (.inr (.inl (parentInput s n)))) : OracleComp World (BitVec 256))
    traceC c (n - 1) (nextState s n v)

def segSteps (n c : Nat) : Nat := remainingSteps n - remainingSteps (n - c)

theorem rs_mono : ∀ (c n : Nat), remainingSteps (n - c) ≤ remainingSteps n := by
  intro c
  induction c with
  | zero => intro n; simp
  | succ c ih =>
    intro n
    by_cases h : n = 0
    · subst h; simp
    · have s1 := stepCount (n := n) (by omega)
      have := ih (n - 1)
      rw [show n - (c + 1) = n - 1 - c by omega]
      omega

theorem seg_succ (n c : Nat) (h : c + 1 ≤ n) :
    segSteps n (c + 1) = width n + controlSteps n + segSteps (n - 1) c := by
  unfold segSteps
  have s1 := stepCount (n := n) (by omega)
  have m := rs_mono c (n - 1)
  rw [show n - (c + 1) = n - 1 - c by omega]
  omega

/-- A node of a segment as a `Step`. -/
theorem node_stepX (x : Nat) (hx : x < 8388608) (s : MachineState) (n : Nat) (bound : n < 8388607)
    (ready : ReadyX s (n + 1) x) (hne : n ≠ x) (h1 : 0 < n) (hw : n + 1 ≠ 524288) :
    Step s (width (n + 1) + controlSteps (n + 1)) (width (n + 1) + controlSteps (n + 1) + 7) 1
      ((liftM (World.query (.inr (.inl (parentInput s (n + 1))))) : OracleComp World (BitVec 256)) >>= fun v =>
        pure (nextState s (n + 1) v))
      (fun t => ReadyX t n x ∧ t.getReg .x8 = s.getReg .x8) := by
  refine ⟨fun fuel => ?_, fun t ht => ?_⟩
  · rw [node_stdX x hx s n fuel bound ready hne h1 hw]
    simp only [bind_assoc, pure_bind]
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ht
    obtain ⟨v, _, rfl⟩ := ht
    exact ⟨next_regsX v ready, laneKeeps s (n + 1) v .x8 (by decide) (by decide) (by decide)⟩

theorem Step.of_eq {s : MachineState} {n c q : Nat} {t t' : OracleComp World MachineState}
    {P : MachineState → Prop} (h : Step s n c q t P) (e : t = t') : Step s n c q t' P := by
  subst e; exact h

theorem seg_run (x : Nat) (hx : x < 8388608) : ∀ (c n : Nat) (s : MachineState), c ≤ n → n ≤ 8388607 →
    x < n - c → 0 < n - c → (n ≤ 524287 ∨ 524288 ≤ n - c) → ReadyX s n x →
    Step s (segSteps n c) (segSteps n c + 7 * c) c (traceC c n s)
      (fun t => ReadyX t (n - c) x ∧ t.getReg .x8 = s.getReg .x8) := by
  intro c
  induction c with
  | zero =>
    intro n s _ _ _ _ _ r
    exact (Step.pure s ⟨by simpa using r, rfl⟩).congr (by simp [segSteps]) (by simp [segSteps]) rfl
  | succ c ih =>
    intro n s hc hn hxl hl hw r
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have node := node_stepX x hx s m (by omega) r (by omega) (by omega) (by omega)
    refine Step.congr (n := (width (m + 1) + controlSteps (m + 1)) + segSteps m c)
      (c := (width (m + 1) + controlSteps (m + 1) + 7) + (segSteps m c + 7 * c)) (q := 1 + c) ?_
      (by rw [seg_succ (m + 1) c (by omega)]; rfl) (by rw [seg_succ (m + 1) c (by omega)]; simp only [Nat.add_sub_cancel]; omega)
      (by omega)
    refine Step.of_eq (node.bind (t2 := traceC c m) (fun t ht => ?_)) (by simp only [traceC, bind_assoc, pure_bind, Nat.add_sub_cancel])
    obtain ⟨rt, x8⟩ := ht
    refine (ih m t (by omega) (by omega) (by omega) (by omega) (by omega) rt).mono (fun u ⟨ru, u8⟩ => ?_)
    exact ⟨by simpa [show m + 1 - (c + 1) = m - c by omega] using ru, u8.trans x8⟩

end CommitGolfCandidate.C9
