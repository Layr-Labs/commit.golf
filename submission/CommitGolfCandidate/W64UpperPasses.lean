import CommitGolfCandidate.W64UpperEdge

namespace CommitGolfCandidate.W64.Upper
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Grouped TwoPermutationPrototype.Sampling
open Seg
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode QuartetCommit.physicalHeap uWidth rows fixedRows

structure PassEntry (n k : Nat) (s : MachineState) : Prop where
  base : BaseRegs s
  pc : s.pc = wordPC (if k = 0 then exitWord else headWord)
  cur : Cursor s n

def turn (n left : Nat) (s : MachineState) : Trace := do
  let t ← rows uWidth n s
  return passEndState left t

def fixedTurn (o : Oracle) (n left : Nat) (s : MachineState) :=
  passEndState left (fixedRows o uWidth n s)

theorem counted_turn (o : Oracle) (n left : Nat) (s : MachineState) :
    o.run (turn n left s) = pure (fixedTurn o n left s, uWidth) := by
  rw [turn, oracle_run_bind, counted_rows, pure_bind]; simp only [oracle_run_pure, pure_bind, fixedTurn, Nat.add_zero]

theorem turn_run (w : Nat) (hw : w = uWidth) (n k : Nat) (s : MachineState) (lim : k + 1 ≤ uGroups)
    (inv : n = (k + 1) * w)
    (ent : PassEntry n (k + 1) s) :
    Runs Group.img s (turn n (k + 1) s) (6 * w + edgeSteps (k + 1)) w := by
  have hbounds : w ≤ n ∧ n < 65536 := by subst hw; unfold uGroups uWidth at *; omega
  have pc : s.pc = wordPC headWord := by simpa only [Nat.succ_ne_zero, ite_false] using ent.pc
  have regs := base_cursor_row s ent.base ent.cur
  have a : Runs Group.img s (rows w n s) (6 * w) w := by
    intro fuel
    rw [run_rows 2 n w fuel s (by subst hw; unfold uWidth rowWidth; decide) (by omega) hbounds.1 regs.toParentRegs regs.mask (by exact pc)]
    rw [show 13 * w = 6 * w + 7 * w by omega]
  rw [show turn n (k + 1) s = (do let t ← rows w n s; return passEndState (k + 1) t) by subst hw; rfl]
  change Runs _ _ _ _ (w + 0)
  apply compose a
  intro t ht
  obtain ⟨r, p⟩ := rows_post false w n 0 headWord s t regs pc hbounds.1 ht
  have p' : t.pc = wordPC (headWord + 6 * uWidth) := by subst hw; exact p
  exact edge_run t (n - w) (k + 1) (by omega) lim (by subst hw; unfold uWidth at *; omega) p' r

theorem turn_post (w : Nat) (hw : w = uWidth) (n k : Nat) (s t : MachineState) (lim : k + 1 ≤ uGroups)
    (inv : n = (k + 1) * w)
    (ent : PassEntry n (k + 1) s) (h : t ∈ support (turn n (k + 1) s)) :
    PassEntry (n - w) k t := by
  have hbounds : w ≤ n ∧ n < 65536 := by subst hw; unfold uGroups uWidth at *; omega
  rw [show turn n (k + 1) s = (do let v ← rows w n s; return passEndState (k + 1) v) by subst hw; rfl] at h
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨v, ran, rfl⟩ := h
  have sp : s.pc = wordPC headWord := by simpa only [Nat.succ_ne_zero, ite_false] using ent.pc
  have regs := base_cursor_row s ent.base ent.cur
  obtain ⟨endRegs, _⟩ := rows_post false w n 0 headWord s v regs sp hbounds.1 ran
  obtain ⟨pc, _, base, cur, _⟩ := edge_post (n - w) (k + 1) v endRegs
  exact ⟨base, by simpa [edgePC] using pc, cur⟩

def passes (n : Nat) : Nat → MachineState → Trace
  | 0, s => pure s
  | k + 1, s => turn n (k + 1) s >>= passes (n - uWidth) k

def fixedPasses (o : Oracle) (n : Nat) : Nat → MachineState → MachineState
  | 0, s => s
  | k + 1, s => fixedPasses o (n - uWidth) k (fixedTurn o n (k + 1) s)

def passSteps : Nat → Nat
  | 0 => 0
  | k + 1 => (6 * uWidth + edgeSteps (k + 1)) + passSteps k

private theorem passes_run_gen (w : Nat) (hw : w = uWidth) (n k : Nat) (s : MachineState) (lim : k ≤ uGroups)
    (inv : n = k * w) (ent : PassEntry n k s) :
    Runs Group.img s (passes n k s) (passSteps k) (k * w) := by
  induction k generalizing n s with
  | zero => simp [Runs, passes, passSteps, Execution.charge]
  | succ k ih =>
    have sub_eq : n - uWidth = n - w := by rw [hw]
    have step_eq : passSteps (k + 1) = (6 * w + edgeSteps (k + 1)) + passSteps k := by
      rw [passSteps, hw]
    rw [Nat.succ_mul, Nat.add_comm (k * w) _, step_eq, passes, sub_eq]
    apply compose (turn_run w hw n k s lim inv ent)
    intro t hit
    exact ih (n - w) t (by omega) (by rw [Nat.succ_mul] at inv; omega) (turn_post w hw n k s t lim inv ent hit)

theorem passes_run (n k : Nat) (s : MachineState) (lim : k ≤ uGroups)
    (inv : n = k * uWidth) (ent : PassEntry n k s) :
    Runs Group.img s (passes n k s) (passSteps k) (k * uWidth) :=
  passes_run_gen uWidth rfl n k s lim inv ent

private theorem passes_post_gen (w : Nat) (hw : w = uWidth) (n k : Nat) (s t : MachineState) (lim : k ≤ uGroups)
    (inv : n = k * w)
    (ent : PassEntry n k s) (reach : t ∈ support (passes n k s)) :
    BaseRegs t ∧ Cursor t 0 ∧ t.pc = wordPC exitWord := by
  induction k generalizing s n with
  | zero =>
    simp only [passes, support_pure, Set.mem_singleton_iff] at reach; subst t
    simp only [Nat.zero_mul] at inv
    exact ⟨ent.base, by simpa [inv] using ent.cur, ent.pc⟩
  | succ k ih =>
    rw [passes, show n - uWidth = n - w by rw [hw], mem_support_bind_iff] at reach
    obtain ⟨u, h, next⟩ := reach
    exact ih (n - w) u (by omega) (by rw [Nat.succ_mul] at inv; omega) (turn_post w hw n k s u lim inv ent h) next

theorem passes_post (n k : Nat) (s t : MachineState) (lim : k ≤ uGroups)
    (inv : n = k * uWidth)
    (ent : PassEntry n k s) (reach : t ∈ support (passes n k s)) :
    BaseRegs t ∧ Cursor t 0 ∧ t.pc = wordPC exitWord :=
  passes_post_gen uWidth rfl n k s t lim inv ent reach

theorem counted_passes (o : Oracle) (n k : Nat) (s : MachineState) :
    o.run (passes n k s) = pure (fixedPasses o n k s, k * uWidth) := by
  have gen (w : Nat) (hw : w = uWidth) (n k : Nat) (s : MachineState) :
      o.run (passes n k s) = pure (fixedPasses o n k s, k * w) := by
    induction k generalizing n s with
    | zero => simpa only [passes, fixedPasses, Nat.zero_mul] using oracle_run_pure o s
    | succ k ih =>
      have ct : o.run (turn n (k + 1) s) = pure (fixedTurn o n (k + 1) s, w) := by
        rw [hw]; exact counted_turn o n (k + 1) s
      rw [passes, fixedPasses, oracle_run_bind, ct, pure_bind]; dsimp only
      rw [ih (n - uWidth), pure_bind, Nat.succ_mul, Nat.add_comm (k * w)]
  exact gen uWidth rfl n k s

private theorem passes_content_gen (w : Nat) (hw : w = uWidth) (o : Oracle) (msg : Message) (salts : CompleteSaltTape) (before : Memory)
    (n k : Nat) (s : MachineState) (ent : PassEntry n k s)
    (lim : k ≤ uGroups) (inv : n = k * w)
    (m : LevelMem (QuartetCommit.physicalHeap o msg salts) before n s) :
    LevelMem (QuartetCommit.physicalHeap o msg salts) before 0 (fixedPasses o n k s) := by
  induction k generalizing n s with
  | zero =>
    simp only [Nat.zero_mul] at inv
    simpa [fixedPasses, inv] using m
  | succ k ih =>
    have hbounds : w ≤ n ∧ n < 65536 := by subst hw; unfold uGroups uWidth at *; omega
    let rowsEnd := fixedRows o w n s
    let u := fixedTurn o n (k + 1) s
    have hit : u ∈ support (turn n (k + 1) s) := by
      apply writer_support (o.world.withAddCost Oracle.callCost) _ (u, uWidth)
      change (_, _) ∈ support (o.run (turn n (k + 1) s)); rw [counted_turn]; simp [u]
    have regs := base_cursor_row s ent.base ent.cur
    have rowM := rows_content o msg salts before false n w 0 hbounds.1 hbounds.2 s regs m
    have endM : u.mem = rowsEnd.mem := by dsimp [u, rowsEnd, fixedTurn, passEndState]; subst hw; rfl
    have sub_eq : n - uWidth = n - w := by rw [hw]
    have result := ih (n - w) u (turn_post w hw n k s u lim inv ent hit) (by omega)
      (by rw [Nat.succ_mul] at inv; omega) (level_mem_congr endM rowM)
    simpa only [fixedPasses, sub_eq] using result

theorem passes_content (o : Oracle) (msg : Message) (salts : CompleteSaltTape) (before : Memory)
    (n k : Nat) (s : MachineState) (ent : PassEntry n k s)
    (lim : k ≤ uGroups) (inv : n = k * uWidth)
    (m : LevelMem (QuartetCommit.physicalHeap o msg salts) before n s) :
    LevelMem (QuartetCommit.physicalHeap o msg salts) before 0 (fixedPasses o n k s) :=
  passes_content_gen uWidth rfl o msg salts before n k s ent lim inv m

end CommitGolfCandidate.W64.Upper
