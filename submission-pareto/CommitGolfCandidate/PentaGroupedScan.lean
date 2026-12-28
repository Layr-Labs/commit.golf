import CommitGolfCandidate.PentaGroupedPacketRun
import CommitGolfCandidate.TwoPermutationCounted

/-! Full 16,777,215-leaf loop scan (`4485 * 3740 + 3315`) plus the trailing leaf (`i = 16777215`),
reaching word 45,201 (`leafZeroWords`) with exact step, cycle, and oracle-call counts. -/
namespace TwoPermutationPrototype.PentaGrouped
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp CommitGolfCandidate
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Quad.Commit
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

abbrev N_loop : Nat := 16777215

def startPC (i : Nat) : Word := if i = N_loop then wordPC 45190 else wordPC (firstWord (i % 3740))
def edgeCost (i : Nat) : Nat :=
  if i % 3740 = 3314 then if i + 1 = N_loop then 2 else 1
  else if i % 3740 = 3739 then 1 else 0
def controlCost (i : Nat) : Nat :=
  2 * (i / 3740) + (if 3315 ≤ i % 3740 then 1 else 0) + (if i = N_loop then 1 else 0)
def S (i : Nat) : Nat := bodySum i + (44 * (i / 3740) + rb (i % 3740)) + controlCost i
def Q (i : Nat) : Nat := 2 * i + heads i + (if rank i = 1 then 1 else 0)
def C (i : Nat) : Nat := S i + 7 * Q i

theorem control_succ (i : Nat) (hi : i < N_loop) :
    controlCost (i + 1) = controlCost i + edgeCost i := by
  unfold controlCost edgeCost N_loop at *
  split_ifs <;> omega

theorem calls_plan (i : Nat) :
    opCalls (plan i) = if rank i = 0 then 4 else if rank i = 1 then 1 else 2 := by
  unfold plan; dsimp only; rw [within_rank]; split_ifs <;> rfl

theorem length_plan (i : Nat) : (plan i).length = bodyLen i + (if rebase (i % 3740) then 1 else 0) := by
  have h := congrArg List.length (plan_words i)
  rw [List.length_map, packet_length] at h
  have keq : keyed (i % 3740) = keyed i := by unfold keyed; rw [within_period]
  simpa [bodyLen, within_rank, within_period, keq] using h

theorem cumul (i : Nat) (hi : i < N_loop) :
    S (i + 1) = S i + (plan i).length + edgeCost i ∧ Q (i + 1) = Q i + opCalls (plan i) := by
  have rs := rebases_succ i
  rw [calls_plan, length_plan]; unfold S Q
  rw [heads_succ, control_succ i hi, bodySum_succ]
  have hr := rank_eq_mod i
  have hr1 := rank_eq_mod (i + 1)
  split_ifs at rs ⊢ <;> constructor <;> omega

def stepTrace (s : MachineState) (i : Nat) : OracleComp World MachineState := do
  let t ← runOps (plan i) s
  return t.setPC (startPC (i + 1))

structure Live (s : MachineState) (i : Nat) extends PacketRegs s i where
  pc : s.pc = startPC i
  stop : s.getReg .x28 = wordAddress (msgWord N_loop)
  out : s.getReg .x8 = 4294971392
  heapBase : s.getReg .x9 = 4294971424

theorem step_live (s : MachineState) (i : Nat) (hi : i < N_loop) (r : Live s i)
    (u : MachineState) (reach : u ∈ support (stepTrace s i)) : Live u (i + 1) := by
  simp only [stepTrace, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at reach
  obtain ⟨t, hit, rfl⟩ := reach
  have post := (walk_post _ _ _ (packet_walk s i hi r.toPacketRegs)).2 t hit
  obtain ⟨src, hp, ct, sel, sz, pr, out, hbase, stop, pins, stride⟩ := post
  exact ⟨⟨src, hp, ct, sel, sz, pr, pins, stride⟩, rfl, stop.trans r.stop, out.trans r.out, hbase.trans r.heapBase⟩

theorem edge_run (s : MachineState) (i fuel : Nat) (hi : i < N_loop)
    (start : s.pc = wordPC (firstWord (i % 3740) + (plan i).length))
    (msg : s.getReg .x10 = wordAddress (entryWord (i + 1)))
    (stop : s.getReg .x28 = wordAddress (msgWord N_loop)) :
    execute image (edgeCost i + fuel) s true = (do
      let z ← execute image fuel (s.setPC (startPC (i + 1))) true
      return z.charge (edgeCost i) 0) := by
  have len : (plan i).length = (packet (i % 3740)).length := by
    have h := congrArg List.length (plan_words i); simpa using h
  rw [len, packet_next] at start
  by_cases test : i % 3740 = 3314
  · rw [if_pos test] at start
    have pc : s.pc = wordPC 35034 := start
    have fetchB : fetch image s = some (.base (.BNE .x10 .x28 8)) :=
      fetch_decoded s 35034 (by decide) pc _ (by decide +kernel)
    have ent : entryWord (i + 1) = msgWord (i + 1) := by
      have : rank (i + 1) = 4 := by unfold rank; omega
      unfold entryWord; rw [if_neg (by omega)]
    have msg' : s.getReg .x10 = wordAddress (msgWord (i + 1)) := ent ▸ msg
    have same : s.getReg .x10 = s.getReg .x28 ↔ i + 1 = N_loop := by
      rw [msg', stop]
      constructor
      · intro h
        have w := wordAddress_injective_of_bound (by unfold msgWord; dsimp [N_loop] at hi; omega)
          (by unfold msgWord; decide) h
        unfold msgWord at w; dsimp [N_loop] at w ⊢; omega
      · intro h; rw [h]
    by_cases last : i + 1 = N_loop
    · let mid := s.setPC (wordPC 35035)
      have op : ordinaryStep s (.base (.BNE .x10 .x28 8)) = some mid := by
        simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, pc, mid, same.mpr last]; rfl
      have fj : fetch image mid = some (.base (.JAL .x0 40620)) :=
        fetch_decoded mid 35035 (by decide) rfl _ (by decide +kernel)
      have jump : ordinaryStep mid (.base (.JAL .x0 40620)) = some (s.setPC (wordPC 45190)) := by
        simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, mid, MachineState.setPC, MachineState.setReg]; rfl
      rw [edgeCost, if_pos test, if_pos last, startPC, if_pos last,
        show 2 + fuel = (fuel + 1) + 1 by omega, execute_ordinary_step _ _ _ _ _ _ fetchB op,
        execute_ordinary_step _ _ _ _ _ _ fj jump]
      simp [Execution.charge, instructionCycles, ← Nat.add_assoc]
    · have next : (i + 1) % 3740 = 3315 := by omega
      have op : ordinaryStep s (.base (.BNE .x10 .x28 8)) = some (s.setPC (wordPC 35036)) := by
        simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, pc, mt same.mp last, wordPC, signExtend13]
      rw [edgeCost, if_pos test, if_neg last, startPC, if_neg last, next, first_word_3315, Nat.add_comm 1 fuel,
        execute_ordinary_step _ _ _ _ _ _ fetchB op]; rfl
  · rw [if_neg test] at start
    have more : i + 1 ≠ N_loop := by unfold N_loop; omega
    by_cases edge : i % 3740 = 3739
    · have pc : s.pc = wordPC 39527 := by rw [start, edge]; exact congrArg wordPC first_word_3740
      have fj : fetch image s = some (.base (.JAL .x0 1939168)) :=
        fetch_decoded s 39527 (by decide) pc _ (by decide +kernel)
      have jump : ordinaryStep s (.base (.JAL .x0 1939168)) = some (s.setPC (wordPC 31)) := by
        simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, pc, MachineState.setReg]; rfl
      have next : (i + 1) % 3740 = 0 := by omega
      rw [edgeCost, if_neg test, if_pos edge, startPC, if_neg more, next, first_word_0, Nat.add_comm 1 fuel,
        execute_ordinary_step _ _ _ _ _ _ fj jump]; rfl
    · have next : (i + 1) % 3740 = i % 3740 + 1 := by omega
      rw [edgeCost, if_neg test, if_neg edge, Nat.zero_add, startPC, if_neg more, next, ← start]
      cases s; simp [MachineState.setPC, Execution.charge]

theorem packet_execute (s : MachineState) (i fuel : Nat) (hi : i < N_loop) (r : Live s i) :
    execute image ((plan i).length + edgeCost i + fuel) s true =
      (do let t ← stepTrace s i; let z ← execute image fuel t true
          return z.charge ((plan i).length + edgeCost i + 7 * opCalls (plan i)) (opCalls (plan i))) := by
  have walkOK := walk_post _ _ _ (packet_walk s i hi r.toPacketRegs)
  have pc : s.pc = wordPC (firstWord (i % 3740)) := by simpa [startPC, Nat.ne_of_lt hi] using r.pc
  rw [Nat.add_assoc, run_ops (plan i) _ _ s true pc (plan_fetch i) walkOK.1]
  simp only [stepTrace, bind_assoc, pure_bind]
  apply bind_congr_of_forall_mem_support; intro t hit
  have p := walkOK.2 t hit
  have pct : t.pc = wordPC (firstWord (i % 3740) + (plan i).length) := by
    rw [ops_pc _ s t hit, pc]; unfold wordPC; rw [← BitVec.ofNat_add]; congr 1 <;> omega
  rw [edge_run t i fuel hi pct p.1 (p.2.2.2.2.2.2.2.2.1.trans r.stop)]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro z; apply congrArg pure
  cases z; simp [Execution.charge, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

def scan : Nat → Nat → MachineState → OracleComp World MachineState
  | 0, _, s => pure s
  | n + 1, i, s => do let t ← stepTrace s i; scan n (i + 1) t

theorem scan_post (n i : Nat) (s t : MachineState) (bound : i + n ≤ N_loop) (r : Live s i)
    (reach : t ∈ support (scan n i s)) : Live t (i + n) := by
  induction n generalizing i s with
  | zero => simp only [scan, support_pure, Set.mem_singleton_iff] at reach; subst t; exact r
  | succ n ih =>
    rw [scan, mem_support_bind_iff] at reach
    obtain ⟨u, h, rest⟩ := reach
    simpa only [show i + (n + 1) = (i + 1) + n by omega] using
      ih (i + 1) u (by omega) (step_live s i (by omega) r u h) rest

theorem monotone_counts (i n : Nat) (bound : i + n ≤ N_loop) :
    S i ≤ S (i + n) ∧ Q i ≤ Q (i + n) ∧ C i ≤ C (i + n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h := ih (by omega)
    have g := cumul (i + k) (by omega)
    rw [show i + (k + 1) = i + k + 1 by omega]
    unfold C at *; omega

attribute [local irreducible] stepTrace S Q C edgeCost opCalls plan

theorem run_scan (n i : Nat) (s : MachineState) (bound : i + n ≤ N_loop) (r : Live s i) (fuel : Nat) :
    execute image (S (i + n) - S i + fuel) s true = (do
      let t ← scan n i s; let z ← execute image fuel t true
      return z.charge (C (i + n) - C i) (Q (i + n) - Q i)) := by
  induction n generalizing i s with
  | zero => simp [scan, Execution.charge]
  | succ n ih =>
    have h := cumul i (by omega)
    have m := monotone_counts (i + 1) n (by omega)
    have next : i + (n + 1) = (i + 1) + n := by omega
    have price : C (i + 1) = C i + ((plan i).length + edgeCost i + 7 * opCalls (plan i)) := by
      unfold C; rw [h.1, h.2]; omega
    rw [next, show S ((i + 1) + n) - S i + fuel = (plan i).length + edgeCost i + (S ((i + 1) + n) - S (i + 1) + fuel) by omega,
      packet_execute s i _ (by omega) r]
    simp only [scan, bind_assoc]
    apply bind_congr_of_forall_mem_support; intro u reach
    rw [ih (i + 1) u (by omega) (step_live s i (by omega) r u reach)]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro last; apply bind_congr; intro out; apply congrArg pure
    cases out; simp only [Execution.charge, Execution.mk.injEq, true_and]; constructor <;> omega

attribute [local semireducible] S Q C opCalls

theorem scan_counts : S N_loop = 177174565 ∧ Q N_loop = 35079632 ∧ C N_loop = 422731989 ∧
    S 0 = 0 ∧ Q 0 = 0 ∧ C 0 = 0 := by
  decide

theorem trailing_execute (s : MachineState) (r : Live s N_loop) (fuel : Nat) :
    execute image (11 + fuel) s true = (do
      let t ← runOps trailingPlan s
      let z ← execute image fuel t true
      return z.charge 25 2) := by
  have walkOK := walk_post _ _ _ (trailing_walk s r.toPacketRegs)
  have pc : s.pc = wordPC 45190 := by simpa [startPC] using r.pc
  have h := run_ops trailingPlan 45190 fuel s true pc trailing_plan_fetch walkOK.1
  have len : trailingPlan.length = 11 := rfl
  have calls : opCalls trailingPlan = 2 := rfl
  simpa only [len, calls] using h

theorem trailing_post (s t : MachineState) (r : Live s N_loop) (hit : t ∈ support (runOps trailingPlan s)) :
    t.pc = wordPC 45201 ∧ t.getReg .x12 = wordAddress (leafWord 16777215) ∧
    t.getReg .x5 = 0 ∧ t.getReg .x11 = 200 ∧ t.getReg .x13 = 1 ∧
    t.getReg .x8 = 4294971392 ∧ t.getReg .x9 = 4294971424 := by
  have walkOK := walk_post _ _ _ (trailing_walk s r.toPacketRegs)
  obtain ⟨x12, x5, x11, x13, x8, x9⟩ := walkOK.2 t hit
  have pc : s.pc = wordPC 45190 := by simpa [startPC] using r.pc
  have pct : t.pc = wordPC 45201 := by
    rw [ops_pc _ s t hit, pc, show trailingPlan.length = 11 from rfl]; rfl
  exact ⟨pct, x12, x5, x11, x13, x8.trans r.out, x9.trans r.heapBase⟩

end TwoPermutationPrototype.PentaGrouped
