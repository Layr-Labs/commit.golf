import CommitGolfCandidate.RDHeader
import CommitGolfCandidate.RDPrehash
import CommitGolfCandidate.RDCut
import CommitGolfCandidate.D2ROMSites
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
attribute [local irreducible] R4.DetRun readBuffer Late.treeNode
def bulkSteps (k : Nat) := 1008 * k + k / 3 + k / 42 + (k % 126) / 84 + 4 * (k / 126) - (if 174762 ≤ k then 1 else 0)
def bulkCycles (k : Nat) := 3465 * k + k / 3 + k / 42 + (k % 126) / 84 + 4 * (k / 126) - (if 174762 ≤ k then 1 else 0)
private theorem clocks (t : Nat) (b : t < 174762) :
    bulkSteps t + (1007 + backCost t) = bulkSteps (t + 1) ∧ bulkCycles t + (3464 + backCost t) = bulkCycles (t + 1) := by
  -- Account for each independent wrap separately, without enumerating
  -- combinations of three divisibility tests and two end conditions.
  have rows : t/3 + (if t%3 = 2 then 1 else 0) = (t+1)/3 := by split <;> omega
  have fives : t/42 + (if t%42 = 41 then 1 else 0) = (t+1)/42 := by split <;> omega
  have roots : t%126/84 + 2*(t/126) + (if t%126 = 83 ∨ t%126 = 125 then 1 else 0) =
      (t+1)%126/84 + 2*((t+1)/126) := by split <;> omega
  have jump : 2*(t/126) + (if t%126 = 125 then (if t+1 < 174762 then 2 else 1) else 0) +
      (if 174762 ≤ t+1 then 1 else 0) = 2*((t+1)/126) := by split_ifs <;> omega
  unfold bulkSteps bulkCycles backCost incrLength
  rw [if_neg (Nat.not_le.mpr b)]
  constructor <;> apply Nat.eq_sub_of_add_eq <;> omega
private theorem here (t : Nat) (b : t < 174762) :
    listed (tilePC t) (instructions (t % 126) fullCore) ∧ listed (tilePC t + (instructions (t % 126) fullCore).length) (instructions (t % 126) (finishOps (t % 126 % 84))) := by
  have len : (instructions (t % 126) fullCore).length = 1002 := (instructions_length _ 0 _).trans fullFacts.2.2.2.2.1
  let j : Fin 126 := ⟨t % 126, Nat.mod_lt t (by decide)⟩
  have matchPC : refPC j = tilePC t := by simp [j, refPC, tilePC, b]
  rw [len, ← matchPC]
  exact ⟨bulkListed j, finishListed j⟩
theorem tiles (o : Oracle) (m : Message) (r : Tape) (s : MachineState) (ip : s.pc = Late.pcAt 81987) (fx : Fixed 0 s)
    (st : State o m r 0 s) (k : Nat) (bk : k ≤ 174762) :
    ∃ u, MRun o s (bulkSteps k) u (bulkCycles k) (351 * k) ∧ u.pc = Late.pcAt (tilePC k) ∧ Fixed k u ∧ State o m r k u := by
  induction k with
  | zero => exact ⟨s, DetRun.refl o (R4.submission.image .commit) s, ip, fx, st⟩
  | succ k ih =>
    have bound : k < 174762 := by omega
    obtain ⟨a, pre, pa, fa, sa⟩ := ih bound.le
    let d := inputs o m r k
    have count : d.count = 96 := by change min 96 (16777216 - 96 * k) = 96; omega
    obtain ⟨site, end_⟩ := here k bound
    obtain ⟨u, body, pos, f, data, out, last⟩ := groupRun o d k _ bound.le (Or.inr count) a fa pa fullCore (by rw [count]; exact fullFacts) site end_ (startGroup bound.le sa)
    simp only [count, show ¬96 = 64 by decide, ite_false] at body pos
    have next := finishGroup bound.le sa out data
    obtain ⟨v, latch_, vp, mem, vf⟩ := latch o u k bound pos f last
    obtain ⟨steps, cycles⟩ := clocks k bound
    have run := pre.trans (body.trans latch_)
    change MRun o s (bulkSteps k + (1007 + backCost k)) v (bulkCycles k + (3464 + backCost k)) (351 * k + (351 + 0)) at run
    rw [steps, cycles] at run
    exact ⟨v, by simpa only [Nat.mul_succ] using run, vp, vf, next.same mem⟩
theorem cacheLoop (o : Oracle) (m : Message) (r : Tape) (s : MachineState) (ip : s.pc = Late.pcAt 81955) (x8 : s.getReg .x8 = 4096) (x18 : s.getReg .x18 = 5905584160) (e : Env s)
    (st : State o m r 0 s) : ∃ u, MRun o s 176228820 u 605620713 61341699 ∧ u.pc = Late.pcAt 210765 ∧ Env u ∧
      u.getReg .x28 = 16383 ∧ State o m r 174763 u := by
  obtain ⟨v, head, pc, mem, fx⟩ := setup o s ip x8 x18 e
  obtain ⟨a, bulk, pa, fa, sa⟩ := tiles o m r v pc fx (st.same mem) 174762 le_rfl
  obtain ⟨site, tail⟩ := raggedListed
  have len : (instructions (174762 % 126) raggedCore).length = 723 := (instructions_length _ 0 _).trans raggedFacts.2.2.2.2.1
  have end_ : listed (210035 + (instructions (174762 % 126) raggedCore).length) (instructions (174762 % 126) (finishOps (174762 % 126 % 84))) := by rw [len]; exact tail
  obtain ⟨b, body, pb, fb, data, out, _⟩ := groupRun o (inputs o m r 174762) 174762 210035 le_rfl (Or.inl rfl) a fa pa raggedCore raggedFacts site end_ (startGroup le_rfl sa)
  -- Restore the plain 14-bit mask once, immediately before the two upper passes.
  let restore : List Instr := [.LUI .x28 4, .ADDI .x28 .x28 4095]
  have p : b.pc = Late.pcAt 210763 := pb
  obtain ⟨endRun, mem', endPC⟩ := runSetup 210763 restore o b p (by decide) (by decide +kernel)
  let u := restore.foldl execInstrBr b
  have env' : Env u := ⟨fb.env.mode, fb.env.kind, fb.env.width, fb.env.root⟩
  have restored := RungA.Setup.known_header restore envRegs b (List.all_eq_true.mp (by decide)) (envOk fb.env)
  have mask : u.getReg .x28 = 16383 := restored .x28 16383 (by decide +kernel)
  exact ⟨u, ((head.trans bulk).trans body).trans endRun, endPC, env', mask,
    (finishGroup le_rfl sa out data).same mem'⟩
theorem lowPhase : RungD.LowPhase := by
  intro o m r s draw
  obtain ⟨a, pre, pc, x8, x18, env, initial⟩ := prehash o m r s draw
  obtain ⟨u, run, pos, env', mask, st⟩ := cacheLoop o m r a pc x8 x18 env initial
  refine ⟨u, pre.trans run, pos, env', mask, ⟨?_, st.salts, ?_, st.omitted, st.gaps⟩, ?_, st.blank⟩
  · intro i b
    have e := st.leaves i b (by change i < 16777218 at b; omega)
    exact e.trans ((R5.low_node _ _ 0 i (by decide)).trans (RungC.refNode o m r 0 i (by decide)).symm)
  · intro j b
    have e := st.fives j (by change j < 349526 at b; omega) b
    exact e.trans ((R5.low_node _ _ 5 j (by decide)).trans (RungC.refNode o m r 5 j (by decide)).symm)
  · intro h l b j ok; have eq : h = 6 := by omega
    subst h; exact st.roots j ok
end CommitGolfCandidate.RungD.Tile
