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
def bulkSteps (k : Nat) := 1011 * k + 272 * (k / 126) + rowWin (k % 126) + 2 * (k / 42) + 2 * (k / 126) - (if 174762 ≤ k then 1 else 0)
def bulkCycles (k : Nat) := 3468 * k + 272 * (k / 126) + rowWin (k % 126) + 2 * (k / 42) + 2 * (k / 126) - (if 174762 ≤ k then 1 else 0)
private theorem rowWin_le_next (j : Nat) (hj : j < 125) : rowWin j ≤ rowWin (j + 1) := by
  unfold rowWin
  by_cases h1 : (8832 * j) / 4096 ≤ 268 <;> by_cases h2 : (8832 * (j + 1)) / 4096 ≤ 268
  · rw [Nat.min_eq_left h1, Nat.min_eq_left h2]; omega
  · rw [Nat.min_eq_left h1, Nat.min_eq_right (by omega)]; omega
  · rw [Nat.min_eq_right (by omega), Nat.min_eq_left h2]; omega
  · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
private theorem clocks (t : Nat) (b : t < 174762) :
    bulkSteps t + (1007 + backCost t) = bulkSteps (t + 1) ∧ bulkCycles t + (3464 + backCost t) = bulkCycles (t + 1) := by
  unfold bulkSteps bulkCycles backCost incrLength
  by_cases edge126 : t % 126 = 125
  · have hdiv : (t + 1) / 126 = t / 126 + 1 := by omega
    have hmod : (t + 1) % 126 = 0 := by omega
    have h42 : t % 42 = 41 := by omega
    have hw125 : rowWin 125 = 268 := by decide
    have hw0 : rowWin 0 = 0 := by decide
    simp only [edge126, hdiv, hmod, h42, hw125, hw0, ↓reduceIte]
    split_ifs <;> omega
  · have hj : t % 126 < 125 := by have := Nat.mod_lt t (by decide : 0 < 126); omega
    have hdiv : (t + 1) / 126 = t / 126 := by omega
    have hmod : (t + 1) % 126 = t % 126 + 1 := by omega
    have hmono := rowWin_le_next (t % 126) hj
    simp only [edge126, hdiv, hmod, ↓reduceIte]
    split_ifs <;> omega
private theorem here (t : Nat) (b : t < 174762) :
    listed (tilePC t) (instructions (t % 126) fullCore) ∧ listed (tilePC t + (instructions (t % 126) fullCore).length) (instructions (t % 126) (finishOps (t % 42))) := by
  have len : (instructions (t % 126) fullCore).length = 1002 := (instructions_length _ 0 _).trans fullFacts.2.2.2.2.1
  let j : Fin 126 := ⟨t % 126, Nat.mod_lt t (by decide)⟩
  have matchPC : refPC j = tilePC t := by simp [j, refPC, tilePC, b]
  have mod_ : j.val % 42 = t % 42 := by dsimp [j]; omega
  rw [len, ← matchPC, ← mod_]
  exact ⟨bulkListed j, finishListed j⟩
theorem tiles (o : Oracle) (m : Message) (r : Tape) (s : MachineState) (ip : s.pc = Late.pcAt 81988) (fx : Fixed 0 s)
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
    obtain ⟨u, body, pos, f, data, out⟩ := groupRun o d k _ bound.le (Or.inr count) a fa pa fullCore (by rw [count]; exact fullFacts) site end_ (startGroup bound.le sa)
    simp only [count, show ¬96 = 64 by decide, ite_false] at body pos
    have next := finishGroup bound.le sa out data
    obtain ⟨v, latch_, vp, mem, vf⟩ := latch o u k bound pos f
    obtain ⟨steps, cycles⟩ := clocks k bound
    have run := pre.trans (body.trans latch_)
    change MRun o s (bulkSteps k + (1007 + backCost k)) v (bulkCycles k + (3464 + backCost k)) (351 * k + (351 + 0)) at run
    rw [steps, cycles] at run
    exact ⟨v, by simpa only [Nat.mul_succ] using run, vp, vf, next.same mem⟩
theorem cacheLoop (o : Oracle) (m : Message) (r : Tape) (s : MachineState) (ip : s.pc = Late.pcAt 81952) (e : Env s)
    (st : State o m r 0 s) : ∃ u, MRun o s 177073478 u 606465371 61341699 ∧ u.pc = Late.pcAt 210765 ∧ Env u ∧
      u.getReg .x28 = 16383 ∧ State o m r 174763 u := by
  obtain ⟨v, head, pc, mem, fx⟩ := setup o s ip e
  obtain ⟨a, bulk, pa, fa, sa⟩ := tiles o m r v pc fx (st.same mem) 174762 le_rfl
  obtain ⟨site, tail⟩ := raggedListed
  have len : (instructions (174762 % 126) raggedCore).length = 696 := (instructions_length _ 0 _).trans raggedFacts.2.2.2.2.1
  have end_ : listed (210064 + (instructions (174762 % 126) raggedCore).length) (instructions (174762 % 126) (finishOps (174762 % 42))) := by rw [len]; exact tail
  obtain ⟨b, body, pb, fb, data, out⟩ := groupRun o (inputs o m r 174762) 174762 210064 le_rfl (Or.inl rfl) a fa pa raggedCore raggedFacts site end_ (startGroup le_rfl sa)
  exact ⟨b, (head.trans bulk).trans body, pb, fb.env, fb.mask, finishGroup le_rfl sa out data⟩
theorem lowPhase : RungD.LowPhase := by
  intro o m r s draw
  obtain ⟨a, pre, pc, env, initial⟩ := prehash o m r s draw
  obtain ⟨u, run, pos, env', mask, st⟩ := cacheLoop o m r a pc env initial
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
