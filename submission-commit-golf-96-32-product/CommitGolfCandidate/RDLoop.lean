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
/-- One complete period executes 127039 ordinary words followed by
    two controls. The last period takes the branch and omits the JAL. -/
def bulkSteps (k : Nat) := 127041*(k/126)+lineBefore (k%126) - (if 174762≤k then 1 else 0)
def bulkCycles (k : Nat) := bulkSteps k+2457*k
private theorem clocks (t : Nat) (b : t < 174762) :
    bulkSteps t + (bodySteps (t%126) + backCost t) = bulkSteps (t+1) ∧
    bulkCycles t + (bodySteps (t%126) + 7*351 + backCost t) = bulkCycles (t+1) := by
  have next : bulkSteps t + (bodySteps (t%126) + backCost t) = bulkSteps (t+1) := by
    have w := widthLaw ⟨t%126,Nat.mod_lt _ (by decide)⟩
    change lineBefore (t%126) + (bodySteps (t%126) + incAt (t%126)) =
      (if t%126=125 then 127039 else lineBefore (t%126+1)) at w
    unfold bulkSteps backCost incrLength
    rw [if_neg (Nat.not_le.mpr b)]
    apply Nat.eq_sub_of_add_eq
    by_cases edge:t%126=125
    · have reset : lineBefore ((t+1)%126)=0 := by rw [show (t+1)%126=0 by omega] <;> rfl
      rw [if_pos edge] at w
      rw [if_pos edge,reset]
      split_ifs <;> omega
    · have ix : (t+1)%126=t%126+1:=by omega
      have more : ¬174762≤t+1:=by omega
      rw [if_neg edge] at w
      rw [if_neg edge,if_neg more,ix]
      omega
  refine ⟨next,?_⟩
  unfold bulkCycles;omega
private theorem here (t : Nat) (b : t < 174762) :
    listed (tilePC t) (instructions (t % 126) (coreAt (t%126))) ∧ listed (tilePC t + (instructions (t % 126) (coreAt (t%126))).length) (instructions (t % 126) (finishOps (t % 126 % 84))) := by
  have len : (instructions (t % 126) (coreAt (t%126))).length = 1003 + turnCharge (t%126) := coreLength (fullFacts _) _
  let j : Fin 126 := ⟨t % 126, Nat.mod_lt t (by decide)⟩
  have matchPC : refPC j = tilePC t := by simp [j, refPC, tilePC, b]
  rw [len, ← matchPC]
  exact ⟨bulkListed j, finishListed j⟩
theorem tiles (o : Oracle) (m : Message) (r : Tape) (s : MachineState) (ip : s.pc = Late.pcAt 81990) (fx : Fixed 0 s 0)
    (st : State o m r 0 s) (k : Nat) (bk : k ≤ 174762) :
    ∃ u, MRun o s (bulkSteps k) u (bulkCycles k) (351 * k) ∧ u.pc = Late.pcAt (tilePC k) ∧ Fixed k u 0 ∧ State o m r k u := by
  induction k with
  | zero => exact ⟨s, DetRun.refl o (R4.submission.image .commit) s, ip, fx, st⟩
  | succ k ih =>
    have bound : k < 174762 := by omega
    obtain ⟨a, pre, pa, fa, sa⟩ := ih bound.le
    let d := inputs o m r k
    have count : d.count = 96 := by change min 96 (16777216 - 96 * k) = 96; omega
    obtain ⟨site, end_⟩ := here k bound
    obtain ⟨u, body, pos, f, data, out, last⟩ := groupRun o d k _ bound.le (Or.inr count) (by intro h;omega) a fa pa (coreAt (k%126)) (by rw [count]; exact fullFacts _) site end_ (startGroup bound.le sa)
    simp only [count, show ¬96 = 64 by decide, ite_false] at body pos f
    have next := finishGroup bound.le sa out data
    obtain ⟨v, latch_, vp, mem, vf⟩ := latch o u k bound pos f last
    obtain ⟨steps, cycles⟩ := clocks k bound
    have run := pre.trans (body.trans latch_)
    change MRun o s (bulkSteps k + (bodySteps (k%126) + backCost k)) v (bulkCycles k + (bodySteps (k%126) + 7*351 + backCost k)) (351 * k + (351 + 0)) at run
    rw [steps, cycles] at run
    exact ⟨v, by simpa only [Nat.mul_succ] using run, vp, vf, next.same mem⟩
theorem cacheLoop (o : Oracle) (m : Message) (r : Tape) (s : MachineState) (ip : s.pc = Late.pcAt 81955) (x8 : s.getReg .x8 = 4096) (x18 : s.getReg .x18 = 5905584160) (e : Env s)
    (st : State o m r 0 s) : ∃ u, MRun o s 176206634 u 605598527 61341699 ∧ u.pc = Late.pcAt 210765 ∧ Env u ∧
      u.getReg .x28 = 16383 ∧ u.getReg .x10 = Z 5351936224 ∧ u.getReg .x12 = Z 5360324896 ∧ State o m r 174763 u := by
  obtain ⟨v, head, pc, mem, fx⟩ := setup o s ip x8 x18 e
  obtain ⟨a, bulk, pa, fa, sa⟩ := tiles o m r v pc fx (st.same mem) 174762 le_rfl
  obtain ⟨site, tail⟩ := raggedListed
  have len : (instructions (174762 % 126) raggedCore).length = 723 := coreLength raggedFacts _
  have end_ : listed (210032 + (instructions (174762 % 126) raggedCore).length) (instructions (174762 % 126) (finishOps (174762 % 126 % 84))) := by rw [len]; exact tail
  obtain ⟨b, body, pb, fb, data, out, bx12⟩ := groupRun o (inputs o m r 174762) 174762 210032 le_rfl (Or.inl rfl) (fun _=>rfl) a fa pa raggedCore raggedFacts site end_ (startGroup le_rfl sa)
  let restore : List Instr := [
    .ADDI .x10 .x29 2160, .LUI .x26 13, .ADD .x26 .x26 .x28,
    .ADDI .x26 .x26 1, .ADDI .x28 .x16 2431]
  have p : b.pc = Late.pcAt 210760 := pb
  obtain ⟨endRun, mem', endPC⟩ := runSetup 210760 restore o b p (by decide) (by decide +kernel)
  let u := restore.foldl execInstrBr b
  have restored := RungA.Setup.known_header restore (regStage 174762 0) b
    (List.all_eq_true.mp (by decide)) (agrees_of_fixed fb)
  have env' : Env u := ⟨fb.env.mode, fb.env.kind, fb.env.width,
    restored .x26 4294971392 (by decide +kernel)⟩
  have mask : u.getReg .x28 = 16383 := restored .x28 16383 (by decide +kernel)
  have x10u : u.getReg .x10 = Z 5351936224 := restored .x10 (Z 5351936224) (by decide +kernel)
  have x12u : u.getReg .x12 = Z 5360324896 := bx12
  exact ⟨u, ((head.trans bulk).trans body).trans endRun, endPC, env', mask, x10u, x12u,
    (finishGroup le_rfl sa out data).same mem'⟩
theorem lowPhase : RungD.LowPhase := by
  intro o m r s draw
  obtain ⟨a, pre, pc, x8, x18, env, initial⟩ := prehash o m r s draw
  obtain ⟨u, run, pos, env', mask, x10u, x12u, st⟩ := cacheLoop o m r a pc x8 x18 env initial
  refine ⟨u, pre.trans run, pos, env', mask, x10u, x12u, ⟨?_, st.salts, ?_, st.omitted, st.gaps⟩, ?_, st.blank⟩
  · intro i b
    have e := st.leaves i b (by change i < 16777218 at b; omega)
    exact e.trans ((R5.low_node _ _ 0 i (by decide)).trans (RungC.refNode o m r 0 i (by decide)).symm)
  · intro j b
    have e := st.fives j (by change j < 349526 at b; omega) b
    exact e.trans ((R5.low_node _ _ 5 j (by decide)).trans (RungC.refNode o m r 5 j (by decide)).symm)
  · intro h l b j ok; have eq : h = 6 := by omega
    subst h; exact st.roots j ok
end CommitGolfCandidate.RungD.Tile
