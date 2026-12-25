import CommitGolfCandidate.D2Increment
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open Late (pcAt)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 600000
attribute [local irreducible] R4.DetRun R4.submission R4.listed R4.getOp execute
def backCost (t : Nat) := incrLength t + (if t % 126 = 125 then (if t + 1 < 174762 then 2 else 1) else 0)
private theorem branchLoop (o : Oracle) (s : MachineState) (pc : s.pc = pcAt 209652) (live : s.getReg .x22 ≠ s.getReg .x20) :
    ∃ u, MRun o s 2 u 2 0 ∧ u.pc = pcAt 81988 ∧ u.mem = s.mem ∧ ∀ q, u.getReg q = s.getReg q := by
  let a := execInstrBr s (.BEQ .x22 .x20 1648)
  have br : MRun o s 1 a 1 0 := DetRun.step1 (hasOp_sound loopSite.1 s pc) rfl
  have ip : a.pc = pcAt 209653 := by dsimp only [a, execInstrBr]; simp only [beq_iff_eq, if_neg live]; exact pc_step_idx s 209652 pc
  let u := a.setPC (pcAt 81988)
  have jump : MRun o a 1 u 1 0 := by
    apply DetRun.step1 (hasOp_sound loopSite.2 a ip)
    change some (a.setPC (a.pc + _)) = some u; rw [ip]; rfl
  have eq : a = s.setPC (s.pc + 4) := by simp only [a, execInstrBr, beq_iff_eq, if_neg live]
  exact ⟨u, br.trans jump, rfl, (by change a.mem = s.mem; rw [eq]; rfl), fun q => by change a.getReg q = s.getReg q; rw [eq]; rfl⟩
private theorem branchDone (o : Oracle) (s : MachineState) (pc : s.pc = pcAt 209652) (done_ : s.getReg .x22 = s.getReg .x20) :
    ∃ u, MRun o s 1 u 1 0 ∧ u.pc = pcAt 210064 ∧ u.mem = s.mem ∧ ∀ q, u.getReg q = s.getReg q := by
  let a := execInstrBr s (.BEQ .x22 .x20 1648)
  have br : MRun o s 1 a 1 0 := DetRun.step1 (hasOp_sound loopSite.1 s pc) rfl
  have eq : a = s.setPC (s.pc + signExtend13 1648) := by simp only [a, execInstrBr, beq_iff_eq, if_pos done_]
  refine ⟨a, br, ?_, (by rw [eq]; rfl), fun q => by rw [eq]; rfl⟩
  rw [eq]; change s.pc + signExtend13 1648 = _; rw [pc]; rfl
private theorem beforeEnd (n : Nat) (lt : n < 4161) :
    Z (5351936320 + 2016 * n) ≠ Z (5351936320 + 2016 * 4161) := by
  intro eq
  have m := congrArg BitVec.toNat eq
  change (5351936320 + 2016 * n) % 2^64 = (5351936320 + 2016 * 4161) % 2^64 at m
  rw [Nat.mod_eq_of_lt (by omega : 5351936320 + 2016 * n < 2^64), Nat.mod_eq_of_lt (by decide : 5351936320 + 2016 * 4161 < 2^64)] at m
  omega
private theorem rowWin_mono (j : Nat) (hj : j < 125) : rowWin j ≤ rowWin (j + 1) := by
  unfold rowWin
  by_cases h1 : (8832 * j) / 4096 ≤ 268 <;> by_cases h2 : (8832 * (j + 1)) / 4096 ≤ 268
  · rw [Nat.min_eq_left h1, Nat.min_eq_left h2]; omega
  · rw [Nat.min_eq_left h1, Nat.min_eq_right (by omega)]; omega
  · rw [Nat.min_eq_right (by omega), Nat.min_eq_left h2]; omega
  · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
private theorem insideNext (t : Nat) (bt : t < 174762) (notEnd : t % 126 ≠ 125) :
    tilePC t + 1007 + incrLength t = tilePC (t + 1) := by
  unfold tilePC incrLength
  have more : t + 1 < 174762 := by omega
  have hj : t % 126 < 125 := by have := Nat.mod_lt t (by decide : 0 < 126); omega
  have hm : (t + 1) % 126 = t % 126 + 1 := by omega
  have hmono := rowWin_mono (t % 126) hj
  rw [if_pos bt, if_pos more, if_neg notEnd, hm]
  split_ifs <;> omega
theorem latch (o : Oracle) (s : MachineState) (t : Nat) (bt : t < 174762) (pos : s.pc = pcAt (tilePC t + 1007)) (f : Fixed t s) :
    ∃ u, MRun o s (backCost t) u (backCost t) 0 ∧ u.pc = pcAt (tilePC (t + 1)) ∧ u.mem = s.mem ∧ Fixed (t + 1) u := by
  obtain ⟨u, go, ip, mem, fx⟩ := increment o s t bt pos f
  by_cases edge126 : t % 126 = 125
  · have edge42 : t % 42 = 41 := by omega
    have len : incrLength t = 10 := by simp [incrLength, edge126, edge42]
    rw [len] at go ip
    have reached : tilePC t + 1007 + 10 = 209652 := by simp only [tilePC, if_pos bt, edge126, rowWin]; decide
    rw [reached] at ip
    have mod0 : (t + 1) % 126 = 0 := by omega
    have dest : u.getReg .x22 = Z (5351936320 + 2016 * ((t + 1) / 42)) := fx.origin .x22 ⟨.roots, 0⟩ rfl
    by_cases more : t + 1 < 174762
    · have ne : u.getReg .x22 ≠ u.getReg .x20 := by rw [dest, fx.endPtr]; exact beforeEnd _ (by omega)
      obtain ⟨v, back, pc', m, regs⟩ := branchLoop o u ip ne
      have target : tilePC (t + 1) = 81988 := by simp [tilePC, more, mod0, rowWin]
      have bill : backCost t = 12 := by simp [backCost, len, edge126, more]
      rw [bill, target]; exact ⟨v, go.trans back, pc', m.trans mem, fx.stable (fun q _ => regs q)⟩
    · have eq : u.getReg .x22 = u.getReg .x20 := by rw [dest, fx.endPtr, show (t + 1) / 42 = 4161 by omega]
      obtain ⟨v, done_, pc', m, regs⟩ := branchDone o u ip eq
      have target : tilePC (t + 1) = 210064 := by simp [tilePC, more]
      have bill : backCost t = 11 := by simp [backCost, len, edge126, more]
      rw [bill, target]; exact ⟨v, go.trans done_, pc', m.trans mem, fx.stable (fun q _ => regs q)⟩
  · have bill : backCost t = incrLength t := by simp [backCost, edge126]
    rw [bill]
    exact ⟨u, go, ip.trans (congrArg pcAt (insideNext t bt edge126)), mem, fx⟩
end CommitGolfCandidate.RungD.Tile
