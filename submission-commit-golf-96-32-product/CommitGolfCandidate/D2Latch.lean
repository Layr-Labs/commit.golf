import CommitGolfCandidate.D2Increment
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open Late (pcAt)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 600000
attribute [local irreducible] R4.DetRun R4.submission R4.listed R4.getOp execute
def backCost (t : Nat) := incrLength t + (if t % 126 = 125 then (if t + 1 < 174762 then 2 else 1) else 0)
private theorem branchLoop (o : Oracle) (s : MachineState) (pc : s.pc = pcAt 209042) (live : (s.getReg .x23).ult (s.getReg .x28) = true) :
    ∃ u, MRun o s 2 u 2 0 ∧ u.pc = pcAt 81987 ∧ u.mem = s.mem ∧ ∀ q, u.getReg q = s.getReg q := by
  let a := execInstrBr s (.BGEU .x23 .x28 3972)
  have br : MRun o s 1 a 1 0 := DetRun.step1 (hasOp_sound loopSite.1 s pc) rfl
  have ip : a.pc = pcAt 209043 := by simp [a, execInstrBr, live]; exact pc_step_idx s 209042 pc
  let u := a.setPC (pcAt 81987)
  have jump : MRun o a 1 u 1 0 := by
    apply DetRun.step1 (hasOp_sound loopSite.2 a ip)
    change some (a.setPC (a.pc + _)) = some u; rw [ip]; rfl
  have eq : a = s.setPC (s.pc + 4) := by simp [a, execInstrBr, live]
  exact ⟨u, br.trans jump, rfl, (by change a.mem = s.mem; rw [eq]; rfl), fun q => by change a.getReg q = s.getReg q; rw [eq]; rfl⟩
private theorem branchDone (o : Oracle) (s : MachineState) (pc : s.pc = pcAt 209042) (done_ : (s.getReg .x23).ult (s.getReg .x28) = false) :
    ∃ u, MRun o s 1 u 1 0 ∧ u.pc = pcAt 210035 ∧ u.mem = s.mem ∧ ∀ q, u.getReg q = s.getReg q := by
  let a := execInstrBr s (.BGEU .x23 .x28 3972)
  have br : MRun o s 1 a 1 0 := DetRun.step1 (hasOp_sound loopSite.1 s pc) rfl
  have eq : a = s.setPC (s.pc + signExtend13 3972) := by simp [a, execInstrBr, done_]
  refine ⟨a, br, ?_, (by rw [eq]; rfl), fun q => by rw [eq]; rfl⟩
  rw [eq]; change s.pc + signExtend13 3972 = _; rw [pc]; rfl
/-- All comparisons before the last occur at least 126 tiles earlier.
    Only the final period reaches the high part of the mask register. -/
private theorem beforeEnd (n : Nat) (lt : n + 126 ≤ 174762) :
    (Z (4096 + 24576*n + 12352)).ult (Z 4294918143) = true := by
  simp only [BitVec.ult, Z, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 4096 + 24576*n + 12352 < 2^64 by omega),
    Nat.mod_eq_of_lt (show 4294918143 < 2^64 by decide)]
  exact decide_eq_true (by omega)
private theorem insideNext (t : Nat) (bt : t < 174762) (notEnd : t % 126 ≠ 125) :
    tilePC t + 1007 + incrLength t = tilePC (t + 1) := by
  unfold tilePC incrLength
  have more : t + 1 < 174762 := by omega
  have hj : t % 126 < 125 := by have := Nat.mod_lt t (by decide : 0 < 126); omega
  have hm : (t + 1) % 126 = t % 126 + 1 := by omega
  rw [ite_eq_left bt, ite_eq_left more, hm]
  have shift (u n : Nat) :
      (u + 1) / (n + 1) = u / (n + 1) + (if u % (n + 1) = n then 1 else 0) := by
    simp only [Nat.succ_div, Nat.dvd_iff_mod_eq_zero, Nat.succ_mod_succ_eq_zero_iff]
  have h84 : t % 126 % 84 = 83 ↔ t % 126 = 83 ∨ t % 126 = 125 := by omega
  rw [shift (t % 126) 2, shift (t % 126) 41, shift (t % 126) 83,
    Nat.mod_mod_of_dvd t (show 3 ∣ 126 by decide),
    Nat.mod_mod_of_dvd t (show 42 ∣ 126 by decide)]
  simp only [Nat.reduceAdd, h84]
  omega
theorem latch (o : Oracle) (s : MachineState) (t : Nat) (bt : t < 174762) (pos : s.pc = pcAt (tilePC t + 1007)) (f : Fixed t s)
    (last : s.getReg .x10 = Z (5335159072+96*t) ∧ s.getReg .x12 = Z (5351936320+(96*(t/2)+32*(t%2)))) :
    ∃ u, MRun o s (backCost t) u (backCost t) 0 ∧ u.pc = pcAt (tilePC (t + 1)) ∧ u.mem = s.mem ∧ Fixed (t + 1) u := by
  obtain ⟨u, go, ip, mem, fx⟩ := increment o s t bt pos f last
  by_cases edge126 : t % 126 = 125
  · have edge42 : t % 42 = 41 := by omega
    have edge3 : t % 3 = 2 := by omega
    have len : incrLength t = 4 := by simp [incrLength, edge3, edge42, edge126]
    rw [len] at go ip
    have reached : tilePC t + 1007 + 4 = 209042 := by simp only [tilePC, if_pos bt, edge126]
    rw [reached] at ip
    have mod0 : (t + 1) % 126 = 0 := by omega
    have cursor : u.getReg .x23 = Z (4096+24576*(t+1)+12352) :=
      fx.origin .x23 ⟨.msg,12352⟩ rfl
    by_cases more : t + 1 < 174762
    · have ne : (u.getReg .x23).ult (u.getReg .x28) = true := by
        rw [cursor, fx.mask]; exact beforeEnd _ (by omega)
      obtain ⟨v, back, pc', m, regs⟩ := branchLoop o u ip ne
      have target : tilePC (t + 1) = 81987 := by simp [tilePC, more, mod0]
      have bill : backCost t = 6 := by simp [backCost, len, edge126, more]
      rw [bill, target]; exact ⟨v, go.trans back, pc', m.trans mem, fx.stable (fun q _ => regs q)⟩
    · have eq : (u.getReg .x23).ult (u.getReg .x28) = false := by
        rw [cursor, fx.mask, show t + 1 = 174762 by omega]; decide
      obtain ⟨v, done_, pc', m, regs⟩ := branchDone o u ip eq
      have target : tilePC (t + 1) = 210035 := by simp [tilePC, more]
      have bill : backCost t = 5 := by simp [backCost, len, edge126, more]
      rw [bill, target]; exact ⟨v, go.trans done_, pc', m.trans mem, fx.stable (fun q _ => regs q)⟩
  · have bill : backCost t = incrLength t := by simp [backCost, edge126]
    rw [bill]
    exact ⟨u, go, ip.trans (congrArg pcAt (insideNext t bt edge126)), mem, fx⟩
end CommitGolfCandidate.RungD.Tile
