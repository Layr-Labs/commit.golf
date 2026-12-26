import CommitGolfCandidate.D2Increment
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open Late (pcAt)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 600000
attribute [local irreducible] R4.DetRun R4.submission R4.listed R4.getOp execute
def backCost (t : Nat) := incrLength t + (if t % 126 = 125 then (if t + 1 < 174762 then 3 else 2) else 0)
private theorem branchLoop (o : Oracle) (s : MachineState) (pc : s.pc = pcAt 209044) (live : (s.getReg .x31).ult (s.getReg .x26) = true) :
    ∃ u, MRun o s 2 u 2 0 ∧ u.pc = pcAt 81987 ∧ u.mem = s.mem ∧ ∀ q, u.getReg q = s.getReg q := by
  let a := execInstrBr s (.BGEU .x31 .x26 3948)
  have br : MRun o s 1 a 1 0 := DetRun.step1 (hasOp_sound loopSite.1 s pc) rfl
  have ip : a.pc = pcAt 209045 := by simp [a, execInstrBr, live]; exact pc_step_idx s 209044 pc
  let u := a.setPC (pcAt 81987)
  have jump : MRun o a 1 u 1 0 := by
    apply DetRun.step1 (hasOp_sound loopSite.2 a ip)
    change some (a.setPC (a.pc + _)) = some u; rw [ip]; rfl
  have eq : a = s.setPC (s.pc + 4) := by simp [a, execInstrBr, live]
  exact ⟨u, br.trans jump, rfl, (by change a.mem = s.mem; rw [eq]; rfl), fun q => by change a.getReg q = s.getReg q; rw [eq]; rfl⟩
private theorem branchDone (o : Oracle) (s : MachineState) (pc : s.pc = pcAt 209044) (done_ : (s.getReg .x31).ult (s.getReg .x26) = false) :
    ∃ u, MRun o s 1 u 1 0 ∧ u.pc = pcAt 210031 ∧ u.mem = s.mem ∧ ∀ q, u.getReg q = s.getReg q := by
  let a := execInstrBr s (.BGEU .x31 .x26 3948)
  have br : MRun o s 1 a 1 0 := DetRun.step1 (hasOp_sound loopSite.1 s pc) rfl
  have eq : a = s.setPC (s.pc + signExtend13 3948) := by simp [a, execInstrBr, done_]
  refine ⟨a, br, ?_, (by rw [eq]; rfl), fun q => by rw [eq]; rfl⟩
  rw [eq]; change s.pc + signExtend13 3948 = _; rw [pc]; rfl
/-- At the full-tile boundary x31 is 576 bytes beyond the commitment
    base. Before that it is below the base. No separate sentinel is needed. -/
private theorem beforeEnd (n : Nat) (lt : n < 174762) :
    (Z (4096 + 24576*n + 16960)).ult (Z 4294971392) = true := by
  simp only [BitVec.ult, Z, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 4096 + 24576*n + 16960 < 2^64 by omega),
    Nat.mod_eq_of_lt (show 4294971392 < 2^64 by decide)]
  exact decide_eq_true (by omega)
private theorem insideNext (t : Nat) (bt : t < 174762) (notEnd : t % 126 ≠ 125) :
    tilePC t + 1007 + incrLength t = tilePC (t + 1) := by
  unfold tilePC incrLength
  have more : t + 1 < 174762 := by omega
  have hj : t % 126 < 125 := by have := Nat.mod_lt t (by decide : 0 < 126); omega
  have hm : (t + 1) % 126 = t % 126 + 1 := by omega
  rw [if_pos bt, if_pos more, hm]
  split_ifs <;> omega
theorem latch (o : Oracle) (s : MachineState) (t : Nat) (bt : t < 174762) (pos : s.pc = pcAt (tilePC t + 1007)) (f : Fixed t s)
    (last : s.getReg .x10 = Z (5335159072+96*t)) :
    ∃ u, MRun o s (backCost t) u (backCost t) 0 ∧ u.pc = pcAt (tilePC (t + 1)) ∧ u.mem = s.mem ∧ Fixed (t + 1) u := by
  obtain ⟨u, go, ip, mem, fx⟩ := increment o s t bt pos f last
  by_cases edge126 : t % 126 = 125
  · have edge42 : t % 42 = 41 := by omega
    have edge3 : t % 3 = 2 := by omega
    have len : incrLength t = 4 := by simp [incrLength, edge3, edge42]
    rw [len] at go ip
    have reached : tilePC t + 1007 + 4 = 209043 := by simp only [tilePC, if_pos bt, edge126]
    rw [reached] at ip
    have mod0 : (t + 1) % 126 = 0 := by omega
    -- Bias the message center for the period comparison, after the last narrow mask.
    let a:=execInstrBr u (.ADD .x31 .x23 .x1)
    have first:MRun o u 1 a 1 0:=DetRun.step1 (hasOp_sound biasSite u ip) rfl
    have atBranch:a.pc=pcAt 209044:=pc_step_idx u 209043 ip
    have cursor : a.getReg .x31 = Z (4096+24576*(t+1)+16960) := by
      change u.getReg .x23 + u.getReg .x1 = _
      rw [fx.origin .x23 ⟨.msg,12352⟩ rfl, fx.origin .x1 ⟨.mem,4608⟩ rfl]
      exact (BitVec.ofNat_add ..).symm.trans (congrArg Z (by simp [Addr.atTile]))
    have fa : Fixed (t+1) a:=fx.masked (fun q ne=>MachineState.getReg_setReg_ne _ _ _ _ ne.symm)
    by_cases more : t + 1 < 174762
    · have ne : (a.getReg .x31).ult (a.getReg .x26) = true := by
        rw [cursor, fa.env.root]; exact beforeEnd _ more
      obtain ⟨v, back, pc', m, regs⟩ := branchLoop o a atBranch ne
      have target : tilePC (t + 1) = 81987 := by simp [tilePC, more, mod0]
      have bill : backCost t = 7 := by simp [backCost, len, edge126, more]
      rw [bill, target]; exact ⟨v, (go.trans first).trans back, pc', m.trans mem, fa.stable (fun q _ => regs q)⟩
    · have eq : (a.getReg .x31).ult (a.getReg .x26) = false := by
        rw [cursor, fa.env.root, show t + 1 = 174762 by omega]; decide
      obtain ⟨v, done_, pc', m, regs⟩ := branchDone o a atBranch eq
      have target : tilePC (t + 1) = 210031 := by simp [tilePC, more]
      have bill : backCost t = 6 := by simp [backCost, len, edge126, more]
      rw [bill, target]; exact ⟨v, (go.trans first).trans done_, pc', m.trans mem, fa.stable (fun q _ => regs q)⟩
  · have bill : backCost t = incrLength t := by simp [backCost, edge126]
    rw [bill]
    exact ⟨u, go, ip.trans (congrArg pcAt (insideNext t bt edge126)), mem, fx⟩
end CommitGolfCandidate.RungD.Tile
