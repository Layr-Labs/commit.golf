import CommitGolfCandidate.D2Increment
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open Late (pcAt)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 600000
attribute [local irreducible] R4.DetRun R4.submission R4.listed R4.getOp execute
def backCost (t : Nat) := incrLength t + (if t % 126 = 125 then 2 else 0)
private theorem branchLoop (o : Oracle) (s : MachineState) (pc : s.pc = pcAt 209016) (live : (s.getReg .x23).ult (s.getReg .x28) = true) :
    ∃ u, MRun o s 2 u 2 0 ∧ u.pc = pcAt 81989 ∧ u.mem = s.mem ∧ ∀ q, u.getReg q = s.getReg q := by
  let a := execInstrBr s (.BGEU .x23 .x28 4092)
  have br : MRun o s 1 a 1 0 := DetRun.step1 (hasOp_sound loopSite.1 s pc) rfl
  have ip : a.pc = pcAt 209017 := by simp [a, execInstrBr, live]; exact pc_step_idx s 209016 pc
  let u := a.setPC (pcAt 81989)
  have jump : MRun o a 1 u 1 0 := by
    apply DetRun.step1 (hasOp_sound loopSite.2.1 a ip)
    change some (a.setPC (a.pc + _)) = some u; rw [ip]; rfl
  have eq : a = s.setPC (s.pc + 4) := by simp [a, execInstrBr, live]
  exact ⟨u, br.trans jump, rfl, (by change a.mem = s.mem; rw [eq]; rfl), fun q => by change a.getReg q = s.getReg q; rw [eq]; rfl⟩
private theorem branchDone (o : Oracle) (s : MachineState) (pc : s.pc = pcAt 209016) (done_ : (s.getReg .x23).ult (s.getReg .x28) = false) :
    ∃ u, MRun o s 2 u 2 0 ∧ u.pc = pcAt 210060 ∧ u.mem = s.mem ∧ ∀ q, u.getReg q = s.getReg q := by
  let a := execInstrBr s (.BGEU .x23 .x28 4092)
  have br : MRun o s 1 a 1 0 := DetRun.step1 (hasOp_sound loopSite.1 s pc) rfl
  have eq : a = s.setPC (s.pc + signExtend13 4092) := by simp [a, execInstrBr, done_]
  have ipa : a.pc = pcAt 210039 := by rw [eq]; change s.pc + signExtend13 4092 = _; rw [pc]; rfl
  let u := a.setPC (pcAt 210060)
  have jump : MRun o a 1 u 1 0 := by
    apply DetRun.step1 (hasOp_sound loopSite.2.2 a ipa)
    change some (a.setPC (a.pc + _)) = some u; rw [ipa]; rfl
  exact ⟨u, br.trans jump, rfl, (by change a.mem = s.mem; rw [eq]; rfl), fun q => by change a.getReg q = s.getReg q; rw [eq]; rfl⟩
private theorem beforeEnd (n : Nat) (lt : n + 126 ≤ 174762) :
    (Z (4096 + 24576*n + 12864)).ult (Z 4294918143) = true := by
  simp only [BitVec.ult, Z, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 4096 + 24576*n + 12864 < 2^64 by omega),
    Nat.mod_eq_of_lt (show 4294918143 < 2^64 by decide)]
  exact decide_eq_true (by omega)
private theorem insideNext (t : Nat) (bt : t < 174762) (notEnd : t % 126 ≠ 125) :
    tilePC t + bodySteps (t%126) + incrLength t = tilePC (t + 1) := by
  have more : t + 1 < 174762 := by omega
  have hm : (t + 1) % 126 = t % 126 + 1 := by omega
  have h := widthLaw ⟨t%126,Nat.mod_lt _ (by decide)⟩
  simp only [Fin.val_mk,if_neg notEnd] at h
  simp only [tilePC,incrLength,if_pos bt,if_pos more,hm]
  omega
theorem latch (o : Oracle) (s : MachineState) (t : Nat) (bt : t < 174762) (pos : s.pc = pcAt (tilePC t + bodySteps (t%126))) (f : Fixed t s 3)
    (last : s.getReg .x12 = Z (5351936320+(96*(t/2)+32*(t%2)))) :
    ∃ u, MRun o s (backCost t) u (backCost t) 0 ∧ u.pc = pcAt (tilePC (t + 1)) ∧ u.mem = s.mem ∧ Fixed (t + 1) u 0 := by
  obtain ⟨u, go, ip, mem, fx⟩ := increment o s t bt pos f last
  by_cases edge126 : t % 126 = 125
  · have len : incrLength t = 1 := by rw [incrLength,edge126] <;> rfl
    rw [len] at go ip
    have reached : tilePC t + bodySteps (t%126) + 1 = 209016 := by
      rw [tilePC,if_pos bt,edge126] <;> rfl
    rw [reached] at ip
    have mod0 : (t + 1) % 126 = 0 := by omega
    have cursor : u.getReg .x23 = Z (4096+24576*(t+1)+12864) :=
      fx.origin .x23 ⟨.msg,12864⟩ rfl
    have bill : backCost t = 3 := by simp [backCost, len, edge126]
    rw [bill]
    by_cases more : t + 1 < 174762
    · have ne : (u.getReg .x23).ult (u.getReg .x28) = true := by
        rw [cursor, fx.mask]; exact beforeEnd _ (by omega)
      obtain ⟨v, back, pc', m, regs⟩ := branchLoop o u ip ne
      have target : tilePC (t + 1) = 81989 := by rw [tilePC,if_pos more,mod0] <;> rfl
      rw [target]; exact ⟨v, go.trans back, pc', m.trans mem, fx.stable (fun q _ => regs q)⟩
    · have eq : (u.getReg .x23).ult (u.getReg .x28) = false := by
        rw [cursor, fx.mask, show t + 1 = 174762 by omega]; decide
      obtain ⟨v, done_, pc', m, regs⟩ := branchDone o u ip eq
      have target : tilePC (t + 1) = 210060 := by simp [tilePC, more]
      rw [target]; exact ⟨v, go.trans done_, pc', m.trans mem, fx.stable (fun q _ => regs q)⟩
  · have bill : backCost t = incrLength t := by simp [backCost, edge126]
    rw [bill]
    exact ⟨u, go, ip.trans (congrArg pcAt (insideNext t bt edge126)), mem, fx⟩
end CommitGolfCandidate.RungD.Tile
