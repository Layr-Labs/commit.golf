import CommitGolfCandidate.W64LevelSetup

namespace CommitGolfCandidate.W64.Upper
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Grouped
open Seg
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 550000
set_option maxRecDepth 6000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode

def edgeSteps (left : Nat) := if left = 1 then 1 else 2
def edgePC (left : Nat) := if left = 1 then exitWord else headWord

private theorem unit {im : Image} {s t : MachineState} {op : Instr} (f : fetch im s = some (.base op))
    (step : ordinaryStep s (.base op) = some t) (cost : instructionCycles (.base op) = 1) :
    Runs im s (Pure.pure t) 1 0 := by
  apply deterministic; intro fuel; rw [Nat.add_comm 1 fuel, execute_ordinary_step _ _ _ _ _ true f step, cost]

private theorem then_ {im s u t n m} (a : Runs im s (Pure.pure u) n 0) (b : Runs im u (Pure.pure t) m 0) :
    Runs im s (Pure.pure t) (n + m) 0 := by
  have all := compose (next := fun _ => Pure.pure t) a (by intro v hit; simp only [support_pure, Set.mem_singleton_iff] at hit; subst v; exact b)
  simpa only [pure_bind, Nat.zero_add] using all

theorem entry_run (s : MachineState) (pc : s.pc = wordPC entryWord) :
    Runs Group.img s (Pure.pure (s.setPC (wordPC headWord))) 1 0 := by
  have f := entry_fetch s pc
  have st : ordinaryStep s (.base (.JAL .x0 entryImm)) = some (s.setPC (wordPC headWord)) := by
    change some ((s.setReg .x0 (s.pc + 4)).setPC (s.pc + signExtend21 entryImm)) = _
    rw [show s.setReg .x0 (s.pc + 4) = s from rfl, pc, entry_target]
  exact unit f st rfl

private theorem end_pc :
    wordPC (headWord + 6 * uWidth) + signExtend13 8 = wordPC exitWord ∧
    (wordPC (headWord + 6 * uWidth) + 4) + signExtend21 backImm = wordPC headWord := by
  decide +kernel

theorem edge_run (s : MachineState) (m left : Nat) (pos : 0 < left) (bound : left ≤ uGroups)
    (inv : m = (left - 1) * uWidth)
    (pc : s.pc = wordPC (headWord + 6 * uWidth))
    (r : RowRegs s false m 0) :
    Runs Group.img s (Pure.pure (passEndState left s)) (edgeSteps left) 0 := by
  have br := edge_fetch_0 s pc
  have e := end_pc
  have x10 := r.source
  have x9 := r.heap
  by_cases last : left = 1
  · have hm : m = 0 := by rw [last, Nat.sub_self, Nat.zero_mul] at inv; exact inv
    have eq10 : s.getReg .x10 = s.getReg .x9 := by rw [x10, x9, hm, Nat.mul_zero]
    have st : ordinaryStep s (.base (.BEQ .x10 .x9 8)) = some (s.setPC (wordPC exitWord)) := by
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, ite_true, execInstrBr,
        eq10, beq_self_eq_true, ite_true, pc, e.1]
    simpa only [edgeSteps, passEndState, ite_eq_left last] using unit br st rfl
  · have hlt : 0 < m ∧ m < 65536 := by
      unfold uGroups uWidth at *
      omega
    have ne10 : s.getReg .x10 ≠ s.getReg .x9 := by
      rw [x10, x9]; intro h
      have v := congrArg BitVec.toNat h
      unfold wordAddress treeWord at v
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at v
      omega
    let u := s.setPC (s.pc + 4)
    have stepB : ordinaryStep s (.base (.BEQ .x10 .x9 8)) = some u := by
      simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, beq_iff_eq, ne10, u]
    have upc : u.pc = wordPC (headWord + 6 * uWidth + 1) := by
      change s.pc + 4 = _; rw [pc, wordPC, wordPC]
      change BitVec.ofNat 64 (4096 + 4 * (headWord + 6 * uWidth)) + BitVec.ofNat 64 4 = _
      rw [← BitVec.ofNat_add]; apply congrArg; omega
    have back := edge_fetch_1 u upc
    have jump : ordinaryStep u (.base (.JAL .x0 backImm)) = some (s.setPC (wordPC headWord)) := by
      have z : u.pc + signExtend21 backImm = wordPC headWord := by
        change (s.pc + 4) + _ = _; rw [pc]; exact e.2
      change some ((u.setReg .x0 _).setPC _) = _
      rw [show u.setReg .x0 (u.pc + 4) = u from rfl, z]; rfl
    have finish := then_ (unit br stepB rfl) (unit back jump rfl)
    simpa only [edgeSteps, passEndState, ite_eq_right last] using finish

theorem edge_post (m left : Nat) (s : MachineState)
    (r : RowRegs s false m 0) :
    let t := passEndState left s
    t.pc = wordPC (edgePC left) ∧ t.mem = s.mem ∧ BaseRegs t ∧ Cursor t m ∧ RowRegs t false m 0 := by
  let t := passEndState left s
  have keep (q : Reg) : t.getReg q = s.getReg q := MachineState.getReg_setPC
  have base : BaseRegs t :=
    ⟨(keep _).trans r.h0, (keep _).trans r.width, (keep _).trans r.kind,
     (keep _).trans r.heap, (keep _).trans r.out, (keep _).trans r.mask⟩
  have cur : Cursor t m := ⟨(keep _).trans r.source, (keep _).trans r.target⟩
  exact ⟨rfl, rfl, base, cur, base_cursor_row t base cur⟩

end CommitGolfCandidate.W64.Upper
