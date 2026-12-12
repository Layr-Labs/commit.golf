import CommitGolfCandidate.GradedReference.C6Ghost

/-! # C6: effects of individual instructions under the official `ordinaryStep` -/

namespace GradedParent.C6
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64

set_option autoImplicit false

theorem exec_of_step {st nxt : MachineState} {i : Instr} (h : ordinaryStep st (.base i) = some nxt)
    (hi : ordinaryStep st (.base i) = if memoryArgumentsValid st i then some (execInstrBr st i) else none) :
    nxt = execInstrBr st i := by
  rw [hi] at h
  split at h
  · exact (Option.some.inj h).symm
  · simp at h

theorem getReg_setReg_setPC_eq {st : MachineState} {rd : Reg} {v p : Word} (h : rd ≠ .x0) :
    ((st.setReg rd v).setPC p).getReg rd = v := by
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq h]

theorem getReg_setReg_setPC_ne {st : MachineState} {rd r : Reg} {v p : Word} (h : r ≠ rd) :
    ((st.setReg rd v).setPC p).getReg r = st.getReg r := by
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)]

theorem mem_setReg_setPC {st : MachineState} {rd : Reg} {v p : Word} :
    ((st.setReg rd v).setPC p).mem = st.mem := by
  cases rd <;> rfl

theorem toNat_add_imm (x : Word) (c : Nat) (hc : c < 18446744073709551616) :
    (x + BitVec.ofNat 64 c).toNat = (x.toNat + c) % 18446744073709551616 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, two_pow_64, Nat.mod_eq_of_lt hc]

/-- An `ALU`-style step writing `rd := v`. -/
structure Writes (st nxt : MachineState) (rd : Reg) (v : Word) : Prop where
  pc : nxt.pc = st.pc + 4
  dest : rd ≠ .x0 → nxt.getReg rd = v
  other : ∀ r, r ≠ rd → nxt.getReg r = st.getReg r
  mem : nxt.mem = st.mem

theorem writes_of {st nxt : MachineState} {rd : Reg} {v : Word}
    (h : nxt = (st.setReg rd v).setPC (st.pc + 4)) : Writes st nxt rd v := by
  subst h
  exact ⟨rfl, fun h0 => getReg_setReg_setPC_eq h0, fun r hr => getReg_setReg_setPC_ne hr, mem_setReg_setPC⟩

theorem step_ADDI {st nxt : MachineState} {rd rs : Reg} {imm : BitVec 12}
    (h : ordinaryStep st (.base (.ADDI rd rs imm)) = some nxt) :
    Writes st nxt rd (st.getReg rs + signExtend12 imm) :=
  writes_of (by rw [exec_of_step h rfl]; rfl)

theorem step_SLLI {st nxt : MachineState} {rd rs : Reg} {sh : BitVec 6}
    (h : ordinaryStep st (.base (.SLLI rd rs sh)) = some nxt) :
    Writes st nxt rd (st.getReg rs <<< sh.toNat) :=
  writes_of (by rw [exec_of_step h rfl]; rfl)

theorem step_SRLI {st nxt : MachineState} {rd rs : Reg} {sh : BitVec 6}
    (h : ordinaryStep st (.base (.SRLI rd rs sh)) = some nxt) :
    Writes st nxt rd (st.getReg rs >>> sh.toNat) :=
  writes_of (by rw [exec_of_step h rfl]; rfl)

theorem step_ADD {st nxt : MachineState} {rd r1 r2 : Reg}
    (h : ordinaryStep st (.base (.ADD rd r1 r2)) = some nxt) :
    Writes st nxt rd (st.getReg r1 + st.getReg r2) :=
  writes_of (by rw [exec_of_step h rfl]; rfl)

theorem step_OR {st nxt : MachineState} {rd r1 r2 : Reg}
    (h : ordinaryStep st (.base (.OR rd r1 r2)) = some nxt) :
    Writes st nxt rd (st.getReg r1 ||| st.getReg r2) :=
  writes_of (by rw [exec_of_step h rfl]; rfl)

theorem step_SLTU {st nxt : MachineState} {rd r1 r2 : Reg}
    (h : ordinaryStep st (.base (.SLTU rd r1 r2)) = some nxt) :
    Writes st nxt rd (if BitVec.ult (st.getReg r1) (st.getReg r2) then 1 else 0) :=
  writes_of (by rw [exec_of_step h rfl]; rfl)

theorem step_LUI {st nxt : MachineState} {rd : Reg} {imm : BitVec 20}
    (h : ordinaryStep st (.base (.LUI rd imm)) = some nxt) :
    Writes st nxt rd ((imm.zeroExtend 32 <<< 12 : BitVec 32).signExtend 64) :=
  writes_of (by rw [exec_of_step h rfl]; rfl)

theorem step_LBU {st nxt : MachineState} {rd rs : Reg} {off : BitVec 12}
    (h : ordinaryStep st (.base (.LBU rd rs off)) = some nxt) :
    Writes st nxt rd ((st.getByte (st.getReg rs + signExtend12 off)).zeroExtend 64) := by
  have e := exec_of_step h rfl
  exact writes_of (by rw [e]; rfl)

theorem step_LD {st nxt : MachineState} {rd rs : Reg} {off : BitVec 12}
    (h : ordinaryStep st (.base (.LD rd rs off)) = some nxt) :
    Writes st nxt rd (st.getMem (st.getReg rs + signExtend12 off)) := by
  have e := exec_of_step h rfl
  exact writes_of (by rw [e]; rfl)

/-- A conditional branch: registers and memory unchanged; the pc follows the condition. -/
structure Branches (st nxt : MachineState) (c : Bool) (off : Word) : Prop where
  regs : ∀ r, nxt.getReg r = st.getReg r
  mem : nxt.mem = st.mem
  taken : c = true → nxt.pc = st.pc + off
  fall : c = false → nxt.pc = st.pc + 4

theorem branches_of {st nxt : MachineState} {c : Bool} {off : Word}
    (h : nxt = if c then st.setPC (st.pc + off) else st.setPC (st.pc + 4)) : Branches st nxt c off := by
  subst h
  cases c
  · exact ⟨fun r => by simp, rfl, fun h => by simp at h, fun _ => rfl⟩
  · exact ⟨fun r => by simp, rfl, fun _ => rfl, fun h => by simp at h⟩

theorem step_BEQ {st nxt : MachineState} {r1 r2 : Reg} {off : BitVec 13}
    (h : ordinaryStep st (.base (.BEQ r1 r2 off)) = some nxt) :
    Branches st nxt (st.getReg r1 == st.getReg r2) (signExtend13 off) :=
  branches_of (by rw [exec_of_step h rfl]; rfl)

theorem step_BNE {st nxt : MachineState} {r1 r2 : Reg} {off : BitVec 13}
    (h : ordinaryStep st (.base (.BNE r1 r2 off)) = some nxt) :
    Branches st nxt (st.getReg r1 != st.getReg r2) (signExtend13 off) :=
  branches_of (by rw [exec_of_step h rfl]; rfl)

theorem step_BLTU {st nxt : MachineState} {r1 r2 : Reg} {off : BitVec 13}
    (h : ordinaryStep st (.base (.BLTU r1 r2 off)) = some nxt) :
    Branches st nxt (BitVec.ult (st.getReg r1) (st.getReg r2)) (signExtend13 off) :=
  branches_of (by rw [exec_of_step h rfl]; rfl)

theorem step_JAL0 {st nxt : MachineState} {off : BitVec 21}
    (h : ordinaryStep st (.base (.JAL .x0 off)) = some nxt) :
    (∀ r, nxt.getReg r = st.getReg r) ∧ nxt.mem = st.mem ∧ nxt.pc = st.pc + signExtend21 off := by
  have e := exec_of_step h rfl
  subst e
  refine ⟨fun r => ?_, ?_, rfl⟩
  · simp only [execInstrBr, MachineState.getReg_setPC]
    by_cases hr : r = .x0
    · subst hr; rfl
    · exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)
  · rfl

theorem step_SB {st nxt : MachineState} {r1 r2 : Reg} {off : BitVec 12}
    (h : ordinaryStep st (.base (.SB r1 r2 off)) = some nxt) :
    nxt = (st.setByte (st.getReg r1 + signExtend12 off) ((st.getReg r2).truncate 8)).setPC (st.pc + 4) :=
  by rw [exec_of_step h rfl]; rfl

theorem step_SD {st nxt : MachineState} {r1 r2 : Reg} {off : BitVec 12}
    (h : ordinaryStep st (.base (.SD r1 r2 off)) = some nxt) :
    nxt = (st.setMem (st.getReg r1 + signExtend12 off) (st.getReg r2)).setPC (st.pc + 4) :=
  by rw [exec_of_step h rfl]; rfl

/-- Reading the pc of a branch outcome: an offset other than 4 picks the direction. -/
theorem pc_add_toNat (x : Word) (c : Nat) (hc : c < 18446744073709551616) :
    (x + BitVec.ofNat 64 c).toNat = (x.toNat + c) % 18446744073709551616 := toNat_add_imm x c hc

end GradedParent.C6
