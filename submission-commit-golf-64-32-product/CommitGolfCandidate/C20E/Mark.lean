import CommitGolfCandidate.C20E.Frame
namespace C20E
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (fastBits slowBits proofBase slowBase)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

open C19B.Op (Marks high walk doneWalk)
set_option maxHeartbeats 2100000

theorem walk_empty (k : Nat) (s : MachineState) (lt : C19B.regs s .x4 < 1024)
    (e : EmptyFlags s) : EmptyFlags (seq s (walk k)) := by
  induction k generalizing s
  all_goals
    let v := execInstrBr s (.SB .x4 .x3 1024)
    let t := execInstrBr v (.SRLI .x4 .x4 1)
    have step : EmptyFlags v := by
      intro n hn
      have a : s.getReg .x4 + signExtend12 1024 = bv (C19B.regs s .x4+1024) := by
        rw [show signExtend12 1024 = bv 1024 by decide]
        unfold C19B.regs bv
        rw [← BitVec.ofNat_add_ofNat,BitVec.ofNat_toNat];simp
      simp only [v,execInstrBr,a,getByte_setPC',byte_setByte _ _ (by omega : C19B.regs s .x4+1024 < W64) (by omega : 512+n < W64),
        ite_eq_right (by omega : C19B.regs s .x4+1024 ≠ 512+n)]
      exact e n hn
  case zero => exact step
  case succ k ih =>
    have small : C19B.regs t .x4 < 1024 := by
      have eq : v.getReg .x4 = s.getReg .x4 := by simp [v,execInstrBr,getReg_setByte']
      unfold C19B.regs at *
      simp only [t,execInstrBr,MachineState.getReg_setPC,getReg_setReg_same _ _ _ (by decide : Reg.x4 ≠ .x0),
        eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
      exact lt_of_le_of_lt (Nat.div_le_self _ _) lt
    exact ih t small step

def firstGroups (p : Positions) (j : Nat) :=
  ((ordered p).take j).map (c4Group ∘ Subtype.val)

structure Marking (x : CheckInput) (j : Nat) (s : MachineState) : Prop where
  pc : At (if j = x.positions.card then 38 else 13) s
  x8 : s.getReg .x8 = bv 4294971392
  x9 : s.getReg .x9 = bv 16384
  x14 : s.getReg .x14 = bv 17314086912
  x15 : s.getReg .x15 = bv proofBase
  x16 : s.getReg .x16 = bv x.positions.card
  x17 : s.getReg .x17 = bv x.proof.length
  x18 : s.getReg .x18 = bv 17179869184
  x1 : s.getReg .x1 = bv (ix j)
  x2 : s.getReg .x2 = bv (x.positions.card-j)
  x3 : s.getReg .x3 = 1
  marks : Marks s (firstGroups x.positions j)
  empty : EmptyFlags s
  mem : high (checkStart x) s

def initCode : List Instr :=
  [.ADDI .x8 .x11 0,.LUI .x9 4,.ADDI .x18 .x13 0,.ADDI .x1 .x13 0,.ADDI .x2 .x16 0,.ADDI .x3 .x0 1]

theorem mark_begin (o : Oracle) (x : CheckInput) (pos : 0 < x.positions.card) :
    ∃ t, Reach o (checkStart x) t [] ∧ Marking x 0 t := by
  let s := checkStart x
  have pc : At 0 s := rfl
  have lim := card_bound x.positions
  have nz : s.getReg .x16 ≠ s.getReg .x0 := by
    change bv x.positions.card ≠ bv 0
    rw [Ne,bv_inj (by omega) (by decide)];omega
  let u := s.setPC (s.pc+signExtend13 28)
  have r : Reach o s u [] := by
    have h := one_step (o := o) (i := .BNE .x16 .x0 28) pc rfl (by simp) rfl
    simp only [execInstrBr,bne_iff_ne,ite_eq_left nz] at h;exact h
  have pc' : At 7 u := C19B.pc_branch pc (signExtend13 28) rfl rfl
  have ok : linearOK u initCode := by sym [initCode]
  obtain ⟨run,a⟩ := straight (o := o) pc' (show covers 7 initCode = true by decide +kernel) ok
  have zero (n : Nat) (hn : n < 4096) : s.getByte (bv n) = 0 := by
    rw [show s=checkStart x from rfl,checkStart,bv,initial_input_byte candidate .check x _ (by omega)]
    exact C19B.low_byte x n hn
  refine ⟨_,r.trans run,by rw [ite_eq_right (by omega : 0 ≠ x.positions.card)];exact a,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,?_,?_,fun _ _ => rfl⟩
  · change bv x.positions.card + 0#64 = bv (x.positions.card-0)
    rw [BitVec.add_zero,Nat.sub_zero]
  · intro d n _ b
    exact zero (1024+n) (by have := C19B.Op.lvl_lt b;omega)
  · intro n hn;exact zero (512+n) (by omega)

end C20E
