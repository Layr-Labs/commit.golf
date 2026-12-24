import CommitGolfCandidate.C20C.Mem
set_option linter.deprecated false

/-! # C20-C. The symbolic-execution simp set and branch steps -/
namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp GradedParent
open GradedTwoPermutation.Checker GradedTwoPermutation.Sampling
set_option autoImplicit false

theorem accessValid_bv {a n : Nat} (h1 : a + n ≤ 68719476736) (h2 : a % n = 0) :
    accessValid (bv a) n = true := by
  unfold accessValid
  rw [rangeValid_bv h1, bv_toNat (by omega)]
  simp [h2]

/-- Normalizing simp set for straight-line symbolic execution. -/
syntax (name := symTac) "sym" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| sym [$ts,*]) => `(tactic|
  simp (disch := first | decide | omega | assumption) only [linearOK, seq, List.foldl, ordinaryStep,
    List.cons_append, List.nil_append, List.foldl_append, BitVec.reduceToNat,
    memoryArgumentsValid, memAccess, execInstrBr, signExtend12, BitVec.ofNat_eq_ofNat,
    MachineState.getReg_setPC, getReg_setMem', getReg_setByte', getReg_setHalfword',
    getReg_setReg_other, getReg_setReg_same, getMem_setMem_bv_ne, getMem_setMem_bv_eq,
    getMem_setPC', getMem_setReg', getByte_setReg', getByte_setPC', setReg_setPC', setMem_setPC', setPC_setPC', setByte_setPC',
    setHalfword_setPC', pc_setPC', pc_setReg', pc_setMem', add_lit, bv_add, accessValid_bv,
    Nat.add_zero, BitVec.add_zero, ne_eq, reduceCtorEq, not_false_eq_true, and_self,
    and_true, true_and, ite_true, Option.some.injEq, BitVec.reduceSignExtend, Nat.reduceAdd,
    Nat.reduceMul, Nat.reduceMod, Nat.reduceSub, $ts,*])

/-- `sym` without the sign-extension simproc (for negative immediates). -/
syntax (name := symxTac) "symx" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| symx [$ts,*]) => `(tactic|
  simp (disch := first | decide | omega | assumption) only [linearOK, seq, List.foldl, ordinaryStep,
    List.cons_append, List.nil_append, List.foldl_append, BitVec.reduceToNat,
    memoryArgumentsValid, memAccess, execInstrBr, signExtend12, BitVec.ofNat_eq_ofNat,
    MachineState.getReg_setPC, getReg_setMem', getReg_setByte', getReg_setHalfword',
    getReg_setReg_other, getReg_setReg_same, getMem_setMem_bv_ne, getMem_setMem_bv_eq,
    getMem_setPC', getMem_setReg', getByte_setReg', getByte_setPC', setReg_setPC', setMem_setPC', setPC_setPC', setByte_setPC',
    setHalfword_setPC', pc_setPC', pc_setReg', pc_setMem', add_lit, bv_add, accessValid_bv,
    Nat.add_zero, BitVec.add_zero, ne_eq, reduceCtorEq, not_false_eq_true, and_self,
    and_true, true_and, ite_true, Option.some.injEq, Nat.reduceAdd,
    Nat.reduceMul, Nat.reduceMod, Nat.reduceSub, $ts,*])

theorem se_m64 : BitVec.signExtend 64 (BitVec.ofNat 12 4032) = bv 18446744073709551552 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend, BitVec.msb_eq_decide, BitVec.toNat_setWidth_of_le (by decide)]
  simp only [bv, BitVec.toNat_ofNat]
  norm_num

theorem se13 (n : Nat) (h : n < 4096) : signExtend13 (BitVec.ofNat 13 n) = bv n := by
  apply BitVec.eq_of_toNat_eq
  rw [signExtend13, BitVec.toNat_signExtend, BitVec.msb_eq_decide,
    BitVec.toNat_setWidth_of_le (by decide)]
  simp only [bv, BitVec.toNat_ofNat, two64]
  rw [decide_eq_false (by omega)]; simp; omega

theorem se12 (n : Nat) (h : n < 2048) : BitVec.signExtend 64 (BitVec.ofNat 12 n) = bv n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend, BitVec.msb_eq_decide,
    BitVec.toNat_setWidth_of_le (by decide)]
  simp only [bv, BitVec.toNat_ofNat, two64]
  rw [decide_eq_false (by omega)]; simp; omega

/-- One ordinary (possibly branching) step, as reachability. -/
theorem one_step {o : Oracle} {s : MachineState} {p : Nat} {i : Instr}
    (pc : At p s) (op : instr p = some i) (ne : i ≠ .ECALL)
    (st : ordinaryStep s (.base i) = some (execInstrBr s i)) :
    Reach o s (execInstrBr s i) [] := Reach.one (ord_step pc op ne st)

theorem at_jump {s : MachineState} {p k : Nat} (pc : At p s) (lt : p + k < 14346) (w : Word)
    (hw : w = BitVec.ofNat 64 (4 * k)) : At (p + k) (s.setPC (s.pc + w)) := by
  subst hw; exact at_of_pc pc lt

theorem at_step {s : MachineState} {p : Nat} (pc : At p s) (lt : p + 1 < 14346) :
    At (p + 1) (s.setPC (s.pc + 4)) := by
  have := at_of_pc (k := 1) pc lt
  simpa using this

theorem ult_bv {a b : Nat} (ha : a < W64) (hb : b < W64) :
    (bv a).ult (bv b) = decide (a < b) := by
  rw [BitVec.ult_eq_decide, bv_toNat ha, bv_toNat hb]

theorem beq_bv {a b : Nat} (ha : a < W64) (hb : b < W64) :
    (bv a == bv b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have : bv a ≠ bv b := fun e => h ((bv_inj ha hb).mp e)
    simp [this, h]

end C20C
