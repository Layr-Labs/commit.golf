import CommitGolfCandidate.C20C.Levels16
set_option linter.deprecated false

/-! # C20-C. Branches and jumps -/
namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false

theorem beq_ok (s : MachineState) (a b : Reg) (k : BitVec 13) :
    ordinaryStep s (.base (.BEQ a b k)) = some (execInstrBr s (.BEQ a b k)) := by
  simp [ordinaryStep, memoryArgumentsValid, memAccess]

theorem bne_ok (s : MachineState) (a b : Reg) (k : BitVec 13) :
    ordinaryStep s (.base (.BNE a b k)) = some (execInstrBr s (.BNE a b k)) := by
  simp [ordinaryStep, memoryArgumentsValid, memAccess]

theorem bltu_ok (s : MachineState) (a b : Reg) (k : BitVec 13) :
    ordinaryStep s (.base (.BLTU a b k)) = some (execInstrBr s (.BLTU a b k)) := by
  simp [ordinaryStep, memoryArgumentsValid, memAccess]

theorem jal_ok (s : MachineState) (k : BitVec 21) :
    ordinaryStep s (.base (.JAL .x0 k)) = some (execInstrBr s (.JAL .x0 k)) := by
  simp [ordinaryStep, memoryArgumentsValid, memAccess]

/-- A control transfer that only moves the pc. -/
theorem flow {o : Oracle} {s : MachineState} {p q : Nat} {i : Instr} (pc : At p s)
    (op : instr p = some i) (ne : i ≠ .ECALL)
    (st : ordinaryStep s (.base i) = some (execInstrBr s i)) {w : Word}
    (ex : execInstrBr s i = s.setPC (s.pc + w)) (hw : (s.pc + w).toNat = 4096 + 4 * q) :
    ∃ t, Reach o s t [] ∧ At q t ∧ (∀ r, t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) ∧
      (∀ a, t.getByte a = s.getByte a) :=
  ⟨s.setPC (s.pc + w), by rw [← ex]; exact one_step pc op ne st, by unfold At C19B.At; exact hw,
    fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem fwd {s : MachineState} {p : Nat} (pc : At p s) (k : Nat) (hk : p + k < 14344) :
    (s.pc + bv (4 * k)).toNat = 4096 + 4 * (p + k) := by
  unfold At C19B.At at pc
  rw [BitVec.toNat_add, pc, bv_toNat (by omega), two64]; omega

theorem bwd {s : MachineState} {p : Nat} (pc : At p s) (d : Nat) (h0 : 0 < d) (hd : d ≤ p) (hp : p < 14344) :
    (s.pc + bv (18446744073709551616 - 4 * d)).toNat = 4096 + 4 * (p - d) := by
  unfold At C19B.At at pc
  rw [BitVec.toNat_add, pc, bv_toNat (by omega), two64]; omega

theorem se21 (n : Nat) (h : n < 1048576) : signExtend21 (BitVec.ofNat 21 n) = bv n := by
  apply BitVec.eq_of_toNat_eq
  rw [signExtend21, BitVec.toNat_signExtend, BitVec.msb_eq_decide,
    BitVec.toNat_setWidth_of_le (by decide)]
  simp only [bv, BitVec.toNat_ofNat, two64]
  rw [decide_eq_false (by omega)]; simp; omega

theorem se21_neg (d : Nat) (h1 : 0 < d) (h2 : d ≤ 1048576) :
    signExtend21 (BitVec.ofNat 21 (2097152 - d)) = bv (18446744073709551616 - d) := by
  apply BitVec.eq_of_toNat_eq
  rw [signExtend21, BitVec.toNat_signExtend, BitVec.msb_eq_decide,
    BitVec.toNat_setWidth_of_le (by decide)]
  simp only [bv, BitVec.toNat_ofNat, two64]
  rw [decide_eq_true (by omega)]; simp; omega

theorem jal_to {o : Oracle} {s : MachineState} {p : Nat} (q : Nat) (pc : At p s)
    (op : instr p = some (.JAL .x0 (BitVec.ofNat 21 (4 * (q - p))))) (hpq : p < q) (hq : q < 14344) :
    ∃ t, Reach o s t [] ∧ At q t ∧ (∀ r, t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) ∧
      (∀ a, t.getByte a = s.getByte a) := by
  refine flow (o := o) (q := q) pc op (fun h => by cases h) (jal_ok _ _) (w := bv (4 * (q - p))) ?_ ?_
  · show s.setPC (s.pc + signExtend21 _) = _
    rw [se21 _ (by omega)]
  · rw [fwd pc _ (by omega)]; congr 1; omega

theorem jal_back {o : Oracle} {s : MachineState} {p : Nat} (q : Nat) (pc : At p s)
    (op : instr p = some (.JAL .x0 (BitVec.ofNat 21 (2097152 - 4 * (p - q))))) (hqp : q < p) (hp : p < 14344) :
    ∃ t, Reach o s t [] ∧ At q t ∧ (∀ r, t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) ∧
      (∀ a, t.getByte a = s.getByte a) := by
  refine flow (o := o) (q := q) pc op (fun h => by cases h) (jal_ok _ _)
    (w := bv (18446744073709551616 - 4 * (p - q))) ?_ ?_
  · show s.setPC (s.pc + signExtend21 _) = _
    rw [se21_neg _ (by omega) (by omega)]
  · rw [bwd pc _ (by omega) (by omega) hp]; congr 1; omega

/-- A conditional branch on equality. -/
theorem beq_to {o : Oracle} {s : MachineState} {p : Nat} {a b : Reg} (k : Nat) (pc : At p s)
    (op : instr p = some (.BEQ a b (BitVec.ofNat 13 (4 * k)))) (hk : 0 < k) (hk' : 4 * k < 4096)
    (hq : p + k < 14344) :
    ∃ t, Reach o s t [] ∧ At (if s.getReg a = s.getReg b then p + k else p + 1) t ∧
      (∀ r, t.getReg r = s.getReg r) ∧ (∀ x, t.getMem x = s.getMem x) ∧ (∀ x, t.getByte x = s.getByte x) := by
  by_cases e : s.getReg a = s.getReg b
  · rw [if_pos e]
    refine flow (o := o) pc op (fun h => by cases h) (beq_ok _ _ _ _) (w := bv (4 * k)) ?_ (fwd pc k hq)
    simp only [execInstrBr, e, beq_self_eq_true, ite_true, se13 _ hk']
  · rw [if_neg e]
    refine flow (o := o) pc op (fun h => by cases h) (beq_ok _ _ _ _) (w := bv (4 * 1)) ?_ (fwd pc 1 (by omega))
    simp only [execInstrBr, beq_iff_eq, e, ite_false]; rfl

end C20C
