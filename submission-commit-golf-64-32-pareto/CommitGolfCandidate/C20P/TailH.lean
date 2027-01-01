import CommitGolfCandidate.C20P.Tail

/-! # C20-P. Honest scan tail: the computed length `x25` and the passing branch. -/
namespace C20P
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

theorem bv_sub2 {a b : Nat} (hb : b ≤ a) (ha : a < W64) : bv a - bv b = bv (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, bv, BitVec.toNat_ofNat, two64]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 18446744073709551616)]
  omega

theorem tailA_x1 {s : MachineState} {n f g : Nat}
    (x16 : s.getReg .x16 = bv n) (x26 : s.getReg .x26 = bv f) (x6 : s.getReg .x6 = bv g) :
    (seq s tailA).getReg .x1 = bv (392 * n + 24 * f + 8 * g) := by
  sym [tailA, x16, x26, x6, getReg_x0', BitVec.zero_add]
  simp only [mul_bv, shl_bv, bv_add]
  congr 1; ring

theorem tailB_sym (s : MachineState) :
    (seq s tailB).getReg .x25 = s.getReg .x1 +
      ((s.getReg .x16 * (0#64 + BitVec.signExtend 64 (572 : BitVec 12)) +
        (s.getReg .x26 - s.getReg .x6) * (0#64 + BitVec.signExtend 64 (46 : BitVec 12)) -
        s.getReg .x27 * (0#64 + BitVec.signExtend 64 (8 : BitVec 12)) +
        BitVec.signExtend 64 (7 : BitVec 12)) >>> (3 : Nat)) := by
  sym [tailB, getReg_x0']

theorem tailB_x25 (s : MachineState) {X n f g l : Nat}
    (x1 : s.getReg .x1 = bv X) (x16 : s.getReg .x16 = bv n) (x26 : s.getReg .x26 = bv f)
    (x6 : s.getReg .x6 = bv g) (x27 : s.getReg .x27 = bv l) (hg : g ≤ f)
    (hl : 8 * l ≤ 572 * n + 46 * (f - g)) (bn : n < 2 ^ 30) (bf : f < 2 ^ 30) :
    (seq s tailB).getReg .x25 = bv (X + (572 * n + 46 * (f - g) - 8 * l + 7) / 8) := by
  have c572 : (0#64 + BitVec.signExtend 64 (572 : BitVec 12)) = bv 572 := by decide
  have c46 : (0#64 + BitVec.signExtend 64 (46 : BitVec 12)) = bv 46 := by decide
  have c8 : (0#64 + BitVec.signExtend 64 (8 : BitVec 12)) = bv 8 := by decide
  have c7 : BitVec.signExtend 64 (7 : BitVec 12) = bv 7 := by decide
  rw [tailB_sym, x1, x16, x26, x6, x27, c572, c46, c8, c7, bv_sub2 hg (by omega),
    mul_bv, mul_bv, mul_bv, bv_add, bv_sub2 (by omega) (by omega), bv_add,
    srl_bv _ _ (by omega), bv_add]
  congr 2; omega

/-- The honest length branch: when `x17` holds the formula length, the tail passes to pc 4396. -/
theorem tail_pass {o : Oracle} {s : MachineState} {B n f g l : Nat} (pc : At 4371 s)
    (x16 : s.getReg .x16 = bv n) (x26 : s.getReg .x26 = bv f) (x6 : s.getReg .x6 = bv g)
    (x15 : s.getReg .x15 = bv B) (x27 : s.getReg .x27 = bv l)
    (x17 : s.getReg .x17 = bv (392 * n + 24 * f + 8 * g + (572 * n + 46 * (f - g) - 8 * l + 7) / 8))
    (hg : g ≤ f) (hl : 8 * l ≤ 572 * n + 46 * (f - g)) (bn : n < 2 ^ 30) (bf : f < 2 ^ 30) :
    ∃ t, Reach o s t [] ∧ At 4396 t ∧ t.mem = s.mem ∧
      t.getReg .x22 = bv (B + 392 * n + 24 * f + 8 * g) ∧ t.getReg .x23 = 0 ∧ t.getReg .x5 = 0 ∧
      (∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x3 → q ≠ .x22 → q ≠ .x23 → q ≠ .x24 → q ≠ .x25 → q ≠ .x5 →
        t.getReg q = s.getReg q) := by
  obtain ⟨rA, aA, vA, kA, mA⟩ := tailA_run (o := o) pc x16 x26 x6 x15
  obtain ⟨rB, aB, kB, mB⟩ := tailB_run (o := o) aA
  have a1 := tailA_x1 (s := s) x16 x26 x6
  have e25 := tailB_x25 (seq s tailA) a1 ((kA _ (by decide) (by decide) (by decide)).trans x16)
    ((kA _ (by decide) (by decide) (by decide)).trans x26) ((kA _ (by decide) (by decide) (by decide)).trans x6)
    ((kA _ (by decide) (by decide) (by decide)).trans x27) hg hl bn bf
  set u := seq (seq s tailA) tailB with hu
  have rb := one_step (o := o) (i := .BEQ .x25 .x17 8) aB i4391 (by simp) rfl
  have e : u.getReg .x25 = u.getReg .x17 := by
    rw [e25, kB _ (by decide) (by decide) (by decide), kA _ (by decide) (by decide) (by decide), x17]
  have ex : execInstrBr u (.BEQ .x25 .x17 8) = u.setPC (u.pc + signExtend13 8) := by
    simp only [execInstrBr, e, beq_self_eq_true, ↓reduceIte]
  rw [ex] at rb
  have a2 : At 4393 (u.setPC (u.pc + signExtend13 8)) :=
    at_jump (p := 4391) (k := 2) aB (by omega) _ (by decide)
  obtain ⟨rC, aC, c23, c5, kC, mC⟩ := tailC_run (o := o) a2
  refine ⟨_, rA.trans (rB.trans (rb.trans rC)), aC, ?_, ?_, c23, c5, ?_⟩
  · rw [mC, mem_setPC, mB, mA]
  · rw [kC _ (by decide) (by decide) (by decide), MachineState.getReg_setPC,
      kB _ (by decide) (by decide) (by decide), vA]
  · intro q h1 h2 h3 h22 h23 h24 h25 h5
    rw [kC q h23 h24 h5, MachineState.getReg_setPC, kB q h2 h3 h25, kA q h1 h2 h22]

end C20P
