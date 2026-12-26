import CommitGolfCandidate.C20C.Tail
set_option linter.deprecated false

/-! # C20-C. Arithmetic, halfword-store and permutation helpers for the record prologue -/
namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false

theorem bv_mul (a b : Nat) : bv a * bv b = bv (a * b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [bv, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [← Nat.mul_mod]

theorem bv_shr {a : Nat} (k : Nat) (h : a < W64) : bv a >>> k = bv (a / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv_toNat h, bv_toNat (lt_of_le_of_lt (Nat.div_le_self a _) h),
    Nat.shiftRight_eq_div_pow]

theorem bv_and1 {a : Nat} (h : a < W64) : bv a &&& bv 1 = bv (a % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv_toNat h, bv_toNat (by norm_num), bv_toNat (by omega)]
  exact Nat.and_one_is_mod a

theorem bv_xor1 {b : Nat} (h : b < 2) : bv b ^^^ bv 1 = bv (1 - b) := by
  obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
  all_goals decide

theorem trunc16_mod (x : Nat) (h : x < W64) : ((bv x).truncate 16).toNat = x % 2 ^ 16 := by
  simp only [BitVec.truncate, BitVec.toNat_setWidth, bv_toNat h]

theorem getMem_setHalfword_ne (s : MachineState) {x b : Nat} (h : BitVec 16) (hx : x % 2 = 0)
    (hxw : x + 2 ≤ W64) (alb : b % 8 = 0) (hb : b + 8 ≤ W64) (ne : b + 8 ≤ x ∨ x + 2 ≤ b) :
    (s.setHalfword (bv x) h).getMem (bv b) = s.getMem (bv b) := by
  unfold MachineState.setHalfword
  rw [C19B.align_ofNat (by omega)]
  exact getMem_setMem_bv_ne s _ (by omega) (by omega) (by omega)

theorem getMem_setHalfword_hi (s : MachineState) {x b : Nat} (h : BitVec 16) (hx : x = b + 6)
    (alb : b % 8 = 0) (hb : b + 8 ≤ W64) :
    (s.setHalfword (bv x) h).getMem (bv b) = replaceHalfword (s.getMem (bv b)) 3 h := by
  subst hx
  rw [getMem_setHalfword_top s h alb hb alb hb, if_pos rfl]

/-- One forward permutation call: input `[a, a+200)`, output `[d, d+200)`. -/
theorem permute_run {o : Oracle} {s : MachineState} {p a d : Nat} (pc : At p s)
    (code : covers p [.ECALL] = true)
    (t0 : s.getReg .x5 = 0) (kind : s.getReg .x13 = 1) (len : s.getReg .x11 = 200)
    (src : s.getReg .x10 = bv a) (dst : s.getReg .x12 = bv d)
    (ha : a % 8 = 0) (hd : d % 8 = 0) (ra : a + 200 ≤ 68719476736) (rd : d + 200 ≤ 68719476736) :
    ∃ t, Reach o s t [.permutation (pin s a) (o.permutation (pin s a))] ∧ At (p + 1) t ∧
      (∀ r, t.getReg r = s.getReg r) ∧
      (∀ j, j < 25 → (t.getMem (bv (d + 8 * j))).toNat = (o.permutation (pin s a)).toNat / 2 ^ (64 * j) % 2 ^ 64) ∧
      (∀ b, b % 8 = 0 → b + 8 ≤ W64 → (b + 8 ≤ d ∨ d + 200 ≤ b) → t.getMem (bv b) = s.getMem (bv b)) := by
  have op : instr p = some .ECALL := by
    have := code; simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
  refine ⟨_, Reach.one (permute_step pc op t0 kind len src dst ha hd ra rd), ?_, ?_, ?_, ?_⟩
  · have := at_next pc (instr_lt op)
    unfold At C19B.At at *
    rw [wb_pc]
    exact this
  · intro r; exact wb_reg _ _ _ r
  · intro j hj
    exact wb_word (bits := 1600) s d j _ hd (by norm_num; omega) (by norm_num; omega)
  · intro b al hb out
    exact wb_frame (bits := 1600) s d b _ al hb (by norm_num; omega) (by norm_num; omega)

theorem xor_low (x m : Nat) (hm : m < 2 ^ 64) :
    x ^^^ m = (x % 2 ^ 64 ^^^ m) + 2 ^ 64 * (x / 2 ^ 64) := by
  have d := Nat.div_add_mod (x ^^^ m) (2 ^ 64)
  rw [Nat.xor_div_two_pow, Nat.xor_mod_two_pow, Nat.div_eq_of_lt hm, Nat.xor_zero,
    Nat.mod_eq_of_lt hm] at d
  omega

end C20C
