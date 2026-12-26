import CommitGolfCandidate.C20C.Level
set_option linter.deprecated false

/-! # C20-C. Compression calls, masks and hardened chains at `[128,192)` -/
namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp GradedParent
open GradedTwoPermutation.Checker GradedTwoPermutation.Sampling
set_option autoImplicit false
set_option maxHeartbeats 8000000

theorem mem_setReg (s : MachineState) (r : Reg) (v : Word) : (s.setReg r v).mem = s.mem := by
  cases r <;> rfl

theorem cin_of_mem {s t : MachineState} (h : t.mem = s.mem) (a : Nat) : cin t a = cin s a := by
  unfold cin readBuffer MachineState.getByte MachineState.getMem
  rw [h]

theorem nw_of_mem {s t : MachineState} (h : t.mem = s.mem) (a n : Nat) : nw t a n = nw s a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [nw_succ, nw_succ, ih]; unfold MachineState.getMem; rw [h]

/-- One compression call: input `[a, a+64)`, output `[d, d+32)`. -/
theorem compress_run {o : Oracle} {s : MachineState} {p a d : Nat} (pc : At p s)
    (code : covers p [.ECALL] = true)
    (t0 : s.getReg .x5 = 0) (kind : s.getReg .x13 = 0) (len : s.getReg .x11 = 64)
    (src : s.getReg .x10 = bv a) (dst : s.getReg .x12 = bv d)
    (ha : a % 8 = 0) (hd : d % 8 = 0) (ra : a + 64 ≤ 68719476736) (rd : d + 32 ≤ 68719476736) :
    ∃ t, Reach o s t [.compression (cin s a) (o.compression (cin s a))] ∧ At (p + 1) t ∧
      (∀ r, t.getReg r = s.getReg r) ∧ nw t d 4 = (o.compression (cin s a)).toNat ∧
      (∀ b, b % 8 = 0 → b + 8 ≤ W64 → (b + 8 ≤ d ∨ d + 32 ≤ b) → t.getMem (bv b) = s.getMem (bv b)) := by
  have op : instr p = some .ECALL := by
    have := code; simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
  refine ⟨_, Reach.one (compress_step pc op t0 kind len src dst ha hd ra rd), ?_, ?_, ?_, ?_⟩
  · have := at_next pc (instr_lt op)
    unfold At C19B.At at *
    rw [wb_pc]
    exact this
  · intro r; exact wb_reg _ _ _ r
  · exact wb_nw4 s d _ hd (by omega)
  · intro b al hb out
    exact wb_frame (bits := 256) s d b _ al hb (by norm_num; omega) (by norm_num; omega)

theorem nw_split (s : MachineState) (a : Nat) : nw s a 8 = nw s a 4 + 2 ^ 256 * nw s (a + 32) 4 := by
  simp only [nw, show a + 8 + 8 + 8 + 8 = a + 32 by ring]
  ring

/-- Mask word 2 (`bits [128..192)`) of a 256-bit value to its low `r` bits (`r ≤ 64`). -/
def maskW2 (X r : Nat) : Nat :=
  X % 2 ^ 128 + 2 ^ 128 * (X / 2 ^ 128 % 2 ^ r) + 2 ^ 192 * (X / 2 ^ 192 % 2 ^ 64)

/-- Word 2 (`bits [128..192)`) of a 256-bit value fits in `r` bits (`(swapW23 v).toNat < 2^(192+r)`). -/
def w2Bound (X r : Nat) : Prop := X < 2 ^ 256 ∧ X / 2 ^ 128 % 2 ^ 64 < 2 ^ r

theorem w2Bound_mono {X r r' : Nat} (h : w2Bound X r) (le : r ≤ r') : w2Bound X r' :=
  ⟨h.1, lt_of_lt_of_le h.2 (Nat.pow_le_pow_right (by norm_num) le)⟩

theorem maskW2_combine (w0 w1 w2 w3 r : Nat) (h0 : w0 < 2 ^ 64) (h1 : w1 < 2 ^ 64)
    (h2 : w2 < 2 ^ 64) (h3 : w3 < 2 ^ 64) (hr : r ≤ 64) :
    maskW2 (w0 + 2 ^ 64 * w1 + 2 ^ 128 * w2 + 2 ^ 192 * w3) r =
      w0 + 2 ^ 64 * w1 + 2 ^ 128 * (w2 % 2 ^ r) + 2 ^ 192 * w3 := by
  have L128 : w0 + 2 ^ 64 * w1 < 2 ^ 128 := by
    have : 2 ^ 64 * w1 ≤ 2 ^ 64 * (2 ^ 64 - 1) := Nat.mul_le_mul_left _ (by omega)
    norm_num at *; omega
  have L192 : w0 + 2 ^ 64 * w1 + 2 ^ 128 * w2 < 2 ^ 192 := by
    have : 2 ^ 128 * w2 ≤ 2 ^ 128 * (2 ^ 64 - 1) := Nat.mul_le_mul_left _ (by omega)
    norm_num at *; omega
  have e1 : (w0 + 2 ^ 64 * w1 + 2 ^ 128 * w2 + 2 ^ 192 * w3) % 2 ^ 128 = w0 + 2 ^ 64 * w1 := by
    rw [show w0 + 2 ^ 64 * w1 + 2 ^ 128 * w2 + 2 ^ 192 * w3 =
      (w0 + 2 ^ 64 * w1) + 2 ^ 128 * (w2 + 2 ^ 64 * w3) by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt L128]
  have e2 : (w0 + 2 ^ 64 * w1 + 2 ^ 128 * w2 + 2 ^ 192 * w3) / 2 ^ 128 % 2 ^ r = w2 % 2 ^ r := by
    rw [show w0 + 2 ^ 64 * w1 + 2 ^ 128 * w2 + 2 ^ 192 * w3 =
      2 ^ 128 * (w2 + 2 ^ 64 * w3) + (w0 + 2 ^ 64 * w1) by ring,
      Nat.mul_add_div (by positivity), Nat.div_eq_of_lt L128, Nat.add_zero]
    have dvd : 2 ^ r ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hr
    obtain ⟨q, hq⟩ := dvd
    rw [hq, show w2 + 2 ^ r * q * w3 = w2 + 2 ^ r * (q * w3) by ring, Nat.add_mul_mod_self_left]
  have e3 : (w0 + 2 ^ 64 * w1 + 2 ^ 128 * w2 + 2 ^ 192 * w3) / 2 ^ 192 % 2 ^ 64 = w3 := by
    rw [show w0 + 2 ^ 64 * w1 + 2 ^ 128 * w2 + 2 ^ 192 * w3 =
      2 ^ 192 * w3 + (w0 + 2 ^ 64 * w1 + 2 ^ 128 * w2) by ring,
      Nat.mul_add_div (by positivity), Nat.div_eq_of_lt L192, Nat.add_zero, Nat.mod_eq_of_lt h3]
  unfold maskW2
  rw [e1, e2, e3]

theorem w2Bound_maskW2 (X r : Nat) (hr : r ≤ 64) : w2Bound (maskW2 X r) r := by
  unfold maskW2 w2Bound
  have a0 : X % 2 ^ 128 < 2 ^ 128 := Nat.mod_lt _ (by positivity)
  have a2 : X / 2 ^ 128 % 2 ^ r < 2 ^ r := Nat.mod_lt _ (by positivity)
  have a2' : X / 2 ^ 128 % 2 ^ r < 2 ^ 64 := lt_of_lt_of_le a2 (Nat.pow_le_pow_right (by norm_num) hr)
  have a3 : X / 2 ^ 192 % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  constructor
  · have h1 : 2 ^ 128 * (X / 2 ^ 128 % 2 ^ r) ≤ 2 ^ 128 * (2 ^ 64 - 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : 2 ^ 192 * (X / 2 ^ 192 % 2 ^ 64) ≤ 2 ^ 192 * (2 ^ 64 - 1) := Nat.mul_le_mul_left _ (by omega)
    norm_num at *; omega
  · rw [show X % 2 ^ 128 + 2 ^ 128 * (X / 2 ^ 128 % 2 ^ r) + 2 ^ 192 * (X / 2 ^ 192 % 2 ^ 64) =
      2 ^ 128 * (X / 2 ^ 128 % 2 ^ r + 2 ^ 64 * (X / 2 ^ 192 % 2 ^ 64)) + X % 2 ^ 128 by ring,
      Nat.mul_add_div (by positivity), Nat.div_eq_of_lt a0, Nat.add_zero,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a2']
    exact a2

theorem w2Bound_nw4 (s : MachineState) (a r : Nat) :
    w2Bound (nw s a 4) r ↔ (s.getMem (bv (a + 16))).toNat < 2 ^ r := by
  have hlt : nw s a 4 < 2 ^ 256 := by simpa using nw_lt s a 4
  have h0 := (s.getMem (bv a)).isLt
  have h1 := (s.getMem (bv (a + 8))).isLt
  have h2 := (s.getMem (bv (a + 16))).isLt
  have L128 : (s.getMem (bv a)).toNat + 2 ^ 64 * (s.getMem (bv (a + 8))).toNat < 2 ^ 128 := by
    have : 2 ^ 64 * (s.getMem (bv (a + 8))).toNat ≤ 2 ^ 64 * (2 ^ 64 - 1) := Nat.mul_le_mul_left _ (by omega)
    norm_num at *; omega
  have w2eq : nw s a 4 / 2 ^ 128 % 2 ^ 64 = (s.getMem (bv (a + 16))).toNat := by
    rw [nw_four, show (s.getMem (bv a)).toNat + 2 ^ 64 * (s.getMem (bv (a + 8))).toNat +
      2 ^ 128 * (s.getMem (bv (a + 16))).toNat + 2 ^ 192 * (s.getMem (bv (a + 24))).toNat =
      2 ^ 128 * ((s.getMem (bv (a + 16))).toNat + 2 ^ 64 * (s.getMem (bv (a + 24))).toNat) +
      ((s.getMem (bv a)).toNat + 2 ^ 64 * (s.getMem (bv (a + 8))).toNat) by ring,
      Nat.mul_add_div (by positivity), Nat.div_eq_of_lt L128, Nat.add_zero,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
  unfold w2Bound
  rw [w2eq]
  exact ⟨fun h => h.2, fun h => ⟨hlt, h⟩⟩

/-- The width mask on word 2 (`144(x0)`) of `[128,160)`. -/
theorem mask_run {o : Oracle} {s : MachineState} {p mk : Nat} (pc : At p s)
    (code : covers p (maskc mk) = true) (hmk : mk < 64) :
    Reach o s (seq s (maskc mk)) [] ∧ At (p + 4) (seq s (maskc mk)) ∧
      nw (seq s (maskc mk)) 128 4 = maskW2 (nw s 128 4) (64 - mk) ∧
      (∀ q, q ≠ .x1 → (seq s (maskc mk)).getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → a ≠ 144 → (seq s (maskc mk)).getMem (bv a) = s.getMem (bv a)) := by
  have e_k : (BitVec.ofNat 6 mk).toNat = mk := by rw [BitVec.toNat_ofNat]; omega
  have ok : linearOK s (maskc mk) := by sym [maskc, getReg_x0', e_k]
  obtain ⟨R, A⟩ := straight (o := o) pc code ok
  refine ⟨R, A, ?_, ?_, ?_⟩
  · have w0 : (seq s (maskc mk)).getMem (bv 128) = s.getMem (bv 128) := by sym [maskc, getReg_x0', e_k]
    have w1 : (seq s (maskc mk)).getMem (bv 136) = s.getMem (bv 136) := by sym [maskc, getReg_x0', e_k]
    have w2 : (seq s (maskc mk)).getMem (bv 144) = (s.getMem (bv 144) <<< mk) >>> mk := by
      sym [maskc, getReg_x0', e_k]
    have w3 : (seq s (maskc mk)).getMem (bv 152) = s.getMem (bv 152) := by sym [maskc, getReg_x0', e_k]
    rw [nw_four, nw_four, w0, w1, w2, w3, mask_toNat _ _ hmk,
      maskW2_combine _ _ _ _ _ (s.getMem _).isLt (s.getMem _).isLt (s.getMem _).isLt (s.getMem _).isLt (by omega)]
  · intro q h1
    have h1' := Ne.symm h1
    sym [maskc, h1, h1']
  · intro a al ha ne
    sym [maskc, getReg_x0', e_k]

/-- The non-hardened tail: one compression of `[0,64)` into `[128,160)`, then the mask. -/
def tailN (mk : Nat) : List Instr := [.ADDI .x10 .x0 0, .ADDI .x12 .x0 128, .ECALL] ++ maskc mk

theorem tailN_run {o : Oracle} {s : MachineState} {p mk : Nat} (pc : At p s)
    (code : covers p (tailN mk) = true) (hmk : mk < 64)
    (r5 : s.getReg .x5 = 0) (r11 : s.getReg .x11 = 64) (r13 : s.getReg .x13 = 0) :
    ∃ t, Reach o s t [.compression (cin s 0) (o.compression (cin s 0))] ∧ At (p + 7) t ∧
      nw t 128 4 = maskW2 (o.compression (cin s 0)).toNat (64 - mk) ∧
      t.getReg .x10 = 0 ∧ t.getReg .x12 = bv 128 ∧
      (∀ q, q ≠ .x1 → q ≠ .x10 → q ≠ .x12 → t.getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → (a + 8 ≤ 128 ∨ 160 ≤ a) → t.getMem (bv a) = s.getMem (bv a)) := by
  unfold tailN at code
  obtain ⟨c1, c3⟩ := (covers_append _ _ _).mp code
  obtain ⟨c1, c2⟩ := (covers_append (l := [.ADDI .x10 .x0 0, .ADDI .x12 .x0 128]) (r := [.ECALL]) _).mp c1
  simp only [List.length_cons, List.length_nil, Nat.zero_add] at c2 c3
  have ok : linearOK s [.ADDI .x10 .x0 0, .ADDI .x12 .x0 128] := by sym [getReg_x0']
  obtain ⟨R1, A1⟩ := straight (o := o) pc c1 ok
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = seq s [.ADDI .x10 .x0 0, .ADDI .x12 .x0 128] := ⟨_, rfl⟩
  rw [← hs1] at R1 A1
  have m1 : s1.mem = s.mem := by
    rw [hs1]; simp only [seq, List.foldl, execInstrBr, mem_setReg]; rfl
  have g1 : ∀ q, q ≠ .x10 → q ≠ .x12 → s1.getReg q = s.getReg q := by
    intro q h10 h12
    have h10' := Ne.symm h10
    have h12' := Ne.symm h12
    rw [hs1]; sym [h10, h12, h10', h12']
  have x10v : s1.getReg .x10 = bv 0 := by rw [hs1]; sym [getReg_x0']
  have x12v : s1.getReg .x12 = bv 128 := by rw [hs1]; sym [getReg_x0']
  obtain ⟨s2, R2, A2, G2, N2, M2⟩ := compress_run (o := o) A1 c2
    (by rw [g1 _ (by decide) (by decide)]; exact r5) (by rw [g1 _ (by decide) (by decide)]; exact r13)
    (by rw [g1 _ (by decide) (by decide)]; exact r11) x10v x12v (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have key : cin s1 0 = cin s 0 := cin_of_mem m1 0
  rw [key] at R2 N2
  obtain ⟨R3, A3, N3, G3, M3⟩ := mask_run (o := o) A2 c3 hmk
  refine ⟨_, (R1.trans R2).trans R3, by simpa using A3, ?_, ?_, ?_, ?_, ?_⟩
  · rw [N3, N2]
  · rw [G3 _ (by decide), G2]; exact x10v
  · rw [G3 _ (by decide), G2]; exact x12v
  · intro q h1 h10 h12
    rw [G3 q h1, G2, g1 q h10 h12]
  · intro a al ha out
    rw [M3 a al ha (by omega), M2 a al ha (by omega)]
    unfold MachineState.getMem; rw [m1]

end C20C
