import CommitGolfCandidate.C20C.Prologue
set_option linter.deprecated false

/-! # C20-C. The composed graft record prologue (4398 → 300 … 343 → 4438)

Two permutation rows: `P1 = mem[v, v+200)` and `P2 = mem[4184, 4384)` with
`P2 = ptr ‖ salt ‖ P(P1)[112..200) ‖ v[168..256)`, `ptr = 4152 + 256 i`; the digest is the low
32 bytes of `P(P2)` at 4096. Only `[4096, 4384)` is written. -/
namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open GradedTwoPermutation.Checker GradedTwoPermutation.Sampling
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048

private theorem jmp_to {o : Oracle} {s : MachineState} {p q : Nat} {k : BitVec 21}
    (pc : At p s) (op : instr p = some (.JAL .x0 k))
    (dest : bv (4096 + 4 * p) + signExtend21 k = bv (4096 + 4 * q))
    (hp : 4096 + 4 * p < W64) (hq : 4096 + 4 * q < W64) :
    ∃ t, Reach o s t [] ∧ At q t ∧ (∀ r, t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have st := one_step (o := o) pc op (by intro h; cases h) (pjal_ok s k)
  have hpc : s.pc = bv (4096 + 4 * p) := by
    apply BitVec.eq_of_toNat_eq; rw [pc, bv_toNat hp]
  have j : execInstrBr s (.JAL .x0 k) = s.setPC (bv (4096 + 4 * q)) := by
    show s.setPC (s.pc + signExtend21 k) = _; rw [hpc, dest]
  rw [j] at st
  have Aq : At q (s.setPC (bv (4096 + 4 * q))) := by
    unfold At C19B.At; change (bv (4096 + 4 * q)).toNat = _; exact bv_toNat hq
  exact ⟨s.setPC (bv (4096 + 4 * q)), st, Aq, fun _ => MachineState.getReg_setPC, fun _ => MachineState.getMem_setPC⟩

/-- The second permutation input as a number. -/
def g2N (I S R1 Vt : Nat) : Nat := (4152 + 256 * I) + 2 ^ 64 * S + 2 ^ 192 * (R1 / 2 ^ 896) + 2 ^ 896 * Vt

theorem prologue_run {o : Oracle} {s : MachineState} {X v A Q I : Nat} (pc : At 4398 s)
    (r18 : s.getReg .x18 = bv X) (r14 : s.getReg .x14 = bv v) (r15 : s.getReg .x15 = bv A)
    (r22 : s.getReg .x22 = bv (8 * (Q / 64))) (r23 : s.getReg .x23 = bv (Q % 64))
    (r5 : s.getReg .x5 = 0) (mI : s.getMem (bv X) = bv I) (hI : I < 2 ^ 24)
    (alX : X % 8 = 0) (hX : X + 8 ≤ 68719476736)
    (alv : v % 8 = 0) (lov : 4384 ≤ v) (hv : v + 256 ≤ 68719476736)
    (alA : A % 8 = 0) (hA : A + 16 ≤ 68719476736) (hvA : v + 256 ≤ A) :
    ∃ (t : MachineState) (L : List PublicRow) (P1 P2 : Block),
      Reach o s t L ∧ At 4438 t ∧
      PublicRow.permutation P1 (o.permutation P1) ∈ L ∧
      PublicRow.permutation P2 (o.permutation P2) ∈ L ∧
      P1.toNat = nw s v 25 ∧
      P2.toNat = g2N I ((s.getMem (bv A)).toNat + 2 ^ 64 * (s.getMem (bv (A + 8))).toNat)
        (o.permutation P1).toNat (nw s (v + 168) 11) ∧
      nw t 4096 4 = (o.permutation P2).toNat % 2 ^ 256 ∧
      t.getReg .x19 = bv I ∧ t.getReg .x26 = bv 4096 ∧
      t.getReg .x15 = bv (A + 16) ∧ t.getReg .x22 = bv (8 * (Q / 64)) ∧
      t.getReg .x23 = bv (Q % 64) ∧ t.getReg .x11 = bv 64 ∧ t.getReg .x13 = bv 0 ∧
      (∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x3 → q ≠ .x4 → q ≠ .x10 → q ≠ .x11 → q ≠ .x12 → q ≠ .x13 →
        q ≠ .x15 → q ≠ .x19 → q ≠ .x26 → t.getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → (a + 8 ≤ 4096 ∨ 4384 ≤ a) →
        t.getMem (bv a) = s.getMem (bv a)) := by
  -- 4398: LD x19, 0(x18)
  obtain ⟨R0, A0, y19, G0, M0⟩ := pEntry_run (o := o) pc r18 mI alX hX
  obtain ⟨s0, hs0⟩ : ∃ s0, s0 = seq s pEntry := ⟨_, rfl⟩
  rw [← hs0] at R0 A0 y19 G0 M0
  -- 4399: JAL -> 300
  obtain ⟨s1, R1, A1, G1, M1⟩ := jmp_to (o := o) (p := 4399) (q := 300) A0 pEntryJmp_code
    (by decide +kernel) (by decide) (by decide)
  have mem1 : s1.mem = s.mem := funext fun k => by
    change s1.getMem k = s.getMem k; rw [M1]; unfold MachineState.getMem; rw [M0]
  have gr1 : ∀ q, q ≠ .x19 → s1.getReg q = s.getReg q := fun q h => by rw [G1, G0 q h]
  have y19' : s1.getReg .x19 = bv I := by rw [G1]; exact y19
  -- 300..304
  obtain ⟨R2, A2, ⟨a4, a10, a11, a12, a13⟩, G2, M2⟩ := gA_run (o := o) A1 gA_code
    (by rw [gr1 _ (by decide)]; exact r14)
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = seq s1 gA := ⟨_, rfl⟩
  rw [← hs2] at R2 A2 a4 a10 a11 a12 a13 G2 M2
  have mem2 : s2.mem = s.mem := M2.trans mem1
  -- 305: R1 = P(v[0..200)) -> 4096
  obtain ⟨s3, R3, A3, G3, W3, M3⟩ := permute_run (o := o) A2 gE1_code
    (by rw [G2 _ (by decide) (by decide) (by decide) (by decide) (by decide), gr1 _ (by decide)]; exact r5)
    a13 a11 a10 a12 alv (by norm_num) (by omega) (by norm_num)
  have pin1 : pin s2 v = pin s v := by
    unfold pin readBuffer MachineState.getByte MachineState.getMem; rw [mem2]
  rw [pin1] at R3 W3
  set P1 := pin s v with hP1
  have gr3 : ∀ q, q ≠ .x4 → q ≠ .x10 → q ≠ .x11 → q ≠ .x12 → q ≠ .x13 → q ≠ .x19 →
      s3.getReg q = s.getReg q := fun q h4 h10 h11 h12 h13 h19 => by
    rw [G3, G2 q h4 h10 h11 h12 h13, gr1 q h19]
  have back3 : ∀ a, a % 8 = 0 → a + 8 ≤ W64 → (a + 8 ≤ 4096 ∨ 4296 ≤ a) →
      s3.getMem (bv a) = s.getMem (bv a) := fun a al ha out => by
    rw [M3 a al ha out]; unfold MachineState.getMem; rw [mem2]
  -- 306..314: pointer and salt
  obtain ⟨R4, A4, ⟨b15, b4184, b4192, b4200⟩, G4, M4⟩ := gB_run (o := o) A3 gB_code
    (by rw [G3]; exact a4)
    (by rw [gr3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r15)
    (by rw [G3, G2 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact y19')
    hI alA hA (by omega)
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = seq s3 gB := ⟨_, rfl⟩
  rw [← hs4] at R4 A4 b15 b4184 b4192 b4200 G4 M4
  rw [back3 _ alA (by omega) (by omega)] at b4192
  rw [back3 _ (by omega) (by omega) (by omega)] at b4200
  have r4_4 : s4.getReg .x4 = bv 4096 := by rw [G4 _ (by decide) (by decide), G3]; exact a4
  have r14_4 : s4.getReg .x14 = bv v := by
    rw [G4 _ (by decide) (by decide), gr3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact r14
  -- 315..336: copy v[168..256) -> [4296, 4384)
  obtain ⟨s5, R5, A5, P5, G5, M5⟩ := gCopy_run (o := o) alv lov hv 11 s4 315 (by norm_num) A4 gCopy_code
    r14_4 r4_4
  have r4_5 : s5.getReg .x4 = bv 4096 := by rw [G5 _ (by decide)]; exact r4_4
  -- 337..338
  obtain ⟨R6, A6, ⟨c10, c12⟩, G6, M6⟩ := gC_run (o := o) A5 gC_code r4_5
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = seq s5 gC := ⟨_, rfl⟩
  rw [← hs6] at R6 A6 c10 c12 G6 M6
  have gm6 : ∀ a, s6.getMem a = s5.getMem a := fun a => by unfold MachineState.getMem; rw [M6]
  -- 339: R2 = P(mem[4184, 4384)) -> 4096
  have r11_6 : s6.getReg .x11 = bv 200 := by
    rw [G6 _ (by decide) (by decide), G5 _ (by decide), G4 _ (by decide) (by decide), G3]; exact a11
  have r13_6 : s6.getReg .x13 = bv 1 := by
    rw [G6 _ (by decide) (by decide), G5 _ (by decide), G4 _ (by decide) (by decide), G3]; exact a13
  have r5_6 : s6.getReg .x5 = 0 := by
    rw [G6 _ (by decide) (by decide), G5 _ (by decide), G4 _ (by decide) (by decide),
      gr3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r5
  obtain ⟨s7, R7, A7, G7, W7, M7⟩ := permute_run (o := o) A6 gE2_code r5_6 r13_6 r11_6 c10 c12
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  set P2 := pin s6 4184 with hP2
  -- 340..342
  obtain ⟨R8, A8, ⟨d26, d11, d13⟩, G8, M8⟩ := gD_run (o := o) A7 gD_code
    (by rw [G7, G6 _ (by decide) (by decide)]; exact r4_5)
  obtain ⟨s8, hs8⟩ : ∃ s8, s8 = seq s7 gD := ⟨_, rfl⟩
  rw [← hs8] at R8 A8 d26 d11 d13 G8 M8
  have gm8 : ∀ a, s8.getMem a = s7.getMem a := fun a => by unfold MachineState.getMem; rw [M8]
  -- 343: JAL -> 4438
  obtain ⟨t, R9, A9, G9, M9⟩ := jmp_to (o := o) (p := 343) (q := 4438) A8 gJmp_code
    (by decide +kernel) (by decide) (by decide)
  -- the second input
  have PIN2 : P2.toNat = g2N I ((s.getMem (bv A)).toNat + 2 ^ 64 * (s.getMem (bv (A + 8))).toNat)
      (o.permutation P1).toNat (nw s (v + 168) 11) := by
    rw [hP2, pin_nw s6 _ (by norm_num) (by norm_num), show (25 : Nat) = 1 + (2 + (11 + 11)) from rfl,
      nw_add, nw_add, nw_add]
    simp only [Nat.reduceMul, Nat.reduceAdd]
    -- the pointer and salt words
    have w0 : nw s6 4184 1 = 4152 + 256 * I := by
      simp only [nw, Nat.mul_zero, Nat.add_zero]
      rw [gm6, M5 _ (by norm_num) (by norm_num) (by norm_num), b4184, bv_toNat (by omega)]
    have w1 : nw s6 4192 2 = (s.getMem (bv A)).toNat + 2 ^ 64 * (s.getMem (bv (A + 8))).toNat := by
      simp only [nw, Nat.mul_zero, Nat.add_zero, Nat.reduceAdd]
      rw [gm6, gm6, M5 _ (by norm_num) (by norm_num) (by norm_num), M5 _ (by norm_num) (by norm_num) (by norm_num),
        b4192, b4200]
    -- the first reply's words 14..24
    have w2 : nw s6 4208 11 = (o.permutation P1).toNat / 2 ^ 896 := by
      have h := nw_digits s6 4096 (o.permutation P1).toNat 11 14 (fun k h1 h2 => by
        rw [gm6, M5 _ (by omega) (by omega) (by omega),
          M4 _ (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact W3 k (by omega))
      rw [show 4096 + 8 * 14 = 4208 by norm_num] at h
      rw [h, Nat.mod_eq_of_lt]
      have := (o.permutation P1).isLt
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add]
      simpa [PERMUTATION_WIDTH] using this
    -- the copied value words
    have w3 : nw s6 4296 11 = nw s (v + 168) 11 := by
      apply nw_move; intro j hj
      rw [gm6, P5 j hj, M4 _ (by omega) (by omega) (by omega) (by omega) (by omega),
        back3 _ (by omega) (by omega) (by omega)]
    rw [w0, w1, w2, w3]; unfold g2N; ring
  -- the digest
  have DIG : nw t 4096 4 = (o.permutation P2).toNat % 2 ^ 256 := by
    have h := nw_digits t 4096 (o.permutation P2).toNat 4 0 (fun k h1 h2 => by
      rw [M9, gm8]; exact W7 k (by omega))
    simpa using h
  refine ⟨t, _, P1, P2,
    R0.trans (R1.trans (R2.trans (R3.trans (R4.trans (R5.trans (R6.trans (R7.trans (R8.trans R9)))))))),
    A9, by simp, by simp, by rw [hP1, pin_nw s v alv (by omega)], PIN2, DIG, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [G9, G8 _ (by decide) (by decide) (by decide), G7, G6 _ (by decide) (by decide), G5 _ (by decide),
      G4 _ (by decide) (by decide), G3, G2 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact y19'
  · rw [G9]; exact d26
  · rw [G9, G8 _ (by decide) (by decide) (by decide), G7, G6 _ (by decide) (by decide), G5 _ (by decide)]
    exact b15
  · rw [G9, G8 _ (by decide) (by decide) (by decide), G7, G6 _ (by decide) (by decide), G5 _ (by decide),
      G4 _ (by decide) (by decide), gr3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact r22
  · rw [G9, G8 _ (by decide) (by decide) (by decide), G7, G6 _ (by decide) (by decide), G5 _ (by decide),
      G4 _ (by decide) (by decide), gr3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact r23
  · rw [G9]; exact d11
  · rw [G9]; exact d13
  · intro q h1 h2 h3 h4 h10 h11 h12 h13 h15 h19 h26
    rw [G9, G8 q h11 h13 h26, G7, G6 q h10 h12, G5 q h1, G4 q h1 h15, gr3 q h4 h10 h11 h12 h13 h19]
  · intro a al ha out
    rw [M9, gm8, M7 a al ha (by omega), gm6, M5 a al ha (by omega),
      M4 a al ha (by omega) (by omega) (by omega), back3 a al ha (by omega)]

end C20C
