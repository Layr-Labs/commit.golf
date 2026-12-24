import CommitGolfCandidate.C20C.Partial
set_option linter.deprecated false

/-! # C20-C. The complete partial-sibling setup (both branches of the bit reader) -/
namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp GradedParent
open GradedTwoPermutation.Checker GradedTwoPermutation.Sampling
set_option autoImplicit false
set_option maxHeartbeats 8000000

theorem restP_run {o : Oracle} {s : MachineState} {p A B D u c r : Nat} (pc : At p s)
    (code : covers p (restP r) = true) (hc : c < 2)
    (r27 : s.getReg .x27 = bv (32 * c)) (r26 : s.getReg .x26 = bv D) (r15 : s.getReg .x15 = bv A)
    (r22 : s.getReg .x22 = bv B) (r23 : s.getReg .x23 = bv u)
    (hu : u < 64) (hr1 : 1 ≤ r) (hr : r < 64)
    (alD : D % 8 = 0) (loD : 64 ≤ D) (hiD : D + 32 ≤ 32768)
    (alA : A % 8 = 0) (loA : 32768 ≤ A) (hiA : A + 32 ≤ 68719476736)
    (alB : B % 8 = 0) (loB : 32768 ≤ B) (hiB : B + 16 ≤ 68719476736) :
    ∃ t, Reach o s t [] ∧ At (p + 31) t ∧
      (t.getReg .x15 = bv (A + 24) ∧ t.getReg .x22 = bv (B + 8 * ((u + r) / 64)) ∧
        t.getReg .x23 = bv ((u + r) % 64) ∧
        t.getMem (bv (32 * c)) = s.getMem (bv D) ∧
        t.getMem (bv (32 * c + 8)) = s.getMem (bv (D + 8)) ∧
        t.getMem (bv (32 * c + 16)) = s.getMem (bv (D + 16)) ∧
        t.getMem (bv (32 * c + 24)) = s.getMem (bv (D + 24)) ∧
        t.getMem (bv (32 * (1 - c))) = s.getMem (bv A) ∧
        t.getMem (bv (32 * (1 - c) + 8)) = s.getMem (bv (A + 8)) ∧
        t.getMem (bv (32 * (1 - c) + 16)) = s.getMem (bv (A + 16)) ∧
        (t.getMem (bv (32 * (1 - c) + 24))).toNat =
          window2 (s.getMem (bv B)) (s.getMem (bv (B + 8))) u r) ∧
      (∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x3 → q ≠ .x4 → q ≠ .x15 → q ≠ .x22 → q ≠ .x23 → q ≠ .x27 →
        t.getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → 64 ≤ a → t.getMem (bv a) = s.getMem (bv a)) := by
  rw [restP_eq] at code
  obtain ⟨c1, c2⟩ := (covers_append _ _ _).mp code
  obtain ⟨cb, c3⟩ := (covers_append _ _ _).mp c2
  obtain ⟨c4, c5⟩ := (covers_append _ _ _).mp c3
  rw [prefP_len] at cb c3 c4 c5
  simp only [List.length_cons, List.length_nil, Nat.zero_add] at c4 c5
  rw [fp2_len, show p + 20 + 1 + 6 = p + 27 by omega] at c5
  have opb : instr (p + 20) = some (.BLTU .x2 .x3 28) := by
    have := cb; simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
  have op5 : p + 27 < 14346 := by
    have := c5; unfold fp3 at this
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at this
    exact instr_lt this.1
  obtain ⟨s1, R1, A1, ⟨x2v, x3v, x1v, x22v, x23v, x15v, x27v, mB, mB8⟩, W1, G1, M1⟩ :=
    prefP_run (o := o) pc c1 hc r27 r26 r15 r22 r23 hu hr alD loD hiD alA loA hiA alB loB hiB
  obtain ⟨w0, w1, w2, w3, w4, w5, w6⟩ := W1
  have st := one_step (o := o) A1 opb (by decide) (branch_ok _ _ _ _)
  have lo3 : 32 * (1 - c) + 24 < 64 := by omega
  by_cases small : u + r < 64
  · have cond : BitVec.ult (s1.getReg .x2) (s1.getReg .x3) = true := by
      rw [x2v, x3v, ult_bv (by omega) (by omega)]; simp [small]
    have jmp : execInstrBr s1 (.BLTU .x2 .x3 28) = s1.setPC (s1.pc + bv (4 * 7)) := by
      have e13 : signExtend13 (28 : BitVec 13) = bv (4 * 7) := se13 28 (by norm_num)
      simp only [execInstrBr, cond, ite_true, e13]
    rw [jmp] at st
    have A2 := at_jump (k := 7) A1 (by omega) _ rfl
    rw [show p + 20 + 7 = p + 27 by omega] at A2
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = s1.setPC (s1.pc + bv (4 * 7)) := ⟨_, rfl⟩
    rw [← hs2] at st A2
    have G2 : ∀ q, s2.getReg q = s1.getReg q := by intro q; rw [hs2]; rfl
    have M2 : ∀ a, s2.getMem a = s1.getMem a := by intro a; rw [hs2]; rfl
    have y2 : s2.getReg .x2 = bv (u + r) := by rw [G2]; exact x2v
    have y1 : s2.getReg .x1 = s.getMem (bv B) >>> u := by rw [G2]; exact x1v
    have y27 : s2.getReg .x27 = bv (32 * (1 - c)) := by rw [G2]; exact x27v
    obtain ⟨R3, A3, z23, zwin, G3, M3⟩ :=
      fp3_run (o := o) A2 c5 hc hr1 hr y2 y1 y27 small (s.getMem (bv (B + 8)))
    have q0 : (u + r) / 64 = 0 := by omega
    have q1 : (u + r) % 64 = u + r := by omega
    refine ⟨_, (R1.trans st).trans R3, by rw [show p + 31 = p + 27 + 4 by omega]; exact A3,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, zwin⟩, ?_, ?_⟩
    · rw [G3 _ (by decide) (by decide), G2]; exact x15v
    · rw [G3 _ (by decide) (by decide), G2, x22v, q0]; rfl
    · rw [z23, q1]
    · rw [M3 _ (by omega) (by omega) (by omega), M2]; exact w0
    · rw [M3 _ (by omega) (by omega) (by omega), M2]; exact w1
    · rw [M3 _ (by omega) (by omega) (by omega), M2]; exact w2
    · rw [M3 _ (by omega) (by omega) (by omega), M2]; exact w3
    · rw [M3 _ (by omega) (by omega) (by omega), M2]; exact w4
    · rw [M3 _ (by omega) (by omega) (by omega), M2]; exact w5
    · rw [M3 _ (by omega) (by omega) (by omega), M2]; exact w6
    · intro q h1 h2 h3 h4 h15 h22 h23 h27
      rw [G3 q h1 h23, G2]; exact G1 q h1 h2 h3 h15 h27
    · intro a al ha lo
      rw [M3 a al ha (by omega), M2]; exact M1 a al ha lo
  · have cond : BitVec.ult (s1.getReg .x2) (s1.getReg .x3) = false := by
      rw [x2v, x3v, ult_bv (by omega) (by omega)]; simp [small]
    have nxt : execInstrBr s1 (.BLTU .x2 .x3 28) = s1.setPC (s1.pc + 4) := by
      simp only [execInstrBr, cond]; rfl
    rw [nxt] at st
    have A2 := at_step A1 (by omega)
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = s1.setPC (s1.pc + 4) := ⟨_, rfl⟩
    rw [← hs2] at st A2
    have G2 : ∀ q, s2.getReg q = s1.getReg q := by intro q; rw [hs2]; rfl
    have M2 : ∀ a, s2.getMem a = s1.getMem a := by intro a; rw [hs2]; rfl
    have big : 64 ≤ u + r := by omega
    have y1 : s2.getReg .x1 = s2.getMem (bv B) >>> u := by rw [G2, M2, mB]; exact x1v
    have y2 : s2.getReg .x2 = bv (u + r) := by rw [G2]; exact x2v
    have y3 : s2.getReg .x3 = bv 64 := by rw [G2]; exact x3v
    have y22 : s2.getReg .x22 = bv B := by rw [G2]; exact x22v
    have y23 : s2.getReg .x23 = bv u := by rw [G2]; exact x23v
    have y27 : s2.getReg .x27 = bv (32 * (1 - c)) := by rw [G2]; exact x27v
    have loB' : 64 ≤ B := by omega
    have c45 : covers (p + 20 + 1) (fp2 ++ fp3 .x27 r) = true :=
      (covers_append _ _ _).mpr ⟨c4, by rw [fp2_len, show p + 20 + 1 + 6 = p + 27 by omega]; exact c5⟩
    have ok := fp23_ok hc hu hr1 hr big y1 y2 y3 y22 y23 y27 alB loB' hiB
    obtain ⟨R3, A3⟩ := straight (o := o) A2 c45 ok
    have z23 := fp23_x23 hc hu hr1 hr big y1 y2 y3 y22 y23 y27 alB loB' hiB
    have z22 := fp23_x22 hc hu hr1 hr big y1 y2 y3 y22 y23 y27 alB loB' hiB
    have zwin := fp23_win hc hu hr1 hr big y1 y2 y3 y22 y23 y27 alB loB' hiB
    have G3 := fp23_regs hc hu hr1 hr big y1 y2 y3 y22 y23 y27 alB loB' hiB
    have M3 := fp23_mem hc hu hr1 hr big y1 y2 y3 y22 y23 y27 alB loB' hiB
    rw [M2, M2, mB, mB8] at zwin
    have q0 : (u + r) / 64 = 1 := by omega
    refine ⟨_, (R1.trans st).trans R3, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, zwin⟩, ?_, ?_⟩
    · have := A3
      rw [List.length_append, fp2_len, fp3_len, show p + 20 + 1 + (6 + 4) = p + 31 by omega] at this
      exact this
    · rw [G3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), G2]; exact x15v
    · rw [z22, q0]
    · rw [z23]; congr 1; omega
    · rw [M3 _ (by omega) (by omega) (by omega), M2]; exact w0
    · rw [M3 _ (by omega) (by omega) (by omega), M2]; exact w1
    · rw [M3 _ (by omega) (by omega) (by omega), M2]; exact w2
    · rw [M3 _ (by omega) (by omega) (by omega), M2]; exact w3
    · rw [M3 _ (by omega) (by omega) (by omega), M2]; exact w4
    · rw [M3 _ (by omega) (by omega) (by omega), M2]; exact w5
    · rw [M3 _ (by omega) (by omega) (by omega), M2]; exact w6
    · intro q h1 h2 h3 h4 h15 h22 h23 h27
      rw [G3 q h1 h2 h3 h4 h22 h23, G2]; exact G1 q h1 h2 h3 h15 h27
    · intro a al ha lo
      rw [M3 a al ha (by omega), M2]; exact M1 a al ha lo

end C20C
