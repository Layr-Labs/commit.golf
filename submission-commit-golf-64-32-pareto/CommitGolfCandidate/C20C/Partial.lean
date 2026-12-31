import CommitGolfCandidate.C20C.Tail
set_option linter.deprecated false

/-! # C20-C. A level sibling of `192 + r` bits: three words of A, `r` bits of B -/
namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp GradedParent
open GradedTwoPermutation.Checker GradedTwoPermutation.Sampling
set_option autoImplicit false
set_option maxHeartbeats 8000000

theorem bv_mod_eq {a b : Nat} (h : a % W64 = b % W64) : bv a = bv b := by
  apply BitVec.eq_of_toNat_eq; simp only [bv, BitVec.toNat_ofNat]; exact h

theorem bv_sub' {a b : Nat} (hb : b ≤ a) (ha : a < W64) : bv a - bv b = bv (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv_toNat ha, bv_toNat (by omega), bv_toNat (by omega)]
  omega

def prefP (r : Nat) : List Instr := copy32 .x26 .x27 ++ [.XORI .x27 .x27 32] ++ fp1 .x27 r

def restP (r : Nat) : List Instr := copy32 .x26 .x27 ++ [.XORI .x27 .x27 32] ++ fieldPart .x27 r

theorem restP_eq (r : Nat) : restP r = prefP r ++ ([.BLTU .x2 .x3 28] ++ (fp2 ++ fp3 .x27 r)) := by
  simp [restP, prefP, fieldPart, List.append_assoc]

theorem prefP_len (r : Nat) : (prefP r).length = 20 := by simp [prefP, copy32, fp1]

theorem fp2_len : fp2.length = 6 := rfl

theorem branch_ok (s : MachineState) (a b : Reg) (k : BitVec 13) :
    ordinaryStep s (.base (.BLTU a b k)) = some (execInstrBr s (.BLTU a b k)) := by
  simp [ordinaryStep, memoryArgumentsValid, memAccess]

theorem fp3_len (pb : Reg) (r : Nat) : (fp3 pb r).length = 4 := rfl

/-- The straight prefix of a partial-sibling setup. -/
theorem prefP_run {o : Oracle} {s : MachineState} {p A B D u c r : Nat} (pc : At p s)
    (code : covers p (prefP r) = true) (hc : c < 2)
    (r27 : s.getReg .x27 = bv (32 * c)) (r26 : s.getReg .x26 = bv D) (r15 : s.getReg .x15 = bv A)
    (r22 : s.getReg .x22 = bv B) (r23 : s.getReg .x23 = bv u)
    (hu : u < 64) (hr : r < 64)
    (alD : D % 8 = 0) (loD : 64 ≤ D) (hiD : D + 32 ≤ 32768)
    (alA : A % 8 = 0) (loA : 32768 ≤ A) (hiA : A + 32 ≤ 68719476736)
    (alB : B % 8 = 0) (loB : 32768 ≤ B) (hiB : B + 16 ≤ 68719476736) :
    ∃ s1, Reach o s s1 [] ∧ At (p + 20) s1 ∧
      (s1.getReg .x2 = bv (u + r) ∧ s1.getReg .x3 = bv 64 ∧
        s1.getReg .x1 = s.getMem (bv B) >>> u ∧ s1.getReg .x22 = bv B ∧ s1.getReg .x23 = bv u ∧
        s1.getReg .x15 = bv (A + 24) ∧ s1.getReg .x27 = bv (32 * (1 - c)) ∧
        s1.getMem (bv B) = s.getMem (bv B) ∧ s1.getMem (bv (B + 8)) = s.getMem (bv (B + 8))) ∧
      (s1.getMem (bv (32 * c)) = s.getMem (bv D) ∧
        s1.getMem (bv (32 * c + 8)) = s.getMem (bv (D + 8)) ∧
        s1.getMem (bv (32 * c + 16)) = s.getMem (bv (D + 16)) ∧
        s1.getMem (bv (32 * c + 24)) = s.getMem (bv (D + 24)) ∧
        s1.getMem (bv (32 * (1 - c))) = s.getMem (bv A) ∧
        s1.getMem (bv (32 * (1 - c) + 8)) = s.getMem (bv (A + 8)) ∧
        s1.getMem (bv (32 * (1 - c) + 24)) = s.getMem (bv (A + 16))) ∧
      (∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x3 → q ≠ .x15 → q ≠ .x27 → s1.getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → 64 ≤ a → s1.getMem (bv a) = s.getMem (bv a)) := by
  have e_r : BitVec.signExtend 64 (BitVec.ofNat 12 r) = bv r := se12 r (by omega)
  have e_u : (bv u).toNat % 64 = u := by rw [bv_toNat (by omega)]; omega
  have fl : bv (32 * c) ^^^ 32#64 = bv (32 * (1 - c)) := flip_bv c hc
  have ok : linearOK s (prefP r) := by
    sym [prefP, copy32, fp1, r27, r26, r15, r22, r23, getReg_x0', fl, e_r, e_u]
  obtain ⟨R1, A1⟩ := straight (o := o) pc code ok
  rw [prefP_len] at A1
  refine ⟨_, R1, A1, ?_, ?_, ?_, ?_⟩
  · sym [prefP, copy32, fp1, r27, r26, r15, r22, r23, getReg_x0', fl, e_r, e_u]
    first | done | rfl
  · sym [prefP, copy32, fp1, r27, r26, r15, r22, r23, getReg_x0', fl, e_r, e_u]
  · intro q h1 h2 h3 h15 h27
    have h1' := Ne.symm h1
    have h2' := Ne.symm h2
    have h3' := Ne.symm h3
    have h15' := Ne.symm h15
    have h27' := Ne.symm h27
    sym [prefP, copy32, fp1, h1, h2, h3, h15, h27, h1', h2', h3', h15', h27']
  · intro a al ha lo
    sym [prefP, copy32, fp1, r27, r26, r15, r22, r23, getReg_x0', fl, e_r, e_u]

/-- The short branch: the `r` bits lie in the current B word. -/
theorem fp3_run {o : Oracle} {s2 : MachineState} {p u c r : Nat} {w0 : Word} (pc : At p s2)
    (code : covers p (fp3 .x27 r) = true) (hc : c < 2) (hr1 : 1 ≤ r) (hr : r < 64)
    (y2 : s2.getReg .x2 = bv (u + r)) (y1 : s2.getReg .x1 = w0 >>> u)
    (y27 : s2.getReg .x27 = bv (32 * (1 - c))) (small : u + r < 64) (w1 : Word) :
    Reach o s2 (seq s2 (fp3 .x27 r)) [] ∧ At (p + 4) (seq s2 (fp3 .x27 r)) ∧
      (seq s2 (fp3 .x27 r)).getReg .x23 = bv (u + r) ∧
      ((seq s2 (fp3 .x27 r)).getMem (bv (32 * (1 - c) + 16))).toNat = window2 w0 w1 u r ∧
      (∀ q, q ≠ .x1 → q ≠ .x23 → (seq s2 (fp3 .x27 r)).getReg q = s2.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → a ≠ 32 * (1 - c) + 16 →
        (seq s2 (fp3 .x27 r)).getMem (bv a) = s2.getMem (bv a)) := by
  have e_s : (BitVec.ofNat 6 (64 - r)).toNat = 64 - r := by rw [BitVec.toNat_ofNat]; omega
  have ok3 : linearOK s2 (fp3 .x27 r) := by sym [fp3, y2, y1, y27, e_s]
  obtain ⟨R3, A3⟩ := straight (o := o) pc code ok3
  refine ⟨R3, by simpa [fp3_len] using A3, ?_, ?_, ?_, ?_⟩
  · sym [fp3, y2]
  · sym [fp3, y2, y1, y27, e_s]
    exact window_small _ _ u r small hr1
  · intro q h1 h23
    have h1' := Ne.symm h1
    have h23' := Ne.symm h23
    sym [fp3, h1, h23, h1', h23']
  · intro a al ha ne
    sym [fp3, y2, y1, y27, e_s]

section Cross
variable {o : Oracle} {s2 : MachineState} {p B u c r : Nat}
  (hc : c < 2) (hu : u < 64) (hr1 : 1 ≤ r) (hr : r < 64) (big : 64 ≤ u + r)
  (y1 : s2.getReg .x1 = s2.getMem (bv B) >>> u) (y2 : s2.getReg .x2 = bv (u + r))
  (y3 : s2.getReg .x3 = bv 64) (y22 : s2.getReg .x22 = bv B) (y23 : s2.getReg .x23 = bv u)
  (y27 : s2.getReg .x27 = bv (32 * (1 - c)))
  (alB : B % 8 = 0) (loB : 64 ≤ B) (hiB : B + 16 ≤ 68719476736)
include hc hu hr1 hr big y1 y2 y3 y22 y23 y27 alB loB hiB

theorem e_x' : bv (u + r) + bv 18446744073709551552 = bv (u + r - 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_toNat (by omega), bv_toNat (by omega), bv_toNat (by omega)]
  omega

theorem fp23_ok : linearOK s2 (fp2 ++ fp3 .x27 r) := by
  have e_s : (BitVec.ofNat 6 (64 - r)).toNat = 64 - r := by rw [BitVec.toNat_ofNat]; omega
  have e_v : (bv (64 - u)).toNat % 64 = 64 - u := by rw [bv_toNat (by omega)]; omega
  have e_m : bv 64 - bv u = bv (64 - u) := bv_sub' (by omega) (by omega)
  have e_x := e_x' hc hu hr1 hr big y1 y2 y3 y22 y23 y27 alB loB hiB
  symx [fp2, fp3, se_m64, se12, y1, y2, y3, y22, y23, y27, e_s, e_m, e_v, e_x]

theorem fp23_x23 : (seq s2 (fp2 ++ fp3 .x27 r)).getReg .x23 = bv (u + r - 64) := by
  have e_x := e_x' hc hu hr1 hr big y1 y2 y3 y22 y23 y27 alB loB hiB
  have e_m : bv 64 - bv u = bv (64 - u) := bv_sub' (by omega) (by omega)
  symx [fp2, fp3, se_m64, se12, y1, y2, y3, y22, y23, y27, e_m, e_x]

theorem fp23_x22 : (seq s2 (fp2 ++ fp3 .x27 r)).getReg .x22 = bv (B + 8) := by
  have e_s : (BitVec.ofNat 6 (64 - r)).toNat = 64 - r := by rw [BitVec.toNat_ofNat]; omega
  have e_v : (bv (64 - u)).toNat % 64 = 64 - u := by rw [bv_toNat (by omega)]; omega
  have e_m : bv 64 - bv u = bv (64 - u) := bv_sub' (by omega) (by omega)
  have e_x := e_x' hc hu hr1 hr big y1 y2 y3 y22 y23 y27 alB loB hiB
  symx [fp2, fp3, se_m64, se12, y1, y2, y3, y22, y23, y27, e_s, e_m, e_v, e_x]

theorem fp23_win : ((seq s2 (fp2 ++ fp3 .x27 r)).getMem (bv (32 * (1 - c) + 16))).toNat =
    window2 (s2.getMem (bv B)) (s2.getMem (bv (B + 8))) u r := by
  have e_s : (BitVec.ofNat 6 (64 - r)).toNat = 64 - r := by rw [BitVec.toNat_ofNat]; omega
  have e_v : (bv (64 - u)).toNat % 64 = 64 - u := by rw [bv_toNat (by omega)]; omega
  have e_m : bv 64 - bv u = bv (64 - u) := bv_sub' (by omega) (by omega)
  have e_x := e_x' hc hu hr1 hr big y1 y2 y3 y22 y23 y27 alB loB hiB
  symx [fp2, fp3, se_m64, se12, y1, y2, y3, y22, y23, y27, e_s, e_m, e_v, e_x]
  exact window_cross _ _ u r hu hr (by omega) hr1

theorem fp23_regs : ∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x3 → q ≠ .x4 → q ≠ .x22 → q ≠ .x23 →
    (seq s2 (fp2 ++ fp3 .x27 r)).getReg q = s2.getReg q := by
  intro q h1 h2 h3 h4 h22 h23
  have h1' := Ne.symm h1
  have h2' := Ne.symm h2
  have h3' := Ne.symm h3
  have h4' := Ne.symm h4
  have h22' := Ne.symm h22
  have h23' := Ne.symm h23
  have e_s : (BitVec.ofNat 6 (64 - r)).toNat = 64 - r := by rw [BitVec.toNat_ofNat]; omega
  have e_v : (bv (64 - u)).toNat % 64 = 64 - u := by rw [bv_toNat (by omega)]; omega
  have e_m : bv 64 - bv u = bv (64 - u) := bv_sub' (by omega) (by omega)
  have e_x := e_x' hc hu hr1 hr big y1 y2 y3 y22 y23 y27 alB loB hiB
  symx [fp2, fp3, se_m64, se12, y1, y2, y3, y22, y23, y27, e_s, e_m, e_v, e_x,
    h1, h2, h3, h4, h22, h23, h1', h2', h3', h4', h22', h23']

theorem fp23_mem : ∀ a, a % 8 = 0 → a + 8 ≤ W64 → a ≠ 32 * (1 - c) + 16 →
    (seq s2 (fp2 ++ fp3 .x27 r)).getMem (bv a) = s2.getMem (bv a) := by
  intro a al ha ne
  have e_s : (BitVec.ofNat 6 (64 - r)).toNat = 64 - r := by rw [BitVec.toNat_ofNat]; omega
  have e_v : (bv (64 - u)).toNat % 64 = 64 - u := by rw [bv_toNat (by omega)]; omega
  have e_m : bv 64 - bv u = bv (64 - u) := bv_sub' (by omega) (by omega)
  have e_x := e_x' hc hu hr1 hr big y1 y2 y3 y22 y23 y27 alB loB hiB
  symx [fp2, fp3, se_m64, se12, y1, y2, y3, y22, y23, y27, e_s, e_m, e_v, e_x]

end Cross

end C20C
