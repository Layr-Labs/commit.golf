import CommitGolfCandidate.C20C.Chain
set_option linter.deprecated false

/-! # C20-C. One record's sixteen levels: a 16-step graded path over the recorded rows -/
namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open GradedTwoPermutation.Checker GradedTwoPermutation.Sampling
open GradedParent.C2
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768

theorem levels_run {o : Oracle} {s : MachineState} {I A Q D : Nat} (pc : At 4438 s) (hI : I < 2 ^ 24)
    (r19 : s.getReg .x19 = bv I) (r26 : s.getReg .x26 = bv D) (r15 : s.getReg .x15 = bv A)
    (r22 : s.getReg .x22 = bv (8 * (Q / 64))) (r23 : s.getReg .x23 = bv (Q % 64))
    (r5 : s.getReg .x5 = 0) (r11 : s.getReg .x11 = 64) (r13 : s.getReg .x13 = 0)
    (alD : D % 8 = 0) (loD : 64 ≤ D) (hiD : D + 32 ≤ 32768)
    (alA : A % 8 = 0) (loA : 32768 ≤ A) (hiA : A + 408 ≤ 68719476736)
    (loT : 32768 * 8 ≤ Q) (hiT : 8 * ((Q + 610) / 64) + 16 ≤ 68719476736) :
    ∃ t L, Reach o s t L ∧ At 5181 t ∧
      T.Rows.Path (T.Rows.GradedStep L) (nodeAt I 0) 0 15 (BitVec.ofNat 256 (nw s D 4))
        (BitVec.ofNat 256 (nw t 128 4)) ∧
      nw t 128 4 < 2 ^ 231 ∧ LI t I (A + 368) (Q + 610) ∧ Fr s t := by
  have hQ : ∀ q, q ≤ Q + 610 → 8 * (q / 64) + 16 ≤ 68719476736 := fun q hq => by
    have := Nat.div_le_div_right (c := 64) hq; omega
  have bnd : ∀ a q, a % 8 = 0 → A ≤ a → a ≤ A + 368 → Q ≤ q → q ≤ Q + 610 → Bnd a q :=
    fun a q h1 h2 h3 h4 h5 => ⟨h1, by omega, by omega, by omega, hQ q h5⟩
  -- level 1 (wide: full sibling, 240-bit parent)
  obtain ⟨t1, L1, R1, A1, S1, b1, y26, y15, y22, y23, pad1, G1, M1⟩ :=
    lvl1W_run (o := o) pc code1 r19 hI r26 r15 r22 r23 r5 r11 r13 alD loD hiD alA loA (by omega)
  have I1 : LI t1 I (A + 32) Q := ⟨by rw [G1 _ kept19]; exact r19, y26, y15, y22, y23,
    by rw [G1 _ kept5]; exact r5, by rw [G1 _ kept11]; exact r11, by rw [G1 _ kept13]; exact r13, pad1⟩
  -- levels 2–8 (narrow)
  obtain ⟨t2, L2, R2, A2, I2, S2, b2, F2⟩ :=
    stepN (o := o) (sh := 1) (r := 48) A1 code2 I1 hI le_rfl (by norm_num) (by norm_num) le_rfl b1
      (bnd _ _ (by omega) (by omega) (by omega) le_rfl (by omega))
  obtain ⟨t3, L3, R3, A3, I3, S3, b3, F3⟩ :=
    stepN (o := o) (sh := 2) (r := 46) A2 code3 I2 hI (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (lt_of_lt_of_le b2 (by norm_num)) (bnd _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨t4, L4, R4, A4, I4, S4, b4, F4⟩ :=
    stepN (o := o) (sh := 3) (r := 46) A3 code4 I3 hI (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (lt_of_lt_of_le b3 (by norm_num)) (bnd _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨t5, L5, R5, A5, I5, S5, b5, F5⟩ :=
    stepN (o := o) (sh := 4) (r := 46) A4 code5 I4 hI (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (lt_of_lt_of_le b4 (by norm_num)) (bnd _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨t6, L6, R6, A6, I6, S6, b6, F6⟩ :=
    stepN (o := o) (sh := 5) (r := 46) A5 code6 I5 hI (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (lt_of_lt_of_le b5 (by norm_num)) (bnd _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨t7, L7, R7, A7, I7, S7, b7, F7⟩ :=
    stepN (o := o) (sh := 6) (r := 46) A6 code7 I6 hI (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (lt_of_lt_of_le b6 (by norm_num)) (bnd _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨t8, L8, R8, A8, I8, S8, b8, F8⟩ :=
    stepN (o := o) (sh := 7) (r := 46) A7 code8 I7 hI (by norm_num) le_rfl (by norm_num) (by norm_num)
      (lt_of_lt_of_le b7 (by norm_num)) (bnd _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
  -- levels 9–16 (hard)
  obtain ⟨t9, L9, R9, A9, I9, S9, b9, F9⟩ :=
    stepH (o := o) (hv := 9) (r := 46) (n := 2) (mk := 21) ⟨0, by decide⟩ A8 code9 rfl rfl rfl I8 hI b8
      (by norm_num) le_rfl (by norm_num) (bnd _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨t10, L10, R10, A10, I10, S10, b10, F10⟩ :=
    stepH (o := o) (hv := 10) (r := 43) (n := 5) (mk := 23) ⟨1, by decide⟩ A9 code10 rfl rfl rfl I9 hI
      (lt_of_lt_of_le b9 (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
      (bnd _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨t11, L11, R11, A11, I11, S11, b11, F11⟩ :=
    stepH (o := o) (hv := 11) (r := 41) (n := 11) (mk := 25) ⟨2, by decide⟩ A10 code11 rfl rfl rfl I10 hI
      (lt_of_lt_of_le b10 (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
      (bnd _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨t12, L12, R12, A12, I12, S12, b12, F12⟩ :=
    stepH (o := o) (hv := 12) (r := 39) (n := 11) (mk := 25) ⟨3, by decide⟩ A11 code12 rfl rfl rfl I11 hI
      (lt_of_lt_of_le b11 (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
      (bnd _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨t13, L13, R13, A13, I13, S13, b13, F13⟩ :=
    stepH (o := o) (hv := 13) (r := 39) (n := 11) (mk := 25) ⟨4, by decide⟩ A12 code13 rfl rfl rfl I12 hI
      (lt_of_lt_of_le b12 (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
      (bnd _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨t14, L14, R14, A14, I14, S14, b14, F14⟩ :=
    stepH (o := o) (hv := 14) (r := 39) (n := 11) (mk := 25) ⟨5, by decide⟩ A13 code14 rfl rfl rfl I13 hI
      (lt_of_lt_of_le b13 (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
      (bnd _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨t15, L15, R15, A15, I15, S15, b15, F15⟩ :=
    stepH (o := o) (hv := 15) (r := 39) (n := 11) (mk := 25) ⟨6, by decide⟩ A14 code15 rfl rfl rfl I14 hI
      (lt_of_lt_of_le b14 (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
      (bnd _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
  let t16 := execInstrBr t15 (.JAL .x0 (BitVec.ofNat 21 (4 * (5181 - 5141))))
  have R16 : Reach o t15 t16 [] :=
    one_step (o := o) A15 i5141_skip (fun h => by cases h)
      (by simp [ordinaryStep, memoryArgumentsValid, memAccess])
  have A16 : At 5181 t16 := by
    unfold At C19B.At at A15 ⊢
    change (t15.pc + signExtend21 (BitVec.ofNat 21 (4 * (5181 - 5141)))).toNat = 4096 + 4 * 5181
    have hse : signExtend21 (BitVec.ofNat 21 (4 * (5181 - 5141))) = bv 160 := by decide
    rw [hse, BitVec.toNat_add, A15, bv_toNat (by omega), two64]
  have G16 : ∀ q, t16.getReg q = t15.getReg q := fun _ => rfl
  have M16 : ∀ a, t16.getMem a = t15.getMem a := fun _ => rfl
  have nw16 : nw t16 128 4 = nw t15 128 4 := nw_congr (fun j _ => M16 _)
  have I16 : LI t16 I (A + 368) (Q + 610) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [G16]; exact I15.r19
    · rw [G16]; exact I15.r26
    · rw [G16]; convert I15.r15 using 2
    · rw [G16]; convert I15.r22 using 2
    · rw [G16]; convert I15.r23 using 2
    · rw [G16]; exact I15.r5
    · rw [G16]; exact I15.r11
    · rw [G16]; exact I15.r13
    · exact I15.pad
  have F16 : Fr t15 t16 := ⟨fun q _ => G16 q, fun a _ _ _ => M16 _⟩
  refine ⟨t16, _, R1.trans (R2.trans (R3.trans (R4.trans (R5.trans (R6.trans (R7.trans (R8.trans
    (R9.trans (R10.trans (R11.trans (R12.trans (R13.trans (R14.trans (R15.trans R16)))))))))))))),
    A16, ?_, by rw [nw16]; exact b15, I16,
    (Fr.trans (Fr.trans (Fr.trans (Fr.trans (Fr.trans (Fr.trans (Fr.trans (Fr.trans (Fr.trans (Fr.trans (Fr.trans (Fr.trans (Fr.trans (Fr.trans (Fr.trans (⟨G1, M1⟩ : Fr s t1) F2) F3) F4) F5) F6) F7) F8) F9) F10) F11) F12) F13) F14) F15) F16)⟩
  rw [nw16]
  have e1 : T.Rows.GradedStep L1 (nodeAt I 0) 0 _ _ := S1
  refine seg_cons (gs_mono (fun v hv => by simp [hv]) e1) ?_
  refine seg_cons (gs_mono (fun v hv => by simp [hv]) S2) ?_
  refine seg_cons (gs_mono (fun v hv => by simp [hv]) S3) ?_
  refine seg_cons (gs_mono (fun v hv => by simp [hv]) S4) ?_
  refine seg_cons (gs_mono (fun v hv => by simp [hv]) S5) ?_
  refine seg_cons (gs_mono (fun v hv => by simp [hv]) S6) ?_
  refine seg_cons (gs_mono (fun v hv => by simp [hv]) S7) ?_
  refine seg_cons (gs_mono (fun v hv => by simp [hv]) S8) ?_
  refine seg_cons (gs_mono (fun v hv => by simp [hv]) S9) ?_
  refine seg_cons (gs_mono (fun v hv => by simp [hv]) S10) ?_
  refine seg_cons (gs_mono (fun v hv => by simp [hv]) S11) ?_
  refine seg_cons (gs_mono (fun v hv => by simp [hv]) S12) ?_
  refine seg_cons (gs_mono (fun v hv => by simp [hv]) S13) ?_
  refine seg_cons (gs_mono (fun v hv => by simp [hv]) S14) ?_
  refine seg_cons (gs_mono (fun v hv => by simp [hv]) S15) ?_
  exact .done _ _ _

end C20C
