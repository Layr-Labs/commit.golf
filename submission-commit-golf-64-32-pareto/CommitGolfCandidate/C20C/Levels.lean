import CommitGolfCandidate.C20C.Setup
set_option linter.deprecated false

/-! # C20-C. One authenticated level of a record, for each grade -/
namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open GradedTwoPermutation.Checker GradedTwoPermutation.Sampling
open GradedParent.C2
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024

/-- Registers a level leaves unchanged. -/
def Kept (q : Reg) : Prop :=
  q ≠ .x1 ∧ q ≠ .x2 ∧ q ≠ .x3 ∧ q ≠ .x4 ∧ q ≠ .x10 ∧ q ≠ .x12 ∧ q ≠ .x15 ∧ q ≠ .x22 ∧
    q ≠ .x23 ∧ q ≠ .x26 ∧ q ≠ .x27

theorem cin_oriented {s : MachineState} {node X S : Nat}
    (L : nw s 0 4 = lowHalf node X S) (H : nw s 32 4 = highHalf node X S) :
    (cin s 0).toNat = oriented node X S := by
  rw [cin_nw s 0 (by norm_num) (by norm_num), nw_split, L, show (0 : Nat) + 32 = 32 from rfl, H,
    oriented_halves]

theorem padOK_of {s t : MachineState} (P : PadOK s)
    (M : ∀ a, a % 8 = 0 → a + 8 ≤ W64 → 160 ≤ a → a < 192 → t.getMem (bv a) = s.getMem (bv a)) :
    PadOK t := by
  obtain ⟨p0, p1, p2, p3⟩ := P
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [M 160 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact p0
  · rw [M 168 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact p1
  · rw [M 176 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact p2
  · rw [M 184 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact p3

theorem nw4_lt (s : MachineState) (a : Nat) : nw s a 4 < 2 ^ 256 := by
  simpa using nw_lt s a 4

theorem restP_len (r : Nat) : (restP r).length = 31 := by
  rw [restP_eq, List.length_append, prefP_len]; simp [fp2_len, fp3_len]

theorem lvl1_run {o : Oracle} {s : MachineState} {p A D I Q : Nat} (pc : At p s)
    (code : covers p (pre1 ++ restF ++ tail1) = true)
    (r19 : s.getReg .x19 = bv I) (hI : I < 2 ^ 24)
    (r26 : s.getReg .x26 = bv D) (r15 : s.getReg .x15 = bv A)
    (r22 : s.getReg .x22 = bv (8 * (Q / 64))) (r23 : s.getReg .x23 = bv (Q % 64))
    (r5 : s.getReg .x5 = 0) (r11 : s.getReg .x11 = 64) (r13 : s.getReg .x13 = 0)
    (alD : D % 8 = 0) (loD : 64 ≤ D) (hiD : D + 32 ≤ 32768)
    (alA : A % 8 = 0) (loA : 32768 ≤ A) (hiA : A + 32 ≤ 68719476736) :
    ∃ t L, Reach o s t L ∧ At (p + 28) t ∧
      T.Rows.StepAt L .full (nodeAt I 0) (BitVec.ofNat 256 (nw s D 4)) (BitVec.ofNat 256 (nw t 128 4)) ∧
      nw t 128 4 < 2 ^ 256 ∧
      t.getReg .x26 = bv 128 ∧ t.getReg .x15 = bv (A + 32) ∧
      t.getReg .x22 = bv (8 * (Q / 64)) ∧ t.getReg .x23 = bv (Q % 64) ∧ PadOK t ∧
      (∀ q, Kept q → t.getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → 192 ≤ a → t.getMem (bv a) = s.getMem (bv a)) := by
  obtain ⟨c12, c3⟩ := (covers_append _ _ _).mp code
  have l : (pre1 ++ restF).length = 20 := rfl
  rw [l] at c3
  obtain ⟨s1, R1, A1, L1, H1, x15, G1, M1⟩ := setupF1_run (o := o) pc c12 r19 hI r26 r15
    alD loD hiD alA loA hiA
  obtain ⟨t, R2, A2, N2, x26, _, _, z0, z1, z2, z3, G2, M2⟩ := tail1_run (o := o) A1 c3
    (by rw [G1 _ (by decide) (by decide) (by decide)]; exact r5)
    (by rw [G1 _ (by decide) (by decide) (by decide)]; exact r11)
    (by rw [G1 _ (by decide) (by decide) (by decide)]; exact r13)
  have K := cin_oriented L1 H1
  have step := step_full (rows := [.compression (cin s1 0) (o.compression (cin s1 0))])
    (nw4_lt s D) (nw4_lt s A) K (List.mem_singleton_self _)
  have eY : BitVec.ofNat 256 (nw t 128 4) = o.compression (cin s1 0) := by
    apply BitVec.eq_of_toNat_eq; rw [ofNat_toNat_lt (nw4_lt t 128), N2]; exact rfl
  refine ⟨t, _, R1.trans R2, by rw [show p + 28 = p + 20 + 8 by omega]; exact A2, ?_, nw4_lt t 128,
    x26, ?_, ?_, ?_, ⟨z0, z1, z2, by rw [z3]; decide⟩, ?_, ?_⟩
  · rw [eY]; simpa using step
  · rw [G2 _ (by decide) (by decide) (by decide)]; exact x15
  · rw [G2 _ (by decide) (by decide) (by decide), G1 _ (by decide) (by decide) (by decide)]; exact r22
  · rw [G2 _ (by decide) (by decide) (by decide), G1 _ (by decide) (by decide) (by decide)]; exact r23
  · intro q ⟨h1, _, _, _, h10, h12, h15, _, _, h26, h27⟩
    rw [G2 q h10 h12 h26, G1 q h1 h15 h27]
  · intro a al ha lo
    rw [M2 a al ha (by omega), M1 a al ha (by omega)]

/-- A full-reply step followed by the 240-bit mask is a `wide` step. -/
theorem wide_of_full {rows : List PublicRow} {node : Nat} {X : T.State} {Y : Nat}
    (st : T.Rows.StepAt rows .full node X (BitVec.ofNat 256 Y)) (hY : Y < 2 ^ 256) :
    T.Rows.StepAt rows .wide node X (BitVec.ofNat 256 (Y % 2 ^ 240)) := by
  obtain ⟨sib, y, hit, e⟩ := st
  refine ⟨sib, y, hit, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [padLow_toNat, ← e, ofNat_toNat_lt hY, ofNat_toNat_lt (n := 256) (X := Y % 2 ^ 240)
    (lt_of_lt_of_le (Nat.mod_lt Y (by positivity : 0 < 2 ^ 240)) (by norm_num : (2:Nat) ^ 240 ≤ 2 ^ 256))]

/-- Level 1 (MB-1): the full-sibling step of `lvl1_run`, then the 240-bit mask (`wide`). -/
theorem lvl1W_run {o : Oracle} {s : MachineState} {p A D I Q : Nat} (pc : At p s)
    (code : covers p (pre1 ++ restF ++ tail1 ++ maskc 16) = true)
    (r19 : s.getReg .x19 = bv I) (hI : I < 2 ^ 24)
    (r26 : s.getReg .x26 = bv D) (r15 : s.getReg .x15 = bv A)
    (r22 : s.getReg .x22 = bv (8 * (Q / 64))) (r23 : s.getReg .x23 = bv (Q % 64))
    (r5 : s.getReg .x5 = 0) (r11 : s.getReg .x11 = 64) (r13 : s.getReg .x13 = 0)
    (alD : D % 8 = 0) (loD : 64 ≤ D) (hiD : D + 32 ≤ 32768)
    (alA : A % 8 = 0) (loA : 32768 ≤ A) (hiA : A + 32 ≤ 68719476736) :
    ∃ t L, Reach o s t L ∧ At (p + 32) t ∧
      T.Rows.StepAt L .wide (nodeAt I 0) (BitVec.ofNat 256 (nw s D 4)) (BitVec.ofNat 256 (nw t 128 4)) ∧
      nw t 128 4 < 2 ^ 240 ∧
      t.getReg .x26 = bv 128 ∧ t.getReg .x15 = bv (A + 32) ∧
      t.getReg .x22 = bv (8 * (Q / 64)) ∧ t.getReg .x23 = bv (Q % 64) ∧ PadOK t ∧
      (∀ q, Kept q → t.getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → 192 ≤ a → t.getMem (bv a) = s.getMem (bv a)) := by
  obtain ⟨c1, c2⟩ := (covers_append _ _ _).mp code
  have l : (pre1 ++ restF ++ tail1).length = 28 := rfl
  rw [l] at c2
  obtain ⟨u, L, R1, A1, S1, _, x26, x15, x22, x23, pad, G1, M1⟩ :=
    lvl1_run (o := o) pc c1 r19 hI r26 r15 r22 r23 r5 r11 r13 alD loD hiD alA loA hiA
  obtain ⟨R2, A2, N2, G2, M2⟩ := mask_run (o := o) A1 c2 (by norm_num)
  have e240 : (256 : Nat) - 16 = 240 := rfl
  rw [e240] at N2
  refine ⟨_, _, R1.trans R2, by rw [show p + 32 = p + 28 + 4 by omega]; exact A2, ?_, ?_,
    by rw [G2 _ (by decide)]; exact x26, by rw [G2 _ (by decide)]; exact x15,
    by rw [G2 _ (by decide)]; exact x22, by rw [G2 _ (by decide)]; exact x23, ?_, ?_, ?_⟩
  · rw [N2]
    exact T.Rows.stepAt_mono (fun v hv => by simp [hv]) (wide_of_full S1 (nw4_lt u 128))
  · rw [N2]; exact Nat.mod_lt _ (by positivity)
  · exact padOK_of pad fun a al ha lo hi => M2 a al ha (by omega)
  · intro q hq
    rw [G2 q hq.1, G1 q hq]
  · intro a al ha lo
    rw [M2 a al ha (by omega), M1 a al ha lo]

theorem lvl2_run {o : Oracle} {s : MachineState} {p A I Q : Nat} (pc : At p s)
    (code : covers p (pre3 1 ++ restF ++ tailN 16) = true)
    (r19 : s.getReg .x19 = bv I) (hI : I < 2 ^ 24)
    (r26 : s.getReg .x26 = bv 128) (r15 : s.getReg .x15 = bv A)
    (r22 : s.getReg .x22 = bv (8 * (Q / 64))) (r23 : s.getReg .x23 = bv (Q % 64))
    (r5 : s.getReg .x5 = 0) (r11 : s.getReg .x11 = 64) (r13 : s.getReg .x13 = 0) (pad : PadOK s)
    (alA : A % 8 = 0) (loA : 32768 ≤ A) (hiA : A + 32 ≤ 68719476736) :
    ∃ t L, Reach o s t L ∧ At (p + 28) t ∧
      T.Rows.StepAt L .wide (nodeAt I 1) (BitVec.ofNat 256 (nw s 128 4)) (BitVec.ofNat 256 (nw t 128 4)) ∧
      nw t 128 4 < 2 ^ 240 ∧
      t.getReg .x26 = bv 128 ∧ t.getReg .x15 = bv (A + 32) ∧
      t.getReg .x22 = bv (8 * (Q / 64)) ∧ t.getReg .x23 = bv (Q % 64) ∧ PadOK t ∧
      (∀ q, Kept q → t.getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → 192 ≤ a → t.getMem (bv a) = s.getMem (bv a)) := by
  obtain ⟨c12, c3⟩ := (covers_append _ _ _).mp code
  have l : (pre3 1 ++ restF).length = 21 := rfl
  rw [l] at c3
  obtain ⟨s1, R1, A1, L1, H1, x15, G1, M1⟩ := setupF_run (o := o) pc c12 r19 hI (by norm_num) r26 r15
    (by norm_num) (by norm_num) (by norm_num) alA loA hiA
  obtain ⟨t, R2, A2, N2, _, _, G2, M2⟩ := tailN_run (o := o) A1 c3 (by norm_num)
    (by rw [G1 _ (by decide) (by decide) (by decide)]; exact r5)
    (by rw [G1 _ (by decide) (by decide) (by decide)]; exact r11)
    (by rw [G1 _ (by decide) (by decide) (by decide)]; exact r13)
  have K := cin_oriented L1 H1
  have step := step_wide (rows := [.compression (cin s1 0) (o.compression (cin s1 0))])
    (nw4_lt s 128) (nw4_lt s A) K (List.mem_singleton_self _)
  have lt : nw t 128 4 < 2 ^ 240 := by rw [N2]; exact Nat.mod_lt _ (by positivity)
  refine ⟨t, _, R1.trans R2, by rw [show p + 28 = p + 21 + 7 by omega]; exact A2, ?_, lt,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [N2]; exact step
  · rw [G2 _ (by decide) (by decide) (by decide), G1 _ (by decide) (by decide) (by decide)]; exact r26
  · rw [G2 _ (by decide) (by decide) (by decide)]; exact x15
  · rw [G2 _ (by decide) (by decide) (by decide), G1 _ (by decide) (by decide) (by decide)]; exact r22
  · rw [G2 _ (by decide) (by decide) (by decide), G1 _ (by decide) (by decide) (by decide)]; exact r23
  · exact padOK_of pad fun a al ha lo hi => by rw [M2 a al ha (by omega), M1 a al ha (by omega)]
  · intro q ⟨h1, _, _, _, h10, h12, h15, _, _, _, h27⟩
    rw [G2 q h1 h10 h12, G1 q h1 h15 h27]
  · intro a al ha lo
    rw [M2 a al ha (by omega), M1 a al ha (by omega)]

/-- Levels 3–8: a partial sibling, one compression, a width mask (`wide` or `narrow`). -/
theorem lvlP_run {o : Oracle} {s : MachineState} {p A I Q sh r mk : Nat} (pc : At p s)
    (code : covers p (pre3 sh ++ restP r ++ tailN mk) = true)
    (r19 : s.getReg .x19 = bv I) (hI : I < 2 ^ 24) (hsh : sh < 24)
    (r26 : s.getReg .x26 = bv 128) (r15 : s.getReg .x15 = bv A)
    (r22 : s.getReg .x22 = bv (8 * (Q / 64))) (r23 : s.getReg .x23 = bv (Q % 64))
    (r5 : s.getReg .x5 = 0) (r11 : s.getReg .x11 = 64) (r13 : s.getReg .x13 = 0) (pad : PadOK s)
    (hr1 : 1 ≤ r) (hr : r < 64) (hmk : mk < 64)
    (alA : A % 8 = 0) (loA : 32768 ≤ A) (hiA : A + 32 ≤ 68719476736)
    (loT : 32768 * 8 ≤ Q) (hiT : 8 * (Q / 64) + 16 ≤ 68719476736) :
    ∃ t L S, Reach o s t L ∧ At (p + 41) t ∧ S < 2 ^ (192 + r) ∧
      (∃ K : T.Key, K.toNat = oriented (nodeAt I sh) (nw s 128 4) S ∧
        PublicRow.compression K (o.compression K) ∈ L ∧ nw t 128 4 = (o.compression K).toNat % 2 ^ (256 - mk)) ∧
      t.getReg .x26 = bv 128 ∧ t.getReg .x15 = bv (A + 24) ∧
      t.getReg .x22 = bv (8 * ((Q + r) / 64)) ∧ t.getReg .x23 = bv ((Q + r) % 64) ∧ PadOK t ∧
      (∀ q, Kept q → t.getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → 192 ≤ a → t.getMem (bv a) = s.getMem (bv a)) := by
  obtain ⟨c12, c3⟩ := (covers_append _ _ _).mp code
  have l : (pre3 sh ++ restP r).length = 34 := by rw [List.length_append, restP_len]; rfl
  rw [l] at c3
  obtain ⟨s1, R1, A1, L1, H1, x15, x22, x23, G1, M1⟩ := setupP_run (o := o) pc c12 r19 hI hsh r26 r15
    r22 r23 hr1 hr (by norm_num) (by norm_num) (by norm_num) alA loA hiA loT hiT
  obtain ⟨t, R2, A2, N2, _, _, G2, M2⟩ := tailN_run (o := o) A1 c3 hmk
    (by rw [G1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r5)
    (by rw [G1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r11)
    (by rw [G1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r13)
  have K := cin_oriented L1 H1
  refine ⟨t, _, sibP s A Q r, R1.trans R2, by rw [show p + 41 = p + 34 + 7 by omega]; exact A2,
    sibP_lt s A Q r, ⟨cin s1 0, K, List.mem_singleton_self _, N2⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [G2 _ (by decide) (by decide) (by decide),
      G1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact r26
  · rw [G2 _ (by decide) (by decide) (by decide)]; exact x15
  · rw [G2 _ (by decide) (by decide) (by decide)]; exact x22
  · rw [G2 _ (by decide) (by decide) (by decide)]; exact x23
  · exact padOK_of pad fun a al ha lo hi => by rw [M2 a al ha (by omega), M1 a al ha (by omega)]
  · intro q ⟨h1, h2, h3, h4, h10, h12, h15, h22, h23, _, h27⟩
    rw [G2 q h1 h10 h12, G1 q h1 h2 h3 h4 h15 h22 h23 h27]
  · intro a al ha lo
    rw [M2 a al ha (by omega), M1 a al ha (by omega)]

/-- Levels 9–16: a partial sibling, a tagged chain of `n + 1` compressions, a width mask. -/
theorem lvlH_run {o : Oracle} {s : MachineState} {p A I Q hv r n mk : Nat} (h : T.H) (pc : At p s)
    (code : covers p (pre3 (hv - 1) ++ restP r ++ tailH hv n mk) = true)
    (hh : h.val + 9 = hv) (hk : T.k h = n + 1) (hb : T.b h = 256 - mk)
    (r19 : s.getReg .x19 = bv I) (hI : I < 2 ^ 24)
    (r26 : s.getReg .x26 = bv 128) (r15 : s.getReg .x15 = bv A)
    (r22 : s.getReg .x22 = bv (8 * (Q / 64))) (r23 : s.getReg .x23 = bv (Q % 64))
    (r5 : s.getReg .x5 = 0) (r11 : s.getReg .x11 = 64) (r13 : s.getReg .x13 = 0) (pad : PadOK s)
    (hX : nw s 128 4 < 2 ^ 238)
    (hr1 : 1 ≤ r) (hr : r ≤ 46) (hmk : mk < 64)
    (alA : A % 8 = 0) (loA : 32768 ≤ A) (hiA : A + 32 ≤ 68719476736)
    (loT : 32768 * 8 ≤ Q) (hiT : 8 * (Q / 64) + 16 ≤ 68719476736) :
    ∃ t L, Reach o s t L ∧ At (p + 46 + n) t ∧
      T.Rows.StepAt L (.hard h) (nodeAt I (hv - 1)) (BitVec.ofNat 256 (nw s 128 4))
        (BitVec.ofNat 256 (nw t 128 4)) ∧
      nw t 128 4 < 2 ^ (256 - mk) ∧
      t.getReg .x26 = bv 128 ∧ t.getReg .x15 = bv (A + 24) ∧
      t.getReg .x22 = bv (8 * ((Q + r) / 64)) ∧ t.getReg .x23 = bv ((Q + r) % 64) ∧ PadOK t ∧
      (∀ q, Kept q → t.getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → 192 ≤ a → t.getMem (bv a) = s.getMem (bv a)) := by
  have hv32 : hv < 32 := by have := h.isLt; omega
  obtain ⟨c12, c3⟩ := (covers_append _ _ _).mp code
  have l : (pre3 (hv - 1) ++ restP r).length = 34 := by rw [List.length_append, restP_len]; rfl
  rw [l] at c3
  obtain ⟨s1, R1, A1, L1, H1, x15, x22, x23, G1, M1⟩ := setupP_run (o := o) pc c12 r19 hI (by omega)
    r26 r15 r22 r23 hr1 (by omega) (by norm_num) (by norm_num) (by norm_num) alA loA hiA loT hiT
  have pad1 : PadOK s1 := padOK_of pad fun a al ha lo _ => M1 a al ha (by omega)
  have hS : sibP s A Q r < 2 ^ 238 :=
    lt_of_lt_of_le (sibP_lt s A Q r) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hY : nw s1 32 4 < 2 ^ 238 := by
    rw [H1]; unfold highHalf; split <;> assumption
  obtain ⟨K, t, L, KK, R2, memL, A2, N2, padT, G2, M2⟩ := tailH_run (o := o) (n := n) A1 c3 hv32 hmk
    (by rw [G1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r5)
    (by rw [G1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r11)
    (by rw [G1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r13)
    pad1 hY
  have eP : padN h = (hv + 257) * 2 ^ 240 := by
    unfold padN; rw [show h.val + 266 = hv + 257 by omega]
  have hK : K.toNat = oriented (nodeAt I (hv - 1)) (nw s 128 4) (sibP s A Q r) + 2 ^ 496 * (h.val + 10) := by
    rw [KK, L1, H1, ← oriented_halves, show h.val + 10 = hv + 1 by omega]; ring
  have step := step_hard h o.compression hX hS hK (fun j hj => by rw [eP]; exact memL j (by omega))
  have eParent : BitVec.ofNat 256 (nw t 128 4) =
      BitVec.ofNat 256 ((o.compression (ck o.compression (padN h) K (T.k h - 1))).toNat % 2 ^ T.b h) := by
    rw [N2, eP, hb, show T.k h - 1 = n by omega]
  have lt : nw t 128 4 < 2 ^ (256 - mk) := by rw [N2]; exact Nat.mod_lt _ (by positivity)
  refine ⟨t, L, R1.trans R2, by rw [show p + 46 + n = p + 34 + 12 + n by omega]; exact A2, ?_, lt,
    ?_, ?_, ?_, ?_, padT, ?_, ?_⟩
  · rw [eParent]; exact step
  · rw [G2 _ (by decide) (by decide) (by decide),
      G1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact r26
  · rw [G2 _ (by decide) (by decide) (by decide)]; exact x15
  · rw [G2 _ (by decide) (by decide) (by decide)]; exact x22
  · rw [G2 _ (by decide) (by decide) (by decide)]; exact x23
  · intro q ⟨h1, h2, h3, h4, h10, h12, h15, h22, h23, _, h27⟩
    rw [G2 q h1 h10 h12, G1 q h1 h2 h3 h4 h15 h22 h23 h27]
  · intro a al ha lo
    rw [M2 a al ha lo, M1 a al ha (by omega)]

end C20C
