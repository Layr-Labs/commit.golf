import CommitGolfCandidate.C20P.Bump
import CommitGolfCandidate.C20P.MkSnoc

/-! # C20-P. One iteration of the P93 check mark loop (pc 13..31). -/
namespace C20P
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

/-- The cap ancestors of index `I` are marked. -/
def Occ (s : MachineState) (I : Nat) : Prop :=
  s.getByte (bv (1024 + nodeAt I 15)) = 1 ∧ s.getByte (bv (1024 + nodeAt I 16)) = 1 ∧
  s.getByte (bv (1024 + nodeAt I 17)) = 1 ∧ s.getByte (bv (1024 + 32 + I / 2 ^ 17 / 6)) = 1 ∧
  s.getByte (bv (1024 + 16 + I / 2 ^ 17 / 30)) = 1

theorem Occ.grow {s t : MachineState} {I : Nat} (h : Occ s I) (g : Grow s t) (hI : I < 16777216) :
    Occ t I := by
  have n15 : nodeAt I 15 < 1024 := by unfold nodeAt; norm_num; omega
  have n16 : nodeAt I 16 < 1024 := by unfold nodeAt; norm_num; omega
  have n17 : nodeAt I 17 < 1024 := by unfold nodeAt; norm_num; omega
  exact ⟨g.one (by omega) h.1, g.one (by omega) h.2.1, g.one (by omega) h.2.2.1,
    g.one (by omega) h.2.2.2.1, g.one (by omega) h.2.2.2.2⟩

/-- The groups of the first `j` sorted positions. -/
def grp (x : CheckInput) (j : Nat) : List Nat :=
  ((ordered x.positions).take j).map (fun i => nodeAt i.val.val 15)

structure MarkInv (x : CheckInput) (j : Nat) (s : MachineState) : Prop where
  pc : At (if j = x.positions.card then 32 else 13) s
  x1 : s.getReg .x1 = bv (ixAddr j)
  x2 : s.getReg .x2 = bv (x.positions.card - j)
  x3 : s.getReg .x3 = 1
  x8 : s.getReg .x8 = bv 4294971392
  x9 : s.getReg .x9 = bv 16384
  x14 : s.getReg .x14 = bv 17314086912
  x15 : s.getReg .x15 = bv 34359738368
  x16 : s.getReg .x16 = bv x.positions.card
  x17 : s.getReg .x17 = bv x.proof.length
  x18 : s.getReg .x18 = bv 17179869184
  bits : ∀ n, n < 1024 → Bit (flagOf s n)
  occ : ∀ k (hk : k < (ordered x.positions).length), k < j → Occ s ((ordered x.positions)[k]).val.val
  up : Up (checkStart x) s
  exact : ∀ n, n < 1024 → flagOf s n = if mk (grp x j) n then 1 else 0
  low : ∀ y, y < 1024 → s.getByte (bv y) = (checkStart x).getByte (bv y)

theorem div43 : ∀ c, c < 128 → c * 43 / 256 = c / 6 := by decide
theorem div52 : ∀ c, c < 128 → c / 6 * 52 / 256 = c / 30 := by decide

/-- Body 13..30: mark the five cap ancestors of `I` and the root. -/
theorem body_run {o : Oracle} {s : MachineState} {j I : Nat} (pc : At 13 s)
    (x1 : s.getReg .x1 = bv (ixAddr j)) (hj : j < 16777216)
    (idx : s.getMem (bv (ixAddr j)) = bv I) (hI : I < 16777216) (x3 : s.getReg .x3 = 1) :
    ∃ t, Reach o s t [] ∧ At 29 t ∧ Grow s t ∧ Occ t I ∧
      (∀ q, q ≠ .x4 → q ≠ .x6 → t.getReg q = s.getReg q) ∧
      (∀ n, n < 1024 → flagOf t n = if hitN (nodeAt I 15) n then 1 else flagOf s n) := by
  obtain ⟨s1, r1, a1, v1, k1, m1⟩ := load_run (o := o) pc c13 x1 hj idx hI
  obtain ⟨s2, r2, a2, k2, g2, b2, e2⟩ := sb_run (o := o) a1 i15 (by norm_num) v1
    ((k1 .x3 (by decide)).trans x3) (by omega) (by omega)
  obtain ⟨s3, r3, a3, v3, k3, m3⟩ := shr_run (o := o) a2 c16 (by norm_num)
    ((k2 .x4).trans v1) (by omega)
  obtain ⟨s4, r4, a4, k4, g4, b4, e4⟩ := sb_run (o := o) a3 i17 (by norm_num) v3
    ((k3 .x3 (by decide)).trans ((k2 .x3).trans ((k1 .x3 (by decide)).trans x3))) (by omega) (by omega)
  obtain ⟨s5, r5, a5, v5, k5, m5⟩ := shr_run (o := o) a4 c18 (by norm_num)
    ((k4 .x4).trans v3) (by omega)
  have x3' : s5.getReg .x3 = 1 := by
    rw [k5 .x3 (by decide), k4, k3 .x3 (by decide), k2, k1 .x3 (by decide), x3]
  obtain ⟨s6, r6, a6, k6, g6, b6, e6⟩ := sb_run (o := o) a5 i19 (by norm_num) v5 x3' (by omega) (by omega)
  have hc : I / 2 ^ 15 / 2 ^ 1 / 2 ^ 1 < 128 := by omega
  obtain ⟨s7, r7, a7, v7, k7, m7⟩ := mulshr_run (o := o) a6 c20 (by norm_num)
    ((k6 .x4).trans v5) (by omega)
  have x3'' : s7.getReg .x3 = 1 := by rw [k7 .x3 (by decide) (by decide), k6]; exact x3'
  rw [div43 _ hc] at v7
  obtain ⟨s8, r8, a8, k8, g8, b8, e8⟩ := sb_run (o := o) a7 i23 (by norm_num) v7 x3'' (by omega) (by omega)
  obtain ⟨s9, r9, a9, v9, k9, m9⟩ := mulshr_run (o := o) a8 c24 (by norm_num)
    ((k8 .x4).trans v7) (by omega)
  rw [div52 _ hc] at v9
  have x3''' : s9.getReg .x3 = 1 := by rw [k9 .x3 (by decide) (by decide), k8]; exact x3''
  obtain ⟨s10, r10, a10, k10, g10, b10, e10⟩ := sb_run (o := o) a9 i27 (by norm_num) v9 x3''' (by omega)
    (by omega)
  obtain ⟨s11, r11, a11, k11, g11, b11, e11⟩ := sb_run (o := o) (v := 0) a10 i28 (by norm_num)
    (by rw [getReg_x0']; rfl) ((k10 .x3).trans x3''') (by omega) (by omega)
  have G : Grow s s11 :=
    (Grow.ofMem m1).trans (g2.trans ((Grow.ofMem m3).trans (g4.trans ((Grow.ofMem m5).trans
      (g6.trans ((Grow.ofMem m7).trans (g8.trans ((Grow.ofMem m9).trans (g10.trans g11)))))))))
  refine ⟨s11, r1.trans (r2.trans (r3.trans (r4.trans (r5.trans (r6.trans (r7.trans (r8.trans
    (r9.trans (r10.trans r11))))))))), a11, G, ?_, ?_, ?_⟩
  · have e15 : 1024 + nodeAt I 15 = I / 2 ^ 15 + 1536 := by unfold nodeAt; norm_num; omega
    have e16 : 1024 + nodeAt I 16 = I / 2 ^ 15 / 2 ^ 1 + 1280 := by unfold nodeAt; norm_num; omega
    have e17 : 1024 + nodeAt I 17 = I / 2 ^ 15 / 2 ^ 1 / 2 ^ 1 + 1152 := by unfold nodeAt; norm_num; omega
    have eT : 1024 + 32 + I / 2 ^ 17 / 6 = I / 2 ^ 15 / 2 ^ 1 / 2 ^ 1 / 6 + 1056 := by
      have : I / 2 ^ 17 = I / 2 ^ 15 / 2 ^ 1 / 2 ^ 1 := by omega
      rw [this]; omega
    have eU : 1024 + 16 + I / 2 ^ 17 / 30 = I / 2 ^ 15 / 2 ^ 1 / 2 ^ 1 / 30 + 1040 := by
      have : I / 2 ^ 17 = I / 2 ^ 15 / 2 ^ 1 / 2 ^ 1 := by omega
      rw [this]; omega
    have g3_11 : Grow s2 s11 := (Grow.ofMem m3).trans (g4.trans ((Grow.ofMem m5).trans
      (g6.trans ((Grow.ofMem m7).trans (g8.trans ((Grow.ofMem m9).trans (g10.trans g11)))))))
    have g5_11 : Grow s4 s11 := (Grow.ofMem m5).trans
      (g6.trans ((Grow.ofMem m7).trans (g8.trans ((Grow.ofMem m9).trans (g10.trans g11)))))
    have g7_11 : Grow s6 s11 := (Grow.ofMem m7).trans (g8.trans ((Grow.ofMem m9).trans (g10.trans g11)))
    have g9_11 : Grow s8 s11 := (Grow.ofMem m9).trans (g10.trans g11)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [e15]; exact g3_11.one (by omega) b2
    · rw [e16]; exact g5_11.one (by omega) b4
    · rw [e17]; exact g7_11.one (by omega) b6
    · rw [eT]; exact g9_11.one (by omega) b8
    · rw [eU]; exact g11.one (by omega) b10
  · intro q h4 h6
    rw [k11, k10, k9 q h4 h6, k8, k7 q h4 h6, k6, k5 q h4, k4, k3 q h4, k2, k1 q h4]
  · intro n hn
    have hG : nodeAt I 15 = 512 + I / 32768 := by unfold nodeAt; norm_num; omega
    unfold flagOf
    rw [e11 _ (by omega), e10 _ (by omega), byte_congr m9, e8 _ (by omega), byte_congr m7,
      e6 _ (by omega), byte_congr m5, e4 _ (by omega), byte_congr m3, e2 _ (by omega), byte_congr m1]
    simp only [hitN, hG, Bool.or_eq_true, decide_eq_true_eq]
    split_ifs <;> first | rfl | omega

end C20P
