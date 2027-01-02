import CommitGolfCandidate.G93.UStage
import CommitGolfCandidate.G93.CapPaths

/-! # P93 permutation cap: the `PermSpec` obligation (pc 5309–7098). -/
namespace G93
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent.C2
open GradedTwoPermutation.Sampling GradedTwoPermutation.Checker
open GradedParent.P93 (capWindow capChild)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

theorem lcs_getD (s : MachineState) {N0 nc k : Nat} (hk : k < nc) : (lcs s N0 nc).getD k 0 = value s (N0 + k) := by
  unfold lcs
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

theorem lcs_length (s : MachineState) (N0 nc : Nat) : (lcs s N0 nc).length = nc := by simp [lcs]

theorem lcs_canon {s : MachineState} {N0 nc : Nat} (sm : Small s) (lo : 128 ≤ N0) (hi : N0 + nc ≤ 1024) :
    ∀ v ∈ lcs s N0 nc, GradedParent.C2.T.Rows.Canonical v := by
  intro v hv
  simp only [lcs, List.mem_map, List.mem_range] at hv
  obtain ⟨k, hk, rfl⟩ := hv
  exact canonical_of_small sm (by omega) (by omega)

theorem frame_refl {s t : MachineState} (h : ∀ c, t.getMem c = s.getMem c) (a b : Nat) : Frame s t a b :=
  fun c _ _ _ _ => h _

def setupL : List Instr := [.ADDI .x11 .x0 200, .ADDI .x13 .x0 1, .ADDI .x14 .x9 0, .ADDI .x14 .x14 1024,
  .ADDI .x14 .x14 1024, .ADDI .x14 .x14 1024, .ADDI .x14 .x14 1024]

set_option maxHeartbeats 6000000 in
theorem perm_spec : PermSpec := by
  intro o x t0 pe
  have g := pe.regs
  -- setup 5309–5315
  have z0 : t0.getReg .x0 = bv 0 := rfl
  obtain ⟨R0, A0⟩ := straight (o := o) pe.pc (show covers 5309 setupL = true by decide +kernel)
    (by sym [setupL, z0, g.x9])
  set s1 := seq t0 setupL with hs1
  have s11 : s1.getReg .x11 = 200 := by rw [hs1]; sym [setupL, z0, g.x9]
  have s13 : s1.getReg .x13 = 1 := by rw [hs1]; sym [setupL, z0, g.x9]
  have s14 : s1.getReg .x14 = bv (addr 128) := by unfold addr; rw [hs1]; sym [setupL, z0, g.x9]
  have sk : ∀ q, q ≠ .x11 → q ≠ .x13 → q ≠ .x14 → s1.getReg q = t0.getReg q := by
    intro q a b c; have a' := Ne.symm a; have b' := Ne.symm b; have c' := Ne.symm c
    rw [hs1]; sym [setupL, z0, g.x9, a, b, c, a', b', c']
  have f01 : Frame t0 s1 16384 16384 := frame_refl (fun c => by rw [hs1]; rfl) 16384 16384
  have s9 : s1.getReg .x9 = bv 16384 := (sk _ (by decide) (by decide) (by decide)).trans g.x9
  have s5 : s1.getReg .x5 = 0 := (sk _ (by decide) (by decide) (by decide)).trans g.x5
  have s8 : s1.getReg .x8 = bv 4294971392 := (sk _ (by decide) (by decide) (by decide)).trans g.x8
  -- T_0 … T_20
  obtain ⟨t1, L1, R1, h1⟩ := t_loop o (show At 5316 s1 from A0) s14 s9 s5 s11 s13 21 le_rfl
  have k1 : ∀ q, q ≠ .x1 → q ≠ .x10 → q ≠ .x12 → q ≠ .x14 → t1.getReg q = s1.getReg q := h1.regs
  have m1 : Frame s1 t1 (addr 32) (addr (32 + 21)) := h1.mem
  -- T_21
  obtain ⟨t2, L2, R2, A2, k2, m2r, h2⟩ := lblock_run o (A := addr 254) (F := 53) (off0 := 0) (nc := 2) (level := 1)
    (D := 53) (N0 := 254) (ra := .x14) (by decide) (by decide) h1.pc (by decide) (by decide) t21_head t21_code
    (by decide) h1.x14 (by rfl) (by unfold addr; omega) (by decide) (by unfold addr; omega) (by decide)
    (by unfold addr; omega) (by decide) (by decide)
    ((k1 _ (by decide) (by decide) (by decide) (by decide)).trans s9)
    ((k1 _ (by decide) (by decide) (by decide) (by decide)).trans s5)
    ((k1 _ (by decide) (by decide) (by decide) (by decide)).trans s11)
    ((k1 _ (by decide) (by decide) (by decide) (by decide)).trans s13)
  have m2 : Frame t1 t2 (addr 53) (addr 53 + 32) := m2r
  obtain ⟨t3, R3, A3, _, g3, mt3⟩ := tail14_run (o := o) (A := addr 254) (show At 6729 t2 from A2) t21_tail
    ((k2 _ (by decide) (by decide) (by decide)).trans h1.x14) (by unfold addr; omega)
  have f23 : Frame t2 t3 16384 16384 := frame_refl mt3 16384 16384
  have k3 : ∀ q, q ≠ .x1 → q ≠ .x10 → q ≠ .x12 → q ≠ .x14 → t3.getReg q = s1.getReg q := by
    intro q a b c d; rw [g3 q d, k2 q a b c, k1 q a b c d]
  -- U_0 … U_3
  obtain ⟨t4, L4, R4, h4⟩ := u_loop o (show At 6730 t3 from A3)
    ((k3 _ (by decide) (by decide) (by decide) (by decide)).trans s9)
    ((k3 _ (by decide) (by decide) (by decide) (by decide)).trans s5)
    ((k3 _ (by decide) (by decide) (by decide) (by decide)).trans s11)
    ((k3 _ (by decide) (by decide) (by decide) (by decide)).trans s13) 4 le_rfl
  have k4 : ∀ q, q ≠ .x1 → q ≠ .x10 → q ≠ .x12 → q ≠ .x14 → t4.getReg q = s1.getReg q := by
    intro q a b c d; rw [h4.regs q a b c, k3 q a b c d]
  have m4 : Frame t3 t4 (addr 16) (addr (16 + 4)) := h4.mem
  -- U_4
  obtain ⟨t5, L5, R5, A5, k5, m5r, h5⟩ := lblock_run o (A := 16384) (F := 20) (off0 := 1664) (nc := 2) (level := 2)
    (D := 20) (N0 := 52) (ra := .x9) (by decide) (by decide) h4.pc (by decide) (by decide) u4_head u4_code
    (by decide) ((k4 _ (by decide) (by decide) (by decide) (by decide)).trans s9) (by unfold addr; rfl) (by decide)
    (by decide) (by decide) (by decide) (by unfold addr; omega) (by decide) (by decide)
    ((k4 _ (by decide) (by decide) (by decide) (by decide)).trans s9)
    ((k4 _ (by decide) (by decide) (by decide) (by decide)).trans s5)
    ((k4 _ (by decide) (by decide) (by decide) (by decide)).trans s11)
    ((k4 _ (by decide) (by decide) (by decide) (by decide)).trans s13)
  have m5 : Frame t4 t5 (addr 20) (addr 20 + 32) := m5r
  have k5 : ∀ q, q ≠ .x1 → q ≠ .x10 → q ≠ .x12 → q ≠ .x14 → t5.getReg q = s1.getReg q := by
    intro q a b c d; rw [k5 q a b c, k4 q a b c d]
  -- root window
  obtain ⟨t6, L6, R6, A6, k6, m6r, h6⟩ := lbody_run o (A := 16384) (off0 := 512) (nc := 5) (level := 3)
    (D := 1) (N0 := 16) (ra := .x9) (by decide) (by decide) (show At 7018 t5 from A5) root_code
    (by decide) ((k5 _ (by decide) (by decide) (by decide) (by decide)).trans s9) (by unfold addr; rfl) (by decide)
    (by decide) (by decide) (by decide) (by unfold addr; omega) (by decide) (by decide)
    ((k5 _ (by decide) (by decide) (by decide) (by decide)).trans s9)
    ((k5 _ (by decide) (by decide) (by decide) (by decide)).trans s5)
    ((k5 _ (by decide) (by decide) (by decide) (by decide)).trans s11)
    ((k5 _ (by decide) (by decide) (by decide) (by decide)).trans s13)
  have m6 : Frame t5 t6 (addr 1) (addr 1 + 32) := m6r
  have k6 : ∀ q, q ≠ .x1 → q ≠ .x10 → q ≠ .x12 → q ≠ .x14 → t6.getReg q = s1.getReg q := by
    intro q a b c d; rw [k6 q a b c, k5 q a b c d]
  have R := R0.trans (R1.trans (R2.trans (R3.trans (R4.trans (R5.trans R6)))))
  refine wp_reach R (wp_mono (root_check o (show At 7076 t6 from A6)
    ((k6 _ (by decide) (by decide) (by decide) (by decide)).trans s9)
    ((k6 _ (by decide) (by decide) (by decide) (by decide)).trans s8)) ?_)
  intro e ts H ok i hi
  have rootEq := H ok
  -- the commitment buffer is untouched
  have cm : nw t6 4294971392 4 = x.commitment.toNat := by
    rw [m6.nwk (by decide) (by decide) (by decide) (Or.inr (by unfold addr; omega)),
      m5.nwk (by decide) (by decide) (by decide) (Or.inr (by unfold addr; omega)),
      m4.nwk (by decide) (by decide) (by decide) (Or.inr (by unfold addr; omega)),
      f23.nwk (by decide) (by decide) (by decide) (Or.inr (by omega)),
      m2.nwk (by decide) (by decide) (by decide) (Or.inr (by unfold addr; omega)),
      m1.nwk (by decide) (by decide) (by decide) (Or.inr (by unfold addr; omega)),
      f01.nwk (by decide) (by decide) (by decide) (Or.inr (by omega))]
    exact pe.commitment
  have b : i.val < 16777216 := i.isLt
  obtain ⟨fT, fU⟩ := pe.marks i hi
  generalize hc : i.val / 2 ^ 17 = c at fT fU ⊢
  have c128 : c < 128 := by omega
  -- flags along the run
  have fl3 : ∀ n, n < 1024 → flag t3 n = flag t0 n := by
    intro n hn
    rw [f23.flagk (by decide) hn, m2.flagk (by unfold addr; omega) hn, m1.flagk (by unfold addr; omega) hn,
      f01.flagk (by omega) hn]
  -- value of node `128 + c`
  have v1 : ∀ n, n < 1024 → value s1 n = value t0 n := fun n hn => f01.valk hn (Or.inr (by unfold addr; omega))
  -- the T step
  have sT : C18.CapStep (L1 ++ L2) 1 (c % 6) (value t0 (128 + c)) (value t3 (32 + c / 6)) := by
    by_cases j21 : c / 6 < 21
    · obtain ⟨y, hy, hv⟩ := h1.done (c / 6) j21 (by rw [f01.flagk (by omega) (by omega)]; exact fT)
      refine ⟨tcs s1 (c / 6), ?_, ?_, y, List.mem_append_left _ hy, ?_⟩
      · show (lcs s1 (128 + 6 * (c / 6)) 6).getD (c % 6) 0 = _
        rw [lcs_getD s1 (by omega), v1 _ (by omega)]; congr 1; omega
      · apply C18.wf_one
        show ∀ v ∈ lcs s1 (128 + 6 * (c / 6)) 6, _
        intro v hv
        have e : lcs s1 (128 + 6 * (c / 6)) 6 = lcs t0 (128 + 6 * (c / 6)) 6 :=
          f01.lcsk (by omega) (Or.inr (by unfold addr; omega))
        rw [e] at hv
        exact lcs_canon pe.small (by omega) (by omega) v hv
      · rw [f23.valk (by omega) (Or.inr (by unfold addr; omega)), m2.valk (by omega) (Or.inl (by unfold addr; omega))]
        exact hv
    · have j : c / 6 = 21 := by omega
      have fT' := fT
      rw [j] at fT'
      obtain ⟨y, hy, hv⟩ := h2 (by rw [m1.flagk (by unfold addr; omega) (by omega), f01.flagk (by omega) (by omega)]; exact fT')
      have e : lcs t1 254 2 = lcs t0 254 2 := by
        rw [m1.lcsk (by omega) (Or.inr (by unfold addr; omega)), f01.lcsk (by omega) (Or.inr (by unfold addr; omega))]
      rw [e] at hy
      refine ⟨lcs t0 254 2, ?_, C18.wf_one (lcs_canon pe.small (by omega) (by omega)), y, List.mem_append_right _ hy, ?_⟩
      · rw [lcs_getD t0 (by omega)]; congr 1; omega
      · rw [j, f23.valk (by omega) (Or.inr (by unfold addr; omega))]; exact hv
  -- the U step
  have sU : C18.CapStep (L4 ++ L5) 2 (c / 6 % 5) (value t3 (32 + c / 6)) (value t5 (16 + c / 30)) := by
    by_cases k4' : c / 30 < 4
    · obtain ⟨y, hy, hv⟩ := h4.done (c / 30) k4' (by rw [fl3 _ (by omega)]; exact fU)
      refine ⟨lcs t3 (32 + 5 * (c / 30)) 5, ?_, C18.wf_upper (Or.inl rfl) (by rw [lcs_length]), y,
        List.mem_append_left _ hy, ?_⟩
      · rw [lcs_getD t3 (by omega)]; congr 1; omega
      · rw [m5.valk (by omega) (Or.inl (by unfold addr; omega))]; exact hv
    · have k : c / 30 = 4 := by omega
      have fU' := fU
      rw [k] at fU'
      obtain ⟨y, hy, hv⟩ := h5 (by rw [m4.flagk (by unfold addr; omega) (by omega), fl3 _ (by omega)]; exact fU')
      have e : lcs t4 52 2 = lcs t3 52 2 := m4.lcsk (by omega) (Or.inr (by unfold addr; omega))
      rw [e] at hy
      refine ⟨lcs t3 52 2, ?_, C18.wf_upper (Or.inl rfl) (by rw [lcs_length]; omega), y, List.mem_append_right _ hy, ?_⟩
      · rw [lcs_getD t3 (by omega)]; congr 1; omega
      · rw [k]; exact hv
  -- the root step
  have sR : C18.CapStep L6 3 (c / 30) (value t5 (16 + c / 30)) x.commitment := by
    obtain ⟨y, hy, hv⟩ := h6
    refine ⟨lcs t5 16 5, by rw [lcs_getD t5 (by omega)], C18.wf_upper (Or.inr rfl) (by rw [lcs_length]), y, hy, ?_⟩
    rw [← hv]
    unfold value
    rw [rootEq, cm]
    apply BitVec.eq_of_toNat_eq
    show x.commitment.toNat = x.commitment.toNat % 2 ^ 256
    exact (Nat.mod_eq_of_lt (show x.commitment.toNat < 2 ^ 256 from x.commitment.isLt)).symm
  refine ⟨value t3 (32 + c / 6), value t5 (16 + c / 30), sT.mono ?_, sU.mono ?_, sR.mono ?_⟩
  · intro v hv
    simp only [List.mem_append] at hv ⊢
    rcases hv with h | h
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
  · intro v hv
    simp only [List.mem_append] at hv ⊢
    rcases hv with h | h
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · intro v hv
    simp only [List.mem_append] at ⊢
    exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hv))))))

end G93
