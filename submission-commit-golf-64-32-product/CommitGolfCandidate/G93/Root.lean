import CommitGolfCandidate.G93.LInst

/-! # P93 permutation cap: soundness of the root comparison (pc 7076–7098). -/
namespace G93
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent.C2
open GradedTwoPermutation.Sampling GradedTwoPermutation.Checker
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

theorem reject_fail (o : Oracle) {s : MachineState} (pc : At 7096 s) :
    WP o s (fun e _ => e ≠ .success) := by
  let l := [Instr.ADDI .x5 .x0 1, .ADDI .x10 .x0 1]
  obtain ⟨r, a⟩ := straight (o := o) pc (show covers 7096 l = true by decide +kernel) (by sym [l])
  have h := halt_step (o := o) (show At 7098 (seq s l) from a) (by decide +kernel) rfl
  have z : ¬ (seq s l).getReg .x10 = 0 := by
    rw [show (seq s l).getReg .x10 = 1#64 from rfl]; decide
  rw [if_neg z] at h
  exact wp_reach r (wp_stop h (fun e => by cases e))

theorem cmp_step (o : Oracle) {s u : MachineState} {m X Y : Nat} (hm : m < 4)
    (pc : At (7077 + 4 * m) u) (mem : u.mem = s.mem)
    (r8 : u.getReg .x8 = bv Y) (r26 : u.getReg .x26 = bv X)
    (xa : X % 8 = 0) (xb : X + 32 ≤ 68719476736) (ya : Y % 8 = 0) (yb : Y + 32 ≤ 68719476736)
    {Q : Exit → List PublicRow → Prop}
    (next : ∀ v, At (7077 + 4 * (m + 1)) v → v.mem = s.mem → v.getReg .x8 = bv Y → v.getReg .x26 = bv X →
      s.getMem (bv (Y + 8 * m)) = s.getMem (bv (X + 8 * m)) → WP o v Q)
    (rej : ∀ e rs, e ≠ .success → Q e rs) : WP o u Q := by
  have code := root_blocks m hm
  let l : List Instr := [.LD .x1 .x8 (BitVec.ofNat 12 (8*m)), .LD .x2 .x26 (BitVec.ofNat 12 (8*m))]
  have h : covers (7077 + 4 * m) (l ++ [.BEQ .x1 .x2 8,
      .JAL .x0 (BitVec.ofNat 21 (4*(7096-(7077+3+4*m))))]) = true := code
  obtain ⟨cov, tail⟩ := (covers_append _ _ _).mp h
  have sk := se12 (8*m) (by omega)
  have ok : linearOK u l := by sym [l, r8, r26, sk]
  obtain ⟨run, at'⟩ := straight (o := o) pc cov ok
  set w := seq u l with hw
  have w1 : w.getReg .x1 = u.getMem (bv (Y + 8 * m)) := by rw [hw]; sym [l, r8, r26, sk]
  have w2 : w.getReg .x2 = u.getMem (bv (X + 8 * m)) := by rw [hw]; sym [l, r8, r26, sk]
  have w8 : w.getReg .x8 = bv Y := by rw [hw]; sym [l, r8, r26, sk]
  have w26 : w.getReg .x26 = bv X := by rw [hw]; sym [l, r8, r26, sk]
  have wm : w.mem = u.mem := rfl
  have op : instr (7077 + 4 * m + 2) = some (.BEQ .x1 .x2 (BitVec.ofNat 13 (4*2))) := (covers_at tail).1
  obtain ⟨t, r, at2, regs, tmem, _⟩ := beq_to (o := o) 2 (show At (7077 + 4 * m + 2) w from at') op
    (by decide) (by decide) (by omega)
  have tm : t.mem = s.mem := (funext tmem).trans (wm.trans mem)
  by_cases e : w.getReg .x1 = w.getReg .x2
  · rw [if_pos e] at at2
    refine wp_reach (run.trans r) (wp_mono (next t (by rw [show 7077 + 4 * (m + 1) = 7077 + 4 * m + 2 + 2 by ring]; exact at2)
      tm ((regs _).trans w8) ((regs _).trans w26) ?_) (fun _ _ q => q))
    have mu : ∀ a, u.getMem a = s.getMem a := fun a => congrFun mem a
    rw [w1, w2, mu, mu] at e
    exact e
  · rw [if_neg e] at at2
    have op2 : instr (7077 + 4 * m + 2 + 1) = some (.JAL .x0 (BitVec.ofNat 21 (4 * (7096 - (7077 + 4 * m + 2 + 1))))) := by
      have := (covers_at (covers_at tail).2).1
      rw [show 7096 - (7077 + 4 * m + 2 + 1) = 7096 - (7077 + 3 + 4 * m) by omega]
      exact this
    obtain ⟨v, rv, av, _⟩ := jal_to (o := o) 7096 at2 op2 (by omega) (by decide)
    exact wp_reach (run.trans (r.trans rv)) (wp_mono (reject_fail o av) (fun e' rs h' => rej e' _ h'))

theorem root_check (o : Oracle) {s : MachineState} (pc : At 7076 s)
    (r9 : s.getReg .x9 = bv 16384) (r8 : s.getReg .x8 = bv 4294971392) :
    WP o s (fun e _ => e = .success → nw s (addr 1) 4 = nw s 4294971392 4) := by
  let l : List Instr := [.ADDI .x26 .x9 32]
  obtain ⟨run, at'⟩ := straight (o := o) pc (show covers 7076 l = true by decide +kernel) (by sym [l, r9])
  have u26 : (seq s l).getReg .x26 = bv 16416 := by sym [l, r9]
  have u8 : (seq s l).getReg .x8 = bv 4294971392 := by sym [l, r8]
  have um : (seq s l).mem = s.mem := rfl
  have rej : ∀ (e : Exit) (rs : List PublicRow), e ≠ .success →
      (fun (e : Exit) (_ : List PublicRow) => e = .success → nw s (addr 1) 4 = nw s 4294971392 4) e rs :=
    fun e _ h h' => absurd h' h
  refine wp_reach run (wp_mono (Q := fun e _ => e = .success → nw s (addr 1) 4 = nw s 4294971392 4) ?_ (fun _ _ q => q))
  refine cmp_step o (m := 0) (by decide) (show At (7077 + 4 * 0) (seq s l) from at') um u8 u26
    (by decide) (by decide) (by decide) (by decide) ?_ rej
  intro v0 a0 m0 v08 v026 e0
  refine cmp_step o (m := 1) (by decide) a0 m0 v08 v026 (by decide) (by decide) (by decide) (by decide) ?_ rej
  intro v1 a1 m1 v18 v126 e1
  refine cmp_step o (m := 2) (by decide) a1 m1 v18 v126 (by decide) (by decide) (by decide) (by decide) ?_ rej
  intro v2 a2 m2 v28 v226 e2
  refine cmp_step o (m := 3) (by decide) a2 m2 v28 v226 (by decide) (by decide) (by decide) (by decide) ?_ rej
  intro v3 a3 _ _ _ e3
  refine wp_mono (accepting o (show At 7093 v3 from a3)) ?_
  intro _ _ _ _
  unfold addr
  apply nw_shift
  intro i hi
  interval_cases i
  · exact e0.symm
  · exact e1.symm
  · exact e2.symm
  · exact e3.symm

end G93
