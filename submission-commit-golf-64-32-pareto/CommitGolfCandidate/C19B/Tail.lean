import CommitGolfCandidate.C19B.Edges

/-! The cap loops spend one weighted flag per actual call (weight 1 for
[1,255], weight 12 for [256,511]). The frontier loop needs no well-formedness
assumption on its limit. -/
namespace C19B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000


theorem cap_loop (k : Nat) (s : MachineState) (hp : At 5281 s)
    (hx : regs s .x26 = k+1) (hm : k+1 ≤ 255) (hb : regs s .x9 = 16384) :
    Safe s (32 + 12*(k+1)) (wcnt s (k+1)) := by
  induction k using Nat.strong_induction_on generalizing s with
  | h k ih =>
    have latch : ∀ z, At 5291 z → regs z .x26 = k+1 → regs z .x9 = 16384 →
        Safe z (32+12*k+2) (wcnt z k) := by
      intro z h zc zb
      apply dec (a := .x26) h (by decide) rfl (by decide) (by omega)
      intro n hn x keep fc _
      have nc : regs n .x26 = k := by omega
      have nb := (keep .x9 (by decide)).trans zb
      apply branch (a := .x26) (b := .x0) (off := 8148) (q := 5281) true
        hn (by decide) rfl rfl
      · intro nz m pm rm cm _
        change regs n .x26 ≠ regs n .x0 at nz
        rw [zero] at nz
        obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
        have z' := ih j (by omega) m pm (by rw [rm]; omega) (by omega) ((rm _).trans nb)
        rw [cm,fc] at z'
        rw [hj]
        exact z'
      · intro _ m pm _ _ _
        exact (run_rootB pm).mono (by omega) (Nat.zero_le _)
    rw [show 32+12*(k+1) = (32+12*k+11)+1 by omega]
    apply flagLoad hp (by omega)
    intro n hn load x b c
    rw [hx] at load
    have f := wcnt_split1 s (j := k) (by omega)
    apply branch (a := .x1) (b := .x0) (off := 36) (q := 5291) false
      hn (by decide) rfl rfl
    · intro _ m pm rm cm _
      have l := latch m pm ((rm _).trans (x.trans hx)) ((rm _).trans (b.trans hb))
      rw [cm,c] at l
      exact l.mono (by omega) (by omega)
    · intro nz m pm rm cm _
      change regs n .x1 ≠ regs n .x0 at nz
      rw [zero] at nz
      have nonzero : mb s (1024+(k+1)) ≠ 0 := by
        intro e; simp [e] at load; contradiction
      rw [if_neg nonzero] at f
      have mc := (rm _).trans (x.trans hx)
      have mb' := (rm _).trans (b.trans hb)
      have run := run_capB pm ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (t := k) (by omega)
        (T := 32+12*k+2) (C := 0) (by omega) (by
          intro z hz z9 z26
          simpa only [Nat.zero_add] using latch z hz (z26.trans mc) (z9.trans mb'))
      rw [cm,c] at run
      exact run.mono (by omega) (by omega)

theorem cap_loop_A (k : Nat) (s : MachineState) (hp : At 14287 s)
    (hx : regs s .x26 = 256 + k) (hm : k ≤ 255) (hb : regs s .x9 = 16384) :
    Safe s (3093 + 61*(k+1)) (wcnt s (256 + k)) := by
  induction k using Nat.strong_induction_on generalizing s with
  | h k ih =>
    have latch : ∀ z, At 14345 z → regs z .x9 = 16384 → regs z .x26 = 256 + k →
        Safe z (3093 + 61*k + 3) (wcnt z (255 + k)) := by
      intro z hz zb zx
      apply dec (a := .x26) hz (by decide) (by decide +kernel) (by decide) (by omega)
      intro n hn nx nk nc _
      have nb := (nk .x9 (by decide)).trans zb
      apply plus (a := .x1) (b := .x0) (u := 256) hn (by decide) (by decide +kernel) (by decide)
      intro m hm mx mk mc _
      rw [show (signExtend12 256).toNat = 256 by decide, zero] at mx
      have mb := (mk .x9 (by decide)).trans nb
      have mx26 : regs m .x26 = 255 + k := by
        have := (mk .x26 (by decide)); omega
      apply bgeu (a := .x26) (b := .x1) (off := 7952) (q := 14287) hm (by decide)
        (by decide +kernel) (by decide +kernel)
      · intro hge u hu ru cu
        have hk0 : k ≠ 0 := by omega
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        have u26 : regs u .x26 = 256 + j := by rw [ru]; omega
        have u9 : regs u .x9 = 16384 := (ru _).trans mb
        have r' := ih j (by omega) u hu u26 (by omega) u9
        rw [cu, mc, nc] at r'
        rw [hj, show 255 + j.succ = 256 + j by omega]
        exact r'.mono (by omega) le_rfl
      · intro hlt u hu ru cu
        have hk0 : k = 0 := by omega
        rw [hk0, show 3093 + 61 * 0 = 3092 + 1 by omega]
        apply jump (q := 5281) (off := 2060884) hu (by decide +kernel) (by decide +kernel)
        intro v hv rv cv
        have v26 : regs v .x26 = 255 := by rw [rv, ru]; omega
        have v9 : regs v .x9 = 16384 := (rv _).trans ((ru _).trans mb)
        have r' := cap_loop 254 v hv v26 (by decide) v9
        rw [cv, cu, mc, nc] at r'
        simp only [Nat.reduceAdd, Nat.add_zero] at r' ⊢
        exact r'.mono (by omega) le_rfl
    have f := wcnt_splitA s k
    by_cases hz : mb s (1024 + (256 + k)) = 0
    · rw [if_pos hz, Nat.add_zero] at f
      rw [show 3093 + 61 * (k + 1) = (3093 + 61 * k + 60) + 1 by omega]
      apply flagLoadAt hp (by decide) (by decide +kernel) (by omega)
      intro n hn load x b c
      rw [hx] at load
      have hx1 : regs n .x1 = 0 := by simp [load, hz]
      rw [show 3093 + 61 * k + 60 = (3093 + 61 * k + 59) + 1 by omega]
      apply branch (a := .x1) (b := .x0) (off := 228) (q := 14345) false
        hn (by decide) (by decide +kernel) (by decide +kernel)
      · intro _ m pm rm cm _
        have l := latch m pm ((rm _).trans (b.trans hb)) ((rm _).trans (x.trans hx))
        rw [cm, c] at l
        exact l.mono (by omega) (by omega)
      · intro hne _ _ _ _ _
        simp only [Bool.false_eq_true, ↓reduceIte, zero] at hne
        exact (hne hx1).elim
    · rw [if_neg hz] at f
      have run := run_loopAB hp ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (t := 255 + k) (by omega)
        (T := 3093 + 61 * k + 3) (C := 0) (by omega) (by
          intro z hz9 z9 z26
          simpa only [Nat.zero_add] using latch z hz9 (z9.trans hb) (z26.trans hx))
      exact run.mono (by omega) (by omega)

theorem pad {s : MachineState} (hp : At 5274 s) (hb : regs s .x9 = 16384) :
    Safe s 18720 (wcnt s 511) := by
  have r := run_padB hp (t := 511) le_rfl (T := 18709) (C := 0) (by decide) (by
    intro z hz x b
    have c := cap_loop_A 255 z hz x (by decide) (b.trans hb)
    rw [show 256 + 255 = 511 by decide] at c
    exact c.mono (by decide) (by omega))
  exact r.mono (by decide) (by omega)

theorem frontier (k : Nat) (s : MachineState) (hp : At 5221 s)
    (bound : 68719476736 < regs s .x20 + 2*(k+1)) (hb : regs s .x9 = 16384) :
    Safe s (18722+31*k) (wcnt s 511) := by
  induction k using Nat.strong_induction_on generalizing s with
  | h k ih =>
    rw [show 18722+31*k = 18721+31*k+1 by omega]
    apply branch (a := .x20) (b := .x21) (off := 212) (q := 5274) false hp (by decide) rfl rfl
    · intro _ n hn r c _
      have a := pad hn ((r _).trans hb)
      rw [c] at a
      exact a.mono (by omega) le_rfl
    · intro _ n hn r c _
      rw [show 18721+31*k = 18720+31*k+1 by omega]
      apply indexLoad hn
      intro z hz valid num addr b f
      rw [r] at valid
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      have base := b.trans ((r _).trans hb)
      have run := run_frontB hz ⟨Nat.zero_le _,num⟩ ⟨by omega,by omega⟩ (t := 511) le_rfl
        (T := 18722+31*j+2) (C := 0) (by omega) (by
          intro m pm x y
          apply plus (a := .x20) (b := .x20) (u := 2) pm (by decide) rfl (by decide)
          intro l pl xl k' c' _
          rw [show (signExtend12 2).toNat = 2 by decide,x,addr,r] at xl
          have bl := (k' .x9 (by decide)).trans (y.trans base)
          apply jump (q := 5221) (off := 2096944) pl rfl rfl
          intro v pv rv cv
          have lower : 68719476736 < regs v .x20 + 2*(j+1) := by rw [rv]; omega
          have a := ih j (by omega) v pv lower ((rv _).trans bl)
          rw [cv,c'] at a
          exact a.mono le_rfl (by omega))
      rw [f,c] at run
      exact run.mono (by omega) (by omega)

theorem front_start {s : MachineState} (hp : At 5221 s) (hb : regs s .x9 = 16384) :
    Safe s 1065151908130 (wcnt s 511) :=
  frontier 34359738368 s hp (by omega) hb

end C19B
