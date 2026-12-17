import CommitGolfCandidate.C19B.Edges

/-! The cap loop spends one flag per actual call. The frontier loop needs no
well-formedness assumption on its limit. A continuing halfword load must be in
the 36-bit memory, and the pointer advances by exactly two without wrapping. -/
namespace C19B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000


theorem cap_loop (k : Nat) (s : MachineState) (hp : At 5277 s)
    (hx : regs s .x26 = k+1) (hm : k+1 ≤ 255) (hb : regs s .x9 = 16384) :
    Safe s (32 + 12*(k+1)) (cnt s (k+1)) := by
  induction k using Nat.strong_induction_on generalizing s with
  | h k ih =>
    have latch : ∀ z, At 5287 z → regs z .x26 = k+1 → regs z .x9 = 16384 →
        Safe z (32+12*k+2) (cnt z k) := by
      intro z h zc zb
      apply dec (a := .x26) h (by decide) rfl (by decide) (by omega)
      intro n hn x keep fc
      have nc : regs n .x26 = k := by omega
      have nb := (keep .x9 (by decide)).trans zb
      apply branch (a := .x26) (b := .x0) (off := 8148) (q := 5277) true
        hn (by decide) rfl rfl
      · intro nz m pm rm cm
        change regs n .x26 ≠ regs n .x0 at nz
        rw [zero] at nz
        obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
        have z' := ih j (by omega) m pm (by rw [rm]; omega) (by omega) ((rm _).trans nb)
        rw [cm,fc] at z'
        rw [hj]
        exact z'
      · intro _ m pm _ _
        exact (run_rootB pm).mono (by omega) (Nat.zero_le _)
    rw [show 32+12*(k+1) = (32+12*k+11)+1 by omega]
    apply flagLoad hp (by omega)
    intro n hn load x b c
    rw [hx] at load
    have f := cnt_split s k
    apply branch (a := .x1) (b := .x0) (off := 36) (q := 5287) false
      hn (by decide) rfl rfl
    · intro _ m pm rm cm
      have l := latch m pm ((rm _).trans (x.trans hx)) ((rm _).trans (b.trans hb))
      rw [cm,c] at l
      exact l.mono (by omega) (by omega)
    · intro nz m pm rm cm
      change regs n .x1 ≠ regs n .x0 at nz
      rw [zero] at nz
      have nonzero : mb s (1024+(k+1)) ≠ 0 := by
        intro e; simp [e] at load; contradiction
      rw [ite_eq_right nonzero] at f
      have mc := (rm _).trans (x.trans hx)
      have mb' := (rm _).trans (b.trans hb)
      have run := run_capB pm ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (t := k) (by omega)
        (T := 32+12*k+2) (C := 0) (by omega) (by
          intro z hz z9 z26
          simpa only [Nat.zero_add] using latch z hz (z26.trans mc) (z9.trans mb'))
      rw [cm,c] at run
      exact run.mono (by omega) (by omega)

theorem pad {s : MachineState} (hp : At 5270 s) (hb : regs s .x9 = 16384) :
    Safe s 3100 (cnt s 255) := by
  have r := run_padB hp (t := 255) le_rfl (T := 3092) (C := 0) (by decide) (by
    intro z hz x b
    simpa only [Nat.zero_add] using cap_loop 254 z hz x (by decide) (b.trans hb))
  exact r.mono (by decide) (by omega)

theorem frontier (k : Nat) (s : MachineState) (hp : At 5217 s)
    (bound : 68719476736 < regs s .x20 + 2*(k+1)) (hb : regs s .x9 = 16384) :
    Safe s (3102+31*k) (cnt s 255) := by
  induction k using Nat.strong_induction_on generalizing s with
  | h k ih =>
    rw [show 3102+31*k = 3101+31*k+1 by omega]
    apply branch (a := .x20) (b := .x21) (off := 212) (q := 5270) false hp (by decide) rfl rfl
    · intro _ n hn r c
      have a := pad hn ((r _).trans hb)
      rw [c] at a
      exact a.mono (by omega) le_rfl
    · intro _ n hn r c
      rw [show 3101+31*k = 3100+31*k+1 by omega]
      apply indexLoad hn
      intro z hz valid num addr b f
      rw [r] at valid
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      have base := b.trans ((r _).trans hb)
      have run := run_frontB hz ⟨Nat.zero_le _,num⟩ ⟨by omega,by omega⟩ (t := 255) le_rfl
        (T := 3102+31*j+2) (C := 0) (by omega) (by
          intro m pm x y
          apply plus (a := .x20) (b := .x20) (u := 2) pm (by decide) rfl (by decide)
          intro l pl xl k' c'
          rw [show (signExtend12 2).toNat = 2 by decide,x,addr,r] at xl
          have bl := (k' .x9 (by decide)).trans (y.trans base)
          apply jump (q := 5217) (off := 2096944) pl rfl rfl
          intro v pv rv cv
          have lower : 68719476736 < regs v .x20 + 2*(j+1) := by rw [rv]; omega
          have a := ih j (by omega) v pv lower ((rv _).trans bl)
          rw [cv,c'] at a
          rw [Nat.zero_add]
          exact a)
      rw [f,c] at run
      exact run.mono (by omega) (by omega)

theorem front_start {s : MachineState} (hp : At 5217 s) (hb : regs s .x9 = 16384) :
    Safe s 1065151892510 (cnt s 255) :=
  frontier 34359738368 s hp (by omega) hb

end C19B
