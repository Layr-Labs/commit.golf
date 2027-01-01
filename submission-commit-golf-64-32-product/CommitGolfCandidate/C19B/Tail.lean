import CommitGolfCandidate.C19B.CapChain

/-! P93: the height-16 loop (flags [256,511], weight 17), the height-17 loop (flags [128,255],
weight 1), the permutation cap stage (`cap_stage`), the padding check and the frontier loop.
The frontier loop needs no well-formedness assumption on its limit. -/
namespace C19B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem cap_loop (k : Nat) (s : MachineState) (hp : At 5296 s)
    (hx : regs s .x26 = k+1) (hm : k+1 ≤ 255) (hlo : 128 ≤ k+1) (hb : regs s .x9 = 16384) :
    Safe s (1791 + 13*(k+1)) (wcnt s (k+1)) := by
  induction k using Nat.strong_induction_on generalizing s with
  | h k ih =>
    have latch : ∀ z, At 5306 z → regs z .x26 = k+1 → regs z .x9 = 16384 →
        Safe z (1791+13*k+3) (wcnt z k) := by
      intro z h zc zb
      apply dec (a := .x26) h (by decide) rfl (by decide) (by omega)
      intro n hn x keep fc _
      have nc : regs n .x26 = k := by omega
      have nb := (keep .x9 (by decide)).trans zb
      apply plus (a := .x1) (b := .x0) (u := 127) hn (by decide) rfl (by decide)
      intro m hm mx mk mc _
      rw [show (signExtend12 127).toNat = 127 by decide, zero] at mx
      have mx' : regs m .x1 = 127 := by omega
      have mb := (mk .x9 (by decide)).trans nb
      have m26 : regs m .x26 = k := (mk .x26 (by decide)).trans nc
      apply branch (a := .x26) (b := .x1) (off := 8144) (q := 5296) true
        hm (by decide) rfl rfl
      · intro nz y py ry cy _
        change regs m .x26 ≠ regs m .x1 at nz
        rw [m26, mx'] at nz
        obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
        have z' := ih j (by omega) y py (by rw [ry]; omega) (by omega) (by omega) ((ry _).trans mb)
        rw [cy, mc, fc] at z'
        subst hj
        exact z'.mono (by omega) le_rfl
      · intro eq y py ry cy _
        change regs m .x26 = regs m .x1 at eq
        rw [m26, mx'] at eq
        have r := cap_stage py ((ry _).trans mb)
        rw [cy, mc, fc] at r
        subst eq
        exact r.mono (by omega) le_rfl
    rw [show 1791+13*(k+1) = (1791+13*k+12)+1 by omega]
    apply flagLoad hp (by omega)
    intro n hn load x b c
    rw [hx] at load
    have f := wcnt_split1 s (j := k) (by omega) (by omega)
    apply branch (a := .x1) (b := .x0) (off := 36) (q := 5306) false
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
        (T := 1791+13*k+3) (C := 0) (by omega) (by
          intro z hz z9 z26
          simpa only [Nat.zero_add] using latch z hz (z26.trans mc) (z9.trans mb'))
      rw [cm,c] at run
      exact run.mono (by omega) (by omega)

theorem cap_loop_A (k : Nat) (s : MachineState) (hp : At 15305 s)
    (hx : regs s .x26 = 256 + k) (hm : k ≤ 255) (hb : regs s .x9 = 16384) :
    Safe s (5107 + 61*(k+1)) (wcnt s (256 + k)) := by
  induction k using Nat.strong_induction_on generalizing s with
  | h k ih =>
    have latch : ∀ z, At 15363 z → regs z .x9 = 16384 → regs z .x26 = 256 + k →
        Safe z (5107 + 61*k + 3) (wcnt z (255 + k)) := by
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
      apply bgeu (a := .x26) (b := .x1) (off := 7952) (q := 15305) hm (by decide)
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
        rw [hk0, show 5107 + 61 * 0 = 5106 + 1 by omega]
        apply jump (q := 5296) (off := 2056872) hu (by decide +kernel) (by decide +kernel)
        intro v hv rv cv
        have v26 : regs v .x26 = 255 := by rw [rv, ru]; omega
        have v9 : regs v .x9 = 16384 := (rv _).trans ((ru _).trans mb)
        have r' := cap_loop 254 v hv v26 (by decide) (by decide) v9
        rw [cv, cu, mc, nc] at r'
        simp only [Nat.reduceAdd, Nat.add_zero] at r' ⊢
        exact r'.mono (by omega) le_rfl
    have f := wcnt_splitA s k
    by_cases hz : mb s (1024 + (256 + k)) = 0
    · rw [if_pos hz, Nat.add_zero] at f
      rw [show 5107 + 61 * (k + 1) = (5107 + 61 * k + 60) + 1 by omega]
      apply flagLoadAt hp (by decide) (by decide +kernel) (by omega)
      intro n hn load x b c
      rw [hx] at load
      have hx1 : regs n .x1 = 0 := by simp [load, hz]
      rw [show 5107 + 61 * k + 60 = (5107 + 61 * k + 59) + 1 by omega]
      apply branch (a := .x1) (b := .x0) (off := 228) (q := 15363) false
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
        (T := 5107 + 61 * k + 3) (C := 0) (by omega) (by
          intro z hz9 z9 z26
          simpa only [Nat.zero_add] using latch z hz9 (z9.trans hb) (z26.trans hx))
      exact run.mono (by omega) (by omega)

theorem pad {s : MachineState} (hp : At 5289 s) (hb : regs s .x9 = 16384) :
    Safe s 20734 (wcnt s 511) := by
  have r := run_padB hp (t := 511) le_rfl (T := 20723) (C := 0) (by decide) (by
    intro z hz x b
    have c := cap_loop_A 255 z hz x (by decide) (b.trans hb)
    rw [show 256 + 255 = 511 by decide] at c
    exact c.mono (by decide) (by omega))
  exact r.mono (by decide) (by omega)

theorem holds_regs {a : AState} {s n : MachineState} (H : Holds a s)
    (e : ∀ r, regs n r = regs s r) : Holds a n := by
  intro r
  have := e r
  simp only [regs] at this
  rw [this]
  exact H r

theorem holds_regs_ne {a : AState} {s n : MachineState} (H : Holds a s) (rd : Reg)
    (top : aget a rd.toNat = Itv.top) (e : ∀ r, r ≠ rd → regs n r = regs s r) : Holds a n := by
  intro r
  by_cases h : r = rd
  · subst h; rw [top]; exact Itv.mem_top _
  · have := e r h
    simp only [regs] at this
    rw [this]
    exact H r

theorem frontier (k : Nat) (s : MachineState) (hp : At 5223 s)
    (bound : 68719476736 < regs s .x20 + 2*(k+1)) (hb : regs s .x9 = 16384) :
    Safe s (20736+32*k) (wcnt s 511) := by
  induction k using Nat.strong_induction_on generalizing s with
  | h k ih =>
    rw [show 20736+32*k = 20735+32*k+1 by omega]
    apply branch (a := .x20) (b := .x21) (off := 264) (q := 5289) false hp (by decide) rfl rfl
    · intro _ n hn r c _
      have a := pad hn ((r _).trans hb)
      rw [c] at a
      exact a.mono (by omega) le_rfl
    · intro _ n hn r c _
      rw [show 20735+32*k = 20734+32*k+1 by omega]
      apply indexLoad hn
      intro z hz valid num addr b f
      rw [r] at valid
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      have base := b.trans ((r _).trans hb)
      have x20z : regs z .x20 = regs s .x20 := addr.trans (r _)
      -- closing steps at 5276 / 5287: x20 += 2, jump back to 5223
      have close : ∀ (q : Nat) (y : MachineState), At q y → (q = 5276 ∨ q = 5287) →
          instr q = some (.ADDI .x20 .x20 2) →
          instr (q+1) = some (.JAL .x0 (if q = 5276 then 2096936 else 2096892)) →
          tgt (q+1) (signExtend21 (if q = 5276 then (2096936 : BitVec 21) else 2096892)).toNat = some 5223 →
          regs y .x20 = regs s .x20 → regs y .x9 = 16384 →
          Safe y (20736+32*j+2) (wcnt y 511) := by
        intro q y hy hq hi1 hi2 ht y20 y9
        apply plus (a := .x20) (b := .x20) (u := 2) hy (by omega) hi1 (by decide)
        intro l pl xl k' c' _
        rw [show (signExtend12 2).toNat = 2 by decide, y20] at xl
        have bl := (k' .x9 (by decide)).trans y9
        apply jump (q := 5223) pl hi2 ht
        intro v pv rv cv
        have lower : 68719476736 < regs v .x20 + 2*(j+1) := by rw [rv]; omega
        have a := ih j (by omega) v pv lower ((rv _).trans bl)
        rw [cv,c'] at a
        exact a.mono (by omega) le_rfl
      have eA : frontA.pre frontA.stop = [(9, ⟨16384, 16384⟩), (27, ⟨16384, 2113504⟩)] := by decide
      have run := run_frontA hz ⟨Nat.zero_le _,num⟩ ⟨by omega,by omega⟩ (t := 511) le_rfl
        (T := 20734+32*j+29) (C := 0) (by omega) (by
          intro m pm hA m20 _ m9
          have m9' : regs m .x9 = 16384 := m9.trans base
          have m20' : regs m .x20 = regs s .x20 := m20.trans x20z
          rw [show 20734+32*j+29 = (20734+32*j+28)+1 by omega]
          apply bltu (a := .x26) (b := .x1) (off := 96) (q := 5252) pm (by decide) rfl rfl
          · -- node < 256: 230-bit or 256-bit field
            intro _ y py ry cy
            rw [show 20734+32*j+28 = (20734+32*j+27)+1 by omega]
            apply plus (a := .x1) (b := .x0) (u := 128) py (by decide) rfl (by decide)
            intro l pl xl kl cl _
            have hl : Holds (frontA.pre frontA.stop) l :=
              holds_regs_ne (holds_regs hA ry) .x1 (by rw [eA]; decide) kl
            rw [show 20734+32*j+27 = (20734+32*j+26)+1 by omega]
            apply bltu (a := .x26) (b := .x1) (off := 100) (q := 5278) pl (by decide) rfl rfl
            · intro _ u pu ru cu
              have hu : Holds (frontP.pre frontP.first) u := by
                rw [show frontP.pre frontP.first = frontA.pre frontA.stop by decide]
                exact holds_regs hl ru
              have rP := run_frontP pu hu (t := 511) le_rfl (T := 20734+32*j+17) (C := 0) (by omega)
                (fun w pw w20 w9 => (close 5287 w pw (.inr rfl) (by decide +kernel) (by decide +kernel)
                  (by decide +kernel) (w20.trans ((ru _).trans ((kl _ (by decide)).trans ((ry _).trans m20'))))
                  (w9.trans ((ru _).trans ((kl _ (by decide)).trans ((ry _).trans m9'))))).mono
                  (by omega) (by omega))
              rw [cu, cl, cy] at rP
              exact rP.mono (by omega) (by omega)
            · intro _ u pu ru cu
              have hu : Holds (frontS.pre frontS.first) u := by
                rw [show frontS.pre frontS.first = frontA.pre frontA.stop by decide]
                exact holds_regs hl ru
              have rS := run_frontS pu hu (t := 511) le_rfl (T := 20734+32*j+4) (C := 0) (by omega)
                (fun w pw w20 w9 => (close 5276 w pw (.inl rfl) (by decide +kernel) (by decide +kernel)
                  (by decide +kernel) (w20.trans ((ru _).trans ((kl _ (by decide)).trans ((ry _).trans m20'))))
                  (w9.trans ((ru _).trans ((kl _ (by decide)).trans ((ry _).trans m9'))))).mono
                  (by omega) (by omega))
              rw [cu, cl, cy] at rS
              exact rS.mono (by omega) (by omega)
          · -- node >= 256: 238-bit field
            intro _ y py ry cy
            have hy : Holds (frontW.pre frontW.first) y := by
              rw [show frontW.pre frontW.first = frontA.pre frontA.stop by decide]
              exact holds_regs hA ry
            have rW := run_frontW py hy (t := 511) le_rfl (T := 20734+32*j+6) (C := 0) (by omega)
              (fun w pw w20 w9 => by
                rw [show 20734+32*j+6 = (20734+32*j+5)+1 by omega]
                apply jump (q := 5276) (off := 100) pw (by decide +kernel) (by decide +kernel)
                intro v pv rv cv
                have r5 := close 5276 v pv (.inl rfl) (by decide +kernel) (by decide +kernel)
                  (by decide +kernel) ((rv _).trans (w20.trans ((ry _).trans m20')))
                  ((rv _).trans (w9.trans ((ry _).trans m9')))
                rw [cv] at r5
                exact r5.mono (by omega) (by omega))
            rw [cy] at rW
            exact rW.mono (by omega) (by omega))
      rw [f,c] at run
      exact run.mono (by omega) (by omega)

theorem front_start {s : MachineState} (hp : At 5223 s) (hb : regs s .x9 = 16384) :
    Safe s 1099511648512 (wcnt s 511) :=
  frontier 34359738368 s hp (by omega) hb

end C19B
