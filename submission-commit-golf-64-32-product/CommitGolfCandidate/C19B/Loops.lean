import CommitGolfCandidate.C19B.Tail

/-! The record and mark loops. Each record reserves 89 oracle calls and one
possible extra mark. Each mark pass can create at most nine marked bytes.
Only the public position count is used. -/
namespace C19B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000


theorem records (k : Nat) (s : MachineState) (hp : At 4398 s)
    (x : regs s .x16 = k+1) (b : regs s .x9 = 16384)
    (lo : 17179869184 ≤ regs s .x14) (hi : regs s .x14 + 256*(k+1) ≤ 34359738368) :
    Safe s (1065151892510 + 842*(k+1)) (92*(k+1) + cnt s 255) := by
  induction k using Nat.strong_induction_on generalizing s with
  | h k ih =>
    have latch : ∀ z, At 5218 z → regs z .x16 = k+1 → regs z .x9 = 16384 →
        regs z .x14 = regs s .x14 + 256 →
        Safe z (1065151892510 + 842*k+3) (92*k + cnt z 255) := by
      intro z hz zx zb za
      apply dec (a := .x16) hz (by decide) rfl (by decide) (by omega)
      intro n hn nx nk nc
      have nb := (nk .x9 (by decide)).trans zb
      have na := (nk .x14 (by decide)).trans za
      apply branch (a := .x16) (b := .x0) (off := 8) (q := 5221) false
        hn (by decide) rfl rfl
      · intro _ m hm mk mc
        have r := front_start hm ((mk _).trans nb)
        rw [mc,nc] at r
        exact r.mono (by omega) (by omega)
      · intro nz m hm mk mc
        change regs n .x16 ≠ regs n .x0 at nz
        rw [zero] at nz
        apply jump (q := 4398) (off := 2093864) hm rfl rfl
        intro v hv vk vc
        obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
        have vx := (vk .x16).trans (mk _)
        have va := (vk .x14).trans ((mk _).trans na)
        have a := ih j (by omega) v hv (by omega) ((vk _).trans ((mk _).trans nb))
          (by omega) (by omega)
        rw [vc,mc,nc] at a
        exact a.mono (by omega) (by omega)
    have body := run_recordB hp ⟨lo, by omega⟩ ⟨by omega,by omega⟩ (t := 255) le_rfl
      (T := 1065151892510 + 842*k+5) (C := 92*k) (by omega) (by
        intro m hm ma mb' mx
        apply plus (a := .x14) (b := .x14) (u := 256) hm (by decide) rfl (by decide)
        intro n hn na nk nc
        rw [show (signExtend12 256).toNat = 256 by decide,ma] at na
        have nx := (nk .x16 (by decide)).trans (mx.trans x)
        have nb := (nk .x9 (by decide)).trans (mb'.trans b)
        rw [← nc]
        apply run_advanceB hn le_rfl (by omega)
        intro v hv va vb vx
        exact latch v hv (vx.trans nx) (vb.trans nb) (by omega))
    exact body.mono (by omega) (by omega)

theorem checked_scan {s : MachineState} {K : Nat} (hp : At 36 s)
    (x : regs s .x16 = K) (pos : 1 ≤ K) (lim : K ≤ 16777216)
    (b : regs s .x9 = 16384) (v : regs s .x14 = 17314086912) :
    Safe s (1065151896872 + 842*K) (92*K + cnt s 255) := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show K ≠ 0 by omega)
  have run := run_scan hp (t := 255) le_rfl (T := 1065151892510 + 842*K)
    (C := 92*K) (by omega) (by
      intro n hn nb nv nx
      have val := nv.trans v
      rw [hj]
      exact records j n hn (by omega) (nb.trans b) (by omega) (by omega))
  exact run.mono (by omega) le_rfl

theorem mark_loop {K : Nat} (pos : 1 ≤ K) (lim : K ≤ 16777216)
    (k : Nat) (s : MachineState) (hp : At 13 s)
    (x : regs s .x16 = K) (b : regs s .x9 = 16384) (v : regs s .x14 = 17314086912)
    (r : regs s .x2 = k+1) :
    Safe s (1065151896872 + 842*K + 23*(k+1)) (92*K + 8*(k+1) + cnt s 255) := by
  induction k using Nat.strong_induction_on generalizing s with
  | h k ih =>
    have body := run_marks hp (t := 255) le_rfl
      (T := 1065151896872 + 842*K + 23*k+2) (C := 92*K+8*k) (by omega) (by
        intro m hm mr mb' mv mx
        apply dec (a := .x2) hm (by decide) rfl (by decide) (by omega)
        intro n hn nr nk nc
        have nx := (nk .x16 (by decide)).trans (mx.trans x)
        have nb := (nk .x9 (by decide)).trans (mb'.trans b)
        have nv := (nk .x14 (by decide)).trans (mv.trans v)
        apply branch (a := .x2) (b := .x0) (off := 8104) (q := 13) true hn (by decide) rfl rfl
        · intro nz y hy yk yc
          change regs n .x2 ≠ regs n .x0 at nz
          rw [zero] at nz
          obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
          have run := ih j (by omega) y hy ((yk _).trans nx) ((yk _).trans nb) ((yk _).trans nv)
            (by rw [yk]; omega)
          rw [yc,nc] at run
          exact run.mono (by omega) (by omega)
        · intro _ y hy yk yc
          have run := checked_scan hy ((yk _).trans nx) pos lim ((yk _).trans nb) ((yk _).trans nv)
          rw [yc,nc] at run
          exact run.mono (by omega) (by omega))
    exact body.mono (by omega) (by omega)

theorem checker_entry {K : Nat} {s : MachineState} (hp : At 0 s)
    (x : regs s .x16 = K) (lim : K ≤ 16777216)
    (v : regs s .x14 = 17314086912) (c : cnt s 255 = 0) :
    Safe s (1065151896879 + 865*K) (100*K) := by
  rw [show 1065151896879+865*K = 1065151896878+865*K+1 by omega]
  apply branch (a := .x16) (b := .x0) (off := 28) (q := 7) true hp (by decide) rfl rfl
  · intro nz m hm mk mc
    change regs s .x16 ≠ regs s .x0 at nz
    rw [zero] at nz
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show K ≠ 0 by omega)
    have run := run_startB hm (t := 255) le_rfl (T := 1065151896872+865*K+2)
      (C := 100*K) (by omega) (by
        intro n hn nb nv nx
        have nx' := nx.trans ((mk _).trans x)
        have nv' := nv.trans ((mk _).trans v)
        apply plus (a := .x2) (b := .x16) (u := 0) hn (by decide) rfl (by decide)
        intro z hz zr zk zc
        rw [show (signExtend12 0).toNat = 0 by decide,nx'] at zr
        rw [← zc]
        apply run_setup hz le_rfl (by omega)
        intro y hy yr yb yv yx
        have body := mark_loop (K := K) (by omega) lim j y hy
          (yx.trans ((zk .x16 (by decide)).trans nx')) (yb.trans ((zk .x9 (by decide)).trans nb))
          (yv.trans ((zk .x14 (by decide)).trans nv')) (by omega)
        exact body.mono (by omega) (by omega))
    rw [mc,c] at run
    exact run.mono (by omega) (by omega)
  · intro _ m hm _ _
    exact (run_emptyB hm).mono (by omega) (Nat.zero_le _)

end C19B
