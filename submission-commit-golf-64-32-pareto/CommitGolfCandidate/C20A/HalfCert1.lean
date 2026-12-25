import CommitGolfCandidate.C20A.HalfCertCommon

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

private theorem hc_1_0 : cert 4095 1 70325 163 (halfEnv 8598323200 9126872032) (halfEnv 8598323200 9126872032) 604 (bottomOps.map (subAct 32 4)) = true := by decide +kernel
private theorem hc_1_1 : cert 4095 1 70488 164 (halfEnv 8598323200 9126872032) (halfEnv 8598323200 9126898656) 605 (bottomOps.map (subAct 32 5)) = true := by decide +kernel
private theorem hc_1_2 : cert 4095 1 70652 163 (halfEnv 8598323200 9126898656) (halfEnv 8598323200 9126898656) 604 (bottomOps.map (subAct 32 6)) = true := by decide +kernel
private theorem hc_1_3 : cert 4095 1 70815 164 (halfEnv 8598323200 9126898656) (halfEnv 8598323200 9126925280) 605 (bottomOps.map (subAct 32 7)) = true := by decide +kernel

theorem halfBlock1 {b : Ctx} {t j : Nat} (ht : t ≤ 4095) (hj : j ≤ 1)
    {P : Nat → Inv} (step : ∀ k, k ≤ 63 → Maps b t k bottomOps (P k) (P (k + 1)))
    {s : MachineState} {q c' : Nat}
    (hp : At (69671 + 5233 * j + 654) s) (fit : Fit (halfEnv 8598323200 9126872032) t j s) (pre : P (32 * j + 4) (view s) q)
    (tail : ∀ n l, At (69671 + 5233 * j + 1308) n → Fit (halfEnv 8598323200 9126925280) t j n → P (32 * j + 8) (view n) l → Runs b n c' l) :
    Runs b s (2418 + c') q := by
  rw [show 2418 + c' = 604 + (605 + (604 + (605 + c'))) by omega]
  apply line (e := 70325) ht hj hp (by omega) (sameOff hj 654 163 (by omega)) fit hc_1_0 (groupMap32 4 step hj (by decide)) pre
  intro n0 r0 hn0 f0 p0
  apply line (e := 70488) ht hj (by rw [show 69671 + 5233 * j + 817 = 69671 + 5233 * j + 654 + 163 by omega]; exact hn0) (by omega) (sameOff hj 817 164 (by omega)) f0 hc_1_1 (groupMap32 5 step hj (by decide)) p0
  intro n1 r1 hn1 f1 p1
  apply line (e := 70652) ht hj (by rw [show 69671 + 5233 * j + 981 = 69671 + 5233 * j + 817 + 164 by omega]; exact hn1) (by omega) (sameOff hj 981 163 (by omega)) f1 hc_1_2 (groupMap32 6 step hj (by decide)) p1
  intro n2 r2 hn2 f2 p2
  apply line (e := 70815) ht hj (by rw [show 69671 + 5233 * j + 1144 = 69671 + 5233 * j + 981 + 163 by omega]; exact hn2) (by omega) (sameOff hj 1144 164 (by omega)) f2 hc_1_3 (groupMap32 7 step hj (by decide)) p2
  intro n3 r3 hn3 f3 p3
  exact tail n3 r3 (by rw [show 69671 + 5233 * j + 1308 = 69671 + 5233 * j + 1144 + 164 by omega]; exact hn3) f3 (by simpa only [show 32 * j + 8 = 32 * j + 7 + 1 by omega] using p3)

end C20A
