import CommitGolfCandidate.C20A.HalfCertCommon

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

private theorem hc_3_0 : cert 4095 1 71633 163 (halfEnv 8598323200 9126978528) (halfEnv 8598323200 9126978528) 604 (bottomOps.map (subAct 32 12)) = true := by decide +kernel
private theorem hc_3_1 : cert 4095 1 71796 164 (halfEnv 8598323200 9126978528) (halfEnv 8598323200 9127005152) 605 (bottomOps.map (subAct 32 13)) = true := by decide +kernel
private theorem hc_3_2 : cert 4095 1 71960 163 (halfEnv 8598323200 9127005152) (halfEnv 8598323200 9127005152) 604 (bottomOps.map (subAct 32 14)) = true := by decide +kernel
private theorem hc_3_3 : cert 4095 1 72123 164 (halfEnv 8598323200 9127005152) (halfEnv 8598323200 9127031776) 605 (bottomOps.map (subAct 32 15)) = true := by decide +kernel

theorem halfBlock3 {b : Ctx} {t j : Nat} (ht : t ≤ 4095) (hj : j ≤ 1)
    {P : Nat → Inv} (step : ∀ k, k ≤ 63 → Maps b t k bottomOps (P k) (P (k + 1)))
    {s : MachineState} {q c' : Nat}
    (hp : At (69671 + 5233 * j + 1962) s) (fit : Fit (halfEnv 8598323200 9126978528) t j s) (pre : P (32 * j + 12) (view s) q)
    (tail : ∀ n l, At (69671 + 5233 * j + 2616) n → Fit (halfEnv 8598323200 9127031776) t j n → P (32 * j + 16) (view n) l → Runs b n c' l) :
    Runs b s (2418 + c') q := by
  rw [show 2418 + c' = 604 + (605 + (604 + (605 + c'))) by omega]
  apply line (e := 71633) ht hj hp (by omega) (sameOff hj 1962 163 (by omega)) fit hc_3_0 (groupMap32 12 step hj (by decide)) pre
  intro n0 r0 hn0 f0 p0
  apply line (e := 71796) ht hj (by rw [show 69671 + 5233 * j + 2125 = 69671 + 5233 * j + 1962 + 163 by omega]; exact hn0) (by omega) (sameOff hj 2125 164 (by omega)) f0 hc_3_1 (groupMap32 13 step hj (by decide)) p0
  intro n1 r1 hn1 f1 p1
  apply line (e := 71960) ht hj (by rw [show 69671 + 5233 * j + 2289 = 69671 + 5233 * j + 2125 + 164 by omega]; exact hn1) (by omega) (sameOff hj 2289 163 (by omega)) f1 hc_3_2 (groupMap32 14 step hj (by decide)) p1
  intro n2 r2 hn2 f2 p2
  apply line (e := 72123) ht hj (by rw [show 69671 + 5233 * j + 2452 = 69671 + 5233 * j + 2289 + 163 by omega]; exact hn2) (by omega) (sameOff hj 2452 164 (by omega)) f2 hc_3_3 (groupMap32 15 step hj (by decide)) p2
  intro n3 r3 hn3 f3 p3
  exact tail n3 r3 (by rw [show 69671 + 5233 * j + 2616 = 69671 + 5233 * j + 2452 + 164 by omega]; exact hn3) f3 (by simpa only [show 32 * j + 16 = 32 * j + 15 + 1 by omega] using p3)

end C20A
