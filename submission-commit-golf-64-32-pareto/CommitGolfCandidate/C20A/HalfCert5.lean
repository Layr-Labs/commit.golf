import CommitGolfCandidate.C20A.HalfCertCommon

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

private theorem hc_5_0 : cert 4095 1 72951 164 (halfEnv 8598323200 9127074352) (halfEnv 8598323200 9127087664) 605 (bottomOps.map (subAct 32 20)) = true := by decide +kernel
private theorem hc_5_1 : cert 4095 1 73115 164 (halfEnv 8598323200 9127087664) (halfEnv 8598323200 9127100976) 605 (bottomOps.map (subAct 32 21)) = true := by decide +kernel
private theorem hc_5_2 : cert 4095 1 73279 164 (halfEnv 8598323200 9127100976) (halfEnv 8598323200 9127114288) 605 (bottomOps.map (subAct 32 22)) = true := by decide +kernel
private theorem hc_5_3 : cert 4095 1 73443 164 (halfEnv 8598323200 9127114288) (halfEnv 8598323200 9127127600) 605 (bottomOps.map (subAct 32 23)) = true := by decide +kernel

theorem halfBlock5 {b : Ctx} {t j : Nat} (ht : t ≤ 4095) (hj : j ≤ 1)
    {P : Nat → Inv} (step : ∀ k, k ≤ 63 → Maps b t k bottomOps (P k) (P (k + 1)))
    {s : MachineState} {q c' : Nat}
    (hp : At (69671 + 5249 * j + 3280) s) (fit : Fit (halfEnv 8598323200 9127074352) t j s) (pre : P (32 * j + 20) (view s) q)
    (tail : ∀ n l, At (69671 + 5249 * j + 3936) n → Fit (halfEnv 8598323200 9127127600) t j n → P (32 * j + 24) (view n) l → Runs b n c' l) :
    Runs b s (2420 + c') q := by
  rw [show 2420 + c' = 605 + (605 + (605 + (605 + c'))) by omega]
  apply line (e := 72951) ht hj hp (by omega) (sameOff hj 3280 164 (by omega)) fit hc_5_0 (groupMap32 20 step hj (by decide)) pre
  intro n0 r0 hn0 f0 p0
  apply line (e := 73115) ht hj (by rw [show 69671 + 5249 * j + 3444 = 69671 + 5249 * j + 3280 + 164 by omega]; exact hn0) (by omega) (sameOff hj 3444 164 (by omega)) f0 hc_5_1 (groupMap32 21 step hj (by decide)) p0
  intro n1 r1 hn1 f1 p1
  apply line (e := 73279) ht hj (by rw [show 69671 + 5249 * j + 3608 = 69671 + 5249 * j + 3444 + 164 by omega]; exact hn1) (by omega) (sameOff hj 3608 164 (by omega)) f1 hc_5_2 (groupMap32 22 step hj (by decide)) p1
  intro n2 r2 hn2 f2 p2
  apply line (e := 73443) ht hj (by rw [show 69671 + 5249 * j + 3772 = 69671 + 5249 * j + 3608 + 164 by omega]; exact hn2) (by omega) (sameOff hj 3772 164 (by omega)) f2 hc_5_3 (groupMap32 23 step hj (by decide)) p2
  intro n3 r3 hn3 f3 p3
  exact tail n3 r3 (by rw [show 69671 + 5249 * j + 3936 = 69671 + 5249 * j + 3772 + 164 by omega]; exact hn3) f3 (by simpa only [show 32 * j + 24 = 32 * j + 23 + 1 by omega] using p3)

end C20A
