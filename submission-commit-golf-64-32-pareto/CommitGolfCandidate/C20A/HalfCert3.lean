import CommitGolfCandidate.C20A.HalfCertCommon

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

private theorem hc_3_0 : cert 4095 1 76131 197 (halfEnv 8598323200 9126967848) (halfEnv 8598323200 9126981160) 638 (bottomOps.map (subAct 32 12)) = true := by decide +kernel
private theorem hc_3_1 : cert 4095 1 76328 197 (halfEnv 8598323200 9126981160) (halfEnv 8598323200 9126994472) 638 (bottomOps.map (subAct 32 13)) = true := by decide +kernel
private theorem hc_3_2 : cert 4095 1 76525 197 (halfEnv 8598323200 9126994472) (halfEnv 8598323200 9127007784) 638 (bottomOps.map (subAct 32 14)) = true := by decide +kernel
private theorem hc_3_3 : cert 4095 1 76722 197 (halfEnv 8598323200 9127007784) (halfEnv 8598323200 9127021096) 638 (bottomOps.map (subAct 32 15)) = true := by decide +kernel

theorem halfBlock3 {b : Ctx} {t j : Nat} (ht : t ≤ 4095) (hj : j ≤ 1)
    {P : Nat → Inv} (step : ∀ k, k ≤ 63 → Maps b t k bottomOps (P k) (P (k + 1)))
    {s : MachineState} {q c' : Nat}
    (hp : At (73767 + 6305 * j + 2364) s) (fit : Fit (halfEnv 8598323200 9126967848) t j s) (pre : P (32 * j + 12) (view s) q)
    (tail : ∀ n l, At (73767 + 6305 * j + 3152) n → Fit (halfEnv 8598323200 9127021096) t j n → P (32 * j + 16) (view n) l → Runs b n c' l) :
    Runs b s (2552 + c') q := by
  rw [show 2552 + c' = 638 + (638 + (638 + (638 + c'))) by omega]
  apply line (e := 76131) ht hj hp (by omega) (sameOff hj 2364 197 (by omega)) fit hc_3_0 (groupMap32 12 step hj (by decide)) pre
  intro n0 r0 hn0 f0 p0
  apply line (e := 76328) ht hj (by rw [show 73767 + 6305 * j + 2561 = 73767 + 6305 * j + 2364 + 197 by omega]; exact hn0) (by omega) (sameOff hj 2561 197 (by omega)) f0 hc_3_1 (groupMap32 13 step hj (by decide)) p0
  intro n1 r1 hn1 f1 p1
  apply line (e := 76525) ht hj (by rw [show 73767 + 6305 * j + 2758 = 73767 + 6305 * j + 2561 + 197 by omega]; exact hn1) (by omega) (sameOff hj 2758 197 (by omega)) f1 hc_3_2 (groupMap32 14 step hj (by decide)) p1
  intro n2 r2 hn2 f2 p2
  apply line (e := 76722) ht hj (by rw [show 73767 + 6305 * j + 2955 = 73767 + 6305 * j + 2758 + 197 by omega]; exact hn2) (by omega) (sameOff hj 2955 197 (by omega)) f2 hc_3_3 (groupMap32 15 step hj (by decide)) p2
  intro n3 r3 hn3 f3 p3
  exact tail n3 r3 (by rw [show 73767 + 6305 * j + 3152 = 73767 + 6305 * j + 2955 + 197 by omega]; exact hn3) f3 (by simpa only [show 32 * j + 16 = 32 * j + 15 + 1 by omega] using p3)

end C20A
