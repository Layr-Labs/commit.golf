import CommitGolfCandidate.C20A.HalfCertCommon

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

private theorem hc_5_0 : cert 4095 1 77707 197 (halfEnv 8598323200 9127074344) (halfEnv 8598323200 9127087656) 638 (bottomOps.map (subAct 32 20)) = true := by decide +kernel
private theorem hc_5_1 : cert 4095 1 77904 197 (halfEnv 8598323200 9127087656) (halfEnv 8598323200 9127100968) 638 (bottomOps.map (subAct 32 21)) = true := by decide +kernel
private theorem hc_5_2 : cert 4095 1 78101 197 (halfEnv 8598323200 9127100968) (halfEnv 8598323200 9127114280) 638 (bottomOps.map (subAct 32 22)) = true := by decide +kernel
private theorem hc_5_3 : cert 4095 1 78298 197 (halfEnv 8598323200 9127114280) (halfEnv 8598323200 9127127592) 638 (bottomOps.map (subAct 32 23)) = true := by decide +kernel

theorem halfBlock5 {b : Ctx} {t j : Nat} (ht : t ≤ 4095) (hj : j ≤ 1)
    {P : Nat → Inv} (step : ∀ k, k ≤ 63 → Maps b t k bottomOps (P k) (P (k + 1)))
    {s : MachineState} {q c' : Nat}
    (hp : At (73767 + 6305 * j + 3940) s) (fit : Fit (halfEnv 8598323200 9127074344) t j s) (pre : P (32 * j + 20) (view s) q)
    (tail : ∀ n l, At (73767 + 6305 * j + 4728) n → Fit (halfEnv 8598323200 9127127592) t j n → P (32 * j + 24) (view n) l → Runs b n c' l) :
    Runs b s (2552 + c') q := by
  rw [show 2552 + c' = 638 + (638 + (638 + (638 + c'))) by omega]
  apply line (e := 77707) ht hj hp (by omega) (sameOff hj 3940 197 (by omega)) fit hc_5_0 (groupMap32 20 step hj (by decide)) pre
  intro n0 r0 hn0 f0 p0
  apply line (e := 77904) ht hj (by rw [show 73767 + 6305 * j + 4137 = 73767 + 6305 * j + 3940 + 197 by omega]; exact hn0) (by omega) (sameOff hj 4137 197 (by omega)) f0 hc_5_1 (groupMap32 21 step hj (by decide)) p0
  intro n1 r1 hn1 f1 p1
  apply line (e := 78101) ht hj (by rw [show 73767 + 6305 * j + 4334 = 73767 + 6305 * j + 4137 + 197 by omega]; exact hn1) (by omega) (sameOff hj 4334 197 (by omega)) f1 hc_5_2 (groupMap32 22 step hj (by decide)) p1
  intro n2 r2 hn2 f2 p2
  apply line (e := 78298) ht hj (by rw [show 73767 + 6305 * j + 4531 = 73767 + 6305 * j + 4334 + 197 by omega]; exact hn2) (by omega) (sameOff hj 4531 197 (by omega)) f2 hc_5_3 (groupMap32 23 step hj (by decide)) p2
  intro n3 r3 hn3 f3 p3
  exact tail n3 r3 (by rw [show 73767 + 6305 * j + 4728 = 73767 + 6305 * j + 4531 + 197 by omega]; exact hn3) f3 (by simpa only [show 32 * j + 24 = 32 * j + 23 + 1 by omega] using p3)

end C20A
