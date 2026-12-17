import CommitGolfCandidate.C20A.HalfCertCommon

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

private theorem hc_0_0 : cert 4095 1 73767 197 groups64.env (halfEnv 8598323200 9126821416) 638 (bottomOps.map (subAct 32 0)) = true := by decide +kernel
private theorem hc_0_1 : cert 4095 1 73964 197 (halfEnv 8598323200 9126821416) (halfEnv 8598323200 9126834728) 638 (bottomOps.map (subAct 32 1)) = true := by decide +kernel
private theorem hc_0_2 : cert 4095 1 74161 197 (halfEnv 8598323200 9126834728) (halfEnv 8598323200 9126848040) 638 (bottomOps.map (subAct 32 2)) = true := by decide +kernel
private theorem hc_0_3 : cert 4095 1 74358 197 (halfEnv 8598323200 9126848040) (halfEnv 8598323200 9126861352) 638 (bottomOps.map (subAct 32 3)) = true := by decide +kernel

theorem halfBlock0 {b : Ctx} {t j : Nat} (ht : t ≤ 4095) (hj : j ≤ 1)
    {P : Nat → Inv} (step : ∀ k, k ≤ 63 → Maps b t k bottomOps (P k) (P (k + 1)))
    {s : MachineState} {q c' : Nat}
    (hp : At (73767 + 6305 * j + 0) s) (fit : Fit groups64.env t j s) (pre : P (32 * j + 0) (view s) q)
    (tail : ∀ n l, At (73767 + 6305 * j + 788) n → Fit (halfEnv 8598323200 9126861352) t j n → P (32 * j + 4) (view n) l → Runs b n c' l) :
    Runs b s (2552 + c') q := by
  rw [show 2552 + c' = 638 + (638 + (638 + (638 + c'))) by omega]
  apply line (e := 73767) ht hj (by simpa using hp) (by omega) (sameOff hj 0 197 (by omega)) fit hc_0_0 (groupMap32 0 step hj (by decide)) pre
  intro n0 r0 hn0 f0 p0
  apply line (e := 73964) ht hj (by rw [show 73767 + 6305 * j + 197 = 73767 + 6305 * j + 0 + 197 by omega]; exact hn0) (by omega) (sameOff hj 197 197 (by omega)) f0 hc_0_1 (groupMap32 1 step hj (by decide)) p0
  intro n1 r1 hn1 f1 p1
  apply line (e := 74161) ht hj (by rw [show 73767 + 6305 * j + 394 = 73767 + 6305 * j + 197 + 197 by omega]; exact hn1) (by omega) (sameOff hj 394 197 (by omega)) f1 hc_0_2 (groupMap32 2 step hj (by decide)) p1
  intro n2 r2 hn2 f2 p2
  apply line (e := 74358) ht hj (by rw [show 73767 + 6305 * j + 591 = 73767 + 6305 * j + 394 + 197 by omega]; exact hn2) (by omega) (sameOff hj 591 197 (by omega)) f2 hc_0_3 (groupMap32 3 step hj (by decide)) p2
  intro n3 r3 hn3 f3 p3
  exact tail n3 r3 (by rw [show 73767 + 6305 * j + 788 = 73767 + 6305 * j + 591 + 197 by omega]; exact hn3) f3 (by simpa only [show 32 * j + 4 = 32 * j + 3 + 1 by omega] using p3)

end C20A
