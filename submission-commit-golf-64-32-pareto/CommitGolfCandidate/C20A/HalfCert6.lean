import CommitGolfCandidate.C20A.HalfCertCommon

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

private theorem hc_6_0 : cert 4095 1 78495 197 (halfEnv 8598323200 9127127592) (halfEnv 8598323200 9127140904) 638 (bottomOps.map (subAct 32 24)) = true := by decide +kernel
private theorem hc_6_1 : cert 4095 1 78692 197 (halfEnv 8598323200 9127140904) (halfEnv 8598323200 9127154216) 638 (bottomOps.map (subAct 32 25)) = true := by decide +kernel
private theorem hc_6_2 : cert 4095 1 78889 197 (halfEnv 8598323200 9127154216) (halfEnv 8598323200 9127167528) 638 (bottomOps.map (subAct 32 26)) = true := by decide +kernel
private theorem hc_6_3 : cert 4095 1 79086 197 (halfEnv 8598323200 9127167528) (halfEnv 8598323200 9127180840) 638 (bottomOps.map (subAct 32 27)) = true := by decide +kernel

theorem halfBlock6 {b : Ctx} {t j : Nat} (ht : t ≤ 4095) (hj : j ≤ 1)
    {P : Nat → Inv} (step : ∀ k, k ≤ 63 → Maps b t k bottomOps (P k) (P (k + 1)))
    {s : MachineState} {q c' : Nat}
    (hp : At (73767 + 6305 * j + 4728) s) (fit : Fit (halfEnv 8598323200 9127127592) t j s) (pre : P (32 * j + 24) (view s) q)
    (tail : ∀ n l, At (73767 + 6305 * j + 5516) n → Fit (halfEnv 8598323200 9127180840) t j n → P (32 * j + 28) (view n) l → Runs b n c' l) :
    Runs b s (2552 + c') q := by
  rw [show 2552 + c' = 638 + (638 + (638 + (638 + c'))) by omega]
  apply line (e := 78495) ht hj hp (by omega) (sameOff hj 4728 197 (by omega)) fit hc_6_0 (groupMap32 24 step hj (by decide)) pre
  intro n0 r0 hn0 f0 p0
  apply line (e := 78692) ht hj (by rw [show 73767 + 6305 * j + 4925 = 73767 + 6305 * j + 4728 + 197 by omega]; exact hn0) (by omega) (sameOff hj 4925 197 (by omega)) f0 hc_6_1 (groupMap32 25 step hj (by decide)) p0
  intro n1 r1 hn1 f1 p1
  apply line (e := 78889) ht hj (by rw [show 73767 + 6305 * j + 5122 = 73767 + 6305 * j + 4925 + 197 by omega]; exact hn1) (by omega) (sameOff hj 5122 197 (by omega)) f1 hc_6_2 (groupMap32 26 step hj (by decide)) p1
  intro n2 r2 hn2 f2 p2
  apply line (e := 79086) ht hj (by rw [show 73767 + 6305 * j + 5319 = 73767 + 6305 * j + 5122 + 197 by omega]; exact hn2) (by omega) (sameOff hj 5319 197 (by omega)) f2 hc_6_3 (groupMap32 27 step hj (by decide)) p2
  intro n3 r3 hn3 f3 p3
  exact tail n3 r3 (by rw [show 73767 + 6305 * j + 5516 = 73767 + 6305 * j + 5319 + 197 by omega]; exact hn3) f3 (by simpa only [show 32 * j + 28 = 32 * j + 27 + 1 by omega] using p3)

end C20A
