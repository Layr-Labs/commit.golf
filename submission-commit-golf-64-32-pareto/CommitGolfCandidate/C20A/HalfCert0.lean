import CommitGolfCandidate.C20A.HalfCertCommon

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

private theorem hc_0_0 : cert 4095 1 69671 164 groups64.env (halfEnv 8598323200 9126821424) 605 (bottomOps.map (subAct 32 0)) = true := by decide +kernel
private theorem hc_0_1 : cert 4095 1 69835 164 (halfEnv 8598323200 9126821424) (halfEnv 8598323200 9126834736) 605 (bottomOps.map (subAct 32 1)) = true := by decide +kernel
private theorem hc_0_2 : cert 4095 1 69999 164 (halfEnv 8598323200 9126834736) (halfEnv 8598323200 9126848048) 605 (bottomOps.map (subAct 32 2)) = true := by decide +kernel
private theorem hc_0_3 : cert 4095 1 70163 164 (halfEnv 8598323200 9126848048) (halfEnv 8598323200 9126861360) 605 (bottomOps.map (subAct 32 3)) = true := by decide +kernel

theorem halfBlock0 {b : Ctx} {t j : Nat} (ht : t ≤ 4095) (hj : j ≤ 1)
    {P : Nat → Inv} (step : ∀ k, k ≤ 63 → Maps b t k bottomOps (P k) (P (k + 1)))
    {s : MachineState} {q c' : Nat}
    (hp : At (69671 + 5249 * j + 0) s) (fit : Fit groups64.env t j s) (pre : P (32 * j + 0) (view s) q)
    (tail : ∀ n l, At (69671 + 5249 * j + 656) n → Fit (halfEnv 8598323200 9126861360) t j n → P (32 * j + 4) (view n) l → Runs b n c' l) :
    Runs b s (2420 + c') q := by
  rw [show 2420 + c' = 605 + (605 + (605 + (605 + c'))) by omega]
  apply line (e := 69671) ht hj hp (by omega) (sameOff hj 0 164 (by omega)) fit hc_0_0 (groupMap32 0 step hj (by decide)) pre
  intro n0 r0 hn0 f0 p0
  apply line (e := 69835) ht hj (by rw [show 69671 + 5249 * j + 164 = 69671 + 5249 * j + 0 + 164 by omega]; exact hn0) (by omega) (sameOff hj 164 164 (by omega)) f0 hc_0_1 (groupMap32 1 step hj (by decide)) p0
  intro n1 r1 hn1 f1 p1
  apply line (e := 69999) ht hj (by rw [show 69671 + 5249 * j + 328 = 69671 + 5249 * j + 164 + 164 by omega]; exact hn1) (by omega) (sameOff hj 328 164 (by omega)) f1 hc_0_2 (groupMap32 2 step hj (by decide)) p1
  intro n2 r2 hn2 f2 p2
  apply line (e := 70163) ht hj (by rw [show 69671 + 5249 * j + 492 = 69671 + 5249 * j + 328 + 164 by omega]; exact hn2) (by omega) (sameOff hj 492 164 (by omega)) f2 hc_0_3 (groupMap32 3 step hj (by decide)) p2
  intro n3 r3 hn3 f3 p3
  exact tail n3 r3 (by rw [show 69671 + 5249 * j + 656 = 69671 + 5249 * j + 492 + 164 by omega]; exact hn3) f3 (by simpa only [show 32 * j + 4 = 32 * j + 3 + 1 by omega] using p3)

end C20A
