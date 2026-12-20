import CommitGolfCandidate.C20A.HalfCertCommon

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

private theorem hc_1_0 : cert 4095 1 74423 164 (halfEnv 8598323200 9126861352) (halfEnv 8598323200 9126874664) 605 (bottomOps.map (subAct 32 4)) = true := by decide +kernel
private theorem hc_1_1 : cert 4095 1 74587 164 (halfEnv 8598323200 9126874664) (halfEnv 8598323200 9126887976) 605 (bottomOps.map (subAct 32 5)) = true := by decide +kernel
private theorem hc_1_2 : cert 4095 1 74751 164 (halfEnv 8598323200 9126887976) (halfEnv 8598323200 9126901288) 605 (bottomOps.map (subAct 32 6)) = true := by decide +kernel
private theorem hc_1_3 : cert 4095 1 74915 164 (halfEnv 8598323200 9126901288) (halfEnv 8598323200 9126914600) 605 (bottomOps.map (subAct 32 7)) = true := by decide +kernel

theorem halfBlock1 {b : Ctx} {t j : Nat} (ht : t ≤ 4095) (hj : j ≤ 1)
    {P : Nat → Inv} (step : ∀ k, k ≤ 63 → Maps b t k bottomOps (P k) (P (k + 1)))
    {s : MachineState} {q c' : Nat}
    (hp : At (73767 + 5249 * j + 656) s) (fit : Fit (halfEnv 8598323200 9126861352) t j s) (pre : P (32 * j + 4) (view s) q)
    (tail : ∀ n l, At (73767 + 5249 * j + 1312) n → Fit (halfEnv 8598323200 9126914600) t j n → P (32 * j + 8) (view n) l → Runs b n c' l) :
    Runs b s (2420 + c') q := by
  rw [show 2420 + c' = 605 + (605 + (605 + (605 + c'))) by omega]
  apply line (e := 74423) ht hj hp (by omega) (sameOff hj 656 164 (by omega)) fit hc_1_0 (groupMap32 4 step hj (by decide)) pre
  intro n0 r0 hn0 f0 p0
  apply line (e := 74587) ht hj (by rw [show 73767 + 5249 * j + 820 = 73767 + 5249 * j + 656 + 164 by omega]; exact hn0) (by omega) (sameOff hj 820 164 (by omega)) f0 hc_1_1 (groupMap32 5 step hj (by decide)) p0
  intro n1 r1 hn1 f1 p1
  apply line (e := 74751) ht hj (by rw [show 73767 + 5249 * j + 984 = 73767 + 5249 * j + 820 + 164 by omega]; exact hn1) (by omega) (sameOff hj 984 164 (by omega)) f1 hc_1_2 (groupMap32 6 step hj (by decide)) p1
  intro n2 r2 hn2 f2 p2
  apply line (e := 74915) ht hj (by rw [show 73767 + 5249 * j + 1148 = 73767 + 5249 * j + 984 + 164 by omega]; exact hn2) (by omega) (sameOff hj 1148 164 (by omega)) f2 hc_1_3 (groupMap32 7 step hj (by decide)) p2
  intro n3 r3 hn3 f3 p3
  exact tail n3 r3 (by rw [show 73767 + 5249 * j + 1312 = 73767 + 5249 * j + 1148 + 164 by omega]; exact hn3) f3 (by simpa only [show 32 * j + 8 = 32 * j + 7 + 1 by omega] using p3)

end C20A
