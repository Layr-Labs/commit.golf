import CommitGolfCandidate.C20A.HalfCertCommon

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

private theorem hc_6_0 : cert 4095 1 73595 163 (halfEnv 8598323200 9127138272) (halfEnv 8598323200 9127138272) 604 (bottomOps.map (subAct 32 24)) = true := by decide +kernel
private theorem hc_6_1 : cert 4095 1 73758 164 (halfEnv 8598323200 9127138272) (halfEnv 8598323200 9127164896) 605 (bottomOps.map (subAct 32 25)) = true := by decide +kernel
private theorem hc_6_2 : cert 4095 1 73922 163 (halfEnv 8598323200 9127164896) (halfEnv 8598323200 9127164896) 604 (bottomOps.map (subAct 32 26)) = true := by decide +kernel
private theorem hc_6_3 : cert 4095 1 74085 164 (halfEnv 8598323200 9127164896) (halfEnv 8598323200 9127191520) 605 (bottomOps.map (subAct 32 27)) = true := by decide +kernel

theorem halfBlock6 {b : Ctx} {t j : Nat} (ht : t ≤ 4095) (hj : j ≤ 1)
    {P : Nat → Inv} (step : ∀ k, k ≤ 63 → Maps b t k bottomOps (P k) (P (k + 1)))
    {s : MachineState} {q c' : Nat}
    (hp : At (69671 + 5233 * j + 3924) s) (fit : Fit (halfEnv 8598323200 9127138272) t j s) (pre : P (32 * j + 24) (view s) q)
    (tail : ∀ n l, At (69671 + 5233 * j + 4578) n → Fit (halfEnv 8598323200 9127191520) t j n → P (32 * j + 28) (view n) l → Runs b n c' l) :
    Runs b s (2418 + c') q := by
  rw [show 2418 + c' = 604 + (605 + (604 + (605 + c'))) by omega]
  apply line (e := 73595) ht hj hp (by omega) (sameOff hj 3924 163 (by omega)) fit hc_6_0 (groupMap32 24 step hj (by decide)) pre
  intro n0 r0 hn0 f0 p0
  apply line (e := 73758) ht hj (by rw [show 69671 + 5233 * j + 4087 = 69671 + 5233 * j + 3924 + 163 by omega]; exact hn0) (by omega) (sameOff hj 4087 164 (by omega)) f0 hc_6_1 (groupMap32 25 step hj (by decide)) p0
  intro n1 r1 hn1 f1 p1
  apply line (e := 73922) ht hj (by rw [show 69671 + 5233 * j + 4251 = 69671 + 5233 * j + 4087 + 164 by omega]; exact hn1) (by omega) (sameOff hj 4251 163 (by omega)) f1 hc_6_2 (groupMap32 26 step hj (by decide)) p1
  intro n2 r2 hn2 f2 p2
  apply line (e := 74085) ht hj (by rw [show 69671 + 5233 * j + 4414 = 69671 + 5233 * j + 4251 + 163 by omega]; exact hn2) (by omega) (sameOff hj 4414 164 (by omega)) f2 hc_6_3 (groupMap32 27 step hj (by decide)) p2
  intro n3 r3 hn3 f3 p3
  exact tail n3 r3 (by rw [show 69671 + 5233 * j + 4578 = 69671 + 5233 * j + 4414 + 164 by omega]; exact hn3) f3 (by simpa only [show 32 * j + 28 = 32 * j + 27 + 1 by omega] using p3)

end C20A
