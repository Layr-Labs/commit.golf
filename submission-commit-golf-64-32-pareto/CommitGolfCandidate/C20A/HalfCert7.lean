import CommitGolfCandidate.C20A.HalfCertCommon

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

private theorem hc_7_0 : cert 4095 1 74249 163 (halfEnv 8598323200 9127191520) (halfEnv 8598323200 9127191520) 604 (bottomOps.map (subAct 32 28)) = true := by decide +kernel
private theorem hc_7_1 : cert 4095 1 74412 164 (halfEnv 8598323200 9127191520) (halfEnv 8598323200 9127218144) 605 (bottomOps.map (subAct 32 29)) = true := by decide +kernel
private theorem hc_7_2 : cert 4095 1 74576 163 (halfEnv 8598323200 9127218144) (halfEnv 8598323200 9127218144) 604 (bottomOps.map (subAct 32 30)) = true := by decide +kernel
private theorem hc_7_3 : cert 4095 1 74739 165 (halfEnv 8598323200 9127218144) (halfEnv 8598324224 9127244768) 606 (bottomOps.map (subAct 32 31)) = true := by decide +kernel

theorem halfBlock7 {b : Ctx} {t j : Nat} (ht : t ≤ 4095) (hj : j ≤ 1)
    {P : Nat → Inv} (step : ∀ k, k ≤ 63 → Maps b t k bottomOps (P k) (P (k + 1)))
    {s : MachineState} {q c' : Nat}
    (hp : At (69671 + 5233 * j + 4578) s) (fit : Fit (halfEnv 8598323200 9127191520) t j s) (pre : P (32 * j + 28) (view s) q)
    (tail : ∀ n l, At (69671 + 5233 * j + 5233) n → Fit (halfEnv 8598324224 9127244768) t j n → P (32 * j + 32) (view n) l → Runs b n c' l) :
    Runs b s (2419 + c') q := by
  rw [show 2419 + c' = 604 + (605 + (604 + (606 + c'))) by omega]
  apply line (e := 74249) ht hj hp (by omega) (sameOff hj 4578 163 (by omega)) fit hc_7_0 (groupMap32 28 step hj (by decide)) pre
  intro n0 r0 hn0 f0 p0
  apply line (e := 74412) ht hj (by rw [show 69671 + 5233 * j + 4741 = 69671 + 5233 * j + 4578 + 163 by omega]; exact hn0) (by omega) (sameOff hj 4741 164 (by omega)) f0 hc_7_1 (groupMap32 29 step hj (by decide)) p0
  intro n1 r1 hn1 f1 p1
  apply line (e := 74576) ht hj (by rw [show 69671 + 5233 * j + 4905 = 69671 + 5233 * j + 4741 + 164 by omega]; exact hn1) (by omega) (sameOff hj 4905 163 (by omega)) f1 hc_7_2 (groupMap32 30 step hj (by decide)) p1
  intro n2 r2 hn2 f2 p2
  apply line (e := 74739) ht hj (by rw [show 69671 + 5233 * j + 5068 = 69671 + 5233 * j + 4905 + 163 by omega]; exact hn2) (by omega) (sameOff hj 5068 165 (by omega)) f2 hc_7_3 (groupMap32 31 step hj (by decide)) p2
  intro n3 r3 hn3 f3 p3
  exact tail n3 r3 (by rw [show 69671 + 5233 * j + 5233 = 69671 + 5233 * j + 5068 + 165 by omega]; exact hn3) f3 (by simpa only [show 32 * j + 32 = 32 * j + 31 + 1 by omega] using p3)

end C20A
