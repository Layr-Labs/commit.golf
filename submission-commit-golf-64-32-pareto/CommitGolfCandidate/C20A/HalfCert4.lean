import CommitGolfCandidate.C20A.HalfCertCommon

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

private theorem hc_4_0 : cert 4095 1 76919 197 (halfEnv 8598323200 9127021096) (halfEnv 8598323200 9127034408) 638 (bottomOps.map (subAct 32 16)) = true := by decide +kernel
private theorem hc_4_1 : cert 4095 1 77116 197 (halfEnv 8598323200 9127034408) (halfEnv 8598323200 9127047720) 638 (bottomOps.map (subAct 32 17)) = true := by decide +kernel
private theorem hc_4_2 : cert 4095 1 77313 197 (halfEnv 8598323200 9127047720) (halfEnv 8598323200 9127061032) 638 (bottomOps.map (subAct 32 18)) = true := by decide +kernel
private theorem hc_4_3 : cert 4095 1 77510 197 (halfEnv 8598323200 9127061032) (halfEnv 8598323200 9127074344) 638 (bottomOps.map (subAct 32 19)) = true := by decide +kernel

theorem halfBlock4 {b : Ctx} {t j : Nat} (ht : t ≤ 4095) (hj : j ≤ 1)
    {P : Nat → Inv} (step : ∀ k, k ≤ 63 → Maps b t k bottomOps (P k) (P (k + 1)))
    {s : MachineState} {q c' : Nat}
    (hp : At (73767 + 6305 * j + 3152) s) (fit : Fit (halfEnv 8598323200 9127021096) t j s) (pre : P (32 * j + 16) (view s) q)
    (tail : ∀ n l, At (73767 + 6305 * j + 3940) n → Fit (halfEnv 8598323200 9127074344) t j n → P (32 * j + 20) (view n) l → Runs b n c' l) :
    Runs b s (2552 + c') q := by
  rw [show 2552 + c' = 638 + (638 + (638 + (638 + c'))) by omega]
  apply line (e := 76919) ht hj hp (by omega) (sameOff hj 3152 197 (by omega)) fit hc_4_0 (groupMap32 16 step hj (by decide)) pre
  intro n0 r0 hn0 f0 p0
  apply line (e := 77116) ht hj (by rw [show 73767 + 6305 * j + 3349 = 73767 + 6305 * j + 3152 + 197 by omega]; exact hn0) (by omega) (sameOff hj 3349 197 (by omega)) f0 hc_4_1 (groupMap32 17 step hj (by decide)) p0
  intro n1 r1 hn1 f1 p1
  apply line (e := 77313) ht hj (by rw [show 73767 + 6305 * j + 3546 = 73767 + 6305 * j + 3349 + 197 by omega]; exact hn1) (by omega) (sameOff hj 3546 197 (by omega)) f1 hc_4_2 (groupMap32 18 step hj (by decide)) p1
  intro n2 r2 hn2 f2 p2
  apply line (e := 77510) ht hj (by rw [show 73767 + 6305 * j + 3743 = 73767 + 6305 * j + 3546 + 197 by omega]; exact hn2) (by omega) (sameOff hj 3743 197 (by omega)) f2 hc_4_3 (groupMap32 19 step hj (by decide)) p2
  intro n3 r3 hn3 f3 p3
  exact tail n3 r3 (by rw [show 73767 + 6305 * j + 3940 = 73767 + 6305 * j + 3743 + 197 by omega]; exact hn3) f3 (by simpa only [show 32 * j + 20 = 32 * j + 19 + 1 by omega] using p3)

end C20A
