import CommitGolfCandidate.C20A.HalfCertCommon

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

private theorem hc_2_0 : cert 4095 1 75343 197 (halfEnv 8598323200 9126914600) (halfEnv 8598323200 9126927912) 638 (bottomOps.map (subAct 32 8)) = true := by decide +kernel
private theorem hc_2_1 : cert 4095 1 75540 197 (halfEnv 8598323200 9126927912) (halfEnv 8598323200 9126941224) 638 (bottomOps.map (subAct 32 9)) = true := by decide +kernel
private theorem hc_2_2 : cert 4095 1 75737 197 (halfEnv 8598323200 9126941224) (halfEnv 8598323200 9126954536) 638 (bottomOps.map (subAct 32 10)) = true := by decide +kernel
private theorem hc_2_3 : cert 4095 1 75934 197 (halfEnv 8598323200 9126954536) (halfEnv 8598323200 9126967848) 638 (bottomOps.map (subAct 32 11)) = true := by decide +kernel

theorem halfBlock2 {b : Ctx} {t j : Nat} (ht : t ≤ 4095) (hj : j ≤ 1)
    {P : Nat → Inv} (step : ∀ k, k ≤ 63 → Maps b t k bottomOps (P k) (P (k + 1)))
    {s : MachineState} {q c' : Nat}
    (hp : At (73767 + 6305 * j + 1576) s) (fit : Fit (halfEnv 8598323200 9126914600) t j s) (pre : P (32 * j + 8) (view s) q)
    (tail : ∀ n l, At (73767 + 6305 * j + 2364) n → Fit (halfEnv 8598323200 9126967848) t j n → P (32 * j + 12) (view n) l → Runs b n c' l) :
    Runs b s (2552 + c') q := by
  rw [show 2552 + c' = 638 + (638 + (638 + (638 + c'))) by omega]
  apply line (e := 75343) ht hj hp (by omega) (sameOff hj 1576 197 (by omega)) fit hc_2_0 (groupMap32 8 step hj (by decide)) pre
  intro n0 r0 hn0 f0 p0
  apply line (e := 75540) ht hj (by rw [show 73767 + 6305 * j + 1773 = 73767 + 6305 * j + 1576 + 197 by omega]; exact hn0) (by omega) (sameOff hj 1773 197 (by omega)) f0 hc_2_1 (groupMap32 9 step hj (by decide)) p0
  intro n1 r1 hn1 f1 p1
  apply line (e := 75737) ht hj (by rw [show 73767 + 6305 * j + 1970 = 73767 + 6305 * j + 1773 + 197 by omega]; exact hn1) (by omega) (sameOff hj 1970 197 (by omega)) f1 hc_2_2 (groupMap32 10 step hj (by decide)) p1
  intro n2 r2 hn2 f2 p2
  apply line (e := 75934) ht hj (by rw [show 73767 + 6305 * j + 2167 = 73767 + 6305 * j + 1970 + 197 by omega]; exact hn2) (by omega) (sameOff hj 2167 197 (by omega)) f2 hc_2_3 (groupMap32 11 step hj (by decide)) p2
  intro n3 r3 hn3 f3 p3
  exact tail n3 r3 (by rw [show 73767 + 6305 * j + 2364 = 73767 + 6305 * j + 2167 + 197 by omega]; exact hn3) f3 (by simpa only [show 32 * j + 12 = 32 * j + 11 + 1 by omega] using p3)

end C20A
