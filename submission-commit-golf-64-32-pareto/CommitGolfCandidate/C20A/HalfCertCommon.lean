import CommitGolfCandidate.C20A.Blocks

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

theorem groupMap32 {b : Ctx} {t j : Nat} (idx : Nat) {P : Nat → Inv}
    (step : ∀ k, k ≤ 63 → Maps b t k bottomOps (P k) (P (k + 1)))
    (hj : j ≤ 1) (hi : idx ≤ 31) :
    Maps b t j (bottomOps.map (subAct 32 idx)) (P (32 * j + idx)) (P (32 * j + idx + 1)) := by
  intro d h
  rw [play_subAct]
  exact step (32 * j + idx) (by omega) d h

theorem sameOff {j : Nat} (hj : j ≤ 1) (off k : Nat) (hok : off + k ≤ 5249) :
    ∀ u, u < k → read ((69671 + 5249 * j + off) + u) = read ((69671 + off) + u) := by
  intro u hu
  rw [show (69671 + 5249 * j + off) + u = 69671 + 5249 * j + (off + u) by omega,
      show (69671 + off) + u = 69671 + (off + u) by omega]
  exact halfPeriod j hj (off + u) (by omega)

end C20A
