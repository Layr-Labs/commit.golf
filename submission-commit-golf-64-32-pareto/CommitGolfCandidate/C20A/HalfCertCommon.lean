import CommitGolfCandidate.C20A.Blocks

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

theorem mapGroup0 {b : Ctx} {t idx : Nat} {P Q : Inv} (h : Maps b t idx bottomOps P Q) :
    Maps b t 0 (bottomOps.map (subAct 0 idx)) P Q := by
  intro d hd
  rw [play_subAct, show 0 * 0 + idx = idx by omega]
  exact h d hd

end C20A
