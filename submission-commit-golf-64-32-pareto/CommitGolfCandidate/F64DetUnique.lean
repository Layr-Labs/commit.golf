import CommitGolfCandidate.F64DetSegment

namespace CommitGolfCandidate.F64
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option Elab.async false
attribute [local irreducible] execute

theorem detRun_unique {o im s steps t1 t2 cyc calls}
    (h1 : DetRun o im s steps t1 cyc calls) (h2 : DetRun o im s steps t2 cyc calls) : t1 = t2 := by
  have eq := (h1 0).symm.trans (h2 0)
  simp only [execute, oracle_run_pure, map_pure, Execution.charge] at eq
  have hs := congrArg support eq
  simp only [support_pure, Set.singleton_eq_singleton_iff, Prod.mk.injEq, Execution.mk.injEq] at hs
  exact hs.1.2.1

end CommitGolfCandidate.F64
