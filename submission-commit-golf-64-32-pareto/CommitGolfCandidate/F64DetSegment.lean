import CommitGolfCandidate.F64Exec

namespace CommitGolfCandidate.F64
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option Elab.async false
attribute [local irreducible] execute

theorem DetRun.ofSegment (o : Oracle) {im : Image} {s t : MachineState} {n c : Nat}
    (segment : ∀ fuel, execute im (n + fuel) s true =
      (do let e ← execute im fuel t true; pure (e.charge c 0))) :
    DetRun o im s n t c 0 := by
  intro fuel
  rw [segment]
  have mapped : (do let e ← execute im fuel t true; pure (e.charge c 0)) =
      (fun e : Execution => e.charge c 0) <$> execute im fuel t true := by
    rw [map_eq_bind_pure_comp]; rfl
  rw [mapped, oracle_run_map]
  congr 1
  funext ⟨e, k⟩
  simp only [Nat.zero_add]

end CommitGolfCandidate.F64
