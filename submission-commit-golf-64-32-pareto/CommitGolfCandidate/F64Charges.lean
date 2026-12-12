import CommitGolfCandidate.CountingCoins

namespace CommitGolfCandidate.F64
open CommitGolf CommitGolf.Riscv OracleComp
set_option Elab.async false

theorem runCharge (o : Oracle) (x : OracleComp World Execution) (c q : Nat) :
    o.run (do let e ← x; pure (e.charge c q)) =
      (fun p : Execution × Nat => (p.1.charge c q, p.2)) <$> o.run x := by
  have mapForm : (do let e ← x; pure (e.charge c q)) = (fun e : Execution => e.charge c q) <$> x := by
    rw [map_eq_bind_pure_comp]; rfl
  rw [mapForm, oracle_run_map]

end CommitGolfCandidate.F64
