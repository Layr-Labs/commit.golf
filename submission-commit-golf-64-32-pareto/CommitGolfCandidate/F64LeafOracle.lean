import CommitGolfCandidate.C3PCommitMeaning
import CommitGolfCandidate.CountingCoins

namespace CommitGolfCandidate.F64.PairedLeaf
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype.Sampling
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.RV64.C3P

set_option Elab.async false

/-! ### Oracle-counted runs of donor pass loops -/

theorem p1_run_o (o : Oracle) {α : Type} (s : MachineState) (E : Nat)
    (k : MachineState → OracleComp World α) :
    o.run (p1PairTrace s E >>= k) =
      (fun p : α × Nat => (p.1, 6 + p.2)) <$> o.run (k (p1Det o.compression s E)) := by
  simp only [p1PairTrace, bind_assoc, pure_bind]
  rw [oracle_run_public_bind, oracle_run_public_bind, oracle_run_public_bind,
      oracle_run_public_bind, oracle_run_public_bind, oracle_run_public_bind]
  simp only [bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp_def]
  apply bind_congr; intro ⟨a, n⟩
  exact congrArg (fun count : Nat => pure (a, count)) (by omega)

theorem pass1_run_o (o : Oracle) {α : Type} (E : Nat) :
    ∀ n p s (k : MachineState → OracleComp World α),
      o.run (pass1Loop E n p s >>= k) =
        (fun r : α × Nat => (r.1, 6 * n + r.2)) <$> o.run (k (pass1Det o.compression E n p s)) := by
  intro n
  induction n with
  | zero =>
    intro p s k
    simp only [pass1Loop, pure_bind, pass1Det, iter_c_zero, Nat.mul_zero, Nat.zero_add]
    exact (id_map _).symm
  | succ n ih =>
    intro p s k
    simp only [pass1Loop, bind_assoc]
    rw [p1_run_o, ih, Functor.map_map]
    congr 1; funext ⟨a, m⟩; simp only [Function.comp_def]; congr 1; omega

theorem pass2_run_o (o : Oracle) {α : Type} (E : Nat) :
    ∀ n p s (k : MachineState → OracleComp World α),
      o.run (pass2Loop E n p s >>= k) =
        ((List.range n).mapM (fun _ => ($ᵗ PairWord : ProbComp PairWord)) >>= fun ws =>
          o.run (k (pass2Det E ws p s))) := by
  intro n
  induction n with
  | zero =>
    intro p s k
    simp [pass2Loop, pass2Det, fold_c_nil]
  | succ n ih =>
    intro p s k
    simp only [pass2Loop, bind_assoc]
    rw [oracle_run_coins_bind]
    simp only [ih]
    rw [List.range_succ_eq_map, List.mapM_cons]
    simp only [bind_assoc, List.mapM_map, Function.comp_def]
    apply bind_congr; intro w
    apply bind_congr; intro ws
    simp only [pure_bind, pass2Det, fold_c_cons]

theorem p3_run_o (o : Oracle) {α : Type} (s : MachineState) (E D : Nat)
    (k : MachineState → OracleComp World α) :
    o.run (p3PairTrace s E D >>= k) =
      (fun r : α × Nat => (r.1, 2 + r.2)) <$> o.run (k (p3Det (fun x => o.permutation x) s E D)) := by
  simp only [p3PairTrace, bind_assoc, pure_bind]
  rw [oracle_run_public_bind, oracle_run_public_bind]
  simp only [bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp_def]
  apply bind_congr; intro ⟨a, n⟩
  exact congrArg (fun count : Nat => pure (a, count)) (by omega)

theorem pass3_run_o (o : Oracle) {α : Type} (E D : Nat) :
    ∀ n p s (k : MachineState → OracleComp World α),
      o.run (pass3Loop E D n p s >>= k) =
        (fun r : α × Nat => (r.1, 2 * n + r.2)) <$> o.run (k (pass3Det (fun x => o.permutation x) E D n p s)) := by
  intro n
  induction n with
  | zero =>
    intro p s k
    simp only [pass3Loop, pure_bind, pass3Det, iter_c_zero, Nat.mul_zero, Nat.zero_add]
    exact (id_map _).symm
  | succ n ih =>
    intro p s k
    simp only [pass3Loop, bind_assoc]
    rw [p3_run_o, ih, Functor.map_map]
    congr 1; funext ⟨a, m⟩; simp only [Function.comp_def]; congr 1; omega

end CommitGolfCandidate.F64.PairedLeaf
