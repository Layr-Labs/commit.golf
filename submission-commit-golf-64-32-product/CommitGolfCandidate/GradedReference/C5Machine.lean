import CommitGolfCandidate.GradedReference.C3GBudget
import CommitGolfCandidate.GradedReference.Execution
import CommitGolfCandidate.GradedReference.CountingCoins

/-! # C5: a universal call-potential principle for the unchanged official machine

`StructuralCheckBudget s` (C3) quantifies over every oracle and every check input, including
malformed and oversized proofs. This module reduces it, for an arbitrary submission, to a
reply-independent invariant `I` and potential `P` on machine states of the check image:

* every ordinary step from an `I`-state stays in `I` and does not increase `P`;
* every public call from an `I`-state stays in `I` for *every* reply and decreases `P` by at least one.

The semantics are the official `CommitGolf.Riscv.execute` and `Submission.run`, unmodified; the
oversized-proof rejection path is covered. The concrete invariant and potential for the C4 check image
are not constructed here: that is obligation O12-X1. -/

namespace GradedParent.C5
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp GradedParent
open GradedParent.C2.Rows GradedTwoPermutation.Checker
set_option autoImplicit false

/-- Reply-independent call potential for one image under the coin-free check execution. -/
structure CallPotential (image : Image) (I : MachineState → Prop) (P : MachineState → Nat) : Prop where
  ordinary : ∀ (state : MachineState) (instruction : Instruction) (next : MachineState),
    I state → fetch image state = some instruction → ordinaryStep state instruction = some next →
      I next ∧ P next ≤ P state
  call : ∀ (state : MachineState) (input : PublicSpec.Domain) (answer : PublicSpec.Range input),
    I state → fetch image state = some (.base .ECALL) → state.getReg .x5 = 0 →
      oracleInput state = some input →
      I (writeOracleAnswer state (state.getReg .x12) input answer) ∧
        P (writeOracleAnswer state (state.getReg .x12) input answer) + 1 ≤ P state

/-- Every supported coin-free execution from an invariant state makes at most `P state` public calls,
for every fuel, every reply sequence and every way the run ends. -/
theorem execute_calls_le_potential {image : Image} {I : MachineState → Prop} {P : MachineState → Nat}
    (potential : CallPotential image I P) (steps : Nat) :
    ∀ (state : MachineState), I state → ∀ (result : Execution),
      result ∈ support (execute image steps state false) → result.oracleCalls ≤ P state := by
  induction steps with
  | zero =>
    intro state _ result h
    simp only [execute, support_pure, Set.mem_singleton_iff] at h
    subst result
    exact Nat.zero_le _
  | succ steps ih =>
    intro state invariant result h
    simp only [execute, Bool.false_and, Bool.false_eq_true, ite_false] at h
    split at h
    · simp only [support_pure, Set.mem_singleton_iff] at h
      subst result
      exact Nat.zero_le _
    · rename_i fetched
      split at h
      · rename_i call
        split at h
        · simp only [support_pure, Set.mem_singleton_iff] at h
          subst result
          exact Nat.zero_le _
        · rename_i input queried
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
          obtain ⟨answer, _, next, hnext, rfl⟩ := h
          obtain ⟨keeps, drops⟩ := potential.call state input answer invariant fetched call queried
          have := ih _ keeps _ hnext
          simp only [Execution.charge]
          omega
      · split at h <;>
          (simp only [support_pure, Set.mem_singleton_iff] at h; subst result; exact Nat.zero_le _)
    · rename_i instruction _ fetched
      split at h
      · simp only [support_pure, Set.mem_singleton_iff] at h
        subst result
        exact Nat.zero_le _
      · rename_i next stepped
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
        obtain ⟨final, hfinal, rfl⟩ := h
        obtain ⟨keeps, _⟩ := potential.ordinary state instruction next invariant fetched stepped
        have := ih _ keeps _ hfinal
        simp only [Execution.charge]
        omega

/-- The official check observation's call count is bounded by any bound on the coin-free check
execution's supported results; oversized proofs make no calls. -/
theorem check_observation_calls_le (s : Submission) (oracle : Oracle) (input : CheckInput) (bound : Nat)
    (bounded : ∀ result ∈ support (execute (s.image .check) (s.steps .check) (s.initialState .check input) false),
      result.oracleCalls ≤ bound) :
    (checkObservation s oracle input).2 ≤ bound := by
  have erased := congrArg Prod.snd (check_record_erase oracle (s.run .check input))
  simp only at erased
  unfold checkObservation
  rw [erased]
  unfold Submission.run
  dsimp only
  split
  · have run := execute_check_evaluation oracle (s.image .check) (s.steps .check) (s.initialState .check input)
    have counted := execute_counted_with_coins oracle (s.image .check) (s.steps .check)
      (s.initialState .check input) false
      (checkEvaluation oracle (execute (s.image .check) (s.steps .check) (s.initialState .check input) false))
      (by rw [run]; simp)
    have member := check_evaluation_support oracle
      (execute (s.image .check) (s.steps .check) (s.initialState .check input) false)
    have : (Program.check != Program.check) = false := by decide
    simp only [this]
    rw [← counted]
    exact bounded _ member
  · rw [check_evaluation_pure]
    exact Nat.zero_le _

/-- `StructuralCheckBudget` from an input-indexed call potential whose initial value is at most
`100 · |positions|`. -/
theorem structural_budget_of_potential (s : Submission)
    (I : CheckInput → MachineState → Prop) (P : CheckInput → MachineState → Nat)
    (potential : ∀ input, CallPotential (s.image .check) (I input) (P input))
    (initial : ∀ input, I input (s.initialState .check input))
    (start : ∀ input, P input (s.initialState .check input) ≤ 100 * input.positions.card) :
    StructuralCheckBudget s := by
  intro oracle input
  exact check_observation_calls_le s oracle input _ fun result member =>
    (execute_calls_le_potential (potential input) _ _ (initial input) result member).trans (start input)

end GradedParent.C5
