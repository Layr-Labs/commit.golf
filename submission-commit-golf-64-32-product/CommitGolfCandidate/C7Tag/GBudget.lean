import CommitGolfCandidate.C7Tag.GPaths
/-! C7 retagged copy of `CommitGolfCandidate.C3GBudget` (C3, verbatim except: module and namespace
renamed under `C2.T.T`/`C3G.T.T`, and in `Formats` the tag constants set to the ones the frozen C4
images write: first tag `h.val + 10`, continuation tag `h.val + 266` for parent height `h.val + 9`). -/

/-! # C3 (O9 premise): the accepted-cost premise from a structural all-input check budget

`GradedAcceptedTrace` asks that every *accepted* check use at most `2^31` public calls. This module
shows that premise follows from a structural budget on *every* check input (accepted or not) of at
most `100` public calls per opened position, the form the pinned leader proves for its own checker
(`PackedCertificate.CheckerFacts.queryBudget`). Since `|positions| ≤ LENGTH = 2^24`,
`100 · 2^24 = 1,677,721,600 < 2^31`.

This is not inferred from honest-execution costs: `StructuralCheckBudget` quantifies over all check
inputs, including adversarial proofs. The contract's `HonestBudgets` alone would not suffice and is
not used. -/
namespace CommitGolfCandidate.C2.T.Rows
open CommitGolf CommitGolf.Riscv OracleComp CommitGolfCandidate
open TwoPermutationPrototype.Sampling TwoPermutationPrototype.Checker

set_option autoImplicit false

/-- At most `100` public calls per opened position on *every* check input. -/
def StructuralCheckBudget (s : Submission) : Prop :=
  ∀ (oracle : Oracle) (input : CheckInput), (checkObservation s oracle input).2 ≤ 100 * input.positions.card

theorem positions_card_le (input : CheckInput) : input.positions.card ≤ 16777216 := by
  have card : input.positions.card ≤ LENGTH := by simpa [Index] using Finset.card_le_univ input.positions
  exact card

theorem structural_budget_fits {s : Submission} (budget : StructuralCheckBudget s) (oracle : Oracle)
    (input : CheckInput) : (checkObservation s oracle input).2 ≤ 2^31 :=
  calc (checkObservation s oracle input).2 ≤ 100 * input.positions.card := budget oracle input
    _ ≤ 100 * 16777216 := Nat.mul_le_mul_left _ (positions_card_le input)
    _ ≤ 2^31 := by norm_num

/-- The path half of `GradedAcceptedTrace`: every accepted check records a graded opening of every
opened position. -/
def GradedAcceptedPaths (s : Submission) : Prop :=
  ∀ (oracle : Oracle) (input : CheckInput),
    let observed := checkObservation s oracle input
    observed.1.1.exit = .success →
      ∀ index : {i // i ∈ input.positions},
        Nonempty (GradedOpening oracle index.val (input.values index) input.commitment observed.1.2)

theorem graded_trace_of_budget (s : Submission) (budget : StructuralCheckBudget s)
    (paths : GradedAcceptedPaths s) : GradedAcceptedTrace s :=
  fun oracle input accepted => ⟨structural_budget_fits budget oracle input, paths oracle input accepted⟩

/-- **Official binding** from the structural check budget and the recorded graded paths. -/
theorem binding_of_graded_paths (s : Submission) (budget : StructuralCheckBudget s)
    (paths : GradedAcceptedPaths s) : s.scheme.Binding :=
  binding_of_graded_trace s (graded_trace_of_budget s budget paths)

#print axioms structural_budget_fits
#print axioms binding_of_graded_paths

end CommitGolfCandidate.C2.T.Rows
