import CommitGolfCandidate.GradedReference.C7Tag.GRows
import CommitGolfCandidate.GradedReference.C3GLeaf
import CommitGolfCandidate.GradedReference.C3GBridge
import CommitGolfCandidate.GradedReference.C3GChecker
/-! C7 retagged copy of `GradedParent.C3GInterface` (C3, verbatim except: module and namespace
renamed under `C2.T.T`/`C3G.T.T`, and in `Formats` the tag constants set to the ones the frozen C4
images write: first tag `h.val + 10`, continuation tag `h.val + 266` for parent height `h.val + 9`). -/

/-! # C3 (O7, O8, O9, O11 interface): combined event, binding bridge, checker reduction

* `graded_replay_bound_sharp` (O7): with both primitives sampled as in the contract, the
  graded replay evidence of any recorded program with at most `q + 2^32` public calls has
  probability at most `811233/819200 · q/2^120`; `graded_replay_bound` weakens this to the
  C2 draft target type `GradedReplayBound` (`≤ q/2^120`). Composition is a union bound
  (`prEvent_or_le`) with fixed-permutation averaging (`distribution_bind_comm`); no event
  independence is used.
* `binding_of_graded_replay` (O8): the official `Scheme.Binding`, for the unchanged official
  scheme type and game, from a `BindingReplayEvidenceR scheme GradedReplayEvidence (2^32)`.
  The probability premise of the C2 draft is now discharged.
* `GradedCheckerSpec` / `graded_binding_of_checker` (O9/O11 interface): for any submission,
  `Scheme.Binding` follows from an explicit checker specification: every accepted check uses
  at most `2^31` public calls and records a graded opening of each opened position, and two
  recorded graded openings of different values at one position expose graded replay
  evidence. This is the exact remaining candidate-side obligation; nothing is assumed about
  arbitrary accepted openings from honest-execution costs. -/
namespace GradedParent.C2.T.Rows
open CommitGolf CommitGolf.Riscv OracleComp OracleComp.DeferredSampling GradedParent
open GradedTwoPermutation.Sampling GradedTwoPermutation.Checker

set_option autoImplicit false

/-! ### O7: combined event -/

theorem leaf_ofReal (q : ℕ) : (q : ENNReal) / 2 ^ 132 = ENNReal.ofReal ((q : ℝ) / 2 ^ 132) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num)]
  norm_num

/-- Tree share plus leaf share: `811033/819200 + 1/4096 = 811233/819200`. -/
theorem combined_share (q : ℕ) :
    (811033 : ENNReal) / 819200 * ((q : ENNReal) / 2 ^ 120) + (q : ENNReal) / 2 ^ 132 =
      (811233 : ENNReal) / 819200 * ((q : ENNReal) / 2 ^ 120) := by
  have t1 := ofReal_share 811033 819200 q (by norm_num)
  have t2 := ofReal_share 811233 819200 q (by norm_num)
  push_cast at t1 t2
  rw [← t1, ← t2, leaf_ofReal, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

theorem combined_le (q : ℕ) :
    (811233 : ENNReal) / 819200 * ((q : ENNReal) / 2 ^ 120) ≤ (q : ENNReal) / 2 ^ 120 := by
  have share : (811233 : ENNReal) / 819200 ≤ 1 := ENNReal.div_le_of_le_mul (by norm_num)
  calc (811233 : ENNReal) / 819200 * ((q : ENNReal) / 2 ^ 120)
      ≤ 1 * ((q : ENNReal) / 2 ^ 120) := mul_le_mul_of_nonneg_right share (by positivity)
    _ = (q : ENNReal) / 2 ^ 120 := one_mul _

/-- **Combined graded replay bound** (sharp form). -/
theorem graded_replay_bound_sharp {α : Type} (program : OracleComp World α) (q calls : Nat)
    (positive : 1 ≤ q) (small : q ≤ 2 ^ 120) (withReplay : calls ≤ q + 2 ^ 32)
    (bounded : PublicQueryBound (recordRows program) calls) :
    Pr{let result ← (Oracle.sample >>= fun oracle => fixedOracleRun oracle (recordRows program))}[
      GradedReplayEvidence result.2] ≤ (811233 : ENNReal) / 819200 * ((q : ENNReal) / 2 ^ 120) := by
  unfold GradedReplayEvidence
  refine (prEvent_or_le _ _ _).trans ((add_le_add ?_ ?_).trans_eq (combined_share q))
  · have exchanged := EvalDistEq.of_evalDist_eq
      (distribution_bind_comm ($ᵗ Compression) ($ᵗ Perm) (fun compress perm =>
        fixedOracleRun ⟨compress, perm⟩ (recordRows program)))
    simp only [Oracle.sample, bind_assoc, pure_bind]
    rw [exchanged.prEvent_eq (fun result => GradedTreeWitness result.2)]
    exact prEvent_bind_le_of_forall_le_of_support _ _ _ fun p _ =>
      graded_tree_bound_official p program q calls positive small withReplay bounded
  · exact c3p_perm_witness_bound_sharp_R32 program q calls positive small withReplay bounded

/-- The C2 draft target type (`C2Interface.GradedReplayBound`), verbatim. -/
abbrev GradedReplayBound :=
  ∀ (program : OracleComp World Unit) (q calls : Nat),
    1 ≤ q → q ≤ 2^120 → calls ≤ q+2^32 → PublicQueryBound (recordRows program) calls →
    Pr{let result ← (Oracle.sample >>= fun oracle => fixedOracleRun oracle (recordRows program))}[
      GradedReplayEvidence result.2] ≤ (q : ENNReal)/2^120

theorem graded_replay_bound : GradedReplayBound := fun program q calls positive small withReplay bounded =>
  (graded_replay_bound_sharp program q calls positive small withReplay bounded).trans (combined_le q)

/-! ### O8: the official binding statement from graded replay -/

/-- `Scheme.Binding` (official, unchanged) from a replay with allowance `2^32` whose recorded
rows expose `GradedReplayEvidence` whenever both conflicting openings are accepted. The only
remaining premise is the replay specification itself. -/
theorem binding_of_graded_replay (scheme : Scheme)
    (spec : BindingReplayEvidenceR scheme GradedReplayEvidence (2^32)) : scheme.Binding :=
  scheme_binding_of_replay_with_R scheme spec (fun inc hit => replay_mono inc hit) graded_replay_bound

/-! ### O9/O11: checker reduction -/

/-- The candidate-side checker obligation, parametric in the candidate's notion of a recorded
graded opening. `accepted` is a statement about *every* accepted check input (adversarial
proofs included), not about honest executions. -/
structure GradedCheckerSpec (s : Submission) where
  Opening : Oracle → Index → Entry → Commitment → List PublicRow → Prop
  accepted : ∀ (oracle : Oracle) (input : CheckInput),
    (checkObservation s oracle input).1.1.exit = .success →
      (checkObservation s oracle input).2 ≤ 2^31 ∧
      ∀ index : {i // i ∈ input.positions},
        Opening oracle index.val (input.values index) input.commitment (checkObservation s oracle input).1.2
  conflict : ∀ (oracle : Oracle) (index : Index) (root : Commitment) (value₀ value₁ : Entry)
    (rows₀ rows₁ : List PublicRow), value₀ ≠ value₁ →
      Opening oracle index value₀ root rows₀ → Opening oracle index value₁ root rows₁ →
      GradedReplayEvidence (rows₀ ++ rows₁)

theorem graded_checker_extracts (s : Submission) (spec : GradedCheckerSpec s)
    (oracle : Oracle) (claim : Scheme.Claim) (breaks : s.scheme.Breaks oracle claim) :
    ∀ result ∈ support (fixedOracleRun oracle (recordRows (checkerReplay_R32 s claim))),
      GradedReplayEvidence result.2 := by
  obtain ⟨⟨index, member₀, member₁, conflict⟩, accepted₀, accepted₁⟩ := breaks
  have good₀ := checked_acceptance s oracle (leftCheck claim) accepted₀
  have good₁ := checked_acceptance s oracle (rightCheck claim) accepted₁
  obtain ⟨fits₀, path₀⟩ := spec.accepted oracle (leftCheck claim) good₀
  obtain ⟨fits₁, path₁⟩ := spec.accepted oracle (rightCheck claim) good₁
  rw [checker_replay_recorded_R32 s oracle claim fits₀ fits₁]
  intro result found
  simp only [support_pure, Set.mem_singleton_iff] at found
  subst result
  exact spec.conflict oracle index claim.root _ _ _ _ conflict
    (path₀ ⟨index, member₀⟩) (path₁ ⟨index, member₁⟩)

/-- The replay specification built from a checker specification. -/
def graded_replay_from_checker (s : Submission) (spec : GradedCheckerSpec s) :
    BindingReplayEvidenceR s.scheme GradedReplayEvidence (2^32) :=
  ⟨checkerReplay_R32 s, checker_replay_bounded_R32 s, graded_checker_extracts s spec⟩

/-- **Official binding from the graded checker specification.** -/
theorem graded_binding_of_checker (s : Submission) (spec : GradedCheckerSpec s) : s.scheme.Binding :=
  binding_of_graded_replay s.scheme (graded_replay_from_checker s spec)

/-! ### O10 generic path comparison (draft `C2Interface`, over official rows) -/

-- A generic path relation, indexed by the actual height and heap address.
inductive Path (step : Nat → Nat → State → State → Prop) : Nat → Nat → Nat → State → State → Prop where
  | done (node height : Nat) (v : State) : Path step node height 0 v v
  | next {node height length : Nat} {child parent root : State}
      (firstStep : step node height child parent)
      (tail : Path step (node/2) (height+1) length parent root) :
        Path step node height (length+1) child root

theorem path_compare (rows : List PublicRow) (step : Nat → Nat → State → State → Prop)
    (localCompare : ∀ node height a b parent, step node height a parent → step node height b parent →
      GradedTreeWitness rows ∨ a = b)
    {node height length : Nat} {a b root : State}
    (left : Path step node height length a root) (right : Path step node height length b root) :
    GradedTreeWitness rows ∨ a = b := by
  induction length generalizing node height a b root with
  | zero => cases left; cases right; exact Or.inr rfl
  | succ length ih =>
    cases left with
    | next l lt =>
      cases right with
      | next r rt =>
        rcases ih lt rt with hit | same
        · exact Or.inl hit
        · cases same
          exact localCompare _ _ _ _ _ l r

-- A concrete hardened divergence: equal projected final values and unequal first keys give the
-- required complete-chain witness.
theorem hardened_conflict {rows : List PublicRow} {h : H} {r s : Key} {y z : State}
    (left : CompleteChain rows h r y) (right : CompleteChain rows h s z)
    (same : low (b h) y = low (b h) z) : GradedTreeWitness rows ∨ r = s := by
  classical
  by_cases eq : r = s
  · exact Or.inr eq
  · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨h, r, s, y, z, left, right, eq, same⟩)))

#print axioms graded_replay_bound_sharp
#print axioms graded_replay_bound
#print axioms binding_of_graded_replay
#print axioms graded_binding_of_checker
#print axioms path_compare
#print axioms hardened_conflict

end GradedParent.C2.T.Rows
