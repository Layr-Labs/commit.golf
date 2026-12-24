import CommitGolfCandidate.C19B.CommitFacts
import CommitGolfCandidate.C19B.Empty
import CommitGolfCandidate.C18.Conflict
import CommitGolfCandidate.C18.Codec

/-! The remaining positive-size goals and the connection to the original C18 types.
All quantifiers on the oracle and trapdoor are retained. -/
namespace C19B
open CommitGolf CommitGolf.Riscv GradedParent GradedParent.C18Machine OracleComp
open GradedTwoPermutation.Checker GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

abbrev candidate := Artifact.submission

theorem replay_limit (o : Oracle) (x : CheckInput) :
    (checkObservation candidate o x).2 ≤ 2^31 := by
  have b := (observed o x).2
  have g : x.positions.card ≤ 16777216 := by
    change x.positions.card ≤ LENGTH
    simpa [Index] using Finset.card_le_univ x.positions
  exact b.trans (by omega)

theorem accepted_length (o : Oracle) (x : CheckInput)
    (h : (checkObservation candidate o x).1.1.exit = .success) :
    x.proof.length ≤ candidate.sizes.proof := by
  by_contra big
  have r : candidate.run .check x = pure ⟨.failure, initialMachine, 0, 0⟩ := by
    simp only [Submission.run,big,decide_false,Bool.false_eq_true,↓reduceIte]
  have eq := congrArg Prod.fst (check_record_erase o (candidate.run .check x))
  dsimp only at eq
  unfold checkObservation at h
  rw [eq,r,check_evaluation_pure] at h
  contradiction

def RecordedPaths : Prop :=
  ∀ (o : Oracle) (x : CheckInput), x.proof.length ≤ candidate.sizes.proof →
    (checkObservation candidate o x).1.1.exit = .success →
      ∀ i : {i // i ∈ x.positions}, Nonempty (GradedTwoPermutation.Sampling.C18.Opening
        o i.val (x.values i) x.commitment (checkObservation candidate o x).1.2)

theorem trace_of_paths (h : RecordedPaths) : AcceptedTrace candidate := by
  intro o x _ ok
  exact ⟨replay_limit o x,h o x (accepted_length o x ok) ok⟩

def PositiveAcceptance : Prop :=
  ∀ (o : Oracle) (m : Message) (p : Positions) (s : CompleteSaltTape120), 0 < p.card →
    (checkObservation candidate o (honestCheckInput o m p s)).1.1.exit = .success

theorem accepts_of_positive (h : PositiveAcceptance) : HonestAccepted candidate := by
  intro o m p s
  by_cases z : p.card = 0
  · exact empty_accepts o m p s z
  · exact h o m p s (by omega)

def PositiveOpening : Prop :=
  ∀ (d : candidate.scheme.Trapdoor) (p : Positions), 0 < p.card →
    ∀ e ∈ support (candidate.run .opening (d,p)), e.exit = .success ∧
      candidate.openingSucceeded e = true ∧ e.oracleCalls ≤ OPEN_BUDGET p.card ∧
      (p.card = BATCH → e.cycles ≤ 123930 ∧ (candidate.readProof e).length ≤ 66560)

theorem opening_of_positive (h : PositiveOpening) : OpenRuns candidate := by
  intro d p e he
  by_cases z : p.card = 0
  · obtain ⟨ok,good,calls,_,_⟩ := open_empty d p z e he
    exact ⟨ok,good,calls.le.trans (Nat.zero_le _),fun k =>
      False.elim ((show (0:Nat) ≠ BATCH by decide) (z.symm.trans k))⟩
  · exact h d p (by omega) e he

end C19B
