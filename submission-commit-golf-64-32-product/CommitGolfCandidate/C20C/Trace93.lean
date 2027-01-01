import CommitGolfCandidate.C20C.Paths

/-! # C20-C. BIND's `AcceptedTrace93` for the P93 check image

From the P93 recorded-paths composition (`recorded_paths_of`) and the C19B call bound. The two
remaining obligations are `PreRecordSpec` (pre-record phase, C20-F analogue) and `CapSpec`
(binary cap 511..128 + permutation cap stage + root, C20-G analogue). -/
namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp GradedParent
open GradedTwoPermutation.Checker GradedTwoPermutation.Sampling
set_option autoImplicit false

theorem replay_limit93 (o : Oracle) (x : CheckInput) :
    (checkObservation candidate o x).2 ≤ 2^31 := by
  have b := (C19B.observed o x).2
  have g : x.positions.card ≤ 16777216 := by
    change x.positions.card ≤ LENGTH
    simpa [Index] using Finset.card_le_univ x.positions
  exact b.trans (by omega)

theorem accepted_length93 (o : Oracle) (x : CheckInput)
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

theorem trace93_of_paths (h : RecordedPaths93) : C18.AcceptedTrace93 candidate := by
  intro o x obs ok
  exact ⟨replay_limit93 o x, h o x (accepted_length93 o x ok) ok⟩

theorem accepted_trace93 (pre : PreRecordSpec) (cap : CapSpec) : C18.AcceptedTrace93 candidate :=
  trace93_of_paths (recorded_paths_of pre cap)

end C20C
