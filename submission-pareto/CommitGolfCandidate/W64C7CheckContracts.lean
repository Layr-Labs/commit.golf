import CommitGolfCandidate.W64C7CheckTop

/-! # Unconditional `Check.CheckContracts` for `W64-C7+d14+d8`

Connects `CheckTop` (`init_*`, `skipL2Post_props`) through:
- `Check.entry_head_run` (`0 -> 1`)
- `CheckCompose.entry_{reject,empty,ok}_run` (`1 -> fail | 360 | 1306`)
- `CheckLoop3.record_loop_run` (`1306 -> fail | 1828`)
- `CheckCap.unpack_cap_run` (`1828 -> fail | 285`)
- `CheckFrontier.frontier_walk_sound` (`285 -> accept | fail`)

to prove `terminates`, `accepted_spec`, and `honest_accepts`. -/
namespace CommitGolfCandidate.W64C7.CheckContractsProof
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec GradedParent
open TwoPermutationPrototype.Grouped (wordPC)
open GradedTwoPermutation.Sampling GradedTwoPermutation.RV64
open CommitGolfCandidate.W64C7.Format CommitGolfCandidate.W64C7.FormatReal
open CommitGolfCandidate.W64C7.CheckCode CommitGolfCandidate.W64C7.CheckBits
open CommitGolfCandidate.W64C7.CheckHard CommitGolfCandidate.W64C7.CheckRec
open CommitGolfCandidate.W64C7.CheckCompose CommitGolfCandidate.W64C7.CheckRecord
open CommitGolfCandidate.W64C7.CheckLoop CommitGolfCandidate.W64C7.CheckLoop2
open CommitGolfCandidate.W64C7.CheckLoop3 CommitGolfCandidate.W64C7.CheckTop

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
attribute [local irreducible] execute readBuffer ArtifactEncoding.decode
  Artifact.commitCode Artifact.openingCode Artifact.checkCode
  Artifact.commitData Artifact.openingData Artifact.checkData

/-! ### Section 1: Initial input-buffer reading helpers (polymorphic in `s : Submission`) -/

private theorem exec_charge_eval_lift (oracle : Oracle) (s t : MachineState)
    (steps cyc fuel : Nat)
    (h : execute cimg steps s false = (do let z ← execute cimg fuel t false; pure (z.charge cyc 0))) :
    let rest := checkEvaluation oracle (recordRows (execute cimg fuel t false))
    checkEvaluation oracle (recordRows (execute cimg steps s false)) =
      ((rest.1.1.charge cyc 0, rest.1.2), rest.2) := by
  intro rest
  rw [h, record_rows_bind, check_evaluation_bind]
  rcases hres : checkEvaluation oracle (recordRows (execute cimg fuel t false)) with ⟨⟨ex, rs⟩, k⟩
  cases ex
  simp only [rest, hres, record_rows_pure, check_evaluation_pure, pure_bind, List.append_nil,
    Nat.add_zero, Execution.charge]

private theorem check_eval_entry_head (oracle : Oracle) (input : CheckInput) (fuel : Nat) :
    let s := Artifact.submission.initialState .check input
    let t := skipL2Post (execInstrBr s (.JAL .x0 (BitVec.ofNat 21 5188)))
    let rest := checkEvaluation oracle (recordRows (execute cimg fuel t false))
    checkEvaluation oracle (recordRows (execute cimg (10 + fuel) s false)) =
      ((rest.1.1.charge 13 0, rest.1.2), rest.2) := by
  intro s t rest
  exact exec_charge_eval_lift oracle s t (10 + fuel) 13 fuel
    (Check.entry_head_run s (init_pc input) fuel)

/-! ### Section 2: `check_reject_sound` and `check_empty_sound` -/

theorem check_reject_sound (oracle : Oracle) (input : CheckInput)
    (hpl_le : input.proof.length ≤ PROOF_CAP)
    (hlt : input.proof.length < 488 * input.positions.card) :
    ∃ ex : Execution,
      checkEvaluation oracle (recordRows (execute cimg CHECK_STEPS
        (Artifact.submission.initialState .check input) false)) = ((ex, []), 0) ∧
      ex.exit = .failure ∧ ex.cycles ≤ 21 ∧ ex.oracleCalls = 0 := by
  have hcnt_le : input.positions.card ≤ LENGTH := by
    have := Finset.card_le_univ input.positions
    simpa [Fintype.card_fin, LENGTH, LOG_LENGTH] using this
  have hpl_lt : input.proof.length < 2 ^ 64 := by unfold PROOF_CAP at hpl_le; omega
  let s := Artifact.submission.initialState .check input
  let s1 := execInstrBr s (.JAL .x0 (BitVec.ofNat 21 5188))
  have p1 : s1.pc = wordPC 1297 := by
    dsimp only [s1, execInstrBr]; rw [pc_setPC, init_pc input]
    exact CheckRec.se21_pos_at 0 5188 1297 (by decide) (by decide) (by decide) (by decide)
  have hjal_reg : ∀ r, s1.getReg r = s.getReg r := fun r => by
    dsimp only [s1, execInstrBr]; rw [getReg_setPC]
    by_cases h0 : r = .x0
    · subst h0; rfl
    · simp only [MachineState.getReg, MachineState.setReg]
  obtain ⟨tp, tx6, _, _, _, _, tx16, tx17, _, _, _, _⟩ :=
    skipL2Post_props s1 input.positions.card input.proof.length p1
      ((hjal_reg .x11).trans (init_reg_x11 input))
      ((hjal_reg .x13).trans (init_reg_x13 input))
      ((hjal_reg .x14).trans (init_reg_x14 input))
      ((hjal_reg .x15).trans (init_reg_x15 input))
      ((hjal_reg .x16).trans (init_reg_x16 input))
      ((hjal_reg .x17).trans (init_reg_x17 input))
      hcnt_le
  let f := CHECK_STEPS - 15
  obtain ⟨ex, hex, hf, hc, ho⟩ :=
    CheckCompose.entry_reject_run oracle (skipL2Post s1) input.positions.card input.proof.length f
      tp tx6 tx16 tx17 hcnt_le hpl_lt hlt
  have hsteps : CHECK_STEPS = 10 + (5 + f) := by dsimp only [f]; unfold CHECK_STEPS; omega
  refine ⟨ex.charge 13 0, ?_, by simp [Execution.charge, hf],
    by simp [Execution.charge]; omega, by simp [Execution.charge, ho]⟩
  rw [hsteps, check_eval_entry_head oracle input (5 + f), hex]

theorem check_empty_sound (oracle : Oracle) (input : CheckInput)
    (hpl_le : input.proof.length ≤ PROOF_CAP)
    (hz : input.positions.card = 0) :
    ∃ ex : Execution,
      checkEvaluation oracle (recordRows (execute cimg CHECK_STEPS
        (Artifact.submission.initialState .check input) false)) = ((ex, []), 0) ∧
      ex.exit = (if input.proof.length = 0 then .success else .failure) ∧
      ex.cycles ≤ 23 ∧ ex.oracleCalls = 0 := by
  have hcnt_le : input.positions.card ≤ LENGTH := by rw [hz]; exact Nat.zero_le _
  have hpl_lt : input.proof.length < 2 ^ 64 := by unfold PROOF_CAP at hpl_le; omega
  have hge : 488 * input.positions.card ≤ input.proof.length := by rw [hz]; exact Nat.zero_le _
  let s := Artifact.submission.initialState .check input
  let s1 := execInstrBr s (.JAL .x0 (BitVec.ofNat 21 5188))
  have p1 : s1.pc = wordPC 1297 := by
    dsimp only [s1, execInstrBr]; rw [pc_setPC, init_pc input]
    exact CheckRec.se21_pos_at 0 5188 1297 (by decide) (by decide) (by decide) (by decide)
  have hjal_reg : ∀ r, s1.getReg r = s.getReg r := fun r => by
    dsimp only [s1, execInstrBr]; rw [getReg_setPC]
    by_cases h0 : r = .x0
    · subst h0; rfl
    · simp only [MachineState.getReg, MachineState.setReg]
  obtain ⟨tp, tx6, _, _, _, _, tx16, tx17, _, _, _, _⟩ :=
    skipL2Post_props s1 input.positions.card input.proof.length p1
      ((hjal_reg .x11).trans (init_reg_x11 input))
      ((hjal_reg .x13).trans (init_reg_x13 input))
      ((hjal_reg .x14).trans (init_reg_x14 input))
      ((hjal_reg .x15).trans (init_reg_x15 input))
      ((hjal_reg .x16).trans (init_reg_x16 input))
      ((hjal_reg .x17).trans (init_reg_x17 input))
      hcnt_le
  let f := CHECK_STEPS - 17
  obtain ⟨ex, hex, hf, hc, ho⟩ :=
    CheckCompose.entry_empty_run oracle (skipL2Post s1) input.positions.card input.proof.length f
      tp tx6 tx16 tx17 hcnt_le hpl_lt hge hz
  have hsteps : CHECK_STEPS = 10 + (7 + f) := by dsimp only [f]; unfold CHECK_STEPS; omega
  refine ⟨ex.charge 13 0, ?_, by simpa [Execution.charge] using hf,
    by simp [Execution.charge]; omega, by simp [Execution.charge, ho]⟩
  rw [hsteps, check_eval_entry_head oracle input (7 + f), hex]

end CommitGolfCandidate.W64C7.CheckContractsProof
