import CommitGolfCandidate.C3PTranscript
import CommitGolfCandidate.C3PAdmission

/-! # The paired opener's facts and the commit's resources. -/

namespace TwoPermutationPrototype.PackedCertificate
open CommitGolf CommitGolf.Riscv OracleComp TwoPermutationPrototype.Sampling

-- Sequential elaboration, as in C3PAdmission (the verifier builds with parallel elaboration on two CPUs).
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem commit_trace_resources (initial : RiscvZkvm.Rv64.MachineState) (r : Execution)
    (h : r ∈ support (RV64.C3P.commitTraceP initial)) :
    r.exit = .success ∧ r.cycles = 1267751442 ∧ r.oracleCalls = 83886079 := by
  unfold RV64.C3P.commitTraceP at h
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨_, _, _, _, rfl⟩ := h
  exact ⟨rfl, rfl, rfl⟩

theorem commit_resources_of (s : Submission) (lay : RV64.C3P.PairedCommitLayout s) (message : Message)
    (result : Execution) (reachable : result ∈ support (s.run .commit message)) :
    result.exit = .success ∧ result.cycles = 1267751442 ∧ result.oracleCalls = 83886079 := by
  have run : s.run .commit message = RV64.C3P.commitTraceP (s.initialState .commit message) := by
    change execute (s.image .commit) (s.steps .commit) (s.initialState .commit message) true = _
    rw [lay.image, show s.steps .commit = 277895705 + (s.steps .commit - 277895705) by
      have := lay.fuel; omega]
    exact RV64.C3P.paired_commit_execution _ (RV64.C3P.paired_commit_entry _ lay message)
      (RV64.C3P.paired_commit_selector s message) _
  rw [run] at reachable
  exact commit_trace_resources _ result reachable

theorem paired_commit_resources (message : Message) (result : Execution)
    (reachable : result ∈ support (pairedSubmission.run .commit message)) :
    result.exit = .success ∧ result.cycles = 1267751442 ∧ result.oracleCalls = 83886079 :=
  commit_resources_of pairedSubmission paired_commit_layout message result reachable

theorem paired_read_proof_length (s : Submission) (result : Execution) (succeeded : s.openingSucceeded result = true) :
    (s.readProof result).length = (result.state.getReg .x11).toNat := by
  simp only [Submission.readProof, succeeded, ite_true, List.length_map, List.length_range]

theorem paired_opening_facts : OpeningFacts pairedSubmission where
  runs trapdoor positions result reached := by
    have abi := paired_opening_abi
    by_cases empty : positions.card = 0
    · obtain ⟨r, run, wire⟩ := PackedOpening.opening_physical_empty pairedSubmission abi trapdoor positions empty
      rw [run, support_pure, Set.mem_singleton_iff] at reached
      subst reached
      refine ⟨wire.exit, wire.success, ?_, fun batch => ?_⟩
      · rw [wire.calls]; exact Nat.zero_le _
      · have : positions.card = 128 := batch
        omega
    · obtain ⟨P, ys, ended, success, cycles, calls, rest⟩ :=
        PackedOpening.paired_opening_support pairedSubmission abi trapdoor positions (by omega) result reached
      have shape : result = ⟨.success, result.state, result.cycles, result.oracleCalls⟩ := by
        cases result; simp_all
      have succeeded : pairedSubmission.openingSucceeded result = true := by
        rw [shape]; exact rest.succeeded _ _
      refine ⟨success, succeeded, by rw [calls]; unfold OPEN_BUDGET; omega, fun batch => ?_⟩
      obtain ⟨cyc, _⟩ := PackedOpening.scheduled_scored_limits positions batch
      have size : positions.card = 128 := batch
      refine ⟨?_, ?_⟩
      · rw [cycles]
        let xs:=PackedOpening.proofFromTrapdoor (s:=pairedSubmission) (PackedOpening.trapdoorOf pairedSubmission P) positions
        have nonempty : positions.card≠0 := by omega
        have length : xs.length=64000+30*(capFrontierNodes
            (Opening.groupsBefore positions positions.card) 1 8).length := by
          simp [xs,PackedOpening.proofFromTrapdoor,List.length_flatMap,Hybrid.record_bytes,proof_digest_length,
            Opening.openingNodes,nonempty,size,Nat.mul_comm]
        have frontier:=PackedOpening.opening_cap_cycles_frontier (Opening.groupsBefore positions positions.card)
        have cap:=PackedOpening.opening_cap_cycles_bound (Opening.groupsBefore positions positions.card)
        have amount:=Opening.opening_nodes_bound positions
        rw [Opening.openingNodes,if_neg nonempty,size] at amount
        change 12+(PackedOpening.Prepass.prepassCycles positions.card + PackedOpening.restCost positions xs.length) ≤ _
        unfold PackedOpening.restCost PackedOpening.restCycles PackedOpening.Prepass.prepassCycles
          CommitGolfCandidate.R1b.Opening.extra
        rw [size] at length frontier cap ⊢
        split_ifs <;> omega
      · rw [shape, rest.proof]
        exact Hybrid.wireBound positions _ batch
  refines := PackedOpening.paired_transcript_refines pairedSubmission paired_commit_layout paired_opening_abi

end TwoPermutationPrototype.PackedCertificate
