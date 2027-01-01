import CommitGolfCandidate.C20B.MarkLoop
import CommitGolfCandidate.C20B.DFST
import CommitGolfCandidate.C20B.Records
import CommitGolfCandidate.CapWorkspace


namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open CommitGolfCandidate.Graft
open CommitGolfCandidate.Permutation.NonceChain (Key)
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


/-- Any positive position set marks the cap root. -/
theorem root_marked (p : Positions) (pos : 0 < p.card) :
    capIsMarked (sortedGroups p) 1 9 = true := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp pos
  obtain ⟨lo,up⟩ := group_bounds i
  rw [groups_order,capIsMarked,List.any_eq_true]
  refine ⟨c4Group i,List.mem_map.mpr ⟨i,by simp [order,hi],rfl⟩,?_⟩
  rw [beq_iff_eq];omega

/-- The block words 368..535 are zero in the loaded opening state. -/
theorem init_low (td : TD) (p : Positions) : LowZero (init td p) := by
  intro j lo hi
  apply CommitGolfCandidate.cap_initial_zero_word Artifact.submission .opening _ _ (by omega) rfl
  intro buffer member
  simp only [Submission.inputBuffers, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · simp only [fixedBuffer]; change 336+8*j+8 ≤ 8589934592; omega
  · simp only [positionsBuffer]; change 336+8*j+8 ≤ 17179869184; omega

theorem scan_cut : ScanCut := by
  intro o td p pos
  have lim : p.card ≤ 16777216 := by
    change p.card ≤ LENGTH; simpa [Index] using Finset.card_le_univ p
  have card : (order p).length = p.card := by simp [order]
  refine (positive_entry o td p pos lim).bind ?_
  rintro t ⟨pt,ht,mt,ft⟩
  have idx := (indices_init td p).move (by omega) (fun x lo _ => ft x (by omega))
  refine (mark_all o pt ht mt lim idx (by omega) (by omega)).bind ?_
  rintro v0 ⟨pv0,hv0,mv0,fv0⟩
  refine (derive_marks o pv0 hv0.toBase mv0 lim).bind ?_
  rintro v ⟨pv,bv',mv,fv1⟩
  have fv := high_trans fv0 fv1
  rw [List.nil_append,← groups_order] at mv
  have mv := mv.marks (fun h => by
    have r := root_marked p pos
    rw [h] at r; simp [capIsMarked] at r)
  refine (begin_scanT o pv bv' mv lim).bind ?_
  rintro u ⟨pu,hu,fu⟩
  apply (scan_bothT o pu lim hu (root_marked p pos)).imp
  rintro z ⟨pz,hz,fz⟩
  have keep := high_trans ft (high_trans fv (high_trans fu fz))
  refine ⟨pz,hz.regs,(stored_init td p).frame (fun x lo _ => keep x (by omega)),
    (indices_init td p).move (by omega) (fun x lo _ => keep x (by omega)),hz.values,?_⟩
  intro j lo hi
  refine Eq.trans (keep _ (Or.inr ⟨?_,?_⟩)) (init_low td p j lo hi)
  all_goals rw [BitVec.toNat_ofNat]; omega

/-- The executable opening returns the gsparse reference bytes at every
positive set, for every oracle and every trapdoor satisfying Matches. -/
theorem open_meaning : C19B.Op.OpenMeaning :=
  open_meaning_of_scan scan_cut

end C20B
