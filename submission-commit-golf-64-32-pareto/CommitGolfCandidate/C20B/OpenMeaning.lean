import CommitGolfCandidate.C20B.MarkLoop
import CommitGolfCandidate.C20B.Records


namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


/-- Any positive position set marks the cap root. -/
theorem root_marked (p : Positions) (pos : 0 < p.card) :
    capIsMarked (sortedGroups p) 1 8 = true := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp pos
  obtain ⟨lo,up⟩ := group_bounds i
  rw [groups_order,capIsMarked,List.any_eq_true]
  refine ⟨c4Group i,List.mem_map.mpr ⟨i,by simp [order,hi],rfl⟩,?_⟩
  rw [beq_iff_eq];omega

theorem begin_scan (o : Oracle) {s : MachineState} {k : Nat} {gs : List Nat}
    (pc : At 34 s) (base : Base k s) (h : Marks s gs) :
    Reaches o s (fun v => At 38 v ∧ Scanning k gs [] v ∧ high s v) := by
  have ok : linearOK s startScan := by
    simp only [startScan,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcPut]; simp
  apply (fixedStraight pc start_code ok).reaches.imp
  rintro _ ⟨a,rfl⟩
  exact ⟨a,⟨⟨⟨base.trap,base.out,base.size,base.start,base.loaded⟩,h,rfl,rfl,rfl,rfl⟩,
    trivial⟩,fun _ _ => rfl⟩

theorem scan_cut : ScanCut := by
  intro o td p pos
  have lim : p.card ≤ 16777216 := by
    change p.card ≤ LENGTH; simpa [Index] using Finset.card_le_univ p
  have card : (order p).length = p.card := by simp [order]
  refine (positive_entry o td p pos lim).bind ?_
  rintro t ⟨pt,ht,mt,ft⟩
  have idx := (indices_init td p).move (by omega) (fun x lo _ => ft x (by omega))
  refine (mark_all o pt ht mt lim idx (by omega) (by omega)).bind ?_
  rintro v ⟨pv,bv',mv,fv⟩
  rw [List.nil_append,← groups_order] at mv
  refine (begin_scan o pv bv' mv).bind ?_
  rintro u ⟨pu,hu,fu⟩
  apply (scan_both o pu lim hu (root_marked p pos)).imp
  rintro z ⟨pz,hz,fz⟩
  have keep := high_trans ft (high_trans fv (high_trans fu fz))
  exact ⟨pz,hz.regs,(stored_init td p).frame (fun x lo _ => keep x (by omega)),
    (indices_init td p).move (by omega) (fun x lo _ => keep x (by omega)),hz.values⟩

/-- The executable opening returns the sparse reference bytes at every
positive set, for every oracle and every trapdoor satisfying Matches. -/
theorem open_meaning : C19B.Op.OpenMeaning :=
  open_meaning_of_scan scan_cut

end C20B
