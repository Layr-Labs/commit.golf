import CommitGolfCandidate.GradedReference.C7Init
import CommitGolfCandidate.GradedReference.C7Tag.GBudget

/-! # C7: concrete accepted paths and official binding for the frozen submission

Every stage of the frozen checker image is a `Reach` step between cut points (C7Init: front;
C7Rec: record loop; C7Fr: frontier; C7Cap: cap tree and comparison). Their disjunction is an
invariant of every execution. An execution that exits with `success` stops at the accepting `ECALL`
(word 5826), where `AccAt` holds: every opened position has its paired-leaf rows and a complete
24-level graded path to the input commitment among the rows recorded by the official
`checkObservation`. That is `C2.T.Rows.GradedAcceptedPaths GradedReferenceImage.submission`; with the C6
structural budget, the checked C3 reduction gives the official `Scheme.Binding`. -/

namespace GradedParent.C7
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open GradedTwoPermutation GradedTwoPermutation.RV64 GradedTwoPermutation.Sampling
open GradedTwoPermutation.Checker
open GradedParent.ShortTree GradedParent.C2.T GradedParent.C2.T.Rows

set_option autoImplicit false

/-- The cut points of the frozen checker, for one input. -/
def Inv (oracle : Oracle) (input : CheckInput) (d : Cfg) : Prop :=
  d = (st0 input, []) ∨ (∃ i, PLAt input i d) ∨ (∃ n, n ≤ 255 ∧ MPAt input n d) ∨
  (∃ b, b ≤ 510 ∧ FSAt input b d) ∨ (∃ J, RIAt oracle input J d) ∨
  (∃ a, Sim d.1 a ∧ d.1.pc.toNat = 4096 + 4 * 5750 ∧ RX oracle (ctxOf input) a d.2) ∨
  (∃ i, FrAt oracle (ctxOf input) i d) ∨
  (∃ n a, Sim d.1 a ∧ d.1.pc.toNat = 4096 + 4 * 5795 ∧ CI oracle (ctxOf input) n a d.2) ∨
  AccAt oracle (ctxOf input) d

/-- The accepted-path conclusion for the recorded rows. -/
def Goal (oracle : Oracle) (input : CheckInput) (rows : List PublicRow) : Prop :=
  ∀ index : {i // i ∈ input.positions},
    Nonempty (GradedOpening oracle index.val (input.values index) input.commitment rows)

theorem goal_of_acc (oracle : Oracle) (input : CheckInput) {rows : List PublicRow}
    (opens : ∀ j < (ctxOf input).K, Open24 oracle (ctxOf input) rows j) : Goal oracle input rows := by
  intro index
  obtain ⟨j, hj, hpos, hval⟩ := index_at input index
  obtain ⟨nonce, leaf, path⟩ := opens j hj
  rw [hpos, hval] at leaf
  rw [hpos, hval] at path
  exact ⟨⟨nonce, leaf, path⟩⟩

theorem inv_cap {oracle : Oracle} {input : CheckInput} {n : Nat} {d : Cfg}
    (h : CapNext oracle (ctxOf input) n d) : Inv oracle input d := by
  rcases h with ⟨a', hs', hpc', ci'⟩ | acc
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, a', hs', hpc', ci'⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr acc)))))))

theorem inv_fr {oracle : Oracle} {input : CheckInput} {i : Nat} {d : Cfg}
    (h : FrAt oracle (ctxOf input) i d) : Inv oracle input d :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, h⟩))))))

set_option maxRecDepth 20000 in
/-- **Every cut point either is the accepting halt with all graded openings, or reaches another cut
point (or a dead configuration).** -/
theorem prog (oracle : Oracle) (input : CheckInput) (hK : 1 ≤ input.positions.card) :
    ∀ d, Inv oracle input d → (Acc img d ∧ Goal oracle input d.2) ∨ Reach oracle d (Inv oracle input) := by
  intro ⟨st, rows⟩ h
  rcases h with e | ⟨i, a, hs, hpc, pl⟩ | ⟨n, hn, a, hs, hpc, mp⟩ | ⟨b, hb, a, hs, hpc, fs⟩ | ⟨J, a, hs, hpc, ri⟩ |
    ⟨a, hs, hpc, rx⟩ | ⟨i, hfr⟩ | ⟨n, a, hs, hpc, ci⟩ | ⟨a, hs, hpc, x5, x10, opens⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact Or.inr ((front_start oracle input hK).mono fun d h => Or.inr (Or.inl ⟨0, h⟩))
  · exact Or.inr ((pl_step oracle input hs hpc pl).mono fun d h => h.elim
      (fun h => Or.inr (Or.inl ⟨i + 1, h⟩)) (fun h => Or.inr (Or.inr (Or.inl ⟨255, le_refl _, h⟩))))
  · rcases Nat.eq_zero_or_pos n with rfl | hn1
    · exact Or.inr ((fs_head oracle input hs hpc mp).mono fun d h =>
        Or.inr (Or.inr (Or.inr (Or.inl ⟨0, by omega, h⟩))))
    · exact Or.inr ((mp_step oracle input hn1 hn hs hpc mp).mono fun d h =>
        Or.inr (Or.inr (Or.inl ⟨n - 1, by omega, h⟩)))
  · rcases Nat.lt_or_ge b 510 with hb' | hb'
    · exact Or.inr ((fs_step oracle input hb' hs hpc fs).mono fun d h =>
        Or.inr (Or.inr (Or.inr (Or.inl ⟨b + 1, by omega, h⟩))))
    · obtain rfl : b = 510 := by omega
      exact Or.inr ((setup oracle input hK hs hpc fs).mono fun d h =>
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, h⟩)))))
  · refine Or.inr ((rec_step oracle (ctxOf input) hs hpc ri).mono fun d h => ?_)
    obtain ⟨a', hs', (⟨hpc', ri'⟩ | ⟨hpc', rx'⟩)⟩ := h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨J + 1, a', hs', hpc', ri'⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a', hs', hpc', rx'⟩)))))
  · exact Or.inr ((fr_entry oracle (ctxOf input) hs hpc rx).mono fun d h => inv_fr h)
  · rcases fr_step oracle (ctxOf input) hfr with ⟨a, hs, hpc, ci⟩ | r
    · exact Or.inr ((cap_body oracle (ctxOf input) hs hpc ci).mono fun d h => inv_cap h)
    · exact Or.inr (r.mono fun d h => inv_fr h)
  · exact Or.inr ((cap_body oracle (ctxOf input) hs hpc ci).mono fun d h => inv_cap h)
  · have c26 : C6.prog.getD 5826 .ECALL = .ECALL :=
      (codeAt_A (m := 947) (ops := [.ECALL]) (by rfl) (by decide)).head
    exact Or.inl ⟨⟨fetch_at hpc (by decide) c26, (hs.1 .x5).trans x5, (hs.1 .x10).trans x10⟩,
      goal_of_acc oracle input opens⟩

/-- The official check observation of a valid-length input is the recorded frozen execution. -/
theorem observation_eq (oracle : Oracle) (input : CheckInput)
    (hv : input.proof.length ≤ GradedReferenceImage.submission.sizes.proof) :
    checkObservation GradedReferenceImage.submission oracle input =
      recorded oracle img (GradedReferenceImage.submission.steps .check) (st0 input) := by
  unfold checkObservation Submission.run
  simp only [hv, decide_true, ite_true]
  rfl

theorem observation_invalid (oracle : Oracle) (input : CheckInput)
    (hv : ¬ input.proof.length ≤ GradedReferenceImage.submission.sizes.proof) :
    (checkObservation GradedReferenceImage.submission oracle input).1.1.exit = .failure := by
  unfold checkObservation Submission.run
  simp only [hv, decide_false]
  rw [show (if false = true then _ else _) = (pure ⟨.failure, Riscv.initialMachine, 0, 0⟩ : OracleComp World Execution)
    from rfl, recorded_pure]

/-- **O12-X2 (with O4-B): the concrete accepted paths of the frozen C4 checker.** Every accepted
check of `GradedReferenceImage.submission`, for every oracle and every check input (arbitrary proof bytes),
records a complete graded opening of every opened position. -/
theorem pathsT : C2.T.Rows.GradedAcceptedPaths GradedReferenceImage.submission := by
  intro oracle input
  dsimp only
  intro accepted index
  by_cases hK : 1 ≤ input.positions.card
  · by_cases hv : input.proof.length ≤ GradedReferenceImage.submission.sizes.proof
    · have h : (recorded oracle img (GradedReferenceImage.submission.steps .check) (st0 input)).1.1.exit = .success := by
        rw [← observation_eq oracle input hv]; exact accepted
      have g := accepted_reach oracle (Inv oracle input) (Goal oracle input) (prog oracle input hK) _ _
        (Or.inl rfl) h
      rw [observation_eq oracle input hv]
      exact g index
    · have f := observation_invalid oracle input hv
      have : (checkObservation GradedReferenceImage.submission oracle input).1.1.exit = .success := accepted
      rw [f] at this
      exact absurd this (by decide)
  · exfalso
    have := Finset.card_pos.mpr ⟨_, index.2⟩
    omega

/-- **Official binding of the concrete frozen submission** (`Scheme.Binding`, unmodified contract),
from the C6 structural check budget and the C7 accepted paths, through the checked C3 reduction
(retagged to the frozen tags, C7Tag). -/
theorem binding : GradedReferenceImage.submission.scheme.Binding :=
  C2.T.Rows.binding_of_graded_paths GradedReferenceImage.submission C6.structuralCheckBudget pathsT

#print axioms pathsT
#print axioms binding

end GradedParent.C7
