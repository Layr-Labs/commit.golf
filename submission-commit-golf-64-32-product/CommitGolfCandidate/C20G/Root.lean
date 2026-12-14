import CommitGolfCandidate.C20G.Compare

namespace C20G
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent.C2
open GradedTwoPermutation.Sampling GradedTwoPermutation.Checker
open C20E (CapRegs addr)
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

/-- At the comparison entry, either control reaches the rejecting branch or
all four words in the original state are equal. -/
theorem compare_four (o : Oracle) {s : MachineState} (pc : At 5290 s)
    (x8 : s.getReg .x8 = bv 4294971392) (x26 : s.getReg .x26 = bv (addr 1)) :
    (∃ t, Reach o s t [] ∧ At 5309 t) ∨ nw s 4294971392 4 = nw s (addr 1) 4 := by
  have loop (k : Nat) (lim : k ≤ 4) :
      (∃ t, Reach o s t [] ∧ At 5309 t) ∨
      (∃ t, Reach o s t [] ∧ At (5290+4*k) t ∧ C20E.Same s t ∧ ∀ j < k, equalWord s j) := by
    induction k with
    | zero => exact .inr ⟨s,.refl _,pc,⟨fun _ _ _ => rfl,rfl⟩,fun j hj => by omega⟩
    | succ k ih =>
      rcases ih (by omega) with bad|⟨u,r,a,g,words⟩
      · exact .inl bad
      rcases compare_one o a lim ((g.1 _ (by decide) (by decide)).trans x8)
          ((g.1 _ (by decide) (by decide)).trans x26) with ⟨v,rv,av⟩|⟨v,rv,av,eq,gv⟩
      · exact .inl ⟨v,r.trans rv,av⟩
      refine .inr ⟨v,r.trans rv,av,g.trans gv,?_⟩
      intro j hj
      by_cases e : j=k
      · subst j
        unfold equalWord MachineState.getMem at eq
        rw [g.2] at eq
        exact eq
      exact words j (by omega)
  rcases loop 4 le_rfl with bad|⟨_,_,_,_,words⟩
  · exact .inl bad
  right
  rw [nw_four,nw_four]
  have w0 := words 0 (by decide)
  have w1 := words 1 (by decide)
  have w2 := words 2 (by decide)
  have w3 := words 3 (by decide)
  unfold equalWord at w0 w1 w2 w3
  rw [w0,w1,w2,w3]
  rfl

theorem root_eq (o : Oracle) {s : MachineState} (pc : At 5289 s) (g : CapRegs s 0) :
    WP o s (fun e _ => e = .success → nw s 4294971392 4 = nw s (addr 1) 4) := by
  let l := [Instr.ADDI .x26 .x9 32]
  obtain ⟨r,a⟩ := straight (o := o) pc (show covers 5289 l = true by decide +kernel)
    (by sym [l])
  have x26 : (seq s l).getReg .x26 = bv (addr 1) := by
    change s.getReg .x9 + signExtend12 32 = _
    rw [g.x9];rfl
  rcases compare_four o (show At 5290 (seq s l) from a) g.x8 x26 with ⟨v,rv,av⟩|eq
  · exact wp_reach (r.trans rv) (wp_mono (rejection o av)
      (fun _ _ no yes => False.elim (no yes)))
  · intro _ _ _ _
    have same : (seq s l).mem = s.mem := rfl
    rw [nw_of_mem same,nw_of_mem same] at eq
    exact eq

end C20G
