import CommitGolfCandidate.G93.Perm

/-! # ACC: permutation rows of a recorded run are oracle-consistent. -/
namespace A93
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent.C2
open GradedTwoPermutation.Sampling GradedTwoPermutation.Checker
set_option autoImplicit false

theorem step_perm_row {o : Oracle} {s n : MachineState} {rs : List PublicRow}
    (h : step1 o s = .next n rs) {x y : Block} (hm : PublicRow.permutation x y ∈ rs) :
    y = o.permutation x := by
  unfold step1 at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · rename_i q _
        cases h
        rcases q with c | x' | y'
        · simp [queryRows] at hm
        · simp [queryRows, Oracle.answer] at hm
          obtain ⟨rfl, rfl⟩ := hm
          rfl
        · simp only [queryRows, List.mem_singleton, PublicRow.permutation.injEq] at hm
          obtain ⟨h1, h2⟩ := hm
          subst h1 h2
          exact (Equiv.apply_symm_apply o.permutation _).symm
    · split at h <;> cases h
  · split at h
    · cases h
    · cases h; simp at hm

theorem reach_perm_row {o : Oracle} {s t : MachineState} {L : List PublicRow}
    (r : Reach o s t L) {x y : Block} (hm : PublicRow.permutation x y ∈ L) : y = o.permutation x := by
  induction r with
  | refl => simp at hm
  | step h _ ih =>
    rcases List.mem_append.mp hm with a | b
    · exact step_perm_row h a
    · exact ih b

end A93
