import CommitGolfCandidate.C19B.Safe

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! Success on all runs with coins disabled excludes every reachable
random syscall. This is equality of free computations, before choosing
a public oracle or projecting away any costs. -/

theorem enable_of_success (image : Image) (fuel : Nat) (s : MachineState)
    (total : ∀ e ∈ support (execute image fuel s false), e.exit = .success) :
    execute image fuel s true = execute image fuel s false := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    rw [execute] at total
    simp only [execute]
    split
    · rfl
    · rename_i h
      rw [h] at total
      split
      · rename_i tag
        simp only [tag,↓reduceIte] at total
        split
        · rfl
        · rename_i input hy
          rw [hy] at total
          congr 1
          funext y
          have rest := ih (writeOracleAnswer s (s.getReg .x12) input y) (by
            intro e he
            apply total (e.charge (oracleCycles input) 1)
            exact (mem_support_bind_iff _ _ _).mpr ⟨y,mem_support_query _ _,
              (mem_support_bind_iff _ _ _).mpr ⟨e,he,by simp⟩⟩)
          rw [rest]
      · rename_i nt
        split
        · rfl
        · rename_i nh
          simp only [nt,nh,Bool.false_and,Bool.false_eq_true,↓reduceIte,support_pure,
            Set.mem_singleton_iff,forall_eq] at total
          contradiction
    · rename_i ins ne h
      rw [h] at total
      simp only at total
      split
      · rfl
      · rename_i t step
        rw [step] at total
        have rest := ih t (by
          intro e he
          apply total (e.charge (instructionCycles ins) 0)
          exact (mem_support_bind_iff _ _ _).mpr ⟨e,he,by simp⟩)
        rw [rest]

end C19B.Op
