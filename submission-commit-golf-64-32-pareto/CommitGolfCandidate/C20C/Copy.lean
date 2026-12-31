import CommitGolfCandidate.C20C.Sym
set_option linter.deprecated false

/-! # C20-C. Symbolic execution of the 32-byte copy template -/
namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp GradedParent
open GradedTwoPermutation.Checker GradedTwoPermutation.Sampling
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- `ld x1,j(a); sd x1,j(b)` for `j = 0,8,16,24`. -/
def copy32 (a b : Reg) : List Instr :=
  [.LD .x1 a 0, .SD b .x1 0, .LD .x1 a 8, .SD b .x1 8,
   .LD .x1 a 16, .SD b .x1 16, .LD .x1 a 24, .SD b .x1 24]

theorem copy32_run {o : Oracle} {s : MachineState} {p A B : Nat} {ra rb : Reg}
    (pc : At p s) (code : covers p (copy32 ra rb) = true)
    (n1a : ra ≠ .x1) (n1b : rb ≠ .x1)
    (hA : s.getReg ra = bv A) (hB : s.getReg rb = bv B)
    (alA : A % 8 = 0) (alB : B % 8 = 0) (mA : A + 32 ≤ 68719476736) (mB : B + 32 ≤ 68719476736)
    (disj : A + 32 ≤ B ∨ B + 32 ≤ A) :
    Reach o s (seq s (copy32 ra rb)) [] ∧ At (p + 8) (seq s (copy32 ra rb)) ∧
      (∀ r, r ≠ .x1 → (seq s (copy32 ra rb)).getReg r = s.getReg r) ∧
      (∀ x < W64, (seq s (copy32 ra rb)).getByte (bv x) =
        if B ≤ x ∧ x < B + 32 then s.getByte (bv (A + (x - B))) else s.getByte (bv x)) := by
  have n1a' := Ne.symm n1a
  have n1b' := Ne.symm n1b
  have ok : linearOK s (copy32 ra rb) := by
    sym [copy32, hA, hB]
  obtain ⟨r, a⟩ := straight (o := o) pc code ok
  refine ⟨r, a, ?_, ?_⟩
  · intro reg h
    have h' := Ne.symm h
    sym [copy32, h, h']
  · intro x hx
    sym [copy32, hA, hB, getByte_setPC', byte_setMem]
    split_ifs <;> first | omega | rfl |
      exact byte_shiftk s alA alB (by omega) (by omega) (by omega) (by omega) |
      exact byte_shift0 s alA alB (by omega) (by omega) (by omega) | done

end C20C
