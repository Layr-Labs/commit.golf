import CommitGolfCandidate.C19B.OpenStep
import CommitGolfCandidate.GradedReference.CheckEvaluation

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 GradedParent
open C19B.Op

set_option autoImplicit false

/-- A prefix of the actual evaluator under one fixed public oracle. The
postcondition can depend on the oracle answers selected by that evaluator. -/
def FixedCut (o : Oracle) (s : MachineState) (steps cycles calls : Nat)
    (post : MachineState → Prop) : Prop :=
  ∃ t, post t ∧ ∀ fuel,
    (checkEvaluation o (execute im (fuel + steps) s false)).1 =
      (checkEvaluation o (execute im fuel t false)).1.charge cycles calls

theorem FixedCut.imp {o : Oracle} {s : MachineState} {n c q : Nat}
    {P Q : MachineState → Prop} (h : FixedCut o s n c q P) (k : ∀ t, P t → Q t) :
    FixedCut o s n c q Q := by
  obtain ⟨t, ht, run⟩ := h
  exact ⟨t, k t ht, run⟩

theorem FixedCut.bind {o : Oracle} {s : MachineState} {n m c d q r : Nat}
    {P Q : MachineState → Prop} (h : FixedCut o s n c q P)
    (k : ∀ t, P t → FixedCut o t m d r Q) : FixedCut o s (n+m) (c+d) (q+r) Q := by
  obtain ⟨t, ht, first⟩ := h
  obtain ⟨v, hv, next⟩ := k t ht
  refine ⟨v, hv, fun fuel => ?_⟩
  rw [show fuel + (n+m) = (fuel+m)+n by omega, first, next]
  simp [Execution.charge, Nat.add_assoc]

theorem fixedOrd {o : Oracle} {s t : MachineState} {p : Nat} {i : Instr}
    (pc : C19B.At p s) (op : atWord p = some i) (ne : i ≠ .ECALL)
    (run : ordinaryStep s (.base i) = some t) :
    FixedCut o s 1 (instructionCycles (.base i)) 0 (· = t) := by
  refine ⟨t, rfl, fun fuel => ?_⟩
  simp only [execute, fetchO pc op]
  cases i <;> first
    | exact (ne rfl).elim
    | simp only [run, check_evaluation_bind, check_evaluation_pure]

theorem fixedStraight {o : Oracle} {s : MachineState} {p : Nat} {code : List Instr}
    (pc : C19B.At p s) (covered : covers p code = true) (valid : linearOK s code) :
    FixedCut o s code.length (price code) 0
      (fun t => C19B.At (p + code.length) t ∧ t = seq s code) := by
  induction code generalizing p s with
  | nil =>
    exact ⟨s, ⟨pc, rfl⟩, fun _ => by simp [price, Execution.charge]⟩
  | cons i rest ih =>
    obtain ⟨op, cov⟩ := covers_at covered
    obtain ⟨ne, run, next, _, ok⟩ := valid
    have bound : p < 10819 := by
      by_contra h
      simp [atWord, h] at op
    have atNext : C19B.At (p+1) (execInstrBr s i) := by
      unfold C19B.At
      rw [next]
      exact C19B.pc_next pc (by omega)
    simp only [List.length_cons, price, Nat.add_comm rest.length 1]
    refine (fixedOrd (o := o) pc op ne run).bind (r := 0) ?_
    intro t ht
    subst t
    apply (ih atNext cov ok).imp
    intro v hv
    exact ⟨by simpa only [Nat.add_assoc] using hv.1, hv.2⟩

/-- The post-state contains the actual public reply written by the ABI. -/
theorem fixedOracleCall {o : Oracle} {s : MachineState} {p : Nat} {q : PublicSpec.Domain}
    (pc : C19B.At p s) (op : atWord p = some .ECALL) (tag : s.getReg .x5 = 0)
    (input : oracleInput s = some q) :
    FixedCut o s 1 (oracleCycles q) 1
      (· = writeOracleAnswer s (s.getReg .x12) q (o.answer (m := Id) q)) := by
  refine ⟨_, rfl, fun fuel => ?_⟩
  simp only [execute, fetchO pc op, tag, ite_true, input,
    check_evaluation_bind, check_evaluation_pure]
  rw [check_evaluation_public o q]

end C20B
