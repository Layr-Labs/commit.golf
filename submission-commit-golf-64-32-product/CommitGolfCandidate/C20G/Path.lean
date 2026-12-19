import CommitGolfCandidate.C20G.Loop

namespace C20G
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent.C2
open GradedTwoPermutation.Sampling GradedTwoPermutation.Checker
open C20E (CapRegs addr)
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

/-- Node bounds along a requested cap branch. -/
theorem bounds (i : Index) {h : Nat} (lo : 15 ≤ h) (hi : h < 24) :
    2 ≤ nodeAt i.val h ∧ nodeAt i.val h < 1024 := by
  have b : i.val < 16777216 := i.isLt
  interval_cases h <;> norm_num [nodeAt] <;> omega

theorem at_root (i : Index) : nodeAt i.val 24 = 1 := by
  have b : i.val < 16777216 := i.isLt
  norm_num [nodeAt];omega

/-- The endpoints for consecutive steps are in the same final memory.
No equality between unrelated digests is inferred from a compression result. -/
theorem climb {x : CheckInput} {s t : MachineState} {L : List PublicRow}
    (e : CapEntry x s) (links : Links s t 511 L) (i : Index) (hi : i ∈ x.positions)
    (d h : Nat) (lo : 15 ≤ h) (len : h+d=24) :
    T.Rows.Path (T.Rows.GradedStep L) (nodeAt i.val h) h d
      (value t (nodeAt i.val h)) (value t 1) := by
  induction d generalizing h with
  | zero =>
    have eq : h=24 := by omega
    rw [eq,at_root];exact .done _ _ _
  | succ d ih =>
    obtain ⟨l,r⟩ := bounds i lo (by omega)
    have nz : C19B.Op.flag s (nodeAt i.val h/2) ≠ 0 := by
      rw [nodeAt_succ];exact e.occupied i hi _ (by omega) (by omega)
    have hcond : if nodeAt i.val h / 2 < 256 then 16 ≤ h else h = 15 := by
      have b : i.val < 16777216 := i.isLt
      by_cases h15 : h = 15
      · subst h15
        have ge : 256 ≤ nodeAt i.val 15 / 2 := by norm_num [nodeAt]; omega
        rw [ite_eq_right (by omega)]
      · have lt : nodeAt i.val h / 2 < 256 := by
          have : 16 ≤ h := by omega
          have : h ≤ 23 := by omega
          interval_cases h <;> norm_num [nodeAt] <;> omega
        rw [ite_eq_left lt]; omega
    have st := links.step (nodeAt i.val h) h (by omega) (by omega) hcond nz
    rw [nodeAt_succ] at st
    exact seg_cons st (ih (h+1) (by omega) (by omega))

theorem upper_path {x : CheckInput} {s t : MachineState} {L : List PublicRow}
    (e : CapEntry x s) (links : Links s t 511 L) (i : Index) (hi : i ∈ x.positions) :
    T.Rows.Path (T.Rows.GradedStep L) (nodeAt i.val 15) 15 9
      (value s (nodeAt i.val 15)) (value t 1) := by
  have lo : 511 < nodeAt i.val 15 := by norm_num [nodeAt];omega
  have p := climb e links i hi 9 15 le_rfl rfl
  rw [links.keep _ (bounds i le_rfl (by decide)).2 lo] at p
  exact p

end C20G
