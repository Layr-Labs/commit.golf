import CommitGolfCandidate.C19B.OpenGenLoop

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
open GradedTwoPermutation.Sampling P93.Open

/-! The totals of the U loop are the counts of `P93.Open` (OpenCount). -/

section
variable (gs : List Nat)

theorem uA_total : sumR (uA gs) 0 5 = N256 gs := by
  unfold N256; rfl

theorem tF_split (ub : Bool) (j : Nat) : tF gs ub j = tE gs ub j +
    sumR (e238 gs (tMk gs j)) (6*j) (P93.Open.nC j) + sumR (e230 gs) (6*j) (P93.Open.nC j) := by
  unfold tF cF; rw [sumR_plus]; omega

theorem tP_split (ub : Bool) (j : Nat) : tP gs ub j = 1088*tE gs ub j +
    1574*sumR (e238 gs (tMk gs j)) (6*j) (P93.Open.nC j) + 1406*sumR (e230 gs) (6*j) (P93.Open.nC j) := by
  unfold tP cP; rw [sumR_plus,sumR_mul,sumR_mul]; omega

theorem tCost_split (ub : Bool) (j : Nat) : tCost gs ub j = 2 + 4*tE gs ub j + 7*P93.Open.nC j +
    3*sumR (e238 gs (tMk gs j)) (6*j) (P93.Open.nC j) + 3*sumR (m16c gs) (6*j) (P93.Open.nC j) +
    4*sumR (e230 gs) (6*j) (P93.Open.nC j) := by
  unfold tCost cCost
  rw [sumR_plus,sumR_plus,sumR_plus,sumR_mul,sumR_mul,sumR_mul,sumR_const]; omega

/-- Flattening the U level for a function of `j` alone. -/
theorem flatU (F : Nat → Nat) : sumR (fun u => sumR F (5*u) (P93.Open.nT u)) 0 5 = sumR F 0 22 := sum_U F
theorem flatT (F : Nat → Nat) : sumR (fun j => sumR F (6*j) (P93.Open.nC j)) 0 22 = sumR F 0 128 := sum_T F

theorem uF_total : sumR (uF gs) 0 5 = N256 gs + N238 gs + N230 gs := by
  have e : ∀ u, uF gs u = uA gs u + sumR (fun j => sumR (e238 gs (tMk gs j)) (6*j) (P93.Open.nC j)) (5*u) (P93.Open.nT u) +
      sumR (fun j => sumR (e230 gs) (6*j) (P93.Open.nC j)) (5*u) (P93.Open.nT u) := by
    intro u
    unfold uF uA
    rw [sumR_congr (5*u) (P93.Open.nT u) (fun j _ _ => tF_split gs (uMk gs u) j),sumR_plus,sumR_plus]; omega
  rw [sumR_congr 0 5 (fun u _ _ => e u),sumR_plus,sumR_plus,uA_total,flatU,flatU,flatT]
  unfold N238 N230; rfl

theorem uL_total : sumR (uL gs) 0 5 = N230 gs := by
  unfold uL tL; rw [flatU,flatT]; rfl

theorem uP_total : sumR (uP gs) 0 5 = 1088*N256 gs + 1574*N238 gs + 1406*N230 gs := by
  have e : ∀ u, uP gs u = 1088*uA gs u +
      1574*sumR (fun j => sumR (e238 gs (tMk gs j)) (6*j) (P93.Open.nC j)) (5*u) (P93.Open.nT u) +
      1406*sumR (fun j => sumR (e230 gs) (6*j) (P93.Open.nC j)) (5*u) (P93.Open.nT u) := by
    intro u
    unfold uP uA
    rw [sumR_congr (5*u) (P93.Open.nT u) (fun j _ _ => tP_split gs (uMk gs u) j),sumR_plus,sumR_plus,
      sumR_mul,sumR_mul,sumR_mul]; omega
  rw [sumR_congr 0 5 (fun u _ _ => e u),sumR_plus,sumR_plus,sumR_mul,sumR_mul,sumR_mul,uA_total,flatU,flatU,flatT]
  unfold N238 N230; rfl

theorem uCost_total : sumR (uCost gs) 0 5 = 950 + 4*N256 gs + 3*N238 gs + 3*M16 gs + 4*N230 gs := by
  have e : ∀ u, uCost gs u = 2 + 4*uA gs u + sumR (fun j => 2 + 7*P93.Open.nC j) (5*u) (P93.Open.nT u) +
      3*sumR (fun j => sumR (e238 gs (tMk gs j)) (6*j) (P93.Open.nC j)) (5*u) (P93.Open.nT u) +
      3*sumR (fun j => sumR (m16c gs) (6*j) (P93.Open.nC j)) (5*u) (P93.Open.nT u) +
      4*sumR (fun j => sumR (e230 gs) (6*j) (P93.Open.nC j)) (5*u) (P93.Open.nT u) := by
    intro u
    unfold uCost uA
    rw [sumR_congr (5*u) (P93.Open.nT u) (fun j _ _ => tCost_split gs (uMk gs u) j)]
    simp only [sumR_plus,sumR_mul]; omega
  rw [sumR_congr 0 5 (fun u _ _ => e u)]
  simp only [sumR_plus,sumR_mul,sumR_const,flatU,flatT,uA_total]
  rw [show sumR P93.Open.nT 0 5 = 22 by decide,show sumR P93.Open.nC 0 22 = 128 by decide]
  unfold N238 N230 M16; omega

end

end C19B.Op
