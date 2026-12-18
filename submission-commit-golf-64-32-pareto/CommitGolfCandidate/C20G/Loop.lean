import CommitGolfCandidate.C20G.Iteration

namespace C20G
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent.C2
open GradedTwoPermutation.Sampling GradedTwoPermutation.Checker
open C20E (CapRegs addr)
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

open C19B.Op (flag)

/-- At the end of the descending loop the final slots witness every marked
edge in the traversed range. Later writes are strictly below both endpoints. -/
structure Links (s t : MachineState) (n : Nat) (L : List PublicRow) : Prop where
  root : nw t 4294971392 4 = nw s 4294971392 4
  keep : ∀ k, k < 512 → n < k → value t k = value s k
  step : ∀ k h, 0 < k/2 → k/2 ≤ n → 16 ≤ h → flag s (k/2) ≠ 0 →
    T.Rows.GradedStep L k h (value t k) (value t (k/2))

theorem join {s u t : MachineState} {n : Nat} {A B : List PublicRow} (hi : n < 255)
    (a : Effect s u (n+1) A) (b : Links u t n B) : Links s t (n+1) (A++B) := by
  refine ⟨b.root.trans a.root,fun k hk lo => (b.keep k hk (by omega)).trans
    (a.keep k hk lo),?_⟩
  intro k h pos lim lo hit
  by_cases eq : k/2=n+1
  · have nz : flag s (n+1) ≠ 0 := eq ▸ hit
    rw [eq,b.keep k (by omega) (by omega),b.keep (n+1) (by omega) (by omega)]
    exact gs_mono (fun _ hv => List.mem_append_left _ hv) (a.link nz k h eq lo)
  · have nz : flag u (k/2) ≠ 0 := by rw [a.flags _ (by omega)];exact hit
    exact gs_mono (fun _ hv => List.mem_append_right _ hv) (b.step k h pos (by omega) lo nz)

theorem run_cap (o : Oracle) {s : MachineState} {n : Nat} (hi : n ≤ 255)
    (pc : At (if n=0 then 5289 else 5277) s) (g : CapRegs s n) (small : Small s) :
    ∃ t L, Reach o s t L ∧ At 5289 t ∧ CapRegs t 0 ∧ Links s t n L := by
  induction n generalizing s with
  | zero =>
    exact ⟨s,[],.refl _,pc,g,rfl,fun _ _ _ => rfl,fun _ _ pos lim => False.elim (by omega)⟩
  | succ n ih =>
    rw [ite_eq_right (Nat.succ_ne_zero n)] at pc
    obtain ⟨u,A,ru,pu,gu,a⟩ := iteration o hi pc g small
    obtain ⟨t,B,rt,pt,gt,b⟩ := ih (by omega) pu gu a.small
    exact ⟨t,_,ru.trans rt,pt,gt,join hi a b⟩

end C20G
