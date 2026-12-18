import CommitGolfCandidate.C20E.Root

namespace C20G
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent.C2
open GradedTwoPermutation.Sampling GradedTwoPermutation.Checker
open C20E (CapRegs addr)
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

/-- A mismatched word always reaches the concrete rejecting halt. -/
theorem rejection (o : Oracle) {s : MachineState} (pc : At 5309 s) :
    WP o s (fun e _ => e ≠ .success) := by
  let l := [Instr.ADDI .x5 .x0 1,.ADDI .x10 .x0 1]
  obtain ⟨r,a⟩ := straight (o := o) pc (show covers 5309 l = true by decide +kernel)
    (by sym [l])
  have h := halt_step (o := o) (show At 5311 (seq s l) from a) (by decide +kernel) rfl
  have z : (seq s l).getReg .x10 = 1 := rfl
  rw [z,ite_eq_right (by decide)] at h
  exact wp_reach r (wp_stop h (by intro bad;cases bad))

def equalWord (s : MachineState) (k : Nat) : Prop :=
  s.getMem (bv (4294971392+8*k)) = s.getMem (bv (addr 1+8*k))

/-- Invert the root comparison, keeping the jump-to-reject alternative. -/
theorem compare_one (o : Oracle) {s : MachineState} {k : Nat}
    (pc : At (5290+4*k) s) (hk : k < 4)
    (x8 : s.getReg .x8 = bv 4294971392) (x26 : s.getReg .x26 = bv (addr 1)) :
    (∃ t, Reach o s t [] ∧ At 5309 t) ∨
    (∃ t, Reach o s t [] ∧ At (5290+4*(k+1)) t ∧ equalWord s k ∧ C20E.Same s t) := by
  let l := [Instr.LD .x1 .x8 (BitVec.ofNat 12 (8*k)),.LD .x2 .x26 (BitVec.ofNat 12 (8*k))]
  have code : covers (5290+4*k) (l ++ [.BEQ .x1 .x2 8,
      .JAL .x0 (BitVec.ofNat 21 (4*(5309-(5290+3+4*k))))]) = true := C20E.root_blocks k hk
  obtain ⟨cov,tail⟩ := (covers_append _ _ _).mp code
  have sk := se12 (8*k) (by omega)
  have ok : linearOK s l := by sym [l,x8,x26,sk,addr]
  obtain ⟨run,a⟩ := straight (o := o) pc cov ok
  let u := seq s l
  have lhs : u.getReg .x1 = s.getMem (bv (4294971392+8*k)) := by unfold u;sym [l,x8,x26,sk]
  have rhs : u.getReg .x2 = s.getMem (bv (addr 1+8*k)) := by unfold u;sym [l,x8,x26,sk]
  have op : instr (5290+4*k+2) = some (.BEQ .x1 .x2 (BitVec.ofNat 13 (4*2))) := (covers_at tail).1
  obtain ⟨v,r,av,G,M,_⟩ := beq_to (o := o) 2 (show At (5290+4*k+2) u from a) op
    (by decide) (by decide) (by omega)
  by_cases eq : u.getReg .x1 = u.getReg .x2
  · rw [ite_eq_left eq] at av
    right
    rw [lhs,rhs] at eq
    refine ⟨v,run.trans r,by rw [show 5290+4*(k+1)=5290+4*k+2+2 by omega];exact av,
      eq,?_,show v.mem=u.mem from funext M⟩
    intro q h1 h2
    have h1' := Ne.symm h1
    have h2' := Ne.symm h2
    rw [G];unfold u;sym [l,h1,h2,h1',h2']
  · rw [ite_eq_right eq] at av
    left
    have j : instr (5290+3+4*k) =
        some (.JAL .x0 (BitVec.ofNat 21 (4*(5309-(5290+3+4*k))))) := by
      rw [show 5290+3+4*k=5290+4*k+2+1 by omega]
      have e := (covers_at (covers_at tail).2).1
      rw [show 5290+3+4*k=5290+4*k+2+1 by omega] at e
      exact e
    obtain ⟨t,rt,at',_⟩ := jal_to (o := o) 5309
      (show At (5290+3+4*k) v by rw [show 5290+3+4*k=5290+4*k+2+1 by omega];exact av)
      j (by omega) (by decide)
    exact ⟨t,(run.trans r).trans rt,at'⟩

end C20G
