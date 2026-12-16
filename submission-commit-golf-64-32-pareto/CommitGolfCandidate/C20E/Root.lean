import CommitGolfCandidate.C20E.CapStep
namespace C20E
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (fastBits slowBits proofBase slowBase)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

set_option maxHeartbeats 2600000
def Succeeds (o : Oracle) (s : MachineState) := WP o s (fun e _ => e = .success)

theorem root_blocks : ∀ k < 4, covers (5290+4*k) (compareCode 5290 .x8 .x26 k) = true := by
  intro k hk;interval_cases k <;> decide +kernel

theorem accepting (o : Oracle) {s : MachineState} (pc : At 5306 s) : Succeeds o s := by
  let l := [Instr.ADDI .x5 .x0 1,.ADDI .x10 .x0 0]
  obtain ⟨r,a⟩ := straight (o := o) pc (show covers 5306 l = true by decide +kernel)
    (by sym [l])
  have h := halt_step (o := o) (show At 5308 (seq s l) from a) (by decide +kernel) rfl
  have z : (seq s l).getReg .x10 = 0 := rfl
  rw [ite_eq_left z] at h
  exact wp_reach r (wp_stop h rfl)

theorem root_accept (o : Oracle) {d : DigestTape} {p : Positions} {s : MachineState}
    (pos : 0 < p.card) (pc : At 5289 s) (h : CapState o d p s 0) : Succeeds o s := by
  have val := h.ready.computed 8 1 le_rfl (by unfold C19B.Op.lvl;decide) (by decide) (root_set p pos)
  let l := [Instr.ADDI .x26 .x9 32]
  obtain ⟨r,a⟩ := straight (o := o) pc (show covers 5289 l = true by decide +kernel)
    (by sym [l])
  have x26 : (seq s l).getReg .x26 = bv (addr 1) := by rw [show (seq s l).getReg .x26 =
    s.getReg .x9 + signExtend12 32 from rfl,h.regs.x9];rfl
  obtain ⟨t,rt,at',_⟩ := matchDigest o (show At 5290 (seq s l) from a) (by decide) root_blocks
    h.regs.x8 x26 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by unfold addr;decide) (by unfold addr;decide)
    (h.lock.root.trans val.symm)
  exact wp_reach (r.trans rt) (accepting o at')

theorem cap_dec (o : Oracle) {s : MachineState} {n : Nat} {d : DigestTape} {p : Positions}
    (pc : At 5287 s) (g : CapRegs s (n+1)) (hi : n < 255)
    (l : Locked (gradedHeap o.compression d) p s)
    (v : Ready (gradedHeap o.compression d) (sortedGroups p) s n) :
    ∃ t, Reach o s t [] ∧ At (if n=0 then 5289 else 5277) t ∧ CapState o d p t n := by
  let code := [Instr.ADDI .x26 .x26 4095]
  obtain ⟨r,a⟩ := straight (o := o) pc (show covers 5287 code = true by decide +kernel)
    (by sym [code])
  let u := seq s code
  have x26 : u.getReg .x26 = bv n := by
    change s.getReg .x26 + signExtend12 4095 = _
    rw [g.x26,bv,← BitVec.ofNat_add_ofNat,BitVec.add_assoc,
      show BitVec.ofNat 64 1 + signExtend12 4095 = 0#64 from rfl,BitVec.add_zero]
  have eq : u.getReg .x26 = u.getReg .x0 ↔ n=0 := by
    rw [x26];exact bv_inj (by omega) (by decide : 0 < W64)
  have run := one_step (o := o) (i := .BNE .x26 .x0 8148) (show At 5288 u from a) rfl (by simp) rfl
  simp only [execInstrBr,bne_iff_ne,ne_eq,eq] at run
  have step (w : Word) : CapState o d p (u.setPC w) n :=
    ⟨⟨g.x5,g.x8,g.x9,g.x11,g.x13,x26⟩,⟨l.marks,l.root⟩,⟨v.supplied,v.computed⟩⟩
  by_cases hz : n=0
  · simp only [hz,not_true_eq_false,↓reduceIte] at run
    rw [ite_eq_left hz]
    exact ⟨_,r.trans run,at_step a (by decide),step _⟩
  · simp only [hz,not_false_eq_true,↓reduceIte] at run
    rw [ite_eq_right hz]
    exact ⟨_,r.trans run,C19B.pc_branch (show At 5288 u from a) (signExtend13 8148) rfl rfl,step _⟩

theorem cap_loop (o : Oracle) {d : DigestTape} {p : Positions} (pos : 0 < p.card)
    {s : MachineState} {n : Nat} (hi : n ≤ 255)
    (pc : At (if n=0 then 5289 else 5277) s) (h : CapState o d p s n) :
    Succeeds o s := by
  induction n generalizing s with
  | zero => exact root_accept o pos pc h
  | succ n ih =>
    rw [ite_eq_right (Nat.succ_ne_zero n)] at pc
    obtain ⟨u,L,r,a,g,l,v⟩ := cap_body o pc h (by omega) (by omega)
    obtain ⟨t,rt,at',state⟩ := cap_dec o a g hi l v
    exact wp_reach (r.trans rt) (ih (by omega) at' state)

end C20E
