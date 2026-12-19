import CommitGolfCandidate.C20E.Root
namespace C20E
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (fastBits slowBits proofBase slowBase)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

set_option maxHeartbeats 2000000

/-- The terminal stream cursor can fall anywhere in the last machine word,
including exactly at its first bit. -/
theorem padding_run (o : Oracle) {s : MachineState} {A Q : Nat}
    (pc : At 5274 s) (c : Common s A Q) (dec : Decoder s A Q []) :
    ∃ t, Reach o s t [] ∧ At 14287 t ∧ CapRegs t 511 ∧ t.mem = s.mem := by
  let l := [Instr.LD .x1 .x22 0,.SRL .x1 .x1 .x23]
  have hi : 8*(Q/64)+8 ≤ 68719476736 := by have := dec.lim;omega
  have eu : (bv (Q%64)).toNat % 64 = Q%64 := by rw [bv_toNat (by omega)];omega
  have ok : linearOK s l := by sym [l,c.x22,c.x23,eu]
  obtain ⟨r,a⟩ := straight (o := o) pc (show covers 5274 l = true by decide +kernel) ok
  let u := seq s l
  have eq : u.getReg .x1 = u.getReg .x0 := by
    unfold u;sym [l,c.x22,c.x23,eu,getReg_x0',dec.padding]
  have op : instr 5276 = some (.BEQ .x1 .x0 (BitVec.ofNat 13 (4*2))) := by decide +kernel
  obtain ⟨v,rv,av,G,M,_⟩ := beq_to (o := o) 2 (show At 5276 u from a) op
    (by decide) (by decide) (by decide)
  rw [ite_eq_left eq] at av
  have op1 : instr 5278 = some (.JAL .x0 (BitVec.ofNat 21 (4*(14284-5278)))) := by decide +kernel
  obtain ⟨v1,rv1,av1,G1,M1,_⟩ := jal_to (o := o) 14284 (show At 5278 v from av) op1
    (by decide) (by decide)
  let b := [Instr.ADDI .x26 .x0 511,.ADDI .x11 .x0 64,.ADDI .x13 .x0 0]
  obtain ⟨rt,at'⟩ := straight (o := o) (show At 14284 v1 from av1)
    (show covers 14284 b = true by decide +kernel) (by sym [b])
  exact ⟨_,((r.trans rv).trans rv1).trans rt,at',⟨(G1 .x5).trans ((G .x5).trans c.x5),
    (G1 .x8).trans ((G .x8).trans c.x8),(G1 .x9).trans ((G .x9).trans c.x9),
    rfl,rfl,rfl⟩,(show v1.mem=v.mem from funext M1).trans (show v.mem=u.mem from funext M)⟩

theorem after_border (o : Oracle) (d : DigestTape) {p : Positions} (pos : 0 < p.card)
    {s : MachineState} {A Q a : Nat}
    (h : Bordered s (gradedHeap o.compression d) p A Q a [])
    (full : ∀ n ∈ frontier p, Stored (gradedHeap o.compression d) s n) :
    Succeeds o s := by
  have op : instr 5221 = some (.BEQ .x20 .x21 (BitVec.ofNat 13 (4*53))) := by decide +kernel
  obtain ⟨u,r,pc,G,M,_⟩ := beq_to (o := o) 53 h.pc op (by decide) (by decide) (by decide)
  have e : s.getReg .x20 = s.getReg .x21 := h.x20.trans h.x21.symm
  rw [ite_eq_left e] at pc
  have c : Common u A Q :=
    ⟨(G _).trans h.common.x8,(G _).trans h.common.x9,(G _).trans h.common.x5,
      (G _).trans h.common.x15,(G _).trans h.common.x22,(G _).trans h.common.x23⟩
  obtain ⟨v,rv,av,g,m⟩ := padding_run o pc c (h.dec.move fun _ _ _ _ => M _)
  have vm : v.mem=s.mem := m.trans (funext M)
  have byte (x : Word) : v.getByte x = s.getByte x := by
    unfold MachineState.getByte MachineState.getMem;rw [vm]
  have start : CapState o d p v 511 := ⟨g,h.lock.move (fun _ _ _ => byte _) (fun _ _ _ => byte _),
    start_cap (fun n hn => (nw_of_mem vm _ _).trans (h.groups n hn))
      (fun n hn => (nw_of_mem vm _ _).trans (full n hn))⟩
  have vpad : PadOK v :=
    ⟨by rw [show v.getMem (bv 160) = s.getMem (bv 160) from congrFun vm _]; exact h.pad.1,
     by rw [show v.getMem (bv 168) = s.getMem (bv 168) from congrFun vm _]; exact h.pad.2.1,
     by rw [show v.getMem (bv 176) = s.getMem (bv 176) from congrFun vm _]; exact h.pad.2.2.1,
     by rw [show v.getMem (bv 184) = s.getMem (bv 184) from congrFun vm _]; exact h.pad.2.2.2⟩
  exact wp_reach (r.trans rv) (cap_loopA o pos (by decide) le_rfl av start vpad)

end C20E
