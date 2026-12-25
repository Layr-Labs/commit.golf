import CommitGolfCandidate.C20E.Place
import CommitGolfCandidate.C20E.Padding
namespace C20E
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (fastBits slowBits proofBase slowBase)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

set_option maxHeartbeats 2200000

def queueCode : List Instr :=
  [.LHU .x26 .x20 0,.SLLI .x27 .x26 5,.ADD .x27 .x9 .x27,.ADDI .x1 .x0 256]

structure BorderedData (s : MachineState) (A Q a n : Nat) (ns : List Nat) : Prop where
  common : Common s A Q
  x20 : s.getReg .x20 = bv a
  x21 : s.getReg .x21 = bv (a+2*(n::ns).length)
  node : (s.getHalfword (bv a)).toNat = n

theorem queueOpen (o : Oracle) {s : MachineState} {A Q a n : Nat} {ns : List Nat}
    {f : Nat → Digest} {p : Positions}
    (h : Bordered s f p A Q a (n::ns)) (_al : a%2=0) (hi : a+2*(n::ns).length ≤ 8704) :
    ∃ u, Reach o s u [] ∧ At 5222 u ∧ BorderedData u A Q a n ns ∧ u.mem = s.mem := by
  have op : instr 5221 = some (.BEQ .x20 .x21 (BitVec.ofNat 13 (4*53))) := by decide +kernel
  obtain ⟨u,r,a',G,M,_⟩ := beq_to (o := o) 53 h.pc op (by decide) (by decide) (by decide)
  have ne : s.getReg .x20 ≠ s.getReg .x21 := by
    rw [h.x20,h.x21,Ne,bv_inj (by omega) (by omega : a+2*(n::ns).length < W64),List.length_cons]
    omega
  rw [ite_eq_right ne] at a'
  have m : u.mem=s.mem := funext M
  have q := h.queue.congr m
  rw [C20B.Queue] at q
  exact ⟨u,r,a',⟨⟨(G _).trans h.common.x8,(G _).trans h.common.x9,(G _).trans h.common.x5,
      (G _).trans h.common.x15,(G _).trans h.common.x22,(G _).trans h.common.x23⟩,
    (G _).trans h.x20,(G _).trans h.x21,q.1⟩,m⟩

theorem queueHead (o : Oracle) {s : MachineState} {A Q a n : Nat} {ns : List Nat}
    {f : Nat → Digest} {p : Positions}
    (h : Bordered s f p A Q a (n::ns)) (al : a%2=0) (hi : a+2*(n::ns).length ≤ 8704)
    (hn : n < 1024) :
    ∃ t, Reach o s t [] ∧ At (if n<256 then 5250 else 5227) t ∧
      Common t A Q ∧ t.getReg .x27 = bv (addr n) ∧ t.getReg .x20 = bv a ∧
      t.getReg .x21 = bv (a+2*(n::ns).length) ∧ t.mem = s.mem := by
  obtain ⟨u,r,pc,c,m⟩ := queueOpen o h al hi
  rw [List.length_cons] at hi
  have ok : linearOK u queueCode := by sym [queueCode,c.x20]
  obtain ⟨rv,av⟩ := straight (o := o) pc (show covers 5222 queueCode = true by decide +kernel) ok
  let v := seq u queueCode
  have lhu : (u.getHalfword (bv a)).zeroExtend 64 = bv n := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth_of_le (by decide),c.node,bv_toNat (by omega)]
  have sh : bv n <<< (5 : Nat) = bv (n*32) := bv_shl 5 (by norm_num;omega)
  have x26 : v.getReg .x26 = bv n := by unfold v;sym [queueCode,c.x20,lhu]
  have x27 : v.getReg .x27 = bv (addr n) := by
    unfold v;sym [queueCode,c.x20,lhu,sh,c.common.x9]
    congr 1;unfold addr;omega
  have x1 : v.getReg .x1 = bv 256 := rfl
  have op : instr 5226 = some (.BLTU .x26 .x1 96) := by decide +kernel
  have run := one_step (o := o) (show At 5226 v from av) op (by simp) (branch_ok _ _ _ _)
  have cond : BitVec.ult (v.getReg .x26) (v.getReg .x1) = decide (n < 256) := by
    rw [x26,x1,ult_bv (by omega) (by decide)]
  have step : ∃ w, Reach o v (v.setPC w) [] ∧ At (if n<256 then 5250 else 5227) (v.setPC w) := by
    by_cases small : n < 256
    · rw [ite_eq_left small]
      simp only [execInstrBr,cond,decide_eq_true small] at run
      exact ⟨_,run,C19B.pc_branch (show At 5226 v from av) (signExtend13 96) rfl rfl⟩
    · rw [ite_eq_right small]
      simp only [execInstrBr,cond,decide_eq_false small] at run
      exact ⟨_,run,at_step (show At 5226 v from av) (by decide)⟩
  obtain ⟨w,rw',aw⟩ := step
  exact ⟨_,(r.trans rv).trans rw',aw,⟨c.common.x8,c.common.x9,c.common.x5,c.common.x15,
    c.common.x22,c.common.x23⟩,x27,c.x20,c.x21,m⟩

end C20E
