import CommitGolfCandidate.C20E.FrontHead
namespace C20E
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (fastBits slowBits proofBase slowBase)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

set_option maxHeartbeats 2700000

def remBits (n : Nat) := if n < 256 then 46 else 38

theorem width_rem (n : Nat) : capWidth n = 192+remBits n := by
  unfold capWidth remBits;split_ifs <;> omega

theorem frontier_code (n : Nat) :
    covers (if n < 256 then 5250 else 5227) (fieldPart .x27 (remBits n)) = true := by
  unfold remBits
  split
  · decide +kernel
  · decide +kernel

theorem frontier_jump (o : Oracle) {s : MachineState} {n : Nat}
    (pc : At ((if n < 256 then 5250 else 5227)+22) s) :
    ∃ u, Reach o s u [] ∧ At 5272 u ∧ (∀ q, u.getReg q = s.getReg q) ∧ u.mem = s.mem := by
  by_cases low : n < 256
  · rw [ite_eq_left low] at pc
    exact ⟨s,.refl _,pc,fun _ => rfl,rfl⟩
  · rw [ite_eq_right low] at pc
    have op : instr 5249 = some (.JAL .x0 (BitVec.ofNat 21 (4*(5272-5249)))) := by decide +kernel
    obtain ⟨t,r,a,G,M,_⟩ := jal_to (o := o) 5272 pc op (by decide) (by decide)
    exact ⟨t,r,a,G,funext M⟩

theorem frontier_latch (o : Oracle) {s : MachineState} {a : Nat}
    (pc : At 5272 s) (r20 : s.getReg .x20 = bv a) :
    ∃ u, Reach o s u [] ∧ At 5221 u ∧ u.getReg .x20 = bv (a+2) ∧
      (∀ q, q ≠ .x20 → u.getReg q = s.getReg q) ∧ u.mem = s.mem := by
  let code := [Instr.ADDI .x20 .x20 2]
  obtain ⟨r,h⟩ := straight (o := o) pc (show covers 5272 code = true by decide +kernel)
    (by sym [code])
  have op : instr 5273 = some (.JAL .x0 (BitVec.ofNat 21 (2097152-4*(5273-5221)))) := by decide +kernel
  obtain ⟨t,rt,at',G,M,_⟩ := jal_back (o := o) 5221 h op (by decide) (by decide)
  refine ⟨t,r.trans rt,at',?_,?_,show t.mem=(seq s code).mem from funext M⟩
  · rw [G];sym [code,r20]
  · intro q ne;have h' := Ne.symm ne;rw [G];sym [code,ne,h']

structure Filled (s t : MachineState) (A Q a n : Nat) (ns : List Nat) (f : Nat → Digest) : Prop where
  pc : At 5221 t
  regs : Common t (A+24) (Q+remBits n)
  x20 : t.getReg .x20 = bv (a+2)
  x21 : t.getReg .x21 = bv (a+2+2*ns.length)
  dec : Decoder t (A+24) (Q+remBits n) (border f ns)
  val : Stored f t n
  mem : ∀ b, b%8=0 → b+8 ≤ W64 → (b+8 ≤ addr n ∨ addr n+32 ≤ b) →
    t.getMem (bv b) = s.getMem (bv b)

theorem fill (o : Oracle) {s : MachineState} {A Q a n : Nat} {ns : List Nat}
    {d : DigestTape} {p : Positions}
    (h : Bordered s (gradedHeap o.compression d) p A Q a (n::ns))
    (al : a%2=0) (hi : a+2*(n::ns).length ≤ 8704) (lo : 0 < n) (hn : n < 1024) :
    ∃ t, Reach o s t [] ∧ Filled s t A Q a n ns (gradedHeap o.compression d) := by
  let f := gradedHeap o.compression d
  obtain ⟨u,r,pc,c,x27,x20,x21,m⟩ := queueHead o h al hi hn
  have dec : Decoder u A Q ((capWidth n,f n)::border f ns) :=
    h.dec.move fun _ _ _ _ => congrFun m _
  have lt := cap_stored o.compression d n lo hn
  rw [width_rem, Nat.add_sub_cancel_left] at lt
  rw [width_rem] at dec
  have range : 1 ≤ remBits n ∧ remBits n < 64 := by unfold remBits;split <;> decide
  obtain ⟨v,rv,av,b⟩ := place o pc (frontier_code n) c x27 dec range.1 range.2 lt
    (by unfold addr;omega) (by unfold addr;omega)
  obtain ⟨w,rw',aw,G,M⟩ := frontier_jump o av
  have w20 := (G _).trans ((b.regs .x20 (by unfold FPKept;decide)).trans x20)
  obtain ⟨t,rt,at',t20,F,N⟩ := frontier_latch o aw w20
  have tm := N.trans M
  have far (z : Nat) (za : z%8=0) (zh : z+8 ≤ W64) (out : z+8 ≤ addr n ∨ addr n+32 ≤ z) :
      t.getMem (bv z) = s.getMem (bv z) :=
    (congrFun tm _).trans ((b.mem z za zh out).trans (congrFun m _))
  have keep (q : Reg) (hq : q ≠ .x20) := (F q hq).trans (G q)
  refine ⟨t,((r.trans rv).trans rw').trans rt,at',⟨?_,?_,?_,(keep _ (by decide)).trans b.x15,
    (keep _ (by decide)).trans b.x22,(keep _ (by decide)).trans b.x23⟩,t20,?_,?_,
    (nw_of_mem tm _ _).trans b.val,far⟩
  · exact (keep .x8 (by decide)).trans ((b.regs _ (by unfold FPKept;decide)).trans c.x8)
  · exact (keep .x9 (by decide)).trans ((b.regs _ (by unfold FPKept;decide)).trans c.x9)
  · exact (keep .x5 (by decide)).trans ((b.regs _ (by unfold FPKept;decide)).trans c.x5)
  · rw [keep _ (by decide),b.regs _ (by unfold FPKept;decide),x21,List.length_cons,
      show a+2*(ns.length+1)=a+2+2*ns.length by omega]
  · have tail := dec.tail
    rw [show (192+remBits n)/64=3 by omega,show (192+remBits n)%64=remBits n by omega] at tail
    exact tail.move fun z za zh low => (congrFun tm _).trans
      (b.mem z za zh (.inr (by unfold addr;unfold proofBase at low;omega)))

end C20E
