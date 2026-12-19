import CommitGolfCandidate.C20E.FieldEnd
namespace C20E
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (fastBits slowBits proofBase slowBase)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

set_option maxHeartbeats 2400000

/-- An exactly decoded cap slot, with a frame for all other words. -/
structure Placed (s t : MachineState) (A Q D r : Nat) (w : Digest) : Prop where
  x15 : t.getReg .x15 = bv (A+24)
  x22 : t.getReg .x22 = bv (8*((Q+r)/64))
  x23 : t.getReg .x23 = bv ((Q+r)%64)
  val : nw t D 4 = w.toNat
  regs : ∀ q, FPKept q → t.getReg q = s.getReg q
  mem : ∀ a, a%8=0 → a+8 ≤ W64 → (a+8 ≤ D ∨ D+32 ≤ a) → t.getMem (bv a) = s.getMem (bv a)

theorem place (o : Oracle) {p A Q D r : Nat} {s : MachineState} {w : Digest} {fs : Fields}
    (pc : At p s) (code : covers p (fieldPart .x27 r) = true)
    (c : Common s A Q) (dest : s.getReg .x27 = bv D)
    (h : Decoder s A Q ((192+r,w)::fs)) (hr1 : 1 ≤ r) (hr : r < 64) (lt : w.toNat < 2^(192+r))
    (ad : D%8=0) (hd : D+32 ≤ 49152) :
    ∃ t, Reach o s t [] ∧ At (p+22) t ∧ Placed s t A Q D r w := by
  let B := 8*(Q/64)
  let u := Q%64
  have hu : u < 64 := Nat.mod_lt _ (by decide)
  obtain ⟨la32,ha,lq32,hb⟩ := h.field_room (by omega)
  have la : 49152 ≤ A := by have := h.low; unfold proofBase at this; omega
  have ab : B%8=0 := by unfold B;omega
  have lb : 49152 ≤ B := by have := h.low; have := h.sep; unfold proofBase at *; unfold B; omega
  have b : B+16 ≤ 68719476736 := hb
  rw [fieldPart,List.append_assoc,List.append_assoc] at code
  obtain ⟨c1,c2⟩ := (covers_append _ _ _).mp code
  obtain ⟨v,R,a,x⟩ := start_field o pc c1 c.x15 c.x22 c.x23 dest hu hr ad hd h.align la ha ab lb b
  have mb : v.getMem (bv B) = s.getMem (bv B) := x.mem _ ab (by omega) (by omega)
  have mb' : v.getMem (bv (B+8)) = s.getMem (bv (B+8)) := x.mem _ (by omega) (by omega) (by omega)
  obtain ⟨t,T,at',y⟩ := field_end o a c2 (by rw [mb];exact x.x1) x.x2 x.x3 x.x22 x.x23 x.x27 hu hr hr1 ad hd ab b
  refine ⟨_,R.trans T,at',y.x15.trans x.x15,?_,?_,?_,
    fun q hq => (y.regs q hq).trans (x.regs q hq),?_⟩
  · rw [y.x22];congr 1;omega
  · rw [y.x23];congr 1;omega
  · have top := y.top
    rw [mb,mb'] at top
    rw [← h.sibling hr lt,nw_four,y.mem _ ad (by omega) (by omega),
      y.mem (D+8) (by omega) (by omega) (by omega),y.mem (D+16) (by omega) (by omega) (by omega),
      x.mem0,x.mem1,x.mem2,top]
    rfl
  · intro j al lo out
    exact (y.mem j al lo (by omega)).trans (x.mem j al lo (by omega))

end C20E
