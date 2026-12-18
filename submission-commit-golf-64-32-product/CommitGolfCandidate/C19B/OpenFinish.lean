import CommitGolfCandidate.C19B.OpenFront

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! The 46-bit and 39-bit cases have distinct control-flow costs. We use
the more expensive combined charge of 1795 per frontier element. -/

theorem field_advance {s : MachineState} {i r a b u len p y bits j : Nat}
    (pc : At p s) (cov : covers p (field bits) = true) (bd : p+21 ≤ 4919)
    (sm : bits < 64) (hu : u < 64) (h : Edge i (r+1) a b u len s)
    (src : s.getReg .x27 = bv y) (yw : Readable y) (aw : Window a) (bw : Window b)
    (exit : ∀ n, At (p+21) n → Seg n j 0 (fun v => At 4912 v ∧ ∃ x, v = n.setPC x)) :
    Seg s (16+5*((u+bits)/64)+(j+2)) 0
      (fun v => At 4863 v ∧ Edge (i+2) r (a+24) (b+8*((u+bits)/64)) ((u+bits)%64) len v) := by
  refine (field_step pc cov bd hu sm h.cursor src aw bw yw).bind (a := j+2) (b := 0) ?_
  rintro n ⟨pn,hs,c⟩
  have e : Edge i (r+1) (a+24) (b+8*((u+bits)/64)) ((u+bits)%64) len n :=
    ⟨c,hs.x9.trans h.td,hs.x20.trans h.start,hs.x21.trans h.last,hs.x25.trans h.report⟩
  refine (exit n pn).bind (a := 2) (b := 0) ?_
  rintro v ⟨pv,x,rfl⟩
  exact advance pv (e.pc x)

def nextEdge (i r a b u len bits : Nat) (v : MachineState) : Prop :=
  At 4863 v ∧ Edge (i+2) r (a+24) (b+8*((u+bits)/64)) ((u+bits)%64) len v

theorem route {s : MachineState} {i r a b u len y : Nat} (pc : At 4868 s)
    (h : Edge i (r+1) a b u len s) (src : s.getReg .x27 = bv y) (yw : Readable y)
    (hu : u < 64) (aw : Window a) (bw : Window b) :
    ∃ bits cost, bits < 64 ∧ 64*(5+cost)+5*((u+bits)%64) ≤ 1795+5*u ∧
      Seg s cost 0 (nextEdge i r a b u len bits) := by
  by_cases lt : (s.getReg .x26).ult (s.getReg .x1) = true
  · let n := s.setPC (s.pc+signExtend13 92)
    have branch : Seg s 1 0 (fun v => v=n) := ord (i := .BLTU .x26 .x1 92) pc rfl (by simp)
      (t := n) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,lt,↓reduceIte,n])
      rfl (by decide) rfl
    have pn : At 4891 n := pc_branch pc (signExtend13 92) rfl rfl
    refine ⟨46,1+(16+5*((u+46)/64)+(0+2)),by decide,by omega,?_⟩
    refine branch.bind (a := 16+5*((u+46)/64)+(0+2)) (b := 0) ?_
    rintro _ rfl
    apply field_advance pn internal (by decide) (by decide) hu (h.pc _) src yw aw bw
    intro t pt
    exact Seg.refl ⟨pt,t.pc,rfl⟩
  · let n := s.setPC (s.pc+4)
    have branch : Seg s 1 0 (fun v => v=n) := ord (i := .BLTU .x26 .x1 92) pc rfl (by simp)
      (t := n) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,lt,Bool.false_eq_true,↓reduceIte,n])
      rfl (by decide) rfl
    have pn : At 4869 n := pc_next pc (by decide)
    refine ⟨39,1+(16+5*((u+39)/64)+(1+2)),by decide,by omega,?_⟩
    refine branch.bind (a := 16+5*((u+39)/64)+(1+2)) (b := 0) ?_
    rintro _ rfl
    apply field_advance pn bottom (by decide) (by decide) hu (h.pc _) src yw aw bw
    intro t pt
    apply (jump0 (q := 4912) (off := 88) pt rfl rfl).imp
    rintro _ ⟨p,rfl⟩; exact ⟨p,_,rfl⟩

theorem front_run {r i a b u len : Nat} {s : MachineState} (pc : At 4863 s)
    (h : Edge i r a b u len s) (even : i%2=0) (lim : i+2*r ≤ 8448)
    (hu : u < 64) (aw : Window a) (bw : Window b)
    (ar : a+24*r+40 ≤ 68719476736) (br : b+8*r+40 ≤ 68719476736) :
    Budget s (allowance r u) 0 len := by
  induction r generalizing i a b u s with
  | zero => exact front_empty pc h bw
  | succ r ih =>
    have bound : Budget s (64*5+(allowance (r+1) u-64*5)) 0 len := by
      refine before (locate pc h even lim) (calls := 0) (cost := allowance (r+1) u-64*5) ?_
      rintro n ⟨pn,hn,y,src,yw⟩
      obtain ⟨bits,cost,sm,price,seg⟩ := route pn hn src yw hu aw bw
      have carry : (u+bits)/64 ≤ 1 := by omega
      have aa := aw.1; have ab := aw.2.2; have ba := bw.1; have bb := bw.2.2
      apply Budget.weaken (cost := 64*cost+allowance r ((u+bits)%64))
      · refine before seg (calls := 0) (cost := allowance r ((u+bits)%64)) ?_
        rintro t ⟨pt,ht⟩
        exact ih pt ht (by omega) (by omega) (by omega)
          (by unfold Window; exact ⟨by omega,by omega,by omega⟩)
          (by unfold Window; exact ⟨by omega,by omega,by omega⟩) (by omega) (by omega)
      · unfold allowance; omega
    exact bound.weaken (by unfold allowance; omega)

end C19B.Op
