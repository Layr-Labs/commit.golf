import CommitGolfCandidate.C19B.OpenPiece

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! The local path. The sibling index is bounded by its five-bit mask.
For resource safety we need no constraint on the bytes being packed. -/
def scratchAt (i : BitVec 6) (m : Nat) : List Instr :=
  [.SRLI .x1 .x19 i,.ANDI .x1 .x1 (BitVec.ofNat 12 m),.XORI .x1 .x1 1,
   .SLLI .x1 .x1 5,.ADD .x27 .x26 .x1]

theorem scratch {s : MachineState} {p x m a b u : Nat} {i : BitVec 6}
    (pc : At p s) (cov : covers p (scratchAt i m) = true)
    (mask : m < 32) (base : s.getReg .x26 = bv x) (sz : x ≤ 8192) (al : x%8=0)
    (cur : Cursor a b u s) :
    Seg s 5 0 (fun v => At (p+5) v ∧ Stable s v ∧ Cursor a b u v ∧
      ∃ y, v.getReg .x27 = bv y ∧ Readable y) := by
  have ok : linearOK s (scratchAt i m) := by
    simp only [scratchAt,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  let z := ((s.getReg .x19 >>> i.toNat) &&& signExtend12 (BitVec.ofNat 12 m)) ^^^ signExtend12 1
  have bound : z.toNat < 33554432 := by
    unfold z;rw [BitVec.toNat_xor,BitVec.toNat_and,smallOff (by omega),bv,BitVec.toNat_ofNat,two_pow_64]
    exact Nat.xor_lt_two_pow (n := 25) (Nat.and_le_right.trans_lt (by omega)) (by decide)
  obtain ⟨t,e,r⟩ := ix32 base bound (by omega) al
  apply (straight pc cov ok).imp
  rintro _ ⟨pt,rfl⟩
  exact ⟨pt,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨cur.fast,cur.slow,cur.used⟩,t,e,r⟩

def prep (n : Nat) : List Instr :=
  [.ADDI .x10 .x26 0,.ADDI .x26 .x12 0,.ADDI .x6 .x0 (BitVec.ofNat 12 n)]

theorem prepare_row {s : MachineState} {x y p n a b u : Nat}
    (pc : At p s) (cov : covers p (prep n) = true) (size : n ≤ 32) (h : Ready x y s)
    (cur : Cursor a b u s) :
    Seg s 3 0 (fun v => At (p+3) v ∧ Rest s v ∧ Ready y y v ∧ Row x y n v ∧ Cursor a b u v) := by
  have ok : linearOK s (prep n) := by
    simp only [prep,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have X : s.getReg .x26 + signExtend12 0 = bv x := by rw [show signExtend12 0=0#64 by rfl,BitVec.add_zero,h.base]
  have Y : s.getReg .x12 + signExtend12 0 = bv y := by rw [show signExtend12 0=0#64 by rfl,BitVec.add_zero,h.dst]
  have N : s.getReg .x0 + signExtend12 (BitVec.ofNat 12 n) = bv n := by
    rw [smallOff (by omega),show s.getReg .x0 = 0#64 by rfl,BitVec.zero_add]
  apply (straight pc cov ok).imp
  rintro _ ⟨pt,rfl⟩
  exact ⟨pt,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨h.tag,h.trap,h.idx,h.bytes,h.kind,Y,h.dst⟩,
    ⟨h.tag,X,h.bytes,h.dst,h.kind,N⟩,cur.fast,cur.slow,cur.used⟩

theorem Ready.saved {x y z : Nat} {s t : MachineState} (a : Ready x y s)
    (h : Save s t) (new : t.getReg .x12 = bv z) : Ready x z t :=
  ⟨h.rest.x5.trans a.tag,h.rest.x9.trans a.trap,by rw [h.x19];exact a.idx,
    h.x11.trans a.bytes,h.x13.trans a.kind,h.x26.trans a.base,new⟩

theorem lower {p n m x y : Nat} {i : BitVec 6}
    (initOp : covers p (prep (n+1)) = true)
    (loop : LoopCode (p+3) 64 1 8172)
    (source : covers (p+9) (scratchAt i m) = true)
    (code : covers (p+14) (field 48) = true)
    (bd : p+35 ≤ 4919) (mask : m < 32) (size : n < 32)
    (sx : x ≤ 8192) (al : x%8=0) (lim : y+32*(n+1) ≤ 8192) (ya : y%8=0) :
    Piece (Ready x y) (Ready y (y+32*(n+1))) p (p+35) 24 48 (24+13*(n+1)) (n+1) := by
  intro s a b u pc g cur hu aw bw
  rw [show 24+13*(n+1)+5*((u+48)/64)=3+(13*(n+1)+(5+(16+5*((u+48)/64)))) by omega]
  have hr := prepare_row pc initOp (by omega) g cur
  conv => arg 3; rw [← Nat.zero_add (n+1)]
  refine hr.bind (a := 13*(n+1)+(5+(16+5*((u+48)/64)))) (b := n+1+(0+0)) ?_
  rintro v ⟨pv,rv,gv,row,cv⟩
  refine (rebuild loop n pv cv row al ya (by omega) lim size).bind (a := 5+(16+5*((u+48)/64))) (b := 0) ?_
  rintro t ⟨pt,st,dst,ct⟩
  have ht := gv.saved st dst
  refine (scratch (p := p+9) pt source mask ht.base (by omega) ya ct).bind (a := 16+5*((u+48)/64)) (b := 0) ?_
  rintro z ⟨pz,sz,cz,w,src,r⟩
  apply (field_step (p := p+14) pz code bd hu (by decide) cz src aw.front bw.front r).imp
  rintro v' ⟨pv',sv',cv'⟩
  have keep := sz.trans sv'
  exact ⟨pv',ht.saved keep.save (keep.x12.trans dst),rv.trans (st.rest.trans keep.rest),cv'⟩

end C19B.Op
