import CommitGolfCandidate.C19B.OpenRebuild

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! A compositional rule for consecutive parts of the record writer.
The interface tracks absolute pointer displacement and carry bits. -/
def Piece (P Q : MachineState → Prop) (p q bytes bits cost calls : Nat) : Prop :=
  ∀ {s : MachineState} {a b u : Nat}, At p s → P s → Cursor a b u s → u < 64 →
   Space a bytes → Space b (8*((u+bits)/64)) →
   Seg s (cost+5*((u+bits)/64)) calls (fun v => At q v ∧ Q v ∧ Rest s v ∧
     Cursor (a+bytes) (b+8*((u+bits)/64)) ((u+bits)%64) v)

theorem Piece.join {P Q R : MachineState → Prop} {p q r m n x y c d g h : Nat}
    (left : Piece P Q p q m x c g) (right : Piece Q R q r n y d h) (align : m%8=0) :
    Piece P R p r (m+n) (x+y) (c+d) (g+h) := by
  intro s a b u pc pre cur hu aw bw
  have t : (u+(x+y))/64 = (u+x)/64+((u+x)%64+y)/64 := by
    rw [← Nat.add_assoc];omega
  have e : (u+(x+y))%64 = ((u+x)%64+y)%64 := by
    rw [← Nat.add_assoc];omega
  have l := left pc pre cur hu ⟨aw.1,by have := aw.2.1;omega,aw.2.2⟩
    ⟨bw.1,by have := bw.2.1;omega,bw.2.2⟩
  rw [show c+d+5*((u+(x+y))/64)=c+5*((u+x)/64)+(d+5*(((u+x)%64+y)/64)) by omega]
  refine l.bind ?_
  rintro v ⟨pv,qv,rv,cv⟩
  apply (right pv qv cv (by omega) (aw.next m n le_rfl align)
    (bw.next _ _ (by omega) (by omega))).imp
  rintro z ⟨pz,rz,keep,cz⟩
  refine ⟨pz,rz,rv.trans keep,?_⟩
  rw [show a+(m+n)=a+m+n by omega,show b+8*((u+(x+y))/64)=b+8*((u+x)/64)+8*(((u+x)%64+y)/64) by omega,e]
  exact cz

structure Ready (x y : Nat) (s : MachineState) : Prop where
  tag : s.getReg .x5 = 0
  trap : s.getReg .x9 = 8589934592
  idx : (s.getReg .x19).toNat < 16777216
  bytes : s.getReg .x11 = 64
  kind : s.getReg .x13 = 0
  base : s.getReg .x26 = bv x
  dst : s.getReg .x12 = bv y

structure Tall (s : MachineState) : Prop where
  trap : s.getReg .x9 = 8589934592
  idx : (s.getReg .x26).toNat < 33554432

theorem Stable.tall {s t : MachineState} (h : Stable s t) (c : Tall s) : Tall t :=
  ⟨h.x9.trans c.trap,by rw [h.x26];exact c.idx⟩

theorem shifted (x : Word) (i : BitVec 6) : (x >>> i.toNat).toNat ≤ x.toNat := by
  rw [BitVec.toNat_ushiftRight]; exact Nat.shiftRight_le _ _

theorem ix32 {v x : Word} {y : Nat} (base : v = bv y)
    (bnd : x.toNat < 33554432) (sz : y ≤ 8589934592) (al : y%8=0) :
    ∃ t, v + (x <<< (5 : Nat)) = bv t ∧ Readable t := by
  refine ⟨y+32*x.toNat,?_,by exact ⟨by omega,by omega⟩⟩
  rw [base,shift5]; exact BitVec.ofNat_add_ofNat _ _


def PieceD (d : Nat) (P Q : MachineState → Prop) (p q bytes bits cost calls : Nat) : Prop :=
  ∀ {s : MachineState} {a0 b u : Nat}, At p s → P s →
   s.getReg .x15 = bv a0 → Cursor (a0+d) b u (shiftF d s) → u < 64 →
   Space a0 (d+bytes) → Space b (8*((u+bits)/64)) →
   Seg s (cost+5*((u+bits)/64)) calls (fun v => At q v ∧ Q v ∧ Rest s v ∧
     v.getReg .x15 = bv a0 ∧
     Cursor (a0+(d+bytes)) (b+8*((u+bits)/64)) ((u+bits)%64) (shiftF (d+bytes) v))

theorem PieceD.join {d : Nat} {P Q R : MachineState → Prop} {p q r m n x y c1 c2 g h : Nat}
    (left : PieceD d P Q p q m x c1 g) (right : PieceD (d+m) Q R q r n y c2 h) :
    PieceD d P R p r (m+n) (x+y) (c1+c2) (g+h) := by
  intro s a0 b u pc pre f0 cur hu aw bw
  have t : (u+(x+y))/64 = (u+x)/64+((u+x)%64+y)/64 := by rw [← Nat.add_assoc]; omega
  have e : (u+(x+y))%64 = ((u+x)%64+y)%64 := by rw [← Nat.add_assoc]; omega
  have l := left pc pre f0 cur hu ⟨aw.1,by have := aw.2.1;omega,aw.2.2⟩
    ⟨bw.1,by have := bw.2.1;omega,bw.2.2⟩
  rw [show c1+c2+5*((u+(x+y))/64)=c1+5*((u+x)/64)+(c2+5*(((u+x)%64+y)/64)) by omega]
  refine l.bind ?_
  rintro v ⟨pv,qv,rv,fv,cv⟩
  apply (right pv qv fv cv (by omega) ⟨aw.1,by have := aw.2.1;omega,aw.2.2⟩
    (bw.next _ _ (by omega) (by omega))).imp
  rintro z ⟨pz,rz,keep,fz,cz⟩
  refine ⟨pz,rz,rv.trans keep,fz,?_⟩
  rw [show d+(m+n)=d+m+n by omega,
      show b+8*((u+(x+y))/64)=b+8*((u+x)/64)+8*(((u+x)%64+y)/64) by omega, e]
  exact cz

def bumpFast (d : Nat) : List Instr := [.ADDI .x15 .x15 (BitVec.ofNat 12 d)]

theorem closePieceD {P : MachineState → Prop} {p q d bits cost calls : Nat}
    (hd : d < 2048) (h : PieceD 0 P P p q d bits cost calls)
    (cov : covers q (bumpFast d) = true)
    (keepP : ∀ s : MachineState, P s → P (seq s (bumpFast d))) :
    Piece P P p (q+1) d bits (cost+1) calls := by
  intro s a b u pc pre cur hu aw bw
  have c0 : Cursor (a+0) b u (shiftF 0 s) :=
    ⟨by rw [shiftF_x15, cur.fast, Nat.add_zero]; exact BitVec.ofNat_add_ofNat a 0,
     (shiftF_reg 0 s (by decide)).trans cur.slow,
     (shiftF_reg 0 s (by decide)).trans cur.used⟩
  rw [show cost+1+5*((u+bits)/64) = (cost+5*((u+bits)/64))+1 by omega]
  refine (h pc pre cur.fast c0 hu (by simpa using aw) bw).bind (a := 1) (b := 0) ?_
  rintro v ⟨pv,qv,rv,fv,cv⟩
  have ok : linearOK v (bumpFast d) := by
    simp only [bumpFast,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  apply (straight pv cov ok).imp
  rintro _ ⟨pz,rfl⟩
  have fz : (seq v (bumpFast d)).getReg .x15 = bv (a+d) := by
    change v.getReg .x15 + signExtend12 (BitVec.ofNat 12 d) = _
    rw [fv, smallOff hd]; exact BitVec.ofNat_add_ofNat a d
  exact ⟨pz, keepP v qv, rv.trans ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨fz, (shiftF_reg (0+d) v (by decide)).symm.trans cv.slow,
         (shiftF_reg (0+d) v (by decide)).symm.trans cv.used⟩⟩

end C19B.Op
