import CommitGolfCandidate.C19B.OpenRebuild

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! A compositional rule for consecutive parts of the record writer.
The interface tracks the packed-stream displacement and carry bits. The fast
cursor `x15` stays at the start of the record: every writer stores at a fixed
offset inside its 384 bytes, and the record tail advances the cursor once. -/
def Piece (P Q : MachineState → Prop) (p q bits cost calls : Nat) : Prop :=
  ∀ {s : MachineState} {a b u : Nat}, At p s → P s → Cursor a b u s → u < 64 →
   Space a 392 → Space b (8*((u+bits)/64)) →
   Seg s (cost+5*((u+bits)/64)) calls (fun v => At q v ∧ Q v ∧ Rest s v ∧
     Cursor a (b+8*((u+bits)/64)) ((u+bits)%64) v)

theorem Piece.join {P Q R : MachineState → Prop} {p q r x y c d g h : Nat}
    (left : Piece P Q p q x c g) (right : Piece Q R q r y d h) :
    Piece P R p r (x+y) (c+d) (g+h) := by
  intro s a b u pc pre cur hu aw bw
  have t : (u+(x+y))/64 = (u+x)/64+((u+x)%64+y)/64 := by
    rw [← Nat.add_assoc];omega
  have e : (u+(x+y))%64 = ((u+x)%64+y)%64 := by
    rw [← Nat.add_assoc];omega
  have l := left pc pre cur hu aw
    ⟨bw.1,by have := bw.2.1;omega,bw.2.2⟩
  rw [show c+d+5*((u+(x+y))/64)=c+5*((u+x)/64)+(d+5*(((u+x)%64+y)/64)) by omega]
  refine l.bind ?_
  rintro v ⟨pv,qv,rv,cv⟩
  apply (right pv qv cv (by omega) aw
    (bw.next _ _ (by omega) (by omega))).imp
  rintro z ⟨pz,rz,keep,cz⟩
  refine ⟨pz,rz,rv.trans keep,?_⟩
  rw [show b+8*((u+(x+y))/64)=b+8*((u+x)/64)+8*(((u+x)%64+y)/64) by omega,e]
  exact cz

/-- A piece keeps the path constants: they are part of `Rest`. -/
theorem Piece.keep {P Q : MachineState → Prop} {p q bits cost calls : Nat}
    (h : Piece P Q p q bits cost calls) :
    Piece (fun s => P s ∧ Consts s) (fun s => Q s ∧ Consts s) p q bits cost calls := by
  intro s a b u pc g cur hu aw bw
  apply (h pc g.1 cur hu aw bw).imp
  rintro v ⟨pv,qv,rv,cv⟩
  exact ⟨pv,⟨qv,g.2.move rv⟩,rv,cv⟩

/-- The window of a 24-byte field at the fixed offset `d` of a record. -/
theorem Space.field {a d : Nat} (h : Space a 392) (dd : d+24 ≤ 392) (dal : d%8=0) :
    Window (a+d) := (h.next d 24 dd dal).front

structure Ready (x y : Nat) (s : MachineState) : Prop where
  tag : s.getReg .x5 = 0
  trap : s.getReg .x9 = 4311744512
  idx : (s.getReg .x19).toNat < 16777216
  bytes : s.getReg .x11 = 64
  kind : s.getReg .x13 = 0
  /-- A zero base selects immediate addressing through the architectural zero register. -/
  base : s.getReg (if x = 0 then .x0 else .x26) = bv x
  dst : s.getReg .x12 = bv y

theorem Ready.base26 {s : MachineState} {x y : Nat} (h : Ready x y s) (hx : x ≠ 0) :
    s.getReg .x26 = bv x := by
  simpa only [if_neg hx] using h.base

theorem Ready.mkBase {s : MachineState} {x : Nat} (h : s.getReg .x26 = bv x) :
    s.getReg (if x = 0 then .x0 else .x26) = bv x := by
  by_cases hx : x = 0
  · subst x; rfl
  · rw [if_neg hx]; exact h

structure Tall (s : MachineState) : Prop where
  trap : s.getReg .x9 = 4311744512
  idx : (s.getReg .x26).toNat < 33554432

theorem Stable.tall {s t : MachineState} (h : Stable s t) (c : Tall s) : Tall t :=
  ⟨h.x9.trans c.trap,by rw [h.x26];exact c.idx⟩

theorem shifted (x : Word) (i : BitVec 6) : (x >>> i.toNat).toNat ≤ x.toNat := by
  rw [BitVec.toNat_ushiftRight]; exact Nat.shiftRight_le _ _

theorem ix32 {v x : Word} {y : Nat} (base : v = bv y)
    (bnd : x.toNat < 33554432) (sz : y ≤ 4311744512) (al : y%8=0) :
    ∃ t, v + (x <<< (5 : Nat)) = bv t ∧ Readable t := by
  refine ⟨y+32*x.toNat,?_,by exact ⟨by omega,by omega⟩⟩
  rw [base,shift5]; exact BitVec.ofNat_add_ofNat _ _

end C19B.Op
