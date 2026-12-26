import CommitGolfCandidate.WireStep
namespace CommitGolfCandidate.Wire
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp CapB
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000
attribute [local irreducible] execute

def start (back : Bool) := if back then 1247 else 13187
def past (back : Bool) := start back + 8*cost back
def price (back : Bool) := 8*cost back+5

def Scratch (r : Reg) := r≠.x6 ∧ r≠.x7 ∧ r≠.x28 ∧ r≠.x29
structure LoopCode (I : Image) (back : Bool) : Prop where
  moves : ∀ i : Fin 8,chunk I back (start back+i.val*cost back) i.val
  f : At I (past back) (.ADDI .x6 .x6 1068)
  g : At I (past back+1) (.ADDI .x6 .x6 1068)
  h : At I (past back+2) (.ADDI .x7 .x7 8)
  k : At I (past back+3) (.ADDI .x29 .x29 4095)
  j : At I (past back+4) (.BNE .x29 .x0 (if back then 8080 else 8112))

structure Cursor (back : Bool) (l b : Nat) (s t : MachineState) : Prop extends Cells back l (8*b) s t where
  position : t.pc=if b<32 then pc (start back) else pc (past back+5)
  x : t.getReg .x6=addr (base+2136*b)
  y : t.getReg .x7=addr (base+l+8*b)
  counter : t.getReg .x29=addr (32-b)
  save : ∀ a,Scratch a → t.getReg a=s.getReg a

private theorem eight {I : Image} {back : Bool} {l b : Nat} {s t : MachineState}
    (code : LoopCode I back) (lo : 68352≤l) (hi : l+256≤72160) (bn : b<32)
    (cur : Cursor back l b s t) (i : Nat) (ix : i≤8) :
    ∃ u,Run I t u (i*cost back) (i*cost back) ∧ u.pc=pc (start back+i*cost back) ∧
      Cells back l (8*b+i) s u ∧ ∀ a,a≠.x28 → u.getReg a=t.getReg a := by
  induction i with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero]
    exact ⟨t,Run.zero _ _,cur.position.trans (ite_eq_left bn),cur.toCells,fun _ _=>rfl⟩
  | succ i ih =>
    obtain ⟨u,r,p,c,h⟩:=ih (by omega)
    obtain ⟨v,rv,pv,cv,hv⟩:=single lo hi bn (by cases back <;> unfold start cost <;> simp <;> omega : start back+i*cost back+2<2^40)
      ix (code.moves ⟨i,ix⟩) p ((h _ (by decide)).trans cur.x) ((h _ (by decide)).trans cur.y) c
    simp only [Nat.succ_mul i,←Nat.add_assoc]
    exact ⟨v,r.thenDo rv,pv,cv,fun a ne=>(hv a ne).trans (h a ne)⟩

private theorem dec (b : Nat) (bn : b<32) : addr (32-b)+signExtend12 4095=addr (32-(b+1)) := by
  rw [show signExtend12 4095=addr 18446744073709551615 by decide,←BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq;rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega

private theorem trip {I : Image} {back : Bool} {l b : Nat} {s t : MachineState}
    (code : LoopCode I back) (lo : 68352≤l) (hi : l+256≤72160) (bn : b<32)
    (cur : Cursor back l b s t) :
    ∃ u,Run I t u (price back) (price back) ∧ Cursor back l (b+1) s u := by
  obtain ⟨a,r,p,m,h⟩:=eight code lo hi bn cur 8 (by decide)
  have small : past back+4<2^40 := by cases back <;> decide
  obtain ⟨b1,r1,p1,m1,h1⟩:=assign .x6 (a.getReg .x6+addr 1068) p (by unfold past at small;omega) code.f rfl rfl rfl (by decide)
  obtain ⟨b2,r2,p2,m2,h2⟩:=assign .x6 (b1.getReg .x6+addr 1068) p1 (by unfold past at small;omega) code.g rfl rfl rfl (by decide)
  obtain ⟨b3,r3,p3,m3,h3⟩:=assign .x7 (b2.getReg .x7+addr 8) p2 (by unfold past at small;omega) code.h rfl rfl rfl (by decide)
  obtain ⟨b4,r4,p4,m4,h4⟩:=assign .x29 (b3.getReg .x29+signExtend12 4095) p3 (by unfold past at small;omega) code.k rfl rfl rfl (by decide)
  have eq : b4.getReg .x29=addr (32-(b+1)) := by
    simpa [h4,h3,h2,h1,h .x29 (by decide),cur.counter] using dec b bn
  have br : (b4.getReg .x29 != b4.getReg .x0)=decide (b+1<32) := by
    rw [eq,show b4.getReg .x0=addr 0 from rfl];apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne,ne_eq,addrEq (by omega : 32-(b+1)<2^64) (by decide : 0<2^64),decide_eq_true_eq];omega
  obtain ⟨u,r5,p5,m5,h5⟩:=jump (if b+1<32 then pc (start back) else pc (past back+5)) p4 small code.j rfl rfl (by
    have rev : pc (past back+4)+signExtend13 (if back then 8080 else 8112)=pc (start back) := by cases back <;> decide
    change b4.pc=pc (past back+4) at p4
    simp only [execInstrBr,br,p4,rev,pc_add,decide_eq_true_eq]; split <;> rfl)
  refine ⟨u,(((((r.thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5),?_,p5,?_,?_,(h5 _).trans eq,?_⟩
  · rw [Nat.mul_succ];exact m.move (m5.trans (m4.trans (m3.trans (m2.trans m1))))
  · simp [h5,h4,h3,h2,h1,h .x6 (by decide),cur.x,←BitVec.ofNat_add];congr 1 <;> omega
  · simp [h5,h4,h3,h2,h1,h .x7 (by decide),cur.y,←BitVec.ofNat_add];congr 1 <;> omega
  · intro a ne;obtain ⟨a6,a7,a28,a29⟩:=ne
    simp [h5,h4,h3,h2,h1,Ne.symm a6,Ne.symm a7,Ne.symm a29,h a a28,cur.save a ⟨a6,a7,a28,a29⟩]

theorem trips {I : Image} {back : Bool} {l : Nat} {s t : MachineState}
    (code : LoopCode I back) (lo : 68352≤l) (hi : l+256≤72160) (first : Cursor back l 0 s t)
    (b : Nat) (bound : b≤32) :
    ∃ u,Run I t u (b*price back) (b*price back) ∧ Cursor back l b s u := by
  induction b with
  | zero => rw [Nat.zero_mul];exact ⟨t,Run.zero _ _,first⟩
  | succ b ih =>
    obtain ⟨u,r,c⟩:=ih (by omega)
    obtain ⟨v,rv,cv⟩:=trip code lo hi bound c
    rw [Nat.succ_mul]; exact ⟨v,r.thenDo rv,cv⟩
end CommitGolfCandidate.Wire
