import CommitGolfCandidate.C20B.RowStep

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open CommitGolfCandidate.Graft
open CommitGolfCandidate.Permutation.NonceChain (Key)
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


def HeapRow (td : TD) (o : Oracle) (s : MachineState) (y j count : Nat) : Prop :=
  ∀ i, i < count → readBuffer s (y+32*i) 32 = gnodes (gsparse td) o.compression (j+i)

def Inputs (td : TD) (o : Oracle) (s : MachineState) (x y d j count e : Nat) : Prop :=
  ∀ i, i < count →
    let a := x+d*i
    a%8=0 ∧ a+64 ≤ 68719476736 ∧ (a+64 ≤ y ∨ y+32*count ≤ a) ∧
    524288 ≤ j+i ∧ j+i < LENGTH ∧ (e = if j+i < LENGTH/2 then 1 else 0) ∧
    readBuffer s a 32 = gnodes (gsparse td) o.compression (2*(j+i)) ∧
    readBuffer s (a+32) 32 = gnodes (gsparse td) o.compression (2*(j+i)+1)

theorem Inputs.tail {td : TD} {o : Oracle} {s v : MachineState} {x y d j n e : Nat}
    (h : Inputs td o s x y d j (n+1) e) (keep : Away s v y 32) :
    Inputs td o v (x+d) (y+32) d (j+1) n e := by
  intro i hi
  obtain ⟨al,lim,sep,lo,lt,cut,left,right⟩ := h (i+1) (by omega)
  dsimp only
  rw [show x+d+d*i = x+d*(i+1) by rw [Nat.mul_succ]; omega,
      show j+1+i = j+(i+1) by omega]
  refine ⟨al,lim,by omega,lo,lt,cut,?_,?_⟩
  · exact (keep.digest al (by omega) (by omega)).trans left
  · rw [keep.digest (x := x+d*(i+1)+32) (by omega) (by omega) (by omega),right]

/-- Exact value refinement for a whole compression loop. The stride can
be the pair pitch of 416 bytes or the scratch pitch of 64 bytes. -/
theorem rebuild_rows (o : Oracle) (td : TD) {p d e a b u : Nat} {off : BitVec 13}
    (code : LoopCode p d e off) (n : Nat) {x y j : Nat} {s : MachineState}
    (pc : At p s) (cur : Cursor a b u s) (row : Row x y (n+1) s)
    (ya : y%8=0) (yb : y+32*(n+1) ≤ 8192) (nb : n < 32)
    (ins : Inputs td o s x y d j (n+1) e) :
    FixedCut o s ((5+e)*(n+1)) ((12+e)*(n+1)) (n+1) (fun v =>
      At (p+1+e+3+1) v ∧ Save s v ∧ v.getReg .x12 = bv (y+32*(n+1)) ∧
      Cursor a b u v ∧ v.getReg .x24 = s.getReg .x24 ∧ Away s v y (32*(n+1)) ∧
      HeapRow td o v y j (n+1)) := by
  induction n generalizing s x y j with
  | zero =>
    obtain ⟨xa,xb,_,lo,hi,trimmed,l,r⟩ := ins 0 (by omega)
    simp only [Nat.mul_zero,Nat.add_zero] at xa xb l r
    rw [Nat.mul_one,Nat.mul_one]
    apply (row_step o td (j := j) code pc cur row xa ya xb (by omega) nb lo hi trimmed l r).imp
    rintro v ⟨pv,sv,rv,cv,c,m,h⟩
    refine ⟨pv,sv,rv.dst,cv,c,m,?_⟩
    intro i hi
    rw [show i=0 by omega,Nat.mul_zero,Nat.add_zero,Nat.add_zero]; exact h
  | succ n ih =>
    obtain ⟨xa,xb,_,lo,hi,trimmed,l,r⟩ := ins 0 (by omega)
    simp only [Nat.mul_zero,Nat.add_zero] at xa xb l r
    rw [Nat.mul_succ (5+e) (n+1),Nat.add_comm _ (5+e),Nat.mul_succ (12+e) (n+1),
        Nat.add_comm _ (12+e)]
    have step := row_step o td (j := j) code pc cur row xa ya xb (by omega) nb lo hi trimmed l r
    rw [show n.succ+1=1+(n+1) by omega]
    refine step.bind (r := n+1) (m := (5+e)*(n+1)) (d := (12+e)*(n+1)) ?_
    rintro v ⟨pv,sv,rv,cv,c,m,h⟩
    rw [ite_eq_right (by omega : n+1≠0)] at pv
    apply (ih pv cv rv (by omega) (by omega) (by omega) (ins.tail m)).imp
    rintro t ⟨pt,st,dt,ct,carry,keep,out⟩
    rw [show y+32*(1+(n+1)) = y+32+32*(n+1) by omega,
      show 32*(1+(n+1)) = 32+32*(n+1) by omega]
    refine ⟨pt,sv.trans st,dt,ct,carry.trans c,m.join keep,?_⟩
    rintro (_|i) hi
    · simp only [Nat.mul_zero,Nat.add_zero]
      exact (keep.digest ya (by omega) (Or.inl le_rfl)).trans h
    · rw [show y+32*(i+1)=y+32+32*i by omega,show j+(i+1)=j+1+i by omega]
      exact out i (by omega)

end C20B
