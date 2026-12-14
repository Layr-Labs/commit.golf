import CommitGolfCandidate.C20E.Record
import CommitGolfCandidate.C20C.Flow
namespace C20E
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (fastBits slowBits proofBase slowBase)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

set_option maxHeartbeats 3500000

theorem nw_eq_words {s : MachineState} {a b n : Nat} (eq : nw s a n = nw s b n) :
    ∀ k, k < n → s.getMem (bv (a+8*k)) = s.getMem (bv (b+8*k)) := by
  induction n generalizing a b with
  | zero => intro k hk;omega
  | succ n ih =>
    rw [nw_succ,nw_succ] at eq
    have xa := (s.getMem (bv a)).isLt
    have xb := (s.getMem (bv b)).isLt
    intro k hk
    cases k with
    | zero => simp only [Nat.mul_zero,Nat.add_zero];apply BitVec.eq_of_toNat_eq;omega
    | succ k =>
      rw [show a+8*(k+1)=a+8+8*k by omega,show b+8*(k+1)=b+8+8*k by omega]
      apply ih (by omega) k (by omega)

def compareCode (p : Nat) (a b : Reg) (k : Nat) : List Instr :=
  [.LD .x1 a (BitVec.ofNat 12 (8*k)), .LD .x2 b (BitVec.ofNat 12 (8*k)),
   .BEQ .x1 .x2 8, .JAL .x0 (BitVec.ofNat 21 (4*(5309-(p+3+4*k))))]

def Same (s t : MachineState) : Prop :=
  (∀ q, q ≠ .x1 → q ≠ .x2 → t.getReg q = s.getReg q) ∧ t.mem = s.mem

theorem Same.trans {s t u : MachineState} (h : Same s t) (g : Same t u) : Same s u :=
  ⟨fun q a b => (g.1 q a b).trans (h.1 q a b),g.2.trans h.2⟩

theorem compareWord (o : Oracle) {s : MachineState} {p k X Y : Nat} {a b : Reg}
    (pc : At (p+4*k) s) (hk : k < 4) (hp : p+16 < 5312)
    (code : covers (p+4*k) (compareCode p a b k) = true)
    (rA : s.getReg a = bv X) (rB : s.getReg b = bv Y) (nb : b ≠ .x1)
    (xa : X%8=0) (xb : X+32 ≤ 68719476736) (ya : Y%8=0) (yb : Y+32 ≤ 68719476736)
    (eq : nw s X 4 = nw s Y 4) :
    ∃ t, Reach o s t [] ∧ At (p+4*(k+1)) t ∧ Same s t := by
  let l : List Instr := [.LD .x1 a (BitVec.ofNat 12 (8*k)),.LD .x2 b (BitVec.ofNat 12 (8*k))]
  have h : covers (p+4*k) (l ++ [.BEQ .x1 .x2 8,
      .JAL .x0 (BitVec.ofNat 21 (4*(5309-(p+3+4*k))))]) = true := code
  obtain ⟨cov,tail⟩ := (covers_append _ _ _).mp h
  have sk := se12 (8*k) (by omega)
  have nb' := Ne.symm nb
  have ok : linearOK s l := by sym [l,rA,rB,sk,nb,nb']
  obtain ⟨run,at'⟩ := straight (o := o) pc cov ok
  let u := seq s l
  have dif : u.getReg .x1 = u.getReg .x2 := by
    have e := nw_eq_words eq k hk
    unfold u;sym [l,rA,rB,sk,nb,nb',e]
  have g : Same s u := by
    refine ⟨?_,rfl⟩
    intro q h1 h2
    have h1' := Ne.symm h1
    have h2' := Ne.symm h2
    unfold u;sym [l,h1,h2,h1',h2']
  have op : instr (p+4*k+2) = some (.BEQ .x1 .x2 (BitVec.ofNat 13 (4*2))) := (covers_at tail).1
  obtain ⟨t,r,at2,regs,mem,_⟩ := beq_to (o := o) 2 (show At (p+4*k+2) u from at') op
    (by decide) (by decide) (by omega)
  rw [ite_eq_left dif] at at2
  exact ⟨t,run.trans r,by rw [show p+4*(k+1)=p+4*k+2+2 by omega];exact at2,
    g.trans ⟨fun q _ _ => regs q,funext mem⟩⟩

theorem matchDigest (o : Oracle) {s : MachineState} {p X Y : Nat} {a b : Reg}
    (pc : At p s) (hp : p+16 < 5312)
    (codes : ∀ k < 4, covers (p+4*k) (compareCode p a b k) = true)
    (rA : s.getReg a = bv X) (rB : s.getReg b = bv Y)
    (a1 : a ≠ .x1) (a2 : a ≠ .x2) (b1 : b ≠ .x1) (b2 : b ≠ .x2)
    (xa : X%8=0) (xb : X+32 ≤ 68719476736) (ya : Y%8=0) (yb : Y+32 ≤ 68719476736)
    (eq : nw s X 4 = nw s Y 4) :
    ∃ t, Reach o s t [] ∧ At (p+16) t ∧ Same s t := by
  suffices loop : ∀ k ≤ 4, ∃ t, Reach o s t [] ∧ At (p+4*k) t ∧ Same s t from loop 4 le_rfl
  intro k hk
  induction k with
  | zero => exact ⟨s,.refl _,pc,fun _ _ _ => rfl,rfl⟩
  | succ k ih =>
    obtain ⟨u,r,a',hu⟩ := ih (by omega)
    have val : nw u X 4 = nw u Y 4 := by
      have e (z : Nat) : nw u z 4 = nw s z 4 := nw_congr fun _ _ => congrFun hu.2 _
      rw [e,e,eq]
    obtain ⟨t,b',c,d⟩ := compareWord o a' hk hp (codes k hk)
      ((hu.1 _ a1 a2).trans rA) ((hu.1 _ b1 b2).trans rB) b1 xa xb ya yb val
    exact ⟨t,r.trans b',c,hu.trans d⟩

end C20E
