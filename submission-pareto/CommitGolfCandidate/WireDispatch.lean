import CommitGolfCandidate.WireLoop
namespace CommitGolfCandidate.Wire
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp CapB
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 10000
attribute [local irreducible] execute

def lenReg (back : Bool) : Reg := if back then .x17 else .x11
def first (back : Bool) : Nat := if back then 1225 else 13164
def top (back : Bool) : Word := if back then 73472 else 73728
def adjust (back : Bool) (n : Nat) := if back then n+256 else n
def done (back : Bool) : Nat := if back then 1278 else 13208
def idx (b : Bool) (i : Nat) := first b+2*i
def bound (i : Nat) := if i=8 then 72159 else 71922+30*i
def imm (i : Nat) := BitVec.ofNat 12 (bound i+4096-73728)
def delta (i : Nat) := BitVec.ofNat 13 (4*(18-2*i))
structure Guard (I : Image) (b : Bool) : Prop where
  a : ∀ i : Fin 9,At I (idx b i.val) (.ADDI .x7 .x6 (imm i.val))
  br : ∀ i : Fin 9,At I (idx b i.val+1) (.BEQ .x7 (lenReg b) (delta i.val))
  skip : At I (idx b 9) (.JAL .x0 (if b then 140 else 104))

private theorem known : ∀ b : Bool, ∀ i : Fin 9,
    top b+signExtend12 (imm i.val)=addr (bound i.val-(if b then 256 else 0)) ∧
    pc (idx b i.val+1)+signExtend13 (delta i.val)=pc (idx b 9+1) ∧ 71922≤bound i.val ∧ bound i.val≤72159 := by
  decide +kernel

def Match (n i : Nat) := ∃ j : Fin 9, i≤j.val ∧ n=bound j.val
instance (n i) : Decidable (Match n i) := by unfold Match;infer_instance
private theorem allMatch (n : Nat) : Match n 0 ↔ long n := by
  unfold Match long
  constructor
  · rintro ⟨⟨j,hj⟩,_,e⟩
    dsimp at e
    interval_cases j <;> simp [bound] at e <;> omega
  · intro a
    rcases a with a|a|a|a|a|a|a|a|a <;> subst n <;> decide

private theorem seek {I : Image} {b : Bool} {n : Nat} (c : Guard I b) (fit : n<2^64)
    (i k : Nat) (eq : i+k=9) (s : MachineState) (pos : s.pc=pc (idx b i))
    (reg : s.getReg (lenReg b)=addr n) (x : s.getReg .x6=top b) :
    ∃ t h,h≤2*k+1 ∧ Run I s t h h ∧ t.pc=(if Match (adjust b n) i then pc (idx b 9+1) else pc (done b)) ∧
      t.mem=s.mem ∧ ∀ r,r≠.x7 → t.getReg r=s.getReg r := by
  induction k generalizing i s with
  | zero =>
    have e : i=9 := by omega
    subst i
    have miss : ¬Match (adjust b n) 9 := by rintro ⟨j,h,_⟩;omega
    rw [ite_eq_right miss]
    obtain ⟨u,ru,pu,mu,hu⟩:=jump (pc (done b)) pos (by cases b <;> decide) c.skip rfl rfl (by
      change s.setPC (s.pc+signExtend21 _)=_;rw [pos];congr 1;cases b <;> decide)
    exact ⟨u,1,by omega,ru,pu,mu,fun r _=>hu r⟩
  | succ k ih =>
    let j : Fin 9:=⟨i,by omega⟩
    obtain ⟨val,shift,lo,hi⟩:=known b j
    have lim : idx b i+1<2^40 := by unfold idx first;split <;> omega
    obtain ⟨u,ru,pu,mu,hu⟩:=assign .x7 (top b+signExtend12 (imm i)) pos (by omega) (c.a j) rfl rfl
      (by simp only [execInstrBr,x,j]) (by decide)
    have ne : Reg.x7≠lenReg b := by cases b <;> decide
    have tst : (u.getReg .x7 == u.getReg (lenReg b))=decide (adjust b n=bound i) := by
      rw [hu,hu,ite_eq_left rfl,ite_eq_right ne,reg,val]
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq,decide_eq_true_eq,addrEq (by omega : bound j.val-(if b then 256 else 0)<2^64) fit]
      change 71922≤bound i at lo
      change (bound i-(if b then 256 else 0)=n) ↔ _
      cases b <;> simp [adjust] <;> omega
    obtain ⟨v,rv,pv,mv,hv⟩:=jump (if adjust b n=bound i then pc (idx b 9+1) else pc (idx b (i+1)))
      pu lim (c.br j) rfl rfl (by
        change pc (idx b i+1)+signExtend13 (delta i)=_ at shift
        have next : idx b i+1+1=idx b (i+1) := by unfold idx;omega
        simp only [j,execInstrBr,pu,tst,decide_eq_true_eq,shift,pc_add,next];split <;> rfl)
    have same (r : Reg) (nr : r≠.x7) : v.getReg r=s.getReg r := by rw [hv,hu,ite_eq_right (Ne.symm nr)]
    by_cases hit : adjust b n=bound i
    · rw [ite_eq_left hit] at pv
      exact ⟨v,2,by omega,ru.thenDo rv,pv.trans (ite_eq_left (show Match (adjust b n) i from ⟨j,le_rfl,hit⟩)).symm,mv.trans mu,same⟩
    · rw [ite_eq_right hit] at pv
      have rest : Match (adjust b n) i ↔ Match (adjust b n) (i+1) := by
        constructor
        · rintro ⟨a,ha,ea⟩;refine ⟨a,?_,ea⟩;by_contra h;rw [show a.val=i by omega] at ea;contradiction
        · rintro ⟨a,ha,ea⟩;exact ⟨a,by omega,ea⟩
      obtain ⟨t,h,hb,run,p,m,r⟩:=ih (i+1) (by omega) v pv ((same _ (Ne.symm ne)).trans reg) ((same _ (by decide)).trans x)
      exact ⟨t,2+h,by omega,(ru.thenDo rv).thenDo run,by simpa only [rest] using p,m.trans (mv.trans mu),fun a hn=>(r a hn).trans (same a hn)⟩

theorem dispatch {I : Image} {b : Bool} {n : Nat} (c : Guard I b) (fit : n<2^64)
    (s : MachineState) (pos : s.pc=pc (first b)) (reg : s.getReg (lenReg b)=addr n) (x : s.getReg .x6=top b) :
    ∃ t h,h≤19 ∧ Run I s t h h ∧ t.pc=(if long (adjust b n) then pc (idx b 9+1) else pc (done b)) ∧
      t.mem=s.mem ∧ ∀ r,r≠.x7 → t.getReg r=s.getReg r := by
  simpa only [allMatch] using seek c fit 0 9 rfl s (by simpa [idx] using pos) reg x
end CommitGolfCandidate.Wire
