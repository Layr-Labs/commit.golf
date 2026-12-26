import CommitGolfCandidate.WireCodec
import CommitGolfCandidate.CapBMachine
import CommitGolfCandidate.Layout2Memory

namespace CommitGolfCandidate.Wire
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp CapB
open TwoPermutationPrototype.Opening (getReg_setReg)
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
attribute [local irreducible] execute

abbrev base := 13824430176
abbrev atP (s : MachineState) (j : Nat) := gbyte s (base+j)

def At (I : Image) (w : Nat) (op : Instr) :=
  (I.code[w]?).bind decodeInstruction=some (.base op)

theorem assign {I : Image} {w : Nat} {s : MachineState} {inst : Instr} (d : Reg) (v : Word)
    (here : s.pc=pc w) (small : w<2^40) (code : At I w inst)
    (ok : ordinaryStep s (.base inst)=some (execInstrBr s inst)) (cost : instructionCycles (.base inst)=1)
    (effect : execInstrBr s inst=(s.setReg d v).setPC (s.pc+4)) (nz : d≠.x0) :
    ∃ t,Run I s t 1 1 ∧ t.pc=pc (w+1) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if d=r then v else s.getReg r) := by
  have h:=one small here code ok
  rw [cost,effect] at h
  refine ⟨_,h,?_,?_,?_⟩
  · exact (congrArg (fun a : Word=>a+4) here).trans (pc_add w)
  · cases d <;> rfl
  · intro r;simp [getReg_setReg,nz]

theorem jump {I : Image} {w : Nat} {s : MachineState} {inst : Instr} (dest : Word)
    (here : s.pc=pc w) (small : w<2^40) (code : At I w inst)
    (ok : ordinaryStep s (.base inst)=some (execInstrBr s inst)) (cost : instructionCycles (.base inst)=1)
    (effect : execInstrBr s inst=s.setPC dest) :
    ∃ t,Run I s t 1 1 ∧ t.pc=dest ∧ t.mem=s.mem ∧ ∀r,t.getReg r=s.getReg r := by
  have h:=one small here code ok;rw [cost,effect] at h;exact ⟨_,h,rfl,rfl,fun _=>rfl⟩

theorem addrEq {x y : Nat} (a : x<2^64) (b : y<2^64) : addr x=addr y ↔ x=y := by
  constructor
  · intro h; have e := congrArg BitVec.toNat h; simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] using e
  · rintro rfl; rfl

theorem memByte {s t : MachineState} (m : t.mem=s.mem) (q : Nat) : gbyte t q=gbyte s q := by
  simp only [gbyte,MachineState.getByte,MachineState.getMem,m]

private theorem safe {j : Nat} (h : j<72160) : accessValid (addr (base+j)) 1=true := by
  simp [accessValid,rangeValid,base,MEMORY_BYTES,BitVec.toNat_ofNat];omega

private theorem store {I : Image} {w j : Nat} {s : MachineState} {r d : Reg} {u : BitVec 12}
    (here : s.pc=pc w) (small : w<2^40) (code : At I w (.SB r d u))
    (ptr : s.getReg r+signExtend12 u=addr (base+j)) (valid : j<72160) :
    ∃ t,Run I s t 1 1 ∧ t.pc=pc (w+1) ∧ (∀ q, q<2^64 → gbyte t q=
      if q=base+j then (s.getReg d).truncate 8 else gbyte s q) ∧ ∀ a,t.getReg a=s.getReg a := by
  have ok : memoryArgumentsValid s (.SB r d u)=true := by
    change accessValid _ 1=true;rw [ptr];exact safe valid
  let t:=execInstrBr s (.SB r d u)
  refine ⟨t,one small here code (by simp only [ordinaryStep,ok,ite_true]),
    (congrArg (fun v : Word=>v+4) here).trans (pc_add w),?_,by intro a;cases a <;> rfl⟩
  intro q fit
  change (s.setByte _ _).getByte _=_
  simp only [Layout2.byte_store,ptr,addrEq fit (by unfold base;omega : base+j<2^64)]
  rfl

private theorem transfer {I : Image} {w j k : Nat} {s : MachineState} {r d : Reg} {u v : BitVec 12}
    (here : s.pc=pc w) (small : w+1<2^40) (read : At I w (.LBU .x28 r u))
    (write : At I (w+1) (.SB d .x28 v)) (different : Reg.x28≠d)
    (fromPtr : s.getReg r+signExtend12 u=addr (base+j)) (toPtr : s.getReg d+signExtend12 v=addr (base+k))
    (valid : j<72160) (room : k<72160) :
    ∃ t,Run I s t 2 2 ∧ t.pc=pc (w+2) ∧ (∀ q,q<2^64 → gbyte t q=if q=base+k then atP s j else gbyte s q) ∧
      ∀ a,a≠.x28 → t.getReg a=s.getReg a := by
  have ok : memoryArgumentsValid s (.LBU .x28 r u)=true := by
    change accessValid _ 1=true;rw [fromPtr];exact safe valid
  obtain ⟨a,ra,pa,ma,ha⟩:=assign .x28 ((atP s j).zeroExtend 64) here (by omega) read
    (by simp only [ordinaryStep,ok,ite_true]) rfl (by simp only [execInstrBr,fromPtr];rfl) (by decide)
  obtain ⟨t,rt,pt,mt,ht⟩:=store pa small write (by rw [ha,ite_eq_right different];exact toPtr) room
  refine ⟨t,ra.thenDo rt,pt,?_,fun b ne=>by rw [ht,ha,ite_eq_right (Ne.symm ne)]⟩
  intro q fit; rw [mt q fit,ha,memByte ma];simp

structure Cells (back : Bool) (l n : Nat) (s t : MachineState) : Prop where
  byte : ∀ j,j<l+256 → atP t j=frame back l n (atP s) j
  outer : ∀ q,q<2^64 → (q<base ∨ base+(l+256)≤q) → gbyte t q=gbyte s q

theorem cells0 (back l s) : Cells back l 0 s s :=
  ⟨fun _ _ => (initial ..).symm,fun _ _ _ => rfl⟩

theorem Cells.move {b l n s t t'} (h : Cells b l n s t) (m : t'.mem=t.mem) : Cells b l n s t' :=
  ⟨fun j hj => (memByte m _).trans (h.byte j hj),fun q hq sep=>(memByte m q).trans (h.outer q hq sep)⟩

def cost (b : Bool) := if b then 3 else 2

def chunk (I : Image) (back : Bool) (w i : Nat) : Prop :=
  let a := BitVec.ofNat 12 (hole i)
  let b := BitVec.ofNat 12 i
  if back then At I w (.LBU .x28 .x6 a) ∧ At I (w+1) (.SB .x7 .x28 b) ∧ At I (w+2) (.SB .x6 .x0 a)
  else At I w (.LBU .x28 .x7 b) ∧ At I (w+1) (.SB .x6 .x28 a)

private theorem off : ∀ i : Fin 8, signExtend12 (BitVec.ofNat 12 (hole i.val))=addr (hole i.val) ∧
    signExtend12 (BitVec.ofNat 12 i.val)=addr i.val := by decide +kernel

theorem single {I : Image} {back : Bool} {l w b i : Nat} {s t : MachineState}
    (lo : 68352≤l) (hi : l+256≤72160) (bn : b<32) (small : w+2<2^40) (ix : i<8)
    (code : chunk I back w i) (here : t.pc=pc w)
    (x : t.getReg .x6=addr (base+2136*b)) (y : t.getReg .x7=addr (base+l+8*b))
    (old : Cells back l (8*b+i) s t) :
    ∃ u,Run I t u (cost back) (cost back) ∧ u.pc=pc (w+cost back) ∧ Cells back l (8*b+i+1) s u ∧
     ∀ a,a≠.x28 → u.getReg a=t.getReg a := by
  let n:=8*b+i
  have bound : n<256 := by unfold n;omega
  have hb:=hole_bound bound
  have a : t.getReg .x6+signExtend12 (BitVec.ofNat 12 (hole i))=addr (base+hole n) := by
    rw [x,(off ⟨i,ix⟩).1,←BitVec.ofNat_add,Nat.add_assoc];unfold n;rw [hole_block]
  have d : t.getReg .x7+signExtend12 (BitVec.ofNat 12 i)=addr (base+(l+n)) := by
    rw [y,(off ⟨i,ix⟩).2,←BitVec.ofNat_add];congr 1;dsimp [n];omega
  have read:=untouched back l n (atP s) lo bound
  cases back
  · obtain ⟨u,run,p,m,r⟩:=transfer here (by omega) code.1 code.2 (by decide) d a (by omega) (by omega)
    refine ⟨u,run,p,⟨?_,?_⟩,r⟩
    · intro j hj
      have val : atP t (l+n)=atP s (l+n) := (old.byte _ (by omega)).trans read
      change gbyte u _=frame false l (n+1) _ _
      rw [m _ (by unfold base;omega),step _ _ _ _ _ lo bound,val]
      simp only [Nat.add_right_inj,Bool.false_eq_true,false_and,ite_false]
      exact congrArg (fun z => if j=hole n then atP s (l+n) else z) (old.byte j hj)
    · intro q fit sep;rw [m q fit,ite_eq_right (by omega),old.outer q fit sep]
  · obtain ⟨u,run,p,m,r⟩:=transfer here (by omega) code.1 code.2.1 (by decide) a d (by omega) (by omega)
    obtain ⟨v,rv,pv,mv,rg⟩:=store p small code.2.2 (by rw [r _ (by decide)];exact a) (by omega : hole n<72160)
    refine ⟨v,run.thenDo rv,pv,⟨?_,?_⟩,fun j ne=>(rg j).trans (r j ne)⟩
    · intro j hj
      have val : atP t (hole n)=atP s (hole n) := (old.byte _ (by omega)).trans read
      have fit : base+j<2^64 := by unfold base;omega
      change gbyte v _=frame true l (n+1) _ _
      rw [mv _ fit,m _ fit,step _ _ _ _ _ lo bound,val]
      simp only [Nat.add_right_inj,true_and,ite_true]
      change (if j=hole n then 0 else if j=l+n then atP s (hole n) else atP t j)=_
      rw [old.byte j hj]
    · intro q fit sep;rw [mv q fit,ite_eq_right (by omega),m q fit,ite_eq_right (by omega),old.outer q fit sep]
end CommitGolfCandidate.Wire
