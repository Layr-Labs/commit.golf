import CommitGolfCandidate.S10CapCode
import CommitGolfCandidate.S10Fields
import CommitGolfCandidate.S10Actions
import CommitGolfCandidate.R4Memory
set_option Elab.async false
set_option maxRecDepth 5000
namespace CommitGolfCandidate.S10
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Machine (W Safe proofBase)
open Late (Levels SaltTape)
def bitN (b : Bool) : Nat := if b then 1 else 0
def chooseCap (a b : Bool) := bitN a+2*bitN b
def markLeft (ps : Positions) (p : Nat) := marks (indices ps) (2*p)
def markRight (ps : Positions) (p : Nat) := marks (indices ps) (2*p+1)
def tagAt (ps : Positions) (p : Nat) := chooseCap (markLeft ps p) (markRight ps p)

private theorem flagsEq (ps : Positions) (p : Nat) (tree : Levels) :
    (S5.slot tree (indices ps) p).2= (Late.node tree (capLevel (tagAt ps p)) (capIndex p (tagAt ps p))).toNat := by
  unfold S5.slot tagAt markLeft markRight marks
  generalize (indices ps).any (fun i=>S4.nodeIndex i.val 15==2*p)=a
  generalize (indices ps).any (fun i=>S4.nodeIndex i.val 15==2*p+1)=b
  cases a <;> cases b <;> rfl
theorem tagBound (ps : Positions) (p : Nat) : tagAt ps p<4:=by
  unfold tagAt;cases markLeft ps p <;> cases markRight ps p <;> decide

private theorem loadFlags (s : MachineState) (p : Nat) (a b : Bool) (bound : 2*p+1<342)
    (vl : Machine.byte s (512+2*p)=if a then 8 else 0) (vr : Machine.byte s (512+(2*p+1))=if b then 8 else 0) :
    Straight s [.LHU .x6 .x0 (imm12 (512+2*p))] (alu s .x6 (W (8*bitN a+2048*bitN b))) := by
  have addr : s.getReg .x0+signExtend12 (imm12 (512+2*p))=W (512+2*p) :=
    (smallAddr s .x0 0 (512+2*p) rfl (by omega)).trans (congrArg W (Nat.zero_add _))
  have ok : memoryArgumentsValid s (.LHU .x6 .x0 (imm12 (512+2*p)))=true:=by
    change accessValid _ 2=true;rw [addr];apply Safe.valid;exact ⟨by change _≤68719476736;omega,by omega⟩
  apply Straight.one _ rfl
  simp only [ordinaryStep,if_pos ok,execInstrBr,addr]
  change some (alu s .x6 ((s.getHalfword (W (512+2*p))).zeroExtend 64))=_
  have al : (W (512+2*p)).toNat%2=0:=by
    simp only [W,BitVec.toNat_ofNat];omega
  have hb:=R4.getHalfword_bytes s (W (512+2*p)) al
  have one : W (512+2*p)+1#64=W (512+(2*p+1)):=by
    change BitVec.ofNat 64 (512+2*p)+BitVec.ofNat 64 1=_;rw [←BitVec.ofNat_add];rfl
  rw [one] at hb
  have e1:=congrArg BitVec.toNat hb.1;have e2:=congrArg BitVec.toNat hb.2
  change _=(Machine.byte s (512+2*p)).toNat at e1;change _=(Machine.byte s (512+(2*p+1))).toNat at e2
  rw [vl] at e1;rw [vr] at e2
  have lt:=(s.getHalfword (W (512+2*p))).isLt
  congr 2;apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth]
  change _=(8*bitN a+2048*bitN b)%2^64
  generalize s.getHalfword (W (512+2*p))=h at e1 e2 lt ⊢
  have c1 : (if a=true then (8:Byte) else 0).toNat=8*bitN a:=by cases a <;> rfl
  have c2 : (if b=true then (8:Byte) else 0).toNat=8*bitN b:=by cases b <;> rfl
  rw [c1] at e1;rw [c2] at e2
  have ba : bitN a<2:=by unfold bitN;split <;> omega
  have bb : bitN b<2:=by unfold bitN;split <;> omega
  simp only [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow] at e1 e2
  norm_num at e1 e2 lt ⊢
  omega

theorem capWordAt (p : Nat) (bp : p<171) (a b : Bool) :
    capWord (6*p+bitN a+256*bitN b)=capAddr p (chooseCap a b) := by
  cases a <;> cases b <;> simp only [bitN,chooseCap,Bool.false_eq_true,ite_false,ite_true] <;> unfold capWord <;>
    split_ifs <;> first | omega | (congr 1 <;> omega)

structure CapFrame (td : Trapdoor) (ps : Positions) (tree : Levels) (salt : SaltTape) (p : Nat) (s : MachineState) : Prop where
  out : s.getReg .x19=W (proofBase+capOut p)
  lookup : s.getReg .x28=W (capBase+capLook p)
  sources : Sources td ps s
  table : TableMem s
  marks : Marked ps 128 s
  cursor : Good tree salt ps → Cursor (tape tree salt ps) (515328+231*p) s

private theorem capDispEq : ∀ p : Fin 171,
    W (capLook p.val)+signExtend12 (imm12 (capDisp p.val))=W (48*p.val) := by
  decide +kernel

private theorem prepCap (td : Trapdoor) (ps : Positions) (tree : Levels) (salt : SaltTape) (batch : ps.card=128)
    (p : Nat) (bp : p<171) (s : MachineState) (f : CapFrame td ps tree salt p s) :
    ∃ z,Straight s (capPrep p) z ∧ z.mem=s.mem ∧ z.getReg .x12=W (capAddr p (tagAt ps p)) ∧
      ∀ r,r≠.x6 → r≠.x7 → r≠.x12 → z.getReg r=s.getReg r := by
  let a:=markLeft ps p;let b:=markRight ps p;let tag:=tagAt ps p
  have len:(indices ps).length=128:=(Finset.length_sort ..).trans batch
  have mark (i : Nat) (bi:i<342) := f.marks i bi
  simp only [List.take_of_length_le len.le] at mark
  have l:=loadFlags s p a b (by omega) (mark _ (by omega)) (mark _ (by omega))
  let offFlag:=8*bitN a+2048*bitN b
  let v:=alu s .x6 (W offFlag)
  let u:=alu v .x6 (W ((capBase+capLook p)+offFlag))
  have addStep : Straight v [.ADD .x6 .x28 .x6] u := by
    apply Straight.one _ rfl
    change some (alu v .x6 (v.getReg .x28+v.getReg .x6))=_
    have v28 : v.getReg .x28=W (capBase+capLook p):=(aluKeep _ _ _ _ (by decide)).trans f.lookup
    have v6 : v.getReg .x6=W offFlag:=aluGet _ _ _ (by decide)
    rw [v28,v6,←BitVec.ofNat_add]
  let target:=capBase+8*(6*p+bitN a+256*bitN b)
  have ba : bitN a<2:=by unfold bitN;split <;> omega
  have bb : bitN b<2:=by unfold bitN;split <;> omega
  have addr : u.getReg .x6+signExtend12 (imm12 (capDisp p))=W target := by
    have u6 : u.getReg .x6=W ((capBase+capLook p)+offFlag):=aluGet _ _ _ (by decide)
    have split1 : W ((capBase+capLook p)+offFlag)=W capBase+W (capLook p)+W offFlag := by
      simp only [W,BitVec.ofNat_add]
    have split2 : W capBase+W offFlag+W (48*p)=W ((capBase+offFlag)+48*p) := by
      simp only [W,BitVec.ofNat_add]
    rw [u6,split1]
    have rearr : (W capBase+W (capLook p)+W offFlag)+signExtend12 (imm12 (capDisp p))=
        W capBase+W offFlag+(W (capLook p)+signExtend12 (imm12 (capDisp p))) := by
      let A:=W capBase;let B:=W (capLook p);let C:=W offFlag;let D:=signExtend12 (imm12 (capDisp p))
      calc ((A+B)+C)+D = (A+B)+(C+D) := BitVec.add_assoc (A+B) C D
        _ = A+(B+(C+D)) := BitVec.add_assoc A B (C+D)
        _ = A+(B+(D+C)) := by rw [BitVec.add_comm C D]
        _ = A+((B+D)+C) := by rw [←BitVec.add_assoc B D C]
        _ = A+(C+(B+D)) := by rw [BitVec.add_comm (B+D) C]
        _ = (A+C)+(B+D) := (BitVec.add_assoc A C (B+D)).symm
    rw [rearr,capDispEq ⟨p,bp⟩,split2]
    exact congrArg W (by dsimp [offFlag,target];omega)
  have safe : Safe target 8 :=
    ⟨by change target+8≤68719476736;dsimp [target];unfold capBase tableBase;omega,
     by change target%8=0;dsimp [target];unfold capBase tableBase;omega⟩
  have ldStep:=justLoad u .x12 .x6 (capDisp p) target addr safe
  let z:=(u.setReg .x12 (u.getMem (W target))).setPC (u.pc+4)
  have c:=f.table.1 (6*p+bitN a+256*bitN b) (by omega)
  rw [dataWord,if_pos (by omega),capWordAt p bp a b] at c
  have umem : u.mem=s.mem := rfl
  have z12 : z.getReg .x12=W (capAddr p tag) := by
    change (alu u .x12 (u.getMem (W target))).getReg .x12=_
    rw [aluGet _ _ _ (by decide)]
    exact (show u.getMem (W target)=s.getMem (W target) by simp [MachineState.getMem,umem]).trans c
  refine ⟨z,(l.append addStep).append ldStep,rfl,z12,?_⟩
  intro k a6 _ a12
  change (alu u .x12 (u.getMem (W target))).getReg k=s.getReg k
  exact (aluKeep _ _ _ _ a12.symm).trans ((aluKeep _ _ _ _ a6.symm).trans (aluKeep _ _ _ _ a6.symm))

private theorem capBump19Run (w : MachineState) (p : Nat) (bp : p<171)
    (o19 : w.getReg .x19=W (proofBase+capOut p)) :
    ∃ u,Straight w (capBump19Code p) u ∧ u.mem=w.mem ∧ u.getReg .x19=W (proofBase+capOut (p+1)) ∧
      ∀ r,r≠.x19 → u.getReg r=w.getReg r := by
  by_cases edge : p%70=69
  · have g : capOut p≤capOut (p+1) ∧ capOut (p+1)-capOut p<2048:=by
      have : p=69 ∨ p=139:=by omega
      rcases this with h|h <;> subst h <;> decide
    obtain ⟨adv,mem1,next,other1⟩:=addImm w .x19 _ (capOut (p+1)-capOut p) (by omega) (by decide) o19
    exact ⟨_,by simp only [capBump19Code,if_pos edge];exact adv,mem1,next.trans (congrArg W (by omega)),other1⟩
  · have same : capOut (p+1)=capOut p:=by
      by_cases last : p=170
      · subst last;decide
      · unfold capOut;have hp : 70*(p/70)=70*((p+1)/70):=by omega
        rw [hp]
    exact ⟨w,by simp only [capBump19Code,if_neg edge];exact .nil _,rfl,o19.trans (congrArg W (by rw [same])),fun _ _=>rfl⟩

private theorem capBump28Run (u : MachineState) (p : Nat) (bp : p<171)
    (o28 : u.getReg .x28=W (capBase+capLook p)) :
    ∃ z,Straight u (capBump28Code p) z ∧ z.mem=u.mem ∧ z.getReg .x28=W (capBase+capLook (p+1)) ∧
      ∀ r,r≠.x28 → z.getReg r=u.getReg r := by
  by_cases edge : p=84 ∨ p=127
  · have hstep : capLook p+2044=capLook (p+1):=by rcases edge with rfl|rfl <;> decide
    obtain ⟨bump,mem2,look,other2⟩:=addImm u .x28 _ 2044 (by decide) (by decide) o28
    exact ⟨_,by simp only [capBump28Code,if_pos edge];exact bump,mem2,look.trans (congrArg W (by omega)),other2⟩
  · have same : capLook (p+1)=capLook p:=by unfold capLook;split_ifs <;> omega
    exact ⟨u,by simp only [capBump28Code,if_neg edge];exact .nil _,rfl,o28.trans (congrArg W (by rw [same])),fun _ _=>rfl⟩

theorem capBumpRun (w : MachineState) (p : Nat) (bp : p<171)
    (o19 : w.getReg .x19=W (proofBase+capOut p)) (o28 : w.getReg .x28=W (capBase+capLook p)) :
    ∃ z,Straight w (capBump p) z ∧ z.mem=w.mem ∧ z.getReg .x19=W (proofBase+capOut (p+1)) ∧
      z.getReg .x28=W (capBase+capLook (p+1)) ∧ ∀ r,r≠.x19 → r≠.x28 → z.getReg r=w.getReg r := by
  obtain ⟨u,s19,m19,r19,k19⟩:=capBump19Run w p bp o19
  obtain ⟨z,s28,m28,r28,k28⟩:=capBump28Run u p bp ((k19 .x28 (by decide)).trans o28)
  exact ⟨z,s19.append s28,m28.trans m19,(k28 .x19 (by decide)).trans r19,r28,
    fun r a b=>(k28 r b).trans (k19 r a)⟩

theorem capStep (td : Trapdoor) (ps : Positions) (tree : Levels) (salt : SaltTape) (store : Storage td tree salt)
    (batch : ps.card=128) (p : Nat) (bp : p<171) (s : MachineState) (f : CapFrame td ps tree salt p s) :
    ∃ z,Straight s (capCode p) z ∧ CapFrame td ps tree salt (p+1) z := by
  let k:=515328+231*p;let tag:=tagAt ps p
  obtain ⟨v,prep,mem,ptr,keep⟩:=prepCap td ps tree salt batch p bp s f
  have geom:=capGeometry p tag bp (tagBound ps p)
  have base : v.getReg .x19=W (proofBase+capOut p):=(keep _ (by decide) (by decide) (by decide)).trans f.out
  have inBits (u : MachineState) (away : Protect v u) (j : Nat) (hj:j<(231+63)/64) (b : Nat) (hb:b<min 64 (231-64*j)) :
      (u.getMem (W (capAddr p tag+8*j))).getLsbD b=tape tree salt ps (k+64*j+b) := by
    have h:=capData td ps tree salt store u (((Protect.ofMem mem).trans away).sources f.sources) p tag j b bp (tagBound ps p) hj (by omega)
    have e:=tapeCap tree salt ps batch p (64*j+b) bp (by omega)
    rw [flagsEq] at e
    simpa only [k,Nat.add_assoc,BitVec.testBit_toNat] using h.trans e.symm
  have sz := geom.2.2
  have loc : proofBase+capOut p+8*(capOff p/64)=proofBase+8*(k/64):=by
    unfold capOut capOff;dsimp [k]
    have key : 231*p=231*(70*(p/70))+231*(p-70*(p/70)):=by omega
    rw [key];generalize 231*(70*(p/70))=X;generalize 231*(p-70*(p/70))=Y;omega
  obtain ⟨w,copy,frame,saved,cur⟩:=emit v (tape tree salt ps) k 231 (capAddr p tag) _ (capOff p)
    (by decide) (by decide) (by dsimp [k];omega) (by unfold capOff;omega) loc (by unfold capOff;dsimp [k];omega)
    ⟨geom.2.2.2.2,by change capAddr p tag+32≤68719476736;have:=geom.2.2.2.1;unfold Machine.indexBase at this;omega⟩ ptr base
    (Good tree salt ps) (fun g=>(f.cursor g).mem mem (keep _ (by decide) (by decide) (by decide))) inBits
    (fun g u away j hj b lo bb=>by
      have h:=capData td ps tree salt store u (((Protect.ofMem mem).trans away).sources f.sources) p tag j b bp (tagBound ps p) (by omega) bb
      rw [h,←BitVec.testBit_toNat,←flagsEq];exact g.2 p bp _ (by omega))
  have same := (Protect.ofMem mem).trans frame
  obtain ⟨z,bump,zmem,z19,z28,zo⟩:=capBumpRun w p bp ((saved _ (by decide) (by decide) (by decide)).trans base)
    ((saved _ (by decide) (by decide) (by decide)).trans ((keep _ (by decide) (by decide) (by decide)).trans f.lookup))
  have endEq : k+231=515328+231*(p+1):=by dsimp [k];omega
  refine ⟨z,(prep.append copy).append bump,⟨z19,z28,?_,?_,?_,?_⟩⟩
  · exact (same.trans (Protect.ofMem zmem)).sources f.sources
  · exact (same.trans (Protect.ofMem zmem)).table f.table
  · exact protectMarks (same.trans (Protect.ofMem zmem)) f.marks
  · intro g;rw [←endEq];exact (cur g).mem zmem (zo _ (by decide) (by decide))

theorem capWalk (td : Trapdoor) (ps : Positions) (tree : Levels) (salt : SaltTape) (store : Storage td tree salt)
    (batch : ps.card=128) (s : MachineState) (f : CapFrame td ps tree salt 0 s) :
    ∃ z,Straight s capProg z ∧ CapFrame td ps tree salt 171 z := by
  have ind (p : Nat) (le : p≤171) : ∃ u,Straight s ((List.range p).flatMap capCode) u ∧ CapFrame td ps tree salt p u:=by
    induction p with
    | zero=>exact ⟨s,.nil _,f⟩
    | succ p ih=>
      obtain ⟨v,pre,start⟩:=ih (by omega)
      obtain ⟨w,last,done⟩:=capStep td ps tree salt store batch p (by omega) v start
      exact ⟨w,by simpa only [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil] using pre.append last,done⟩
  exact ind 171 le_rfl
end CommitGolfCandidate.S10
