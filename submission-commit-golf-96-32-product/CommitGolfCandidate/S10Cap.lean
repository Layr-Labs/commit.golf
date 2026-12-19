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
    (ptr : s.getReg .x24=512) (vl : Machine.byte s (512+2*p)=if a then 1 else 0) (vr : Machine.byte s (512+(2*p+1))=if b then 1 else 0) :
    Straight s [.LHU .x6 .x24 (imm12 (2*p))] (alu s .x6 (W (bitN a+256*bitN b))) := by
  have addr:=smallAddr s .x24 512 (2*p) ptr (by omega)
  have ok : memoryArgumentsValid s (.LHU .x6 .x24 (imm12 (2*p)))=true:=by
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
  change _=(bitN a+256*bitN b)%2^64
  generalize s.getHalfword (W (512+2*p))=h at e1 e2 lt ⊢
  have c1 : (if a=true then (1:Byte) else 0).toNat=bitN a:=by cases a <;> rfl
  have c2 : (if b=true then (1:Byte) else 0).toNat=bitN b:=by cases b <;> rfl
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
  out : s.getReg .x19=W (proofBase+8*((515712+230*p)/64))
  lookup : s.getReg .x28=W (capBase+48*p)
  base : s.getReg .x24=512
  sources : Sources td ps s
  table : TableMem s
  marks : Marked ps 128 s
  cursor : Cursor (tape tree salt ps) (515712+230*p) s

private theorem prepCap (td : Trapdoor) (ps : Positions) (tree : Levels) (salt : SaltTape) (batch : ps.card=128)
    (p : Nat) (bp : p<171) (s : MachineState) (f : CapFrame td ps tree salt p s) :
    ∃ z,Straight s (capPrep p) z ∧ z.mem=s.mem ∧ z.getReg .x12=W (capAddr p (tagAt ps p)) ∧
      ∀ r,r≠.x6 → r≠.x7 → r≠.x12 → z.getReg r=s.getReg r := by
  let a:=markLeft ps p;let b:=markRight ps p;let tag:=tagAt ps p
  have len:(indices ps).length=128:=(Finset.length_sort ..).trans batch
  have mark (i : Nat) (bi:i<342) := f.marks i bi
  simp only [List.take_of_length_le len.le] at mark
  have l:=loadFlags s p a b (by omega) f.base (mark _ (by omega)) (mark _ (by omega))
  let v:=alu s .x6 (W (bitN a+256*bitN b))
  let x : Reads:=⟨fun _=>capBase+8*(6*p+bitN a+256*bitN b),fun _=>capAddr p tag⟩
  let val : NRegs := fun j=>match j with | .x6=>some (bitN a+256*bitN b) | .x28=>some (capBase+48*p) | _=>none
  have bounds : tag<4:=tagBound ps p
  have ag : Agree val v:=by
    intro k n eq;cases k <;> simp only [val,Option.some.injEq,reduceCtorEq] at eq
    all_goals subst n
    · exact aluGet _ _ _ (by decide)
    · exact (aluKeep _ _ _ _ (by decide)).trans f.lookup
  have ok : okList x val capMath:=by
    simp [capMath,okList,Op.ok,Op.inputs,Op.dest,Op.put,Op.val,number,x,val,tag,tagAt,chooseCap,a,b] <;> omega
  have read (k : Nat) : Safe (x.address k) 8 ∧ v.getMem (W (x.address k))=W (x.value k):=by
    have ba : bitN a<2:=by unfold bitN;split <;> omega
    have bb : bitN b<2:=by unfold bitN;split <;> omega
    have c:=f.table (6*p+bitN a+256*bitN b) (by omega)
    rw [dataWord,if_pos (by omega),capWordAt p bp a b] at c
    exact ⟨⟨by change capBase+8*(6*p+bitN a+256*bitN b)+8≤68719476736;unfold capBase tableBase;omega,by change (capBase+8*_)%8=0;unfold capBase tableBase;omega⟩,c⟩
  obtain ⟨z,math,mem,regs,keep⟩:=runAddress v capMath x val ag ok read
  refine ⟨z,l.append math,mem,regs .x12 _ rfl,?_⟩
  intro k a6 a7 a12
  have ne:k∉capMath.map Op.dest:=by simp [capMath,Op.dest,a6,a7,a12]
  exact (keep _ ne).trans (aluKeep _ _ _ _ a6.symm)

theorem capStep (td : Trapdoor) (ps : Positions) (tree : Levels) (salt : SaltTape) (store : Storage td tree salt)
    (batch : ps.card=128) (p : Nat) (bp : p<171) (s : MachineState) (f : CapFrame td ps tree salt p s) :
    ∃ z,Straight s (capCode p) z ∧ CapFrame td ps tree salt (p+1) z := by
  let k:=515712+230*p;let tag:=tagAt ps p
  obtain ⟨v,prep,mem,ptr,keep⟩:=prepCap td ps tree salt batch p bp s f
  have geom:=capGeometry p tag bp (tagBound ps p)
  have base : v.getReg .x19=W (proofBase+8*(k/64)):=(keep _ (by decide) (by decide) (by decide)).trans f.out
  have inBits (u : MachineState) (away : Protect v u) (j : Nat) (hj:j<(230+63)/64) (b : Nat) (hb:b<min 64 (230-64*j)) :
      (u.getMem (W (capAddr p tag+8*j))).getLsbD b=tape tree salt ps (k+64*j+b) := by
    have h:=capData td ps tree salt store u (((Protect.ofMem mem).trans away).sources f.sources) p tag j b bp (tagBound ps p) hj (by omega)
    have e:=tapeCap tree salt ps batch p (64*j+b) bp (by omega)
    rw [flagsEq] at e
    simpa only [k,Nat.add_assoc,BitVec.testBit_toNat] using h.trans e.symm
  have sz := geom.2.2
  obtain ⟨w,copy,frame,saved,cur⟩:=emit v (tape tree salt ps) k 230 (capAddr p tag) _ (230*p%64)
    (by decide) (by decide) (by dsimp [k];omega) (by omega) (by dsimp [k];omega) (by dsimp [k];omega)
    ⟨geom.2.2.2.2,by change capAddr p tag+32≤68719476736;have:=geom.2.2.2.1;unfold Machine.indexBase at this;omega⟩ ptr base
    (f.cursor.mem mem (keep _ (by decide) (by decide) (by decide))) inBits
  have same := (Protect.ofMem mem).trans frame
  let n:=capBytes p
  obtain ⟨adv,mem1,next,other1⟩:=addImm w .x19 _ n (by unfold n capBytes;omega) (by decide)
    ((saved _ (by decide) (by decide) (by decide)).trans base)
  let u:=alu w .x19 (W ((proofBase+8*(k/64))+n))
  obtain ⟨bump,mem2,look,other2⟩:=addImm u .x28 (capBase+48*p) 48 (by decide) (by decide)
    ((other1 _ (by decide)).trans ((saved _ (by decide) (by decide) (by decide)).trans ((keep _ (by decide) (by decide) (by decide)).trans f.lookup)))
  have endEq : k+230=515712+230*(p+1):=by dsimp [k];omega
  refine ⟨_,(prep.append copy).append (adv.append bump),⟨?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact (other2 _ (by decide)).trans (next.trans (congrArg W ((show ∀ i : Fin 171,(proofBase+8*((515712+230*i.val)/64))+capBytes i=proofBase+8*((515712+230*(i.val+1))/64) by decide) ⟨p,bp⟩)))
  · exact look.trans (congrArg W (by omega))
  · exact (other2 _ (by decide)).trans ((other1 _ (by decide)).trans ((saved _ (by decide) (by decide) (by decide)).trans
      ((keep _ (by decide) (by decide) (by decide)).trans f.base)))
  · exact ((same.trans (Protect.ofMem mem1)).trans (Protect.ofMem mem2)).sources f.sources
  · exact ((same.trans (Protect.ofMem mem1)).trans (Protect.ofMem mem2)).table f.table
  · exact protectMarks ((same.trans (Protect.ofMem mem1)).trans (Protect.ofMem mem2)) f.marks
  · rw [←endEq];exact cur.mem (mem2.trans mem1) ((other2 _ (by decide)).trans (other1 _ (by decide)))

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
