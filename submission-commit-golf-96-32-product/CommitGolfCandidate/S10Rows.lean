import CommitGolfCandidate.S10Fields
import CommitGolfCandidate.S10Actions
set_option Elab.async false
namespace CommitGolfCandidate.S10
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open CommitGolfCandidate.S4 (nodeIndex span childPos radix)
open Late (Levels SaltTape)
open Machine (W Runs proofBase indexBase byte Wrote Safe)

theorem marksNext (ps : Positions) (r u : Nat) (br : r<ps.card) :
    marks ((indices ps).take (r+1)) u=(marks ((indices ps).take r) u || (nodeIndex (recordIndex ps r).val 15==u)) := by
  have b : r<(indices ps).length:=by simpa only [indices,Finset.length_sort] using br
  have i : recordIndex ps r=(indices ps)[r]:=by change (indices ps)[r]?.getD _=_;rw [List.getElem?_eq_getElem b];rfl
  unfold marks;rw [List.take_succ_eq_append_getElem b,i,List.any_append,List.any_cons,List.any_nil,Bool.or_false]

theorem markChanged {ps : Positions} {r : Nat} {s t : MachineState} (br : r<ps.card) (old : Marked ps r s)
    (w : Wrote s t (512+nodeIndex (recordIndex ps r).val 15) 1 (fun _=>1)) : Marked ps (r+1) t := by
  intro u bu;rw [marksNext ps r u br,w _ (by omega)]
  by_cases hit : nodeIndex (recordIndex ps r).val 15=u
  · rw [hit,if_pos (by omega),beq_self_eq_true,Bool.or_true] <;> rfl
  · rw [if_neg (by omega),beq_eq_false_iff_ne.mpr hit,Bool.or_false,old u bu]

structure Frame (td : Trapdoor) (ps : Positions) (tree : Levels) (salt : SaltTape) (t l : Nat) (s : MachineState) : Prop where
  consts : Agree (fixed t) s
  out : s.getReg .x19=W (proofBase+8*((4029*(64*t+lead l))/64))
  count : s.getReg .x9=W (indexBase+1024)
  flagBase : s.getReg .x24=512
  one : s.getReg .x25=1
  buffer : s.getReg .x15=W proofBase
  sources : Sources td ps s
  table : TableMem s
  flags : Marked ps (64*t+l) s
  cursor : Good tree salt ps → Cursor (tape tree salt ps) (4029*(64*t+l)) s

set_option maxRecDepth 20000 in
private theorem finalMark (s : MachineState) (i : Index) (ix : s.getReg .x28=W (i.val/3/128))
    (fb : s.getReg .x24=512) (one : s.getReg .x25=1) :
    let n:=nodeIndex i.val 15
    ∃ z,Straight s [.SRLI .x8 .x28 7,.SB .x8 .x25 (imm12 512)] z ∧ Kept s z ∧ z.getReg .x20=s.getReg .x20 ∧
      Wrote s z (512+n) 1 (fun _=>1) := by
  let n:=nodeIndex i.val 15
  let u:=alu s .x8 (W n)
  have a:=shiftR s .x8 .x28 7 (by decide)
  have ixBound : i.val<16777216:=i.isLt
  rw [ix,Machine.shr _ _ (by omega),show i.val/3/128/2^7=n by dsimp [n,nodeIndex,span];omega] at a
  have addr : u.getReg .x8+signExtend12 (imm12 512)=W (512+n):=
    (smallAddr u .x8 n 512 (aluGet _ _ _ (by decide)) (by decide)).trans (congrArg W (Nat.add_comm _ _))
  have value : u.getReg .x25=1:=(aluKeep _ _ _ _ (by decide)).trans one
  let w:=execInstrBr u (.SB .x8 .x25 (imm12 512))
  have limit : n<342:=by dsimp [n,nodeIndex,span];omega
  have valid : memoryArgumentsValid u (.SB .x8 .x25 (imm12 512))=true:=by
    change accessValid _ 1=true;rw [addr];apply Safe.valid;exact ⟨by change 512+n+1≤68719476736;omega,Nat.mod_one _⟩
  have c : Straight u [.SB .x8 .x25 (imm12 512)] w:=.one (by simp only [ordinaryStep,if_pos valid];rfl) rfl
  have kept (k : Reg) (a : k≠.x8) : w.getReg k=s.getReg k:=
    (show w.getReg k=u.getReg k by cases k <;> rfl).trans (aluKeep s .x8 _ k a.symm)
  refine ⟨w,a.append c,fun k h=>kept k (by intro e;subst k;contradiction),
    kept _ (by decide),?_⟩
  have store:=Machine.storedFlag u (512+n) (1 : Byte) (by omega)
  have equal : w.mem=(u.setByte (W (512+n)) 1).mem:=by simp only [w,execInstrBr,addr,value];rfl
  have eqv:=store.mem equal
  intro q h
  exact (eqv q h).trans (by rfl)

theorem recordRun (td : Trapdoor) (ps : Positions) (tree : Levels) (salt : SaltTape) (stored : Storage td tree salt) (batch : ps.card=128) (t l : Nat) (bt : t<2) (bl : l<64)
    (s : MachineState) (f : Frame td ps tree salt t l s) :
    ∃ z,Straight s (rowCode l) z ∧ Frame td ps tree salt t (l+1) z := by
  let r:=64*t+l
  let i:=recordIndex ps r
  have inside : r<ps.card:=by dsimp [r];omega
  obtain ⟨u,body,frame,keep,loc,bytes⟩:=fieldsRun td ps tree salt stored batch t l bt bl s f.sources f.table f.consts f.out f.cursor 17 le_rfl
  have carry : u.getReg .x28=W (i.val/3/128):=loc _ _ rfl
  obtain ⟨z,mark,kept,carryWord,wr⟩:=finalMark u i carry ((keep _ rfl).trans f.flagBase) ((keep _ rfl).trans f.one)
  have pres:=keep.trans kept
  have nodeLim : nodeIndex i.val 15<342:=by have h:=i.isLt;change i.val<16777216 at h;change i.val/49152<342;omega
  have away (q : Nat) (above : 1024≤q) (h : q<2^64) : byte z q=byte u q:=(wr q h).trans (if_neg (by omega))
  have ss:=frame.sources f.sources
  have ts:=frame.table f.table
  have cur (g : Good tree salt ps) : Cursor (tape tree salt ps) (4029*(64*t+(l+1))) z := by
    have eq : 4029*(64*t+l)+offsetAt 17=4029*(64*t+(l+1)):=by change 4029*(64*t+l)+4029=_;omega
    have bytes:=bytes g
    rw [eq] at bytes
    refine ⟨fun j hj=>?_,fun nz j hj=>by rw [carryWord];exact bytes.pending nz j hj⟩
    unfold outBit;rw [away _ (by unfold proofBase;omega) (by unfold completed proofBase at *;omega)];exact bytes.filled _ hj
  let a:=proofBase+8*((4029*(64*t+lead l))/64)
  have bump : ∃ w,Straight z (if l%4=3 then [.ADDI .x19 .x19 (imm12 (rowBytes l))] else []) w ∧ w.mem=z.mem ∧
      w.getReg .x19=W (proofBase+8*((4029*(64*t+lead (l+1)))/64)) ∧ ∀ r,r≠.x19 → w.getReg r=z.getReg r := by
    by_cases e:l%4=3
    · have step : rowBytes l<2048:=by unfold rowBytes lead;omega
      obtain ⟨add,mem,dest,other⟩:=addImm z .x19 a (rowBytes l) step (by decide) ((pres _ rfl).trans f.out)
      refine ⟨_,by rw [if_pos e];exact add,mem,dest.trans (congrArg W ?_),other⟩
      have sp (x : Nat) : (4029*(64*t+x))/64=4029*t+(4029*x)/64:=by omega
      dsimp [a];rw [sp,sp];unfold rowBytes lead
      rw [show (l+1)/4=l/4+1 by omega];generalize l/4=k
      have mono : (4029*(4*k))/64≤(4029*(4*k+4))/64:=Nat.div_le_div_right (by omega)
      rw [show 4*(k+1)=4*k+4 by ring];omega
    · refine ⟨z,by rw [if_neg e];exact .nil _,rfl,((pres _ rfl).trans f.out).trans (congrArg W ?_),fun _ _=>rfl⟩
      unfold lead;congr 3;omega
  obtain ⟨w,add,mem,dest,other⟩:=bump
  have cb : Agree (fixed t) w := by
    intro ix n h
    have ne : ix≠.x19:=by rintro rfl;cases h
    exact (other _ ne).trans (pres.fixed f.consts ix n h)
  have frameS : Sources td ps z := fun q lo hi=>(away q (by unfold tdBase at lo;omega) (by unfold Machine.valueBase at hi;omega)).trans (ss q lo hi)
  have frameT : TableMem z:=tableOfBytes ts (fun q lo hi=>away q (by unfold capBase tableBase at lo;omega) (by unfold capBase tableBase at hi;omega))
  have mk := markChanged inside (protectMarks frame f.flags) wr
  refine ⟨w,body.append (mark.append add),⟨cb,dest,(other .x9 (by decide)).trans ((pres _ rfl).trans f.count),
    (other .x24 (by decide)).trans ((pres _ rfl).trans f.flagBase),(other .x25 (by decide)).trans ((pres _ rfl).trans f.one),
    (other .x15 (by decide)).trans ((pres _ rfl).trans f.buffer),(Protect.ofMem mem).sources frameS,
    (Protect.ofMem mem).table frameT,protectMarks (Protect.ofMem mem) mk,fun g=>(cur g).mem mem (other _ (by decide))⟩⟩

theorem tileRun (td : Trapdoor) (ps : Positions) (tree : Levels) (salt : SaltTape) (stored : Storage td tree salt) (batch : ps.card=128) (t : Nat) (bt : t<2)
    (s : MachineState) (f : Frame td ps tree salt t 0 s) :
    ∃ z,Straight s tileCode z ∧ Frame td ps tree salt t 64 z := by
  have ind (l : Nat) (le : l≤64) : ∃ u,Straight s ((List.range l).flatMap rowCode) u ∧ Frame td ps tree salt t l u := by
    induction l with
    | zero=>exact ⟨s,.nil _,f⟩
    | succ l ih=>
      obtain ⟨u,pre,frame⟩:=ih (by omega)
      obtain ⟨z,last,done⟩:=recordRun td ps tree salt stored batch t l bt (by omega) u frame
      exact ⟨z,by simpa only [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil] using pre.append last,done⟩
  exact ind 64 le_rfl
end CommitGolfCandidate.S10
