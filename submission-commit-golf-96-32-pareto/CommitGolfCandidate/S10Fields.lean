import CommitGolfCandidate.S10Content
import CommitGolfCandidate.S10Emit
import CommitGolfCandidate.S10FieldFacts
import CommitGolfCandidate.S10Geometry
set_option Elab.async false
namespace CommitGolfCandidate.S10
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open CommitGolfCandidate.S4 (nodeIndex span childPos radix)
open Late (Levels SaltTape)
open Machine (W proofBase)

def temporary : Reg→Bool
  | .x6 | .x7 | .x8 | .x12 | .x14 | .x18 | .x20 | .x21 | .x22 | .x28=>true
  | _=>false
def Kept (s t : MachineState) := ∀ r,temporary r=false → t.getReg r=s.getReg r
theorem Kept.trans {s t u : MachineState} (h : Kept s t) (k : Kept t u) : Kept s u :=
  fun r n=>(k r n).trans (h r n)
theorem Kept.fixed {s t : MachineState} {b : Nat} (h : Kept s t) (ag : Agree (S10.fixed b) s) : Agree (S10.fixed b) t := by
  intro r n e
  have no : temporary r=false:=by cases r <;> first | rfl | simp [S10.fixed] at e
  exact (h r no).trans (ag _ _ e)
def marks (xs : List Index) (u : Nat) := xs.any fun i=>S4.nodeIndex i.val 15==u
def Marked (ps : Positions) (r : Nat) (s : MachineState) :=
  ∀ u<342,Machine.byte s (512+u)=if marks ((indices ps).take r) u then 8 else 0
theorem protectMarks {s t : MachineState} {ps : Positions} {r : Nat} (h : Protect s t) (m : Marked ps r s) : Marked ps r t :=
  fun u b=>(h _ (by omega) (Or.inl (by unfold proofBase;omega))).trans (m u b)
private theorem addrWrites : ∀ l : Fin 64,∀ q : Fin 17,((addressOps l q).map Op.dest).all temporary := by decide
theorem joinedRegs {s : MachineState} {tile i q : Nat} (f : Agree (fixed tile) s) (l : Agree (locals i q) s) :
    Agree (env tile i q) s := by
  intro r n h
  cases e:locals i q r with
  | none=>exact f r n (by simpa [env,e] using h)
  | some val=>exact l r n (by simpa [env,e] using h)

theorem fieldRun (td : Trapdoor) (ps : Positions) (tree : Levels) (salt : SaltTape) (stored : Storage td tree salt) (batch : ps.card=128) (t l q : Nat)
    (bt : t<2) (bl : l<64) (bq : q<17) (s : MachineState) (src : Sources td ps s) (table : TableMem s)
    (consts : Agree (fixed t) s) (states : Agree (locals (recordIndex ps (64*t+l)).val q) s)
    (out : s.getReg .x19=W (proofBase+8*((4026*(64*t+lead l))/64)))
    (cur : Good tree salt ps → Cursor (tape tree salt ps) (4026*(64*t+l)+offsetAt q) s) :
    ∃ z,Straight s (fieldCode l q) z ∧ Protect s z ∧ Kept s z ∧
      Agree (locals (recordIndex ps (64*t+l)).val (q+1)) z ∧
      (Good tree salt ps → Cursor (tape tree salt ps) (4026*(64*t+l)+offsetAt (q+1)) z) := by
  let r:=64*t+l;let i:=recordIndex ps r
  have bi : i.val<16777216:=i.isLt
  obtain ⟨ok,addr,form⟩:=allFacts bq bt bl bi
  obtain ⟨u,prep,mem,regs,stable⟩:=runAddress s (addressOps l q) (reads r i.val) (env t i.val q)
    (joinedRegs consts states) ok (memoryReads r (by dsimp [r];omega) batch src table)
  have saved : Kept s u:=by
    intro k no;apply stable
    intro inside
    have af:=addrWrites ⟨l,bl⟩ ⟨q,bq⟩
    have yes:=List.all_eq_true.mp af k inside
    rw [no] at yes;contradiction
  have noCarry : .x20∉(addressOps l q).map Op.dest := by
    exact (show ∀ a : Fin 64,∀ b : Fin 17,Reg.x20∉(addressOps a b).map Op.dest by decide) ⟨l,bl⟩ ⟨q,bq⟩
  have address := (regs .x12 _ addr).trans (congrArg W (sourceEq i q bq))
  let start:=4026*r
  let a:=targetAddr i q
  let off:=rowOff l+offsetAt q
  let o:=proofBase+8*((4026*(64*t+lead l))/64)
  have layout : start=64*((4026*(64*t+lead l))/64)+rowOff l ∧ rowOff l≤12160:=by
    dsimp [start,r];unfold rowOff lead;omega
  have size:=fieldWidthFacts q bq
  have bound:=targetBounds i q bq
  have br:r<128:=by dsimp [r];omega
  have field (m : MachineState) (keep : Protect u m) (j : Nat) (bj : j<(widthAt q+63)/64)
      (b : Nat) (bb : b<min 64 (widthAt q-64*j)) :
      (m.getMem (W (a+8*j))).getLsbD b=tape tree salt ps (start+offsetAt q+64*j+b) := by
    have read:=peerData td ps tree salt stored m (((Protect.ofMem mem).trans keep).sources src) i q bq j b bj bb
    have value:=tapeRecord tree salt ps batch r q (64*j+b) br bq (by omega)
    exact read.trans (by simpa only [start,Nat.add_assoc] using value.symm)
  obtain ⟨z,copy,away,scratch,next⟩:=emit u (tape tree salt ps) (start+offsetAt q) (widthAt q) a o off
    size.1 size.2.1 (by dsimp [start];omega) (by dsimp [off];omega)
    (by dsimp [off,o];omega) (by dsimp [off];omega)
    ⟨bound.2.2,by change a+8*((widthAt q+63)/64)≤68719476736;change tdBase≤a ∧ a+32≤7650414624 ∧ a%8=0 at bound;omega⟩
    address ((saved _ rfl).trans out) (Good tree salt ps) (fun g=>(cur g).mem mem (stable _ noCarry)) field
    (fun g m keep j bj b lo bb=>peerHigh td ps tree salt stored m (((Protect.ofMem mem).trans keep).sources src) i q bq j b bj lo bb
      (g.1 r br q bq))
  have kept : Kept u z:=by
    intro k no;apply scratch <;> intro e <;> subst k <;> contradiction
  refine ⟨z,by simpa only [fieldCode,off] using prep.append copy,(Protect.ofMem mem).trans away,saved.trans kept,?_,?_⟩
  · intro k n h
    have non : k≠.x6 ∧ k≠.x7 ∧ k≠.x20:=by
      cases k <;> first | decide | simp [locals] at h
    exact (scratch k non.1 non.2.1 non.2.2).trans (regs k n (form k n h))
  · intro g;simpa only [Nat.add_assoc,offsetAt] using next g

theorem fieldsRun (td : Trapdoor) (ps : Positions) (tree : Levels) (salt : SaltTape) (stored : Storage td tree salt) (batch : ps.card=128) (t l : Nat)
    (bt : t<2) (bl : l<64) (s : MachineState) (src : Sources td ps s) (table : TableMem s)
    (consts : Agree (fixed t) s) (out : s.getReg .x19=W (proofBase+8*((4026*(64*t+lead l))/64)))
    (cur : Good tree salt ps → Cursor (tape tree salt ps) (4026*(64*t+l)) s) (q : Nat) (bound : q≤17) :
    ∃ z,Straight s ((List.range q).flatMap (fieldCode l)) z ∧ Protect s z ∧ Kept s z ∧
      Agree (locals (recordIndex ps (64*t+l)).val q) z ∧
      (Good tree salt ps → Cursor (tape tree salt ps) (4026*(64*t+l)+offsetAt q) z) := by
  induction q with
  | zero=>
    refine ⟨s,.nil _,Protect.ofMem rfl,fun _ _=>rfl,?_,cur⟩
    intro r n h;cases r <;> simp [locals] at h
  | succ q ih=>
    obtain ⟨u,pre,frame,keep,dyn,ptr⟩:=ih (by omega)
    obtain ⟨z,last,away,stable,ag,next⟩:=fieldRun td ps tree salt stored batch t l q bt bl (by omega) u (frame.sources src)
      (frame.table table) (keep.fixed consts) dyn ((keep _ rfl).trans out) ptr
    rw [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact ⟨z,pre.append last,frame.trans away,keep.trans stable,ag,next⟩
end CommitGolfCandidate.S10
