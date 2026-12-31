import CommitGolfCandidate.D2StreamROM
import CommitGolfCandidate.D2Ghost
import CommitGolfCandidate.RungAPointers
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
namespace CommitGolfCandidate.RungD.Stream
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Chained (Height Output)
open S5Machine (pcAt count srcAddr dstAddr KnownRegs tagWord)
open S4.Machine (W)
theorem linear (o : Oracle) (s : MachineState) (p : Nat) (ops : List Instr) (ip:s.pc=pcAt p)
    (simple:ops.all S5Machine.setupOp=true) (enc:R4.listed p ops) :
    let t:=ops.foldl execInstrBr s
    Run o s t ops.length ops.length 0 ∧ t.pc=pcAt (p+ops.length) ∧ t.mem=s.mem := by
  have legal:=List.all_eq_true.mp simple
  obtain ⟨m,pc⟩:=S5Machine.header_properties ops s legal
  refine ⟨S5Machine.runs_pure (fun fuel=>S5Machine.execute_linear .commit true ops p s fuel ip
    (fun op h=>S5Machine.header_straight _ (legal op h)) (fun i hi=>R4.listHere enc _ hi)),?_,m⟩
  rw [pc,ip,pcAt,pcAt,←BitVec.ofNat_add];apply congrArg (BitVec.ofNat 64);omega
structure CarryOut (d : Height) (s : MachineState) : Prop where
  tag0 : s.getReg .x29=tagWord d ⟨0,by decide⟩
  mask : s.getReg .x30=S5Machine.heldMask d
  src : s.getReg .x21=W (srcAddr d (42*(count d/42))+2048)
  dst : s.getReg .x22=W (dstAddr d (42*(count d/42)))

theorem enter (o : Oracle) (l : Layer) (s : MachineState) (ip:s.pc=pcAt (headerStart l)) (mode:Mode s)
    (x27:l.val≠0 → s.getReg .x27=4032) (x24:s.getReg .x24=W 7650410528)
    (carry:l.val≠0 → CarryOut (prevHeight l) s)
    (cursors:l.val=0 → s.getReg .x10=5364519328 ∧ s.getReg .x12=5366616480) :
    ∃ u,Run o s u (header l).length (header l).length 0 ∧ u.pc=pcAt (headerStart l+(header l).length) ∧ u.mem=s.mem ∧
      LaneRegs (height l) 0 u ∧
      ∀ q : KnownRegs,S5Machine.Agrees q s → S5Machine.Agrees ((header l).foldl S5Machine.knownStep q) u := by
  obtain ⟨legal,enc,pc,mode',len,kind,src,dst,mask,lim,str,scr,tags⟩:=headers l
  obtain ⟨go,ip',mem⟩:=linear o s _ _ ip legal enc
  have initial:S5Machine.Agrees (inputRegsL l) s:=by
    by_cases z:l.val=0
    · rw [inputRegsL,if_pos z]
      obtain ⟨x10,x12⟩:=cursors z
      intro q x e;cases q <;> simp only [firstRegs,scratchRegs,inputRegs,Option.some.injEq,reduceCtorEq] at e <;> subst x <;>
        first | rfl | exact mode.compress | exact mode.length | exact mode.kind | exact x24 | exact x10 | exact x12
    · rw [inputRegsL,if_neg z]
      have c:=carry z
      intro q x e;cases q <;> simp only [carryRegs,strideRegs,scratchRegs,inputRegs,Option.some.injEq,reduceCtorEq] at e <;> subst x <;> first | rfl | exact c.tag0 | exact c.mask | exact c.src | exact c.dst | exact mode.compress | exact mode.length | exact mode.kind | exact x27 z | exact x24
  have reg:=S5Machine.known_header (header l) (inputRegsL l) s (List.all_eq_true.mp legal) initial
  have dest : ((header l).foldl execInstrBr s).getReg .x22 =
      W (dstAddr (height l) (42*0)+dstBias (ahead (height l) 0)) := by
    rw [show dstBias (ahead (height l) 0)=0 by simp [ahead,bankIndex_zero,oddBank,dstBias],Nat.add_zero]
    exact reg _ _ dst
  exact ⟨_,go,ip',mem,⟨⟨reg _ _ mode',reg _ _ len,reg _ _ kind⟩,reg _ _ src,dest,
    reg _ _ mask,fun j c=>reg _ _ (tags j c),reg _ _ lim,reg _ _ str,reg _ _ scr⟩,
    fun q agree=>S5Machine.known_header (header l) q s (List.all_eq_true.mp legal) agree⟩
theorem State.same {o base salt d p s t} (z:State o base salt d p s) (eqm:t.mem=s.mem) : State o base salt d p t := by
  obtain ⟨g,tag,v,done_,fresh,f⟩:=z.witness;exact ⟨⟨g,tag,v,done_,fresh,f.mem eqm⟩⟩
private theorem tagDifferent : ∀ j:Fin 16,tagReg j≠.x20 ∧ tagReg j≠.x21 ∧ tagReg j≠.x22 := by decide
private theorem rotationSimple : ∀ a b:Bool, (closeOps a b).all S5Machine.setupOp=true := by
  decide
private theorem rotationKeep (a b : Bool) (s : MachineState) (q : Reg) (j:q≠.x21) (k:q≠.x22) :
    ((closeOps a b).foldl execInstrBr s).getReg q = s.getReg q := by
  cases a <;> cases b <;>
    simp only [closeOps,↓reduceIte,ite_true,Bool.false_eq_true,ite_false,List.foldl_cons,List.foldl_nil,
      execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ j.symm,
      MachineState.getReg_setReg_ne _ _ _ _ k.symm]
private theorem rotationSource (a b : Bool) (s : MachineState) :
    ((closeOps a b).foldl execInstrBr s).getReg .x21 = s.getReg .x21+s.getReg .x27 := by
  cases a <;> cases b <;>
    simp only [closeOps,↓reduceIte,ite_true,Bool.false_eq_true,ite_false,List.foldl_cons,List.foldl_nil,execInstrBr,MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x22 ≠ .x21),
      MachineState.getReg_setReg_eq (by decide : Reg.x21 ≠ .x0)]
private theorem rotationDest (a b : Bool) (s : MachineState) (x : Nat)
    (dest : s.getReg .x22=W (x+dstBias a)) (stride : s.getReg .x27=4032)
    (ok : a=true → b=false) :
    ((closeOps a b).foldl execInstrBr s).getReg .x22 = W (x+2016+dstBias b) := by
  cases a with
  | false =>
    cases b with
    | false =>
      change s.getReg .x22+signExtend12 2016=W (x+2016)
      rw [dest,show signExtend12 2016=W 2016 by decide]
      exact (BitVec.ofNat_add ..).symm
    | true =>
      change s.getReg .x22+s.getReg .x27=W (x+2016+2016)
      rw [dest,stride]
      exact (BitVec.ofNat_add (n:=64) (x+0) 4032).symm.trans
        (congrArg W (show x+0+4032=x+2016+2016 by omega))
  | true =>
    have hb:=ok rfl
    subst b
    exact dest

theorem bump (o : Oracle) (l : Layer) (b : Nat) (s : MachineState) (more:b<count (height l)/42)
    (pc:s.pc=pcAt (bankStart l b + bankWords l)) (z:LaneRegs (height l) b s) :
    let ops:=rotateBank (height l) b
    ∃ u,Run o s u ops.length ops.length 0 ∧ u.pc=pcAt (afterBump l (b+1)) ∧ u.mem=s.mem ∧
      LaneRegs (height l) (b+1) u := by
  intro ops
  have facts : ShiftSites l b := shiftSites l ⟨b,more⟩
  obtain ⟨valid,enc,atEnd⟩:=facts
  obtain ⟨go,pos,mem⟩:=linear o s _ ops pc (rotationSimple (ahead (height l) b) (ahead (height l) (b+1))) enc
  let t:=ops.foldl execInstrBr s
  have keep (q : Reg) (j:q≠.x21) (k:q≠.x22) : t.getReg q=s.getReg q:=
    rotationKeep (ahead (height l) b) (ahead (height l) (b+1)) s q j k
  refine ⟨t,go,pos.trans (congrArg pcAt atEnd),mem,
    ⟨⟨(keep _ (by decide) (by decide)).trans z.compress,(keep _ (by decide) (by decide)).trans z.length,
      (keep _ (by decide) (by decide)).trans z.kind⟩,?_,?_,(keep _ (by decide) (by decide)).trans z.mask,?_,
      (keep _ (by decide) (by decide)).trans z.limit,(keep _ (by decide) (by decide)).trans z.stride,
      (keep _ (by decide) (by decide)).trans z.scratch⟩⟩
  · have src : t.getReg .x21 = s.getReg .x21+s.getReg .x27:=
      rotationSource (ahead (height l) b) (ahead (height l) (b+1)) s
    rw [src,z.src,z.stride,show (4032:Word)=W 4032 from rfl,←BitVec.ofNat_add]
    apply congrArg W;unfold srcAddr S5Machine.rowAddress;omega
  · have inc : dstAddr (height l) (42*(b+1)) = dstAddr (height l) (42*b)+2016 := by
      rw [dst_floor,dst_floor];unfold floorAt;omega
    rw [inc]
    exact rotationDest (ahead (height l) b) (ahead (height l) (b+1)) s _ z.dst z.stride valid
  · intro j bj;obtain ⟨_,c,e⟩:=tagDifferent j;exact (keep _ c e).trans (z.tag j bj)

theorem branch (o : Oracle) (l : Layer) (b : Nat) (s : MachineState) (limit:b≤count (height l)/42)
    (pc:s.pc=pcAt (latch l)) (z:LaneRegs (height l) b s) :
    let more:=decide (b<count (height l)/42)
    let k:=if more then 2 else 1
    ∃ u,Run o s u k k 0 ∧ u.pc=pcAt (if more then loop l else latch l+2) ∧ u.mem=s.mem ∧ LaneRegs (height l) b u ∧
      ∀ q,u.getReg q=s.getReg q := by
  intro more k
  have c2:42*(count (height l)/42)<count (height l):=by
    have rem:0<count (height l)%42:=by have h:=(shape l).2.1;simpa [validLanes] using h
    have dm:=Nat.div_add_mod (count (height l)) 42;omega
  have ptrNe : b<count (height l)/42 → s.getReg .x21≠s.getReg .x20 := by
    intro lt eq
    rw [z.src,z.limit] at eq
    have v:=congrArg BitVec.toNat eq
    have c1:42*b<count (height l):=by omega
    have b1:srcAddr (height l) (42*b)+2048<2^64:=by
      have bf:=(S5Machine.buffers c1).1;change srcAddr (height l) (42*b)+96≤2^36 at bf;omega
    have b2:srcAddr (height l) (42*(count (height l)/42))+2048<2^64:=by
      have bf:=(S5Machine.buffers c2).1;change srcAddr (height l) (42*(count (height l)/42))+96≤2^36 at bf;omega
    unfold W at v
    rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt b1,Nat.mod_eq_of_lt b2] at v
    unfold srcAddr S5Machine.rowAddress at v;omega
  have ptrEq : ¬b<count (height l)/42 → s.getReg .x21=s.getReg .x20 := by
    intro ge;have eqb:b=count (height l)/42:=by omega
    rw [z.src,z.limit,eqb]
  obtain ⟨small,beq,jal,back⟩:=gates l
  have found:=S5Machine.decoded_site (by omega : latch l<261754) beq s pc
  by_cases e:b<count (height l)/42
  · have ne:s.getReg .x21≠s.getReg .x20:=ptrNe e
    have beqF:(s.getReg .x21==s.getReg .x20)=false:=beq_eq_false_iff_ne.mpr ne
    let t:=s.setPC (pcAt (latch l+1))
    have st1:ordinaryStep s (.base (.BEQ .x21 .x20 8))=some t:=by
      change some (if s.getReg .x21==s.getReg .x20 then _ else s.setPC (s.pc+4))=_
      rw [beqF,if_neg (by decide : ¬false=true),pc,S5Machine.pc_succ]
    have f2:=S5Machine.decoded_site small jal t rfl
    have st2:ordinaryStep t (.base (.JAL .x0 (S5Machine.disp21 (latch l+1) (loop l))))=some (s.setPC (pcAt (loop l))):=by
      change some (s.setPC (pcAt (latch l+1)+signExtend21 _))=_;rw [back]
    simp only [more,e,decide_true,k,ite_true]
    exact ⟨_,S5Machine.runs_comp (S5Machine.runs_step found st1) (S5Machine.runs_step f2 st2),rfl,rfl,z.stable (fun _ _ _ _=>rfl),fun _=>rfl⟩
  · have eq:s.getReg .x21=s.getReg .x20:=ptrEq e
    have beqT:(s.getReg .x21==s.getReg .x20)=true:=beq_iff_eq.mpr eq
    have st1:ordinaryStep s (.base (.BEQ .x21 .x20 8))=some (s.setPC (pcAt (latch l+2))):=by
      change some (if s.getReg .x21==s.getReg .x20 then s.setPC (s.pc+signExtend13 8) else _)=_
      rw [beqT,if_pos (rfl : true=true),pc]
      apply congrArg (some ∘ s.setPC)
      unfold pcAt
      change BitVec.ofNat 64 _+BitVec.ofNat 64 8=_
      rw [←BitVec.ofNat_add]
      apply congrArg (BitVec.ofNat 64)
      omega
    simp only [more,e,decide_false,k,Bool.false_eq_true,ite_false]
    exact ⟨_,S5Machine.runs_step found st1,rfl,rfl,z.stable (fun _ _ _ _=>rfl),fun _=>rfl⟩
def edgeCost (l : Layer) (b : Nat) :=
  if boundary l b then (if b<count (height l)/42 then 2 else 1) else 0
def nextBank (l : Layer) (b : Nat) :=
  if b<count (height l)/42 then bankStart l b else latch l+2

theorem edge (o : Oracle) (l : Layer) (b : Nat) (s : MachineState) (limit:b≤count (height l)/42)
    (pc:s.pc=pcAt (afterBump l b)) (z:LaneRegs (height l) b s) :
    ∃ u,Run o s u (edgeCost l b) (edgeCost l b) 0 ∧ u.pc=pcAt (nextBank l b) ∧
      u.mem=s.mem ∧ LaneRegs (height l) b u := by
  by_cases wrap : boundary l b
  · rw [afterBump,if_pos wrap] at pc
    obtain ⟨u,path,pos,mem,regs,_⟩:=branch o l b s limit pc z
    simp only [decide_eq_true_eq] at path pos
    rw [edgeCost,if_pos wrap,nextBank,atBoundary wrap]
    exact ⟨u,path,pos,mem,regs⟩
  · have ne : b ≠ count (height l)/42 := by
      intro eq;subst b;exact wrap (bankEndPhase l)
    rw [afterBump,if_neg wrap] at pc
    rw [edgeCost,if_neg wrap,nextBank,if_pos (lt_of_le_of_ne limit ne)]
    exact ⟨s,S5Machine.runs_id .commit true o s,pc,rfl,z⟩

end CommitGolfCandidate.RungD.Stream
