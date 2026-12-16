import CommitGolfCandidate.D2StreamROM
import CommitGolfCandidate.D2Ghost
import CommitGolfCandidate.RungAPointers
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
namespace CommitGolfCandidate.RungD.Stream
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Chained (Height Output)
open S5Machine (pcAt count srcAddr dstAddr KnownRegs)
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
theorem enter (o : Oracle) (l : Layer) (s : MachineState) (ip:s.pc=pcAt (entry l)) (mode:Mode s) :
    ∃ u,Run o s u (header l).length (header l).length 0 ∧ u.pc=pcAt (loop l) ∧ u.mem=s.mem ∧ LaneRegs (height l) 0 u := by
  obtain ⟨legal,enc,pc,mode',len,kind,src,dst,mask,lim,str,tags⟩:=headers l
  obtain ⟨go,ip',mem⟩:=linear o s _ _ ip legal enc
  have initial:S5Machine.Agrees inputRegs s:=by intro q x e;cases q <;> simp only [inputRegs,Option.some.injEq,reduceCtorEq] at e <;> subst x <;> first | rfl | exact mode.compress | exact mode.length | exact mode.kind
  have reg:=S5Machine.known_header (header l) inputRegs s (List.all_eq_true.mp legal) initial
  exact ⟨_,go,ip'.trans (congrArg pcAt pc),mem,⟨⟨reg _ _ mode',reg _ _ len,reg _ _ kind⟩,reg _ _ src,reg _ _ dst,
    reg _ _ mask,fun j c=>reg _ _ (tags j c),reg _ _ lim,fun h=>reg _ _ (str h)⟩⟩
theorem State.same {o base salt d p s t} (z:State o base salt d p s) (eqm:t.mem=s.mem) : State o base salt d p t := by
  obtain ⟨g,tag,v,done_,fresh,f⟩:=z.witness;exact ⟨⟨g,tag,v,done_,fresh,f.mem eqm⟩⟩
private theorem tagDifferent : ∀ j:Fin 16,tagReg j≠.x20 ∧ tagReg j≠.x21 ∧ tagReg j≠.x22 := by decide
theorem bump (o : Oracle) (l : Layer) (b : Nat) (s : MachineState) (more:b<count (height l)/42)
    (pc:s.pc=pcAt (latch l-(closeOps l).length)) (z:LaneRegs (height l) b s) :
    ∃ u,Run o s u (closeOps l).length (closeOps l).length 0 ∧ u.pc=pcAt (latch l) ∧ u.mem=s.mem ∧ LaneRegs (height l) (b+1) u := by
  let d:=height l
  obtain ⟨go,atEnd,mem⟩:=linear o s _ (closeOps l) pc (by cases l;rename_i v _;by_cases h:v<5 <;> simp [closeOps,h] <;> decide) (allSites l).1
  let t:=(closeOps l).foldl execInstrBr s
  have bnd:(closeOps l).length≤latch l:=(show ∀ k:Layer,(closeOps k).length≤latch k by decide) l
  by_cases fast:l.val<5
  · have hd:d.val<13:=by dsimp [d,height];omega
    have keep (q : Reg) (j:q≠.x21) (k:q≠.x22) : t.getReg q=s.getReg q:=by
      simp only [t,closeOps,if_pos fast,List.foldl_cons,List.foldl_nil,execInstrBr,MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ j.symm,MachineState.getReg_setReg_ne _ _ _ _ k.symm]
    refine ⟨t,go,atEnd.trans (congrArg pcAt (by omega)),mem,
      ⟨⟨(keep _ (by decide) (by decide)).trans z.compress,(keep _ (by decide) (by decide)).trans z.length,
        (keep _ (by decide) (by decide)).trans z.kind⟩,?_,?_,(keep _ (by decide) (by decide)).trans z.mask,?_,
        (keep _ (by decide) (by decide)).trans z.limit,fun h=>(keep _ (by decide) (by decide)).trans (z.stride h)⟩⟩
    · simp only [t,closeOps,if_pos fast,List.foldl_cons,List.foldl_nil,execInstrBr,MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x22≠.x21),MachineState.getReg_setReg_eq (by decide : Reg.x21≠.x0)]
      rw [z.src,z.stride hd,show (4032:Word)=W 4032 from rfl,←BitVec.ofNat_add]
      apply congrArg W;unfold srcAddr S5Machine.rowAddress;omega
    · simp only [t,closeOps,if_pos fast,List.foldl_cons,List.foldl_nil,execInstrBr,MachineState.getReg_setPC,
        MachineState.getReg_setReg_eq (by decide : Reg.x22≠.x0),MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x21≠.x22)]
      rw [z.dst,show signExtend12 2016=W 2016 by decide,←BitVec.ofNat_add]
      apply congrArg W;rw [dst_floor,dst_floor];unfold floorAt;omega
    · intro j bj;obtain ⟨_,c,e⟩:=tagDifferent j;exact (keep _ c e).trans (z.tag j bj)
  · have keep (q : Reg) (j:q≠.x21) (k:q≠.x22) : t.getReg q=s.getReg q:=by
      simp only [t,closeOps,if_neg fast,List.foldl_cons,List.foldl_nil,execInstrBr,MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ j.symm,MachineState.getReg_setReg_ne _ _ _ _ k.symm]
    refine ⟨t,go,atEnd.trans (congrArg pcAt (by omega)),mem,
      ⟨⟨(keep _ (by decide) (by decide)).trans z.compress,(keep _ (by decide) (by decide)).trans z.length,
        (keep _ (by decide) (by decide)).trans z.kind⟩,?_,?_,(keep _ (by decide) (by decide)).trans z.mask,?_,
        (keep _ (by decide) (by decide)).trans z.limit,fun h=>False.elim (by dsimp [d,height] at h;omega)⟩⟩
    · simp only [t,closeOps,if_neg fast,List.foldl_cons,List.foldl_nil,execInstrBr,MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x22≠.x21),MachineState.getReg_setReg_eq (by decide : Reg.x21≠.x0)]
      rw [z.src,show signExtend12 2016=W 2016 by decide,BitVec.add_assoc,←BitVec.ofNat_add,←BitVec.ofNat_add]
      apply congrArg W;unfold srcAddr S5Machine.rowAddress;omega
    · simp only [t,closeOps,if_neg fast,List.foldl_cons,List.foldl_nil,execInstrBr,MachineState.getReg_setPC,
        MachineState.getReg_setReg_eq (by decide : Reg.x22≠.x0),MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x21≠.x22)]
      rw [z.dst,show signExtend12 2016=W 2016 by decide,←BitVec.ofNat_add]
      apply congrArg W;rw [dst_floor,dst_floor];unfold floorAt;omega
    · intro j bj;obtain ⟨_,c,e⟩:=tagDifferent j;exact (keep _ c e).trans (z.tag j bj)

theorem branch (o : Oracle) (l : Layer) (b : Nat) (s : MachineState) (limit:b≤count (height l)/42)
    (pc:s.pc=pcAt (latch l)) (z:LaneRegs (height l) b s) :
    let more:=decide (b<count (height l)/42)
    let k:=if l.val<4 then 1 else (if more then 2 else 1)
    ∃ u,Run o s u k k 0 ∧ u.pc=pcAt (if more then loop l else origin l true) ∧ u.mem=s.mem ∧ LaneRegs (height l) b u := by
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
  have pg:=(allSites l).2.1;unfold PtrGate at pg
  by_cases sh:l.val<4
  · rw [if_pos sh] at pg;obtain ⟨small,word,back⟩:=pg
    have found:=S5Machine.decoded_site small word s pc
    by_cases e:b<count (height l)/42
    · have ne:(s.getReg .x21 != s.getReg .x20)=true:=bne_iff_ne.mpr (ptrNe e)
      have step:ordinaryStep s (.base (.BNE .x21 .x20 (S5Machine.disp13 (latch l) (loop l))))=some (s.setPC (pcAt (loop l))):=by
        change some (if s.getReg .x21 != s.getReg .x20 then s.setPC (s.pc+signExtend13 _) else _)=_
        rw [ne,if_pos (rfl : true=true),pc,back]
      simp only [more,e,decide_true,k,if_pos sh,ite_true]
      exact ⟨_,S5Machine.runs_step found step,rfl,rfl,z.stable (fun _ _ _ _=>rfl)⟩
    · have eq:s.getReg .x21=s.getReg .x20:=ptrEq e
      have nne:(s.getReg .x21 != s.getReg .x20)=false:=bne_eq_false_iff_eq.mpr eq
      have step:ordinaryStep s (.base (.BNE .x21 .x20 (S5Machine.disp13 (latch l) (loop l))))=some (s.setPC (pcAt (latch l+1))):=by
        change some (if s.getReg .x21 != s.getReg .x20 then _ else s.setPC (s.pc+4))=_
        rw [nne,if_neg (by decide : ¬false=true),pc,S5Machine.pc_succ]
      simp only [more,e,decide_false,k,if_pos sh,Bool.false_eq_true,ite_false,origin,gateWidth]
      exact ⟨_,S5Machine.runs_step found step,rfl,rfl,z.stable (fun _ _ _ _=>rfl)⟩
  · rw [if_neg sh] at pg;obtain ⟨small,beq,jal,back⟩:=pg
    have found:=S5Machine.decoded_site (by omega : latch l<183171) beq s pc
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
      simp only [more,e,decide_true,k,if_neg sh,ite_true]
      exact ⟨_,S5Machine.runs_comp (S5Machine.runs_step found st1) (S5Machine.runs_step f2 st2),rfl,rfl,z.stable (fun _ _ _ _=>rfl)⟩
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
      simp only [more,e,decide_false,k,if_neg sh,Bool.false_eq_true,ite_false,origin,gateWidth]
      exact ⟨_,S5Machine.runs_step found st1,rfl,rfl,z.stable (fun _ _ _ _=>rfl)⟩
end CommitGolfCandidate.RungD.Stream
