import CommitGolfCandidate.D2StreamROM
import CommitGolfCandidate.D2Ghost
import CommitGolfCandidate.RungAPointers
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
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
  obtain ⟨legal,enc,pc,mode',len,kind,src,dst,mask,count,tags⟩:=headers l
  obtain ⟨go,ip',mem⟩:=linear o s _ _ ip legal enc
  have initial:S5Machine.Agrees inputRegs s:=by intro q x e;cases q <;> simp only [inputRegs,Option.some.injEq,reduceCtorEq] at e <;> subst x <;> first | rfl | exact mode.compress | exact mode.length | exact mode.kind
  have reg:=S5Machine.known_header (header l) inputRegs s (List.all_eq_true.mp legal) initial
  exact ⟨_,go,ip'.trans (congrArg pcAt pc),mem,⟨⟨reg _ _ mode',reg _ _ len,reg _ _ kind⟩,reg _ _ src,reg _ _ dst,
    reg _ _ mask,fun j c=>reg _ _ (tags j c),reg _ _ count⟩⟩
theorem State.same {o base salt d p s t} (z:State o base salt d p s) (eqm:t.mem=s.mem) : State o base salt d p t := by
  obtain ⟨g,tag,v,done_,fresh,f⟩:=z.witness;exact ⟨⟨g,tag,v,done_,fresh,f.mem eqm⟩⟩
private theorem subOne (n : Nat) (pos:0<n) : W n+signExtend12 4095=W (n-1) := by
  rw [show signExtend12 4095= -W 1 by decide,←BitVec.sub_eq_add_neg,show n=(n-1)+1 by omega]
  unfold W;rw [BitVec.ofNat_add,BitVec.add_sub_cancel];congr 1
private theorem tagDifferent : ∀ j:Fin 16,tagReg j≠.x20 ∧ tagReg j≠.x21 ∧ tagReg j≠.x22 := by decide
theorem bump (o : Oracle) (l : Layer) (b : Nat) (s : MachineState) (more:b<count (height l)/20)
    (pc:s.pc=pcAt (latch l-3)) (z:LaneRegs (height l) b s) :
    ∃ u,Run o s u 3 3 0 ∧ u.pc=pcAt (latch l) ∧ u.mem=s.mem ∧ LaneRegs (height l) (b+1) u := by
  let d:=height l
  obtain ⟨go,atEnd,mem⟩:=linear o s _ closeOps pc (by decide) (allSites l).1
  let t:=closeOps.foldl execInstrBr s
  have bnd:3≤latch l:=(show ∀ k:Layer,3≤latch k by decide) l
  have keep (q : Reg) (h:q≠.x20) (j:q≠.x21) (k:q≠.x22) : t.getReg q=s.getReg q:=by
    simp only [t,closeOps,List.foldl_cons,List.foldl_nil,execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ h.symm,
      MachineState.getReg_setReg_ne _ _ _ _ j.symm,MachineState.getReg_setReg_ne _ _ _ _ k.symm]
  refine ⟨t,go,atEnd.trans (congrArg pcAt (by change latch l-3+3=_;omega)),mem,
    ⟨⟨(keep _ (by decide) (by decide) (by decide)).trans z.compress,(keep _ (by decide) (by decide) (by decide)).trans z.length,
      (keep _ (by decide) (by decide) (by decide)).trans z.kind⟩,?_,?_,(keep _ (by decide) (by decide) (by decide)).trans z.mask,?_,?_⟩⟩
  · change s.getReg .x21+signExtend12 1920=_
    rw [z.src,show signExtend12 1920=W 1920 by decide,←BitVec.ofNat_add]
    apply congrArg W;unfold srcAddr S5Machine.rowAddress;omega
  · change s.getReg .x22+signExtend12 960=_
    rw [z.dst,show signExtend12 960=W 960 by decide,←BitVec.ofNat_add]
    apply congrArg W;rw [dst_floor,dst_floor];unfold floorAt;omega
  · intro j b;obtain ⟨a,c,d⟩:=tagDifferent j;exact (keep _ a c d).trans (z.tag j b)
  · change s.getReg .x20+signExtend12 4095=_
    rw [z.count,subOne _ (by omega)];apply congrArg W;omega
/-- The layer latch: `BNE x20,x0,<loop>` (one instruction while tiles remain); after the last tile it falls through
to a jump to the tail. -/
theorem branch (o : Oracle) (l : Layer) (b : Nat) (s : MachineState) (limit:b≤count (height l)/20)
    (pc:s.pc=pcAt (latch l)) (z:LaneRegs (height l) b s) :
    let more:=decide (b<count (height l)/20)
    let k:=if more then 1 else 2
    ∃ u,Run o s u k k 0 ∧ u.pc=pcAt (if more then loop l else latch l+2) ∧ u.mem=s.mem ∧ LaneRegs (height l) b u := by
  intro more k;let d:=height l
  have eq:(s.getReg .x20 !=0)=more:=by
    rw [z.count];by_cases e:b<count d/20
    · have size:count d≤16777216:=S5Machine.level_count_le _
      have ne:W (count d/20-b)≠0:=by intro v;have a:=congrArg BitVec.toNat v;change (count d/20-b)%2^64=0 at a;omega
      simpa [more,d,e] using (show (W (count d/20-b)!=0)=true from bne_iff_ne.mpr ne)
    · have zero:count d/20-b=0:=by omega
      change (W (count d/20-b)!=0)=decide (b<count d/20);rw [zero,decide_eq_false e];rfl
  have ip:s.pc=pcAt (S5Machine.gatePos false (latch l+1)):=by simpa [S5Machine.gatePos] using pc
  obtain ⟨gate,small,jal,land⟩:=(allSites l).2.1
  have run:=S5Machine.gate_run false more _ _ s o ip gate eq
  cases m:more
  · simp only [S5Machine.gateWords,S5Machine.gatePC,k,m,Bool.and_false,ite_false,Bool.false_eq_true] at run ⊢
    let t:=s.setPC (pcAt (latch l+1))
    have found:=S5Machine.decoded_site (pc:=latch l+1) small jal t rfl
    have step : ordinaryStep t (.base (.JAL .x0 (S5Machine.disp21 (latch l+1) (latch l+2))))=some (s.setPC (pcAt (latch l+2))) := by
      change some (s.setPC (pcAt (latch l+1)+signExtend21 (S5Machine.disp21 (latch l+1) (latch l+2))))=_
      rw [land]
    exact ⟨_,S5Machine.runs_comp run (S5Machine.runs_step found step),rfl,rfl,z.stable (fun _ _ _ _=>rfl)⟩
  · simp only [S5Machine.gateWords,S5Machine.gatePC,k,m,Bool.and_true,Bool.and_false,ite_true,ite_false,Bool.false_eq_true] at run ⊢
    exact ⟨_,run,rfl,rfl,z.stable (fun _ _ _ _=>rfl)⟩
end CommitGolfCandidate.RungD.Stream
