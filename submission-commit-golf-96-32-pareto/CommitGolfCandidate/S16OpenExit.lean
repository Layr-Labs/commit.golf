import CommitGolfCandidate.S16CapLoop
import CommitGolfCandidate.S16Start
namespace CommitGolfCandidate.S16.Open
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 RungA
open S4.Machine (W proofBase)
open Late (pcAt)
open R4b (alu aluGet aluKeep NRegs Agree)
set_option Elab.async false
set_option maxHeartbeats 350000
attribute [local irreducible] readBuffer RungA.DetRun execute
structure Halt (s : MachineState) (p : Proof) : Prop where
  stop : ∀ fuel,execute image (fuel+1) s true=pure ⟨.success,s,1,0⟩
  bytes : ∀ n calls,Late.submission.readProof ⟨.success,s,n,calls⟩=p
  succeeded : ∀ n calls,Late.submission.openingSucceeded ⟨.success,s,n,calls⟩=true

theorem successOfLength (s : MachineState) (n c q : Nat) (len:s.getReg .x11=W n) (bound:n≤17179869184) :
    Late.submission.openingSucceeded ⟨.success,s,c,q⟩=true := by
  have raw : (s.getReg .x11).toNat=n:=by rw [len,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  change true && decide ((s.getReg .x11).toNat≤17179869184)=true;rw [raw,decide_eq_true bound];rfl

private theorem haltAt (p : Nat) (s : MachineState) (bytes : Proof) (lim:p<1570) (enc:S4.Machine.stands .opening p .ECALL=true)
    (pc:s.pc=pcAt p) (sel:s.getReg .x5=1) (ok:s.getReg .x10=0) (size:s.getReg .x11=W bytes.length)
    (small:bytes.length≤17179869184) (content:S4.Open.Contains s proofBase bytes) : Halt s bytes := by
  constructor
  · intro fuel;have stop:=S4.Machine.stop (c:=.opening) lim pc (S4.Machine.stood enc) sel fuel true
    simpa only [ok,ite_true] using stop
  · intro n calls;exact S4.Open.reportBytes s bytes n size small content
  · intro n q;exact successOfLength _ _ _ _ size small

def endOps : List Op := [.sub .x11 .x19 .x18,.pos .x5 .x0 1,.pos .x10 .x0 0]
def endRegs (n : Nat) : NRegs | .x0=>some 0 | .x19=>some (proofBase+n) | .x18=>some proofBase | _=>none
private theorem endFacts (n : Nat) : okList (endRegs n) endOps ∧ (finalRegs (endRegs n) endOps .x11)=some n ∧
    (finalRegs (endRegs n) endOps .x5)=some 1 ∧ (finalRegs (endRegs n) endOps .x10)=some 0 := by
  simp [endOps,endRegs,okList,Op.ok,Op.inputs,Op.put,Op.dst,Op.val,finalRegs,R4b.number] <;> omega

theorem finish (o : Oracle) (b : Bool) (s : MachineState) (p : Proof) (pc:s.pc=pcAt (if b then 964 else 1566))
    (base:s.getReg .x18=W proofBase) (dst:s.getReg .x19=W (proofBase+p.length)) (content:S4.Open.Contains s proofBase p) (lim:p.length≤17179869184) :
    ∃ t,RungA.DetRun o image s 3 t 3 0 ∧ Halt t p := by
  let loc:=if b then 964 else 1566
  have site:Site loc endOps 3 3:=by cases b <;> decide +kernel
  have ag:Agree (endRegs p.length) s:=by intro q v e;cases q <;> simp [endRegs] at e <;> subst v <;> first | rfl | exact base | exact dst
  obtain ⟨valid,num,mode,ok⟩:=endFacts p.length
  obtain ⟨t,run,ip,m,reg,_⟩:=arithRun o loc 3 3 endOps _ s pc ag valid site
  exact ⟨t,run,haltAt _ t p (by cases b <;> decide) (by cases b <;> decide +kernel) ip (reg _ _ mode) (reg _ _ ok) (reg _ _ num) lim (content.mem m)⟩

private theorem flush (o : Oracle) (s : MachineState) (pc:s.pc=pcAt 954) (zero:s.getReg .x24=0) :
    ∃ t,RungA.DetRun o image s 3 t 3 0 ∧ t.pc=pcAt 964 ∧ t.mem=s.mem ∧ ∀ q,q≠.x6 → t.getReg q=s.getReg q := by
  let u:=alu s .x6 8
  obtain ⟨setup,ip⟩:=addI o s 954 .x6 .x0 8 8 (by decide) pc (by decide +kernel) rfl
  let w:=u.setPC (pcAt 961)
  have z:u.getReg .x24=0:=(aluKeep s .x6 8 .x24 (by decide)).trans zero
  have eq:u.getReg .x6=8:=aluGet s .x6 8 (by decide)
  have branch : RungA.DetRun o image u 1 w 1 0:=by
    apply RungA.DetRun.step1 ((S4.Machine.fetched .opening 955 (by decide) u ip).trans (S4.Machine.stood (by decide +kernel : S4.Machine.stands .opening 955 (.BLTU .x24 .x6 24))))
    change some (if BitVec.ult (u.getReg .x24) (u.getReg .x6) then u.setPC (u.pc+_) else _)=_
    rw [z,eq,ip];rfl
  have ctrl:=S4.Machine.branch .opening 961 964 .x24 .x0 true (by decide +kernel) w rfl
  have test : ((w.getReg .x24==w.getReg .x0)==true)=true:=by change ((u.getReg .x24==0)==true)=true;rw [z];decide
  rw [test] at ctrl
  let t:=w.setPC (pcAt 964)
  exact ⟨t,(setup.trans branch).trans (RungA.liftRun o ctrl),rfl,rfl,fun q ne=>aluKeep s .x6 8 q ne.symm⟩

theorem fullCap (o : Oracle) (start s : MachineState) (ps : Positions) (batch:ps.card=128)
    (regs:StreamRegs true ps.card 0 (fields start true (S4.Open.indices ps)).length s)
    (pc:s.pc=pcAt 924) (content:Output start s (fields start true (S4.Open.indices ps)) (S4.Open.indices ps) 22) :
    ∃ t c,c+1≤15309 ∧ RungA.DetRun o image s c t c 0 ∧ Halt t (bytesFrom start ps) := by
  let xs:=S4.Open.indices ps
  let pre:=fields start true xs
  have plen:pre.length=76800:=by rw [fieldLen,show xs.length=128 from (Finset.length_sort ..).trans batch];rfl
  obtain ⟨u,head,at_,mem⟩:=capEnter (ps:=ps) xs pre regs content pc
  obtain ⟨v,it,vr,vm⟩:=capLoop o start u xs pre plen at_ mem 180 le_rfl
  have size:(pre++capFields start xs 180).length=82560:=by rw [List.length_append,plen,capLength]
  obtain ⟨w,tail,ip,wm,reg⟩:=flush o v vr.pc vr.bits
  obtain ⟨t,last,halt⟩:=finish o true w _ ip ((reg _ (by decide)).trans vr.outBase) ((reg _ (by decide)).trans vr.dest)
    ((vm.mem wm).bytes) (by omega)
  have fit:=capPrice xs (by intro e;have l:xs.length=128:=(Finset.length_sort ..).trans batch;rw [e] at l;contradiction)
  have eq : bytesFrom start ps=pre++capFields start xs 180:=if_pos batch
  exact ⟨t,4+paid xs 180+3+3,by omega,((head.trans it).trans tail).trans last,eq.symm ▸ halt⟩
end CommitGolfCandidate.S16.Open
