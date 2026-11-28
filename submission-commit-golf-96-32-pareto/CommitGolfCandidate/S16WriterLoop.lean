import CommitGolfCandidate.S16RecordBody
import CommitGolfCandidate.RungCWord
namespace CommitGolfCandidate.S16.Open
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open S4.Machine (W proofBase)
open Late (pcAt)
open R4b (alu aluGet aluKeep)
set_option Elab.async false
set_option maxHeartbeats 500000
attribute [local irreducible] readBuffer RungA.DetRun
def fields (s : MachineState) (b : Bool) (xs : List Index) := xs.flatMap (fun i=>recordFrom s i b)
def recordBytes (b : Bool) := if b then 600 else 888
def marksOf (b : Bool) (xs : List Index) := if b then xs else []
def latchPC (b : Bool) := if b then 922 else 1564
def endLoop (b : Bool) := if b then 924 else 1566
def loopSteps (b : Bool) := if b then 1464 else 501
def loopCycles (b : Bool) := if b then 1539 else 576
theorem fieldLen (s : MachineState) (b : Bool) (xs : List Index) : (fields s b xs).length=xs.length*recordBytes b := by
  have single (i : Index) : (recordFrom s i b).length=recordBytes b:=by
    rw [allFields,List.length_append,prefixLen];change 24+bytesThrough (stop b)=_;cases b <;> decide
  induction xs with
  | nil=>simp [fields]
  | cons i xs ih=>
    change (recordFrom s i b++fields s b xs).length=_
    rw [List.length_append,ih,single,List.length_cons,Nat.add_mul,Nat.one_mul];omega
private theorem markRun (o : Oracle) (s : MachineState) (j : Nat) (small:j<360) (entry:s.pc=pcAt 920)
    (base:s.getReg .x21=W 1024) (pos:s.getReg .x14=W j) (one:s.getReg .x26=1) :
    ∃ t,RungA.DetRun o RungA.image s 2 t 2 0 ∧ t.pc=pcAt 922 ∧ S4.Machine.Wrote s t (1024+j) 1 (fun _=>1) ∧
      ∀ q,q≠.x6 → t.getReg q=s.getReg q := by
  let addr:=1024+j
  let u:=alu s .x6 (W addr)
  have ip : u.pc=pcAt 921:=(congrArg (·+4) entry).trans (Late.pc_succ _).symm
  have add : RungA.DetRun o RungA.image s 1 u 1 0 := by
    apply RungA.DetRun.step1 ((S4.Machine.fetched .opening 920 (by decide) s entry).trans (S4.Machine.stood (by decide +kernel : S4.Machine.stands .opening 920 (.ADD .x6 .x21 .x14))))
    change some (alu s .x6 (s.getReg .x21+s.getReg .x14))=some u
    rw [base,pos,←BitVec.ofNat_add]
  let t:=(u.setByte (W addr) 1).setPC (pcAt 922)
  have at_ : u.getReg .x6+signExtend12 0=W addr := (BitVec.add_zero _).trans (aluGet s .x6 (W addr) (by decide))
  have v : u.getReg .x26=1 := (aluKeep s _ _ _ (by decide : Reg.x6≠.x26)).trans one
  have safe : accessValid (W addr) 1=true:=S4.Machine.Safe.valid ⟨by dsimp [addr,MEMORY_BYTES];omega,by omega⟩
  have write : RungA.DetRun o RungA.image u 1 t 1 0:=by
    apply RungA.DetRun.step1 ((S4.Machine.fetched .opening 921 (by decide) u ip).trans (S4.Machine.stood (by decide +kernel : S4.Machine.stands .opening 921 (.SB .x6 .x26 0))))
    have valid : memoryArgumentsValid u (.SB .x6 .x26 0)=true:=by change accessValid _ 1=true;rw [at_];exact safe
    simp only [ordinaryStep,valid,ite_true]
    change some ((u.setByte (u.getReg .x6+_) _).setPC (u.pc+4))=some t
    rw [at_,v,ip];rfl
  exact ⟨t,add.trans write,rfl,(S4.Machine.storedFlag s addr 1 (by dsimp [addr];omega)).mem (by rfl),fun q ne=>aluKeep _ _ _ _ ne.symm⟩

private theorem keepRegs {b r n l s t} (v:StreamRegs b r n l s) (eq : ∀ q,q≠.x6 → t.getReg q=s.getReg q) : StreamRegs b r n l t :=
  ⟨(eq _ (by decide)).trans v.table,(eq _ (by decide)).trans v.indices,(eq _ (by decide)).trans v.start,
    (eq _ (by decide)).trans v.cursor,(eq _ (by decide)).trans v.salts,(eq _ (by decide)).trans v.count,(eq _ (by decide)).trans v.three,
    fun y=>⟨(eq _ (by decide)).trans (v.batch y).1,(eq _ (by decide)).trans (v.batch y).2.1,(eq _ (by decide)).trans (v.batch y).2.2.1,
      (eq _ (by decide)).trans (v.batch y).2.2.2.1,(eq _ (by decide)).trans (v.batch y).2.2.2.2⟩⟩

private theorem markRow (o : Oracle) (start s : MachineState) (b : Bool) (r n : Nat) (p : Proof) (xs : List Index) (i : Index)
    (regs:StreamRegs b r n p.length s) (data : Output start s p (marksOf b xs) 22)
    (room:proofBase+p.length≤2^64) (pc:s.pc=pcAt (tablePC b (stop b))) (idx:s.getReg .x14=W (atLevel i.val (stop b))) :
    ∃ t,RungA.DetRun o RungA.image s (if b then 2 else 0) t (if b then 2 else 0) 0 ∧ t.pc=pcAt (latchPC b) ∧
      StreamRegs b r n p.length t ∧ Output start t p (marksOf b (xs++[i])) 22 := by
  cases b with
  | false=>exact ⟨s,RungA.DetRun.refl o RungA.image s,pc,regs,data⟩
  | true=>
    obtain ⟨t,run,tp,write,same⟩:=markRun o s (atLevel i.val cap) (atBound i (12:Fin 22)) pc (regs.batch rfl).1 idx (regs.batch rfl).2.1
    exact ⟨t,run,tp,keepRegs regs same,data.mark (by decide) room i write⟩

private theorem latch (o : Oracle) (b : Bool) (s : MachineState) (r n l : Nat) (pos:0<n) (fit:n≤16777216)
    (regs:StreamRegs b r n l s) (entry:s.pc=pcAt (latchPC b)) :
    ∃ t,RungA.DetRun o RungA.image s 2 t 2 0 ∧ t.pc=pcAt (if n=1 then endLoop b else Machine.Open.recordPC b) ∧
      t.mem=s.mem ∧ StreamRegs b r (n-1) l t := by
  let p:=latchPC b
  let u:=alu s .x22 (W (n-1))
  have neg : W n+signExtend12 (R4b.imm12 4095)=W (n-1) :=by
    change W n+(-1#64)=_;rw [←BitVec.sub_eq_add_neg];exact BitVec.ofNat_sub_ofNat_of_le _ 1 (by decide) pos
  obtain ⟨one,up⟩:=addI o s p .x22 .x22 4095 _ (by cases b <;> decide) entry
    (by cases b <;> decide +kernel : S4.Machine.stands .opening p (.ADDI .x22 .x22 (R4b.imm12 4095))=true) ((congrArg (·+_) regs.count).trans neg)
  have ctrl:=S4.Machine.branch .opening (p+1) (Machine.Open.recordPC b) .x22 .x0 false (by cases b <;> decide +kernel) u up
  have cmp : ((u.getReg .x22==u.getReg .x0)==false)=decide (n≠1):=by
    change ((W (n-1)==W 0)==false)=_;rw [S4.Machine.eqNatural _ _ (by omega) (by decide)]
    by_cases e:n=1 <;> simp [e,show n-1=0 ↔ n=1 by omega]
  let t:=u.setPC (pcAt (if n=1 then endLoop b else Machine.Open.recordPC b))
  have last : RungA.DetRun o RungA.image u 1 t 1 0:=by
    apply RungA.liftRun
    rw [cmp] at ctrl
    by_cases e:n=1 <;> cases b <;> simpa [t,e,p,latchPC,endLoop,Machine.Open.recordPC] using ctrl
  have eq (q : Reg) (ne:q≠.x22) : t.getReg q=s.getReg q:=aluKeep _ _ _ _ ne.symm
  refine ⟨t,one.trans last,rfl,rfl,⟨(eq _ (by decide)).trans regs.table,(eq _ (by decide)).trans regs.indices,
    (eq _ (by decide)).trans regs.start,(eq _ (by decide)).trans regs.cursor,(eq _ (by decide)).trans regs.salts,(show t.getReg .x22=W (n-1) from aluGet s .x22 (W (n-1)) (by decide)),
    (eq _ (by decide)).trans regs.three,fun y=>⟨(eq _ (by decide)).trans (regs.batch y).1,(eq _ (by decide)).trans (regs.batch y).2.1,
    (eq _ (by decide)).trans (regs.batch y).2.2.1,(eq _ (by decide)).trans (regs.batch y).2.2.2.1,(eq _ (by decide)).trans (regs.batch y).2.2.2.2⟩⟩⟩

private theorem recordCharges (b : Bool) (r : Nat) :
    (r*loopSteps b+(if b then 1460 else 499)+(if b then 2 else 0)+2=(r+1)*loopSteps b) ∧
    (r*loopCycles b+(if b then 1535 else 574)+(if b then 2 else 0)+2=(r+1)*loopCycles b) := by
  cases b <;> simp [loopSteps,loopCycles,Nat.add_mul] <;> omega

theorem writeRecords (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (b : Bool) (start s : MachineState)
    (view : View o td ps (seen ps) start) (non : 0<ps.card) (pc : s.pc=pcAt (Machine.Open.recordPC b))
    (regs:StreamRegs b 0 ps.card 0 s) (empty : Output start s [] [] 22) :
    let xs:=S4.Open.indices ps
    ∃ t,RungA.DetRun o RungA.image s (ps.card*loopSteps b) t (ps.card*loopCycles b) 0 ∧ t.pc=pcAt (endLoop b) ∧
      StreamRegs b ps.card 0 (fields start b xs).length t ∧ Output start t (fields start b xs) (marksOf b xs) 22 := by
  let xs:=S4.Open.indices ps
  let k:=ps.card
  have length : xs.length=k:=Finset.length_sort ..
  have size:k≤16777216:=by change ps.card≤LENGTH;simpa using Finset.card_le_univ ps
  have ind (r : Nat) (br:r≤k) :
      ∃ t,RungA.DetRun o RungA.image s (r*loopSteps b) t (r*loopCycles b) 0 ∧
        t.pc=pcAt (if r=k then endLoop b else Machine.Open.recordPC b) ∧
        StreamRegs b r (k-r) (fields start b (xs.take r)).length t ∧ Output start t (fields start b (xs.take r)) (marksOf b (xs.take r)) 22 := by
    induction r with
    | zero=>
      refine ⟨s,by rw [Nat.zero_mul,Nat.zero_mul];exact RungA.DetRun.refl o RungA.image s,by rw [if_neg (by omega : ¬0=k)];exact pc,regs,?_⟩
      cases b <;> exact empty
    | succ r ih=>
      obtain ⟨u,pre,up,ur,um⟩:=ih (by omega)
      have low : r<ps.card:=by change r<k;omega
      rw [if_neg (by omega : r≠k)] at up
      let i:=S4.recordIndex ps r
      let p:=fields start b (xs.take r)
      let ps':=p++recordFrom start i b
      have hr : r<xs.length:=by omega
      have ix : xs[r]=i:=by change _=(xs[r]?).getD _;rw [List.getElem?_eq_getElem hr];rfl
      have next : xs.take (r+1)=xs.take r++[i]:=by rw [List.take_succ_eq_append_getElem hr,ix]
      have fields' : fields start b (xs.take (r+1))=ps':=by rw [next];simp [fields,ps',p]
      have len:p.length=r*recordBytes b:=by dsimp [p];rw [fieldLen,List.length_take_of_le (by omega)]
      have room : proofBase+p.length+recordBytes b≤MEMORY_BYTES := by rw [len];cases b <;> dsimp [recordBytes,proofBase,MEMORY_BYTES] <;> omega
      have al : p.length%8=0:=by rw [len];cases b <;> dsimp [recordBytes] <;> omega
      obtain ⟨v,bodyRun,vp,vr,vm,idx⟩:=body o td ps b start u view r (k-r) p _ low ur um up al room
      have outBound : proofBase+ps'.length≤2^64:=by
        rw [←fields',fieldLen,List.length_take_of_le (by omega)];cases b <;> dsimp [proofBase,recordBytes] <;> omega
      obtain ⟨w,mark,wp,wr,mw⟩:=markRow o start v b (r+1) (k-r) ps' (xs.take r) i vr vm outBound vp idx
      obtain ⟨t,inc,tp,mem,done_⟩:=latch o b w (r+1) (k-r) ps'.length (by omega) (by omega) wr wp
      simp only [show k-r=1 ↔ r+1=k by omega] at tp
      rw [←next] at mw
      rw [show k-r-1=k-(r+1) by omega] at done_
      rw [fields']
      refine ⟨t,?_,tp,done_,mw.mem mem⟩
      have run:=((pre.trans bodyRun).trans mark).trans inc
      exact (congrArg₂ (fun n c=>RungA.DetRun o RungA.image s n t c 0) (recordCharges b r).1 (recordCharges b r).2).mp run
  obtain ⟨t,run,ip,out,mem⟩:=ind k le_rfl
  rw [List.take_of_length_le length.le,Nat.sub_self] at out
  rw [List.take_of_length_le length.le] at mem
  exact ⟨t,run,by simpa using ip,out,mem⟩
end CommitGolfCandidate.S16.Open
