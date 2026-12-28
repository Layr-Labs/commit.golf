import CommitGolfCandidate.RDOpenFast
import CommitGolfCandidate.RDOpenReads
import CommitGolfCandidate.RDWriter
set_option Elab.async false
set_option maxRecDepth 6000
namespace CommitGolfCandidate.RungD.Opener
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 RungA
open R4b (Agree)
open S4.Open (initial indices ReadyAtOne)
open S4.Machine (W)
open Late (pcAt)
private theorem abiValue (td : Late.Trapdoor) (ps : Positions) (r : Reg) :
    (initial td ps).getReg r=W ((abi ps.card r).getD 0) := by
  cases r
  case x2=>exact congrArg W Late.openingDataBase
  all_goals rfl


theorem boot (o : Oracle) (td : Late.Trapdoor) (ps : Positions) :
    let k:=ps.card;let s:=initial td ps
    ∃ t,DetRun o image s 6 t 6 0 ∧ t.mem=s.mem ∧ t.pc=pcAt (if k=0 then 64765 else 64766) ∧
      Agree (finalRegs (abi k) initOps) t := by
  intro k s
  have ag : Agree (abi k) s:=by intro reg n h;change abi ps.card reg=some n at h;change (initial td ps).getReg reg=W n;simpa only [h,Option.getD_some] using abiValue td ps reg
  have first:=liftRun o (S4.Machine.jump .opening 0 64760 s rfl (by decide))
  let u:=s.setPC (pcAt 64760)
  obtain ⟨v,setup,ip,m,regs,_⟩:=arithRun o 64760 4 4 initOps (abi k) u rfl ag (setupOK k) (by decide +kernel)
  have ctrl:=S4.Machine.branch .opening 64764 64766 .x16 .x0 false (by decide) v ip
  rw [regs _ _ (testInit k)] at ctrl
  have bound:k≤16777216:=by change ps.card≤LENGTH;simpa using Finset.card_le_univ ps
  have cmp:((W k==v.getReg .x0)==false)=decide (k≠0):=by
    change ((W k==W 0)==false)=_;rw [S4.Machine.eqNatural _ _ (by omega) (by decide)];by_cases e:k=0 <;> simp [e]
  rw [cmp] at ctrl
  let t:=v.setPC (pcAt (if k=0 then 64765 else 64766))
  have one : DetRun o image v 1 t 1 0:=by
    apply liftRun;by_cases ek:k=0 <;> simpa [t,ek] using ctrl
  exact ⟨t,(first.trans setup).trans one,m,rfl,regs⟩

/-- Restore x12 and x13, test the mode (word 1's test) and enter the S10 batch writer (39384) or the ordinary writer. -/
theorem restore (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (s : MachineState)
    (pc:s.pc=pcAt 37951) (ag:Agree (finishRegs ps.card) s) {C : RungA.Cover} (view:Opener.View o td ps C s)
    (hs:∀ h j,Opener.seen (indices ps) h j → C h j) (hf:ps.card≠128 → ∀ h j,Opener.full (indices ps) h j → C h j) :
    ∃ t,DetRun o image s 6 t 6 0 ∧ ReadyAtOne (savedTD t) ps t ∧
      ∀ m r,Cached 5 o m r td → (ps.card=BATCH → BatchReads o m r (savedTD t) ps) ∧ (ps.card≠BATCH → Reads o m r (savedTD t) ps) := by
  have bk:ps.card≤16777216:=by change ps.card≤LENGTH;simpa using Finset.card_le_univ ps
  obtain ⟨ok,back⟩:=restoreOK ps.card bk
  obtain ⟨u,math,ip,mem,regs,_⟩:=arithRun o 37951 4 4 restoreOps _ s pc ag ok (by decide +kernel)
  have entry : Agree (entryRegs ps.card) u:=Agree.weaken regs back
  have ctrl:=S4.Machine.branch .opening 37955 37957 .x16 .x6 false (by decide) u ip
  have cmp : ((u.getReg .x16==u.getReg .x6)==false)=decide (ps.card≠128):=by
    rw [entry .x16 ps.card rfl,entry .x6 128 rfl,S4.Machine.eqNatural _ _ (by omega) (by decide)]
    by_cases b:ps.card=128 <;> simp [b]
  rw [cmp] at ctrl
  let t:=u.setPC (pcAt (if ps.card=128 then 39384 else 5275))
  have far : DetRun o image u 2 t 2 0:=by
    apply liftRun
    by_cases b:ps.card=128
    · have c1 : S4.Machine.Runs .opening u (u.setPC (pcAt 37956)) 1 1:=by simpa [b] using ctrl
      have c2:=S4.Machine.jump .opening 37956 39384 (u.setPC (pcAt 37956)) rfl (by decide)
      have e : t=(u.setPC (pcAt 37956)).setPC (pcAt 39384):=by simp only [t,b,ite_true];rfl
      rw [e];exact c1.trans c2
    · have c1 : S4.Machine.Runs .opening u (u.setPC (pcAt 37957)) 1 1:=by simpa [b] using ctrl
      have c2:=S4.Machine.jump .opening 37957 5275 (u.setPC (pcAt 37957)) rfl (by decide)
      have e : t=(u.setPC (pcAt 37957)).setPC (pcAt 5275):=by simp only [t,b,ite_false];rfl
      rw [e];exact c1.trans c2
  have same:t.mem=s.mem:=mem
  have v:=view.same same
  refine ⟨t,math.trans far,⟨rfl,?_,Opener.savedBytes v⟩,fun m r f=>⟨fun _=>batchReads v hs f,fun nb=>reads v (hf nb) f⟩⟩
  intro reg sel
  change u.getReg reg=_
  rw [abiValue]
  rcases sel with rfl|rfl|rfl|rfl
  · exact entry .x12 _ rfl
  · exact entry .x13 _ rfl
  · exact entry .x15 _ rfl
  · exact entry .x16 _ rfl


section batchExitSec
open R4b (NRegs number)
open S4.Machine (indexBase proofBase)
def batchExitOps : List Op := [.pos .x12 .x8 0, .neg .x13 .x9 1024]
def batchEntryRegs : NRegs:=fun reg=>match reg with
  | .x12=>some tdAddress | .x13=>some indexBase | .x15=>some proofBase | .x16=>some 128 | _=>none
theorem batchExitOK :
    okList (finishRegs 128) batchExitOps ∧ Includes batchEntryRegs (finalRegs (finishRegs 128) batchExitOps) := by
  constructor
  · simp [okList,Op.ok,Op.inputs,Op.dst,Op.put,Op.val,finalRegs,number,finishRegs,tdAddress,indexBase,proofBase,batchExitOps] <;> omega
  · intro reg n e;cases reg <;> simp_all [batchEntryRegs,okList,Op.ok,Op.inputs,Op.dst,Op.put,Op.val,finalRegs,number,finishRegs,tdAddress,indexBase,proofBase,batchExitOps] <;> omega
end batchExitSec

/-- Batch exit (G3): x12:=x8, x13:=x9-1024 and enter the S10 batch writer at 39384 directly. -/
theorem batchExit (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (s : MachineState) (batch:ps.card=128)
    (pc:s.pc=pcAt 69574) (ag:Agree (finishRegs ps.card) s) {C : RungA.Cover} (view:Opener.View o td ps C s)
    (hs:∀ h j,Opener.seen (indices ps) h j → C h j) :
    ∃ t,DetRun o image s 3 t 3 0 ∧ ReadyAtOne (savedTD t) ps t ∧
      ∀ m r,Cached 5 o m r td → (ps.card=BATCH → BatchReads o m r (savedTD t) ps) ∧ (ps.card≠BATCH → Reads o m r (savedTD t) ps) := by
  rw [batch] at ag
  obtain ⟨ok,back⟩:=batchExitOK
  obtain ⟨u,math,ip,mem,regs,_⟩:=arithRun o 69574 2 2 batchExitOps _ s pc ag ok (by decide +kernel)
  have entry : Agree batchEntryRegs u:=Agree.weaken regs back
  have far:=liftRun o (S4.Machine.jump .opening 69576 39384 u ip (by decide))
  let t:=u.setPC (pcAt 39384)
  have same:t.mem=s.mem:=mem
  have v:=view.same same
  refine ⟨t,math.trans far,⟨?_,?_,Opener.savedBytes v⟩,fun m r f=>⟨fun _=>batchReads v hs f,fun nb=>(nb batch).elim⟩⟩
  · rw [if_pos batch] <;> rfl
  · intro reg sel
    change u.getReg reg=_
    rw [abiValue]
    rcases sel with rfl|rfl|rfl|rfl
    · exact entry .x12 _ rfl
    · exact entry .x13 _ rfl
    · exact entry .x15 _ rfl
    · rw [batch];exact entry .x16 _ rfl

theorem prelude (o : Oracle) (td : Late.Trapdoor) (ps : Positions) : RebuildRun o td ps := by
  obtain ⟨u,front,mem,ip,base⟩:=boot o td ps
  have empty : Opener.View o td ps (Opener.seen []) (initial td ps):=by
    refine ⟨?_,?_,fun _ _ _=>rfl⟩ <;> intro h j hit <;> rcases hit with ⟨i,im,_⟩ <;> cases im
  by_cases zero:ps.card=0
  · rw [if_pos zero] at ip
    have hop:=liftRun o (S4.Machine.jump .opening 64765 37951 u ip (by decide))
    rw [zero] at base
    have reg:Agree (finishRegs ps.card) u:=by rw [zero];exact Agree.weaken base emptyOK
    have xs:indices ps=[]:=by apply List.length_eq_zero_iff.mp;simpa only [indices,Finset.length_sort] using zero
    have view:Opener.View o td ps (Opener.seen (indices ps)) u:=by rw [xs];exact empty.same mem
    have none (h j : Nat) (p : Opener.full (indices ps) h j) : Opener.seen (indices ps) h j:=by
      rw [xs] at p;rcases p with ⟨i,im,_⟩|⟨i,im,_⟩ <;> cases im
    obtain ⟨t,finish,ready,proof⟩:=restore o td ps (u.setPC (pcAt 37951)) rfl (fun q x eq=>reg q x eq) (view.same rfl) (fun _ _ p=>p) (fun _=>none)
    have calls:RungD.openCalls ps=0:=by unfold RungD.openCalls;rw [Finset.card_eq_zero.mp zero];rfl
    rw [RebuildRun,calls]
    exact ⟨t,13,13,savedTD t,(front.trans hop).trans finish,by omega,fun _=>by decide,ready,proof⟩
  · rw [if_neg zero] at ip
    obtain ⟨w,n,c,C,body,ns,cs,last,reg,v,hs,hf⟩:=Opener.fastLoopRun o td ps (by omega) u ip base (empty.same mem)
    by_cases batch:ps.card=128
    · rw [if_pos batch] at last
      obtain ⟨t,done,ready,proof⟩:=batchExit o td ps w batch last reg v hs
      refine ⟨t,6+n+3,6+c+3,savedTD t,?_,by omega,?_,ready,proof⟩
      · simpa only [Nat.zero_add,Nat.add_zero,Nat.add_assoc] using (front.trans body).trans done
      · intro _;have:=cs batch;omega
    · rw [if_neg batch] at last
      obtain ⟨t,done,ready,proof⟩:=restore o td ps w last reg v hs hf
      refine ⟨t,6+n+6,6+c+6,savedTD t,?_,by omega,?_,ready,proof⟩
      · simpa only [Nat.zero_add,Nat.add_zero,Nat.add_assoc] using (front.trans body).trans done
      · intro b;change ps.card=128 at b;exact (batch b).elim
end CommitGolfCandidate.RungD.Opener
