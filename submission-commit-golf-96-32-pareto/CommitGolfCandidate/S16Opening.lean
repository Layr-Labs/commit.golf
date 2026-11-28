import CommitGolfCandidate.S16OpenExit
namespace CommitGolfCandidate.S16.Open
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open RungA (image)
open S4.Open (indices initial)
open S4.Machine (W proofBase)
open Late (pcAt)
set_option Elab.async false
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
attribute [local irreducible] readBuffer RungA.DetRun execute
def emptyOps : List RungA.Op := [.pos .x11 .x0 0,.pos .x5 .x0 1,.pos .x10 .x0 0]
theorem emptyWriter (o : Oracle) (s : MachineState) (pc : s.pc=pcAt 566) (reg : R4b.Agree (abi 0) s) :
    ∃ t,RungA.DetRun o image s 4 t 4 0 ∧ Halt t [] := by
  have front:=firstBranch o 0 s (by decide) reg pc
  let u:=s.setPC (pcAt 567)
  have ok:RungA.okList (abi 0) emptyOps:=by simp [emptyOps,RungA.okList,RungA.Op.ok,RungA.Op.inputs,RungA.Op.dst,RungA.Op.put,RungA.Op.val,abi,keptRegs,R4b.number]
  obtain ⟨t,zero,ip,_,r,_⟩:=RungA.arithRun o 567 3 3 emptyOps _ u rfl reg ok (by decide +kernel)
  have halt : Halt t []:=by
    constructor
    · intro fuel
      have e:=S4.Machine.stop (c:=.opening) (n:=570) (by decide) ip (S4.Machine.stood (by decide +kernel : S4.Machine.stands .opening 570 .ECALL))
        (r .x5 1 rfl) fuel true
      simpa only [show t.getReg .x10=(0:Word) from r .x10 0 rfl,ite_true] using e
    · intro n calls
      exact S4.Open.reportBytes t [] n (r .x11 0 rfl) (by decide) (S4.Open.containsEmpty t proofBase)
    · intro n q;exact successOfLength _ 0 _ _ (r .x11 0 rfl) (by decide)
  exact ⟨t,front.trans zero,halt⟩

theorem writer (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (s : MachineState) (pc:s.pc=pcAt 566)
    (reg : R4b.Agree (abi ps.card) s) (view:View o td ps (seen ps) s) :
    ∃ t n c,RungA.DetRun o image s n t c 0 ∧ n≤30000+2000*ps.card ∧ (ps.card=BATCH → c+1≤212407) ∧ Halt t (bytesFrom s ps) := by
  let xs:=indices ps
  have length:xs.length=ps.card:=Finset.length_sort ..
  have limit:ps.card≤16777216:=by change ps.card≤LENGTH;simpa using Finset.card_le_univ ps
  by_cases zero:ps.card=0
  · obtain ⟨t,run,stop⟩:=emptyWriter o s pc (zero ▸ reg)
    have nilp:ps=∅:=Finset.card_eq_zero.mp zero
    have bytes:bytesFrom s ps=[]:=by simp [nilp,bytesFrom,indices,BATCH]
    exact ⟨t,4,4,run,by omega,fun _=>by decide,bytes.symm ▸ stop⟩
  · let b:=decide (ps.card=BATCH)
    have non:0<ps.card:=by omega
    obtain ⟨u,head,up,ur,content⟩:=writerStart s pc reg view non
    obtain ⟨w,records,wp,wr,payload⟩:=writeRecords o td ps b s u view non up ur content
    by_cases batch:ps.card=BATCH
    · have yes:b=true:=decide_eq_true batch
      change RungA.DetRun o image s (if b then 106 else 101) u (if b then 106 else 101) 0 at head
      rw [yes] at head wp records wr payload
      obtain ⟨t,c,cost,capRun,stop⟩:=fullCap o s w ps batch wr wp payload
      have rk:ps.card=128:=batch
      rw [rk] at records
      have joined:=(head.trans records).trans capRun
      refine ⟨t,106+128*1464+c,106+128*1539+c,joined,by omega,by intro _;omega,stop⟩
    · have no:b=false:=decide_eq_false batch
      change RungA.DetRun o image s (if b then 106 else 101) u (if b then 106 else 101) 0 at head
      rw [no] at head wp records wr payload
      have len:(fields s false xs).length=ps.card*888:=(fieldLen s false xs).trans (congrArg (·*888) length)
      obtain ⟨t,last,stop⟩:=finish o false w (fields s false xs) wp wr.start wr.cursor payload.bytes (by rw [len];omega)
      have eq:bytesFrom s ps=fields s false xs:=if_neg batch
      exact ⟨t,101+ps.card*501+3,101+ps.card*576+3,(head.trans records).trans last,by omega,fun h=>(batch h).elim,eq.symm ▸ stop⟩

structure OpeningLaw (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (e : Execution) : Prop where
  run : o.run (Late.submission.run .opening (td,ps))=pure (e,publicCalls ps)
  success : e.exit=.success
  calls : e.oracleCalls=publicCalls ps
  succeeded : Late.submission.openingSucceeded e=true
  price : ps.card=BATCH → e.cycles≤341603
  bytes : ∀ m r,FusedTrapdoor o m r td → Late.submission.readProof e=opening (Fusion.reference o m r) (R4.pairSalts r) ps

private theorem rawABI (td : Late.Trapdoor) (ps : Positions) :
    Late.submission.run .opening (td,ps)=execute image (2^40) (initial td ps) true := by
  have abi (c : Submission) (a : BitVec (8*c.sizes.trapdoor)) :
      c.run .opening (a,ps)=execute (c.image .opening) (c.steps .opening) (c.initialState .opening (a,ps)) true := rfl
  exact abi Late.submission td

private theorem completeRun (o : Oracle) (img : Image) (s t : MachineState) (n c q fuel : Nat) (fit:n<fuel)
    (run : RungA.DetRun o img s n t c q) (stop : ∀ k,execute img (k+1) t true=pure ⟨.success,t,1,0⟩) :
    o.run (execute img fuel s true)=pure ((⟨.success,t,c+1,q⟩:Execution),q) := by
  let rem:=fuel-(n+1)
  have total : fuel=n+(rem+1):=by dsimp [rem];omega
  unfold RungA.DetRun at run
  rw [total,run (rem+1),stop,oracle_run_pure,map_pure]
  rfl

theorem machineOpening (o : Oracle) (td : Late.Trapdoor) (ps : Positions) : ∃ e,OpeningLaw o td ps e := by
  obtain ⟨u,np,cp,pre,bound,price,up,reg,view⟩:=prelude o td ps
  obtain ⟨t,n,c,write,low,charged,halt⟩:=writer o td ps u up reg view
  let q:=publicCalls ps
  let e : Execution:=⟨.success,t,cp+c+1,q⟩
  have total := pre.trans write
  change RungA.DetRun o image (initial td ps) (np+n) t (cp+c) (q+0) at total
  rw [Nat.add_zero] at total
  have mx:ps.card≤16777216:=by change ps.card≤LENGTH;simpa using Finset.card_le_univ ps
  have observed:=completeRun o image (initial td ps) t (np+n) (cp+c) q (2^40) (by omega) total halt.stop
  refine ⟨e,⟨?_,rfl,rfl,halt.succeeded _ _,?_,?_⟩⟩
  · rw [rawABI];exact observed
  · intro h;change cp+c+1≤341603;have:=price h;have:=charged h;omega
  · intro m r f;exact (halt.bytes (cp+c+1) q).trans (bytesCorrect view f)
end CommitGolfCandidate.S16.Open
