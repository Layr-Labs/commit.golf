import CommitGolfCandidate.RDOpenOrd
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
def batchCount (xs : List Index) := (xs.map per).sum
theorem countBatch (ps : Positions) : batchCount (indices ps)=RungD.publicCalls 6 ps := by
  have eqv : (↑(indices ps) : Multiset Index)=ps.val:=Finset.sort_eq _ _
  have eq : RungD.publicCalls 6 ps=ps.sum per:=by
    apply Finset.sum_congr rfl;intro i _;exact calls96 i
  rw [eq];change _=(ps.val.map per).sum;rw [←eqv];rfl
theorem loopRun (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (non:0<ps.card) (s : MachineState)
    (pc:s.pc=pcAt 37365) (ag : Agree (baseRegs ps.card 0) s) (mem:Opener.View o td ps (Opener.seen []) s) :
    ∃ t n c,DetRun o image s n t c (RungD.publicCalls 6 ps) ∧ n≤524*ps.card ∧ c≤967*ps.card ∧
       t.pc=pcAt 37951 ∧ Agree (finishRegs ps.card) t ∧ Opener.View o td ps (Opener.seen (indices ps)) t := by
  let k:=ps.card;let xs:=indices ps
  have ind (r : Nat) (br:r≤k) : ∃ t n c,DetRun o image s n t c (batchCount (xs.take r)) ∧ n≤524*r ∧
      c≤967*r ∧ t.pc=pcAt (Opener.edgePC k r) ∧ Agree (baseRegs k r) t ∧
      Opener.View o td ps (Opener.seen (xs.take r)) t := by
    induction r with
    | zero=>
      refine ⟨s,0,0,DetRun.refl o image s,by decide,by decide,?_,ag,mem⟩
      simpa only [Opener.edgePC,k,if_neg (by omega : ¬0=ps.card)] using pc
    | succ r ih=>
      obtain ⟨u,n,c,pre,ns,cs,ip,regs,known⟩:=ih (by omega)
      have lt:r<k:=by omega
      rw [Opener.edgePC,if_neg (by omega : r≠k)] at ip
      obtain ⟨t,step,out,ready,view⟩:=Opener.iteration o td ps r lt u ip regs known
      let i:=S4.recordIndex ps r
      have hx:r<xs.length:=by simpa only [xs,indices,Finset.length_sort] using lt
      have pick : xs[r]=i:=(show (xs[r]?).getD ⟨0,by decide⟩=xs[r] by rw [List.getElem?_eq_getElem hx];rfl).symm
      have nextCount : batchCount (xs.take (r+1))=batchCount (xs.take r)+per i:=by
        rw [List.take_succ_eq_append_getElem hx,pick];simp [batchCount]
      rw [nextCount]
      refine ⟨_,_,_,pre.trans step,?_,?_,out,ready,view⟩
      · have a:bodySteps (i.val/96)≤521:=by unfold bodySteps;split <;> decide
        change n+(1+bodySteps (i.val/96)+1+1)≤524*(r+1)
        omega
      · have a:bodyCycles (i.val/96)≤964:=by unfold bodyCycles;split <;> decide
        change c+(1+bodyCycles (i.val/96)+1+1)≤967*(r+1)
        omega
  obtain ⟨t,n,c,whole,ns,cs,atEnd,ready,known⟩:=ind k le_rfl
  have len:xs.length=k:=Finset.length_sort ..
  rw [List.take_of_length_le len.le,countBatch] at whole
  rw [List.take_of_length_le len.le] at known
  exact ⟨t,n,c,whole,ns,cs,by simpa [Opener.edgePC] using atEnd,Agree.weaken ready (lastOK k),known⟩

private theorem abiValue (td : Late.Trapdoor) (ps : Positions) (r : Reg) :
    (initial td ps).getReg r=W ((abi ps.card r).getD 0) := by
  cases r
  case x2=>exact congrArg W Late.openingDataBase
  all_goals rfl


theorem boot (o : Oracle) (td : Late.Trapdoor) (ps : Positions) :
    let k:=ps.card;let s:=initial td ps
    ∃ t,DetRun o image s 6 t 6 0 ∧ t.mem=s.mem ∧ t.pc=pcAt (if k=0 then 37951 else 37356) ∧
      Agree (finalRegs (abi k) initOps) t := by
  intro k s
  have ag : Agree (abi k) s:=by intro reg n h;change abi ps.card reg=some n at h;change (initial td ps).getReg reg=W n;simpa only [h,Option.getD_some] using abiValue td ps reg
  have first:=liftRun o (S4.Machine.jump .opening 0 37351 s rfl (by decide))
  let u:=s.setPC (pcAt 37351)
  obtain ⟨v,setup,ip,m,regs,_⟩:=arithRun o 37351 4 4 initOps (abi k) u rfl ag (setupOK k) (by decide +kernel)
  have ctrl:=S4.Machine.branch .opening 37355 37951 .x16 .x0 true (by decide) v ip
  rw [regs _ _ (testInit k)] at ctrl
  have bound:k≤16777216:=by change ps.card≤LENGTH;simpa using Finset.card_le_univ ps
  have cmp:((W k==v.getReg .x0)==true)=decide (k=0):=by
    change ((W k==W 0)==true)=_;rw [S4.Machine.eqNatural _ _ (by omega) (by decide)];simp
  rw [cmp] at ctrl
  let t:=v.setPC (pcAt (if k=0 then 37951 else 37356))
  have one : DetRun o image v 1 t 1 0:=by
    apply liftRun;by_cases ek:k=0 <;> simpa [t,ek] using ctrl
  exact ⟨t,(first.trans setup).trans one,m,rfl,regs⟩

/-- Restore x12 and x13, test the mode (word 1's test) and enter the S10 batch writer (18197) or the ordinary writer. -/
theorem restore (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (s : MachineState)
    (pc:s.pc=pcAt 37951) (ag:Agree (finishRegs ps.card) s) (view:Opener.View o td ps (Opener.seen (indices ps)) s) :
    ∃ t,DetRun o image s 6 t 6 0 ∧ ReadyAtOne (savedTD t) ps t ∧ ∀ m r,Cached 6 o m r td → Reads o m r (savedTD t) ps := by
  have bk:ps.card≤16777216:=by change ps.card≤LENGTH;simpa using Finset.card_le_univ ps
  obtain ⟨ok,back⟩:=restoreOK ps.card bk
  obtain ⟨u,math,ip,mem,regs,_⟩:=arithRun o 37951 4 4 restoreOps _ s pc ag ok (by decide +kernel)
  have entry : Agree (entryRegs ps.card) u:=Agree.weaken regs back
  have ctrl:=S4.Machine.branch .opening 37955 37957 .x16 .x6 false (by decide) u ip
  have cmp : ((u.getReg .x16==u.getReg .x6)==false)=decide (ps.card≠128):=by
    rw [entry .x16 ps.card rfl,entry .x6 128 rfl,S4.Machine.eqNatural _ _ (by omega) (by decide)]
    by_cases b:ps.card=128 <;> simp [b]
  rw [cmp] at ctrl
  let t:=u.setPC (pcAt (if ps.card=128 then 18197 else 5275))
  have far : DetRun o image u 2 t 2 0:=by
    apply liftRun
    by_cases b:ps.card=128
    · have c1 : S4.Machine.Runs .opening u (u.setPC (pcAt 37956)) 1 1:=by simpa [b] using ctrl
      have c2:=S4.Machine.jump .opening 37956 18197 (u.setPC (pcAt 37956)) rfl (by decide)
      have e : t=(u.setPC (pcAt 37956)).setPC (pcAt 18197):=by simp only [t,b,ite_true];rfl
      rw [e];exact c1.trans c2
    · have c1 : S4.Machine.Runs .opening u (u.setPC (pcAt 37957)) 1 1:=by simpa [b] using ctrl
      have c2:=S4.Machine.jump .opening 37957 5275 (u.setPC (pcAt 37957)) rfl (by decide)
      have e : t=(u.setPC (pcAt 37957)).setPC (pcAt 5275):=by simp only [t,b,ite_false];rfl
      rw [e];exact c1.trans c2
  have same:t.mem=s.mem:=mem
  have v:=view.same same
  refine ⟨t,math.trans far,⟨rfl,?_,Opener.savedBytes v⟩,fun m r f=>reads v f⟩
  intro reg sel
  change u.getReg reg=_
  rw [abiValue]
  rcases sel with rfl|rfl|rfl|rfl
  · exact entry .x12 _ rfl
  · exact entry .x13 _ rfl
  · exact entry .x15 _ rfl
  · exact entry .x16 _ rfl


theorem prelude (o : Oracle) (td : Late.Trapdoor) (ps : Positions) : RebuildRun o td ps := by
  obtain ⟨u,front,mem,ip,base⟩:=boot o td ps
  have empty : Opener.View o td ps (Opener.seen []) (initial td ps):=by
    refine ⟨?_,?_,fun _ _ _=>rfl⟩ <;> intro h j hit <;> rcases hit with ⟨i,im,_⟩ <;> cases im
  by_cases zero:ps.card=0
  · rw [if_pos zero] at ip
    rw [zero] at base
    have reg:Agree (finishRegs ps.card) u:=by rw [zero];exact Agree.weaken base emptyOK
    have xs:indices ps=[]:=by apply List.length_eq_zero_iff.mp;simpa only [indices,Finset.length_sort] using zero
    have view:Opener.View o td ps (Opener.seen (indices ps)) u:=by rw [xs];exact empty.same mem
    obtain ⟨t,finish,ready,proof⟩:=restore o td ps u ip reg view
    have calls:RungD.publicCalls 6 ps=0:=by rw [←countBatch,xs];rfl
    rw [RebuildRun,calls]
    exact ⟨t,12,12,savedTD t,front.trans finish,by omega,fun _=>by decide,ready,proof⟩
  · rw [if_neg zero] at ip
    obtain ⟨ok,form⟩:=constantsOK ps.card
    obtain ⟨a,init,pa,ma,ru,_⟩:=arithRun o 37356 9 9 constantsOps _ u ip base ok (by decide +kernel)
    obtain ⟨w,n,c,body,ns,cs,last,reg,v⟩:=Opener.loopRun o td ps (by omega) a pa (Agree.weaken ru form) (empty.same (ma.trans mem))
    obtain ⟨t,done,ready,proof⟩:=restore o td ps w last reg v
    refine ⟨t,15+n+6,15+c+6,savedTD t,?_,by omega,?_,ready,proof⟩
    · simpa only [Nat.zero_add,Nat.add_zero] using ((front.trans init).trans body).trans done
    · intro batch;change ps.card=128 at batch;omega
end CommitGolfCandidate.RungD.Opener
