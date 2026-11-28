import CommitGolfCandidate.S16Iter
namespace CommitGolfCandidate.S16.Open
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 RungA
open R4b (Agree)
open S4.Open (initial indices)
open S4.Machine (W)
open Late (pcAt)
set_option Elab.async false
set_option maxHeartbeats 500000
attribute [local irreducible] readBuffer RungA.DetRun
def listCalls (xs : List Index) := (xs.map (fun i=>groupCalls (i.val/54))).sum
def tailCount (ps : Positions) := ((indices ps).filter fun i=>16777206 ≤ i.val).length
def publicCalls (ps : Positions) := listCalls (indices ps)
theorem callCount (ps : Positions) : publicCalls ps=78*ps.card-62*tailCount ps := by
  have count (xs : List Index) : listCalls xs+62*(xs.filter (fun i=>16777206 ≤ i.val)).length=78*xs.length := by
    induction xs with
    | nil=>rfl
    | cons i xs ih=>
      have bound:i.val<16777216:=i.isLt
      have eq : i.val/54=310689 ↔ 16777206 ≤ i.val := by omega
      change groupCalls (i.val/54)+listCalls xs+62*((i::xs).filter _).length=78*(xs.length+1)
      let f : Index→Bool:=fun j=>decide (16777206 ≤ j.val)
      change groupCalls (i.val/54)+listCalls xs+62*((i::xs).filter f).length=_
      by_cases last:16777206 ≤ i.val
      · have small : groupCalls (i.val/54)=16:=if_pos (eq.mpr last)
        have choose : f i=true:=decide_eq_true last
        rw [small,List.filter_cons_of_pos choose,List.length_cons];change listCalls xs+62*(xs.filter f).length=78*xs.length at ih;omega
      · have big : groupCalls (i.val/54)=78:=if_neg (fun h=>last (eq.mp h))
        have choose : ¬ f i=true:=by change ¬decide (16777206 ≤ i.val)=true;simp [last]
        rw [big,List.filter_cons_of_neg choose];change listCalls xs+62*(xs.filter f).length=78*xs.length at ih;omega
  have eq:=count (indices ps)
  have len : (indices ps).length=ps.card:=Finset.length_sort ..
  unfold publicCalls tailCount;omega

theorem loopRun (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (non:0<ps.card) (s : MachineState)
    (pc:s.pc=pcAt 16) (ag : Agree (loopRegs ps.card 0) s) (initial_ : View o td ps (seenList []) s) :
    ∃ t n c,RungA.DetRun o image s n t c (publicCalls ps) ∧ n≤442*ps.card ∧ c+1≤1009*ps.card ∧
       t.pc=pcAt 536 ∧ Agree (keptRegs ps.card) t ∧ View o td ps (seen ps) t := by
  let k:=ps.card;let xs:=indices ps
  have ind (r : Nat) (br:r≤k) : ∃ t n c,RungA.DetRun o image s n t c (listCalls (xs.take r)) ∧ n≤442*r ∧
      c+(if r=k then 1 else 0)≤1009*r ∧ t.pc=pcAt (edgePC k r) ∧ Agree (loopRegs k r) t ∧
      View o td ps (seenList (xs.take r)) t := by
    induction r with
    | zero=>
      refine ⟨s,0,0,DetRun.refl o image s,by decide,?_,?_,ag,initial_⟩
      · simp only [k,if_neg (by omega : ¬0=ps.card)];omega
      · simpa only [edgePC,k,if_neg (by omega : ¬0=ps.card)] using pc
    | succ r ih=>
      obtain ⟨u,n,c,pre,ns,cs,ip,regs,known⟩:=ih (by omega)
      have lt:r<k:=by omega
      rw [edgePC,if_neg (by omega : r≠k)] at ip
      obtain ⟨t,step,out,ready,view⟩:=iteration o td ps r lt u ip regs known
      let i:=S4.recordIndex ps r
      have hx:r<xs.length:=by simpa only [xs,indices,Finset.length_sort] using lt
      have pick : xs[r]=i:=(show (xs[r]?).getD ⟨0,by decide⟩=xs[r] by rw [List.getElem?_eq_getElem hx];rfl).symm
      have nextCount : listCalls (xs.take (r+1))=listCalls (xs.take r)+groupCalls (i.val/54):=by
        simp only [listCalls,List.take_succ_eq_append_getElem hx,List.map_append,List.sum_append,List.map_cons,List.map_nil,
          List.sum_cons,List.sum_nil,Nat.add_zero,pick]
      let q:=groupCalls (i.val/54)
      let e:=edgeCost ps.card r
      have small:q≤78:=by dsimp [q,groupCalls];split <;> decide
      refine ⟨t,n+(284+2*q+e),c+(305+9*q+e),?_,?_,?_,out,ready,view⟩
      · rw [nextCount];exact pre.trans step
      · have cheap:e≤2:=by dsimp [e,edgeCost];split <;> decide
        omega
      · by_cases last:r+1=k
        · have one:e=1:=if_pos last;rw [if_pos last];omega
        · have two:e=2:=if_neg last;rw [if_neg last];omega
  obtain ⟨t,n,c,whole,ns,cs,atEnd,ready,done_⟩:=ind k le_rfl
  have len:xs.length=k:=Finset.length_sort ..
  rw [List.take_of_length_le len.le] at whole done_
  have keep : Includes (keptRegs k) (loopRegs k k):=by
    intro q val eq;cases q <;> simp [keptRegs,loopRegs] at eq ⊢ <;> assumption
  exact ⟨t,n,c,whole,ns,by simpa using cs,by simpa [edgePC] using atEnd,forget ready keep,done_.equiv (by intro h j;simp [xs,indices,seenList,seen])⟩

theorem bootRegs (td : Late.Trapdoor) (ps : Positions) : Agree (abi ps.card) (initial td ps) := by
  have val (r : Reg) : (initial td ps).getReg r=W ((abi ps.card r).getD 0) := by
    cases r
    case x2=>exact congrArg W Late.openingDataBase
    all_goals rfl
  intro q n eq;simpa only [eq,Option.getD_some] using val q

theorem prelude (o : Oracle) (td : Late.Trapdoor) (ps : Positions) :
    ∃ t n c,RungA.DetRun o image (initial td ps) n t c (publicCalls ps) ∧ n≤45+442*ps.card ∧
      (ps.card=BATCH → c≤129196) ∧ t.pc=pcAt 566 ∧ Agree (abi ps.card) t ∧ View o td ps (seen ps) t := by
  let k:=ps.card;let s:=initial td ps
  have len:k≤16777216:=by change ps.card≤LENGTH;simpa using Finset.card_le_univ ps
  obtain ⟨u,first,up,um,ru,_⟩:=arithRun o 0 3 3 initOps (abi k) s rfl (bootRegs td ps) (initFacts k).1 initSite
  have init:=forget ru (initFacts k).2
  have ctrl:=S4.Machine.alternate .opening 3 5 536 .x18 .x0 false (by decide +kernel) (by decide +kernel) rfl u up
  rw [init .x18 k rfl] at ctrl
  have cmp : ((W k==u.getReg .x0)==false)=decide (k≠0):=by
    change ((W k==W 0)==false)=_;rw [S4.Machine.eqNatural _ _ (by omega) (by decide)]
    by_cases h:k=0 <;> simp [h]
  rw [cmp] at ctrl
  by_cases zero:k=0
  · let v:=u.setPC (pcAt 536)
    have edge : RungA.DetRun o image u 2 v 2 0:=liftRun o (by simpa [zero,v] using ctrl)
    have kept : Includes (keptRegs k) (afterInit k):=by intro q val eq;cases q <;> simp [keptRegs,afterInit] at eq ⊢ <;> assumption
    obtain ⟨t,tail,ip,tm,rt,_⟩:=arithRun o 536 30 30 restoreOps _ v rfl (forget init kept) (restoreFacts k).1 restoreSite
    have nilp : ps=∅:=Finset.card_eq_zero.mp zero
    have calls : publicCalls ps=0:=by simp [publicCalls,listCalls,indices,nilp]
    rw [calls];refine ⟨t,35,35,(first.trans edge).trans tail,by omega,by intro _;decide,ip,forget rt (restoreFacts k).2,?_⟩
    exact ((View.initial o td ps).ofMem (tm.trans um)).equiv (fun h j=>by simp [empty,seen,nilp])
  · let v:=u.setPC (pcAt 5)
    have edge : RungA.DetRun o image u 1 v 1 0:=liftRun o (by simpa [zero,v] using ctrl)
    obtain ⟨w,constants,wp,wm,rw_,_⟩:=arithRun o _ _ _ constantsOps (afterInit k) v rfl init (constantsFacts k).1 constantsSite
    have start : View o td ps (seenList []) w:=((View.initial o td ps).ofMem (wm.trans um)).equiv (fun h j=>by simp [empty,seenList])
    obtain ⟨x,n,c,loop,ns,cs,xp,rx,vx⟩:=loopRun o td ps (by omega) w wp (forget rw_ (constantsFacts k).2) start
    obtain ⟨t,tail,tp,tm,rt,_⟩:=arithRun o _ _ _ restoreOps _ x xp rx (restoreFacts k).1 restoreSite
    refine ⟨t,15+n+30,15+c+30,?_,by omega,?_,tp,forget rt (restoreFacts k).2,vx.ofMem tm⟩
    · simpa only [Nat.zero_add,Nat.add_zero] using ((((first.trans edge).trans constants).trans loop).trans tail)
    · intro batch;change ps.card=128 at batch;omega
end CommitGolfCandidate.S16.Open
