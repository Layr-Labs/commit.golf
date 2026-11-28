import CommitGolfCandidate.S16CellFacts
import CommitGolfCandidate.S16RebuildHash
namespace CommitGolfCandidate.S16.Open
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 RungA
open R4b (Agree)
open S4.Machine (W Code)
open Late (pcAt)
set_option Elab.async false
set_option maxHeartbeats 350000
attribute [local irreducible] readBuffer RungA.DetRun
private theorem compareLt {a b : Nat} (ha:a<2^64) (hb:b<2^64) : (W a).ult (W b)=decide (a<b) := by
  simp only [BitVec.ult,W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]
theorem branchLT (o : Oracle) (s : MachineState) (p endPC a b : Nat) (ra rb : Reg) (pc:s.pc=pcAt p)
    (space:p<Code.opening.count) (word:S4.Machine.stands .opening p (.BLTU ra rb 8))
    (far:S4.Machine.directs .opening (p+1) endPC) (left:s.getReg ra=W a) (right:s.getReg rb=W b)
    (ha:a<2^64) (hb:b<2^64) :
    let cost:=if a<b then 1 else 2
    let t:=s.setPC (pcAt (if a<b then p+2 else endPC))
    DetRun o image s cost t cost 0 := by
  have jump : s.pc+signExtend13 8=pcAt (p+2):=by
    rw [pc];change W (4096+4*p)+W 8=W _;rw [←BitVec.ofNat_add];exact congrArg W (by omega)
  have inc:s.pc+4=pcAt (p+1):=(congrArg (·+4) pc).trans (Late.pc_succ _).symm
  have f:=(S4.Machine.fetched .opening p space s pc).trans (S4.Machine.stood word)
  by_cases touch:a<b
  · simp only [if_pos touch]
    apply DetRun.step1 f
    change some (if (s.getReg ra).ult (s.getReg rb) then _ else _)=_
    rw [left,right,compareLt ha hb,decide_eq_true touch,if_pos (rfl : true=true),jump]
  · simp only [if_neg touch]
    let u:=s.setPC (pcAt (p+1))
    have one:DetRun o image s 1 u 1 0:=by
      apply DetRun.step1 f
      change some (if (s.getReg ra).ult (s.getReg rb) then _ else _)=_
      rw [left,right,compareLt ha hb,decide_eq_false touch,if_neg (by decide : ¬false=true),inc]
    exact one.trans (liftRun o (S4.Machine.jump .opening (p+1) endPC u rfl far))


def existsCell (g h n : Nat) := decide (baseIndex g h+n<width h)
def weight (g h n : Nat) := if existsCell g h n then 1 else 0

theorem cellRun {o td ps C} (k r g h n : Nat) (bg : g≤310689) (low : h<3) (fit : n<members h)
    (s : MachineState) (pc : s.pc=pcAt (cellPC h n))
    (ag : Agree (stageRegs k r g h (shifted h n)) s) (v : View o td ps (frontier C g h n) s) :
    let hits:=weight g h n
    ∃ t,RungA.DetRun o RungA.image s (3+2*hits) t (3+9*hits) hits ∧ t.pc=pcAt (cellPC h n+6) ∧
      Agree (stageRegs k r g h (shifted h n)) t ∧ View o td ps (frontier C g h (n+1)) t := by
  let p:=cellPC h n
  let regs:=stageRegs k r g h (shifted h n)
  let i:=baseIndex g h+n
  have msmall : members h≤54:=(by decide : ∀ d : Fin 3,members d≤54) ⟨h,low⟩
  have max : i<2^64:=by
    have bd:=Nat.mul_le_mul msmall bg;dsimp [i,baseIndex];omega
  have mx:= (by decide : ∀ d : Fin 3,width d<2^64) ⟨h,low⟩
  obtain ⟨check,br,jmp,ptr,ec⟩:=allCells ⟨h,low⟩ ⟨n,by omega⟩ fit
  obtain ⟨ok,hold,index,cnt,ok2,hold2,src,dst⟩:=cellFacts k r g h n bg low fit
  obtain ⟨u,pre,ip,mem,agU,_⟩:=arithRun o p 1 1 (checkIndex n) regs s pc ag ok check
  have psmall : p+3+2≤1570:=ptr.2.2.2
  have test:=branchLT o u (p+1) (p+6) i (width h) .x6 .x26 ip (by change p+1<1570;omega) br jmp
    (agU _ _ index) (agU _ _ cnt) max mx
  have stable : Agree regs u:=forget agU hold
  by_cases kept : i<width h
  · simp only [if_pos kept] at test
    let v0:=u.setPC (pcAt (p+3))
    have av : Agree (finalRegs regs (checkIndex n)) v0:=agU
    obtain ⟨w,ptrRun,wp,wm,wb,_⟩:=arithRun o (p+3) 2 2 _ _ v0 rfl av ok2 ptr
    have stage : Agree regs w:=forget wb hold2
    have sys := hashRun g h n (p+5) low fit kept ((v.ofMem mem).ofMem (show w.mem=u.mem from wm)) wp
      (by have bound : ∀ a : Fin 3,∀ b : Fin 54,b.val<members a → cellPC a b+5<1570:=by decide +kernel
          exact bound ⟨h,low⟩ ⟨n,by omega⟩ fit) ec
      (stage .x5 _ rfl) (stage .x11 _ rfl) (stage .x13 _ rfl)
      (wb .x10 _ src) ((wb .x12 _ dst).trans (congrArg W (dense h low i).symm))
    obtain ⟨t,call,tp,rs,cache⟩:=sys
    have yes : weight g h n=1:=if_pos (decide_eq_true kept)
    rw [yes]
    exact ⟨t,((pre.trans test).trans ptrRun).trans call,tp,fun q val h=>(rs _).trans (stage q val h),cache⟩
  · simp only [if_neg kept] at test
    have no : weight g h n=0:=if_neg (by change ¬ decide (i<width h)=true;simp [kept])
    rw [no]
    exact ⟨u.setPC (pcAt (p+6)),pre.trans test,rfl,stable,(v.ofMem (show (u.setPC (pcAt (p+6))).mem=s.mem from mem)).equiv (frontierSkip C g h n (by omega))⟩

def anchor (h : Nat) (slide : Bool) := if h=0 then 26+(if slide then 3 else 0) else if h=1 then 370 else 496
def hits (g h start n : Nat) := min n (width h-(baseIndex g h+start))

theorem bank {o td ps C} (k r g h b span : Nat) (slide : Bool) (bg : g≤310689) (low : h<3)
    (room : b+span≤members h) (align : ∀ j,j<span → shifted h (b+j)=slide)
    (s : MachineState) (pc : s.pc=pcAt (anchor h slide+6*b))
    (ag : Agree (stageRegs k r g h slide) s) (cache : View o td ps (frontier C g h b) s)
    (n : Nat) (bn : n≤span) :
    let count:=hits g h b n
    ∃ t,RungA.DetRun o RungA.image s (3*n+2*count) t (3*n+9*count) count ∧ t.pc=pcAt (anchor h slide+6*(b+n)) ∧
      Agree (stageRegs k r g h slide) t ∧ View o td ps (frontier C g h (b+n)) t := by
  induction n with
  | zero=>exact ⟨s,DetRun.refl o RungA.image s,pc,ag,cache⟩
  | succ n ih=>
    obtain ⟨u,before,ip,au,vu⟩:=ih (by omega)
    have tag:=align n (by omega)
    have loc : cellPC h (b+n)=anchor h slide+6*(b+n):=by
      rw [←tag];by_cases zero:h=0 <;> by_cases later:44≤b+n <;> simp [cellPC,anchor,shifted,zero,later] <;> omega
    obtain ⟨t,step,tp,at_,vt⟩:=cellRun k r g h (b+n) bg low (by omega) u (loc.symm ▸ ip) (tag.symm ▸ au) vu
    rw [tag] at at_;rw [loc] at tp
    have total : hits g h b (n+1)=hits g h b n+weight g h (b+n):=by
      unfold hits weight existsCell;split <;> simp_all <;> omega
    have sum:=before.trans step
    refine ⟨t,?_,tp.trans (congrArg pcAt (by omega)),at_,vt⟩
    rw [total];convert sum using 1 <;> omega
end CommitGolfCandidate.S16.Open
