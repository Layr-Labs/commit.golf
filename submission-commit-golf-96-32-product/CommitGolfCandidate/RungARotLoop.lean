import CommitGolfCandidate.RungARotGroup
import CommitGolfCandidate.RungARotLatch
namespace CommitGolfCandidate.RungA.Rot
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4 Late Kernel
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
attribute [local irreducible] DetRun readBuffer execute

theorem State.mem {o m r g s t} (p : State o m r g s) (same : t.mem=s.mem) (e : Env t) : State o m r g t := by
  have read (a n : Nat):=readBuffer_of_mem_eq same a n
  exact ⟨e,p.ground.kept (fun a n _ _ _=>read a n) (fun h j k z=>(read _ _).trans (p.ground.gaps h j k z)),
    fun j b v=>(read _ _).trans (p.blank j b v),fun i hi=>(read _ _).trans (p.roots i hi)⟩

private theorem retime {o s n t c q n' c' q'} (run : MRun o s n t c q) (hn : n=n') (hc : c=c') (hq : q=q') : MRun o s n' t c' q' := by
  subst n';subst c';subst q';exact run

theorem walkFull (o : Oracle) (m : Message) (r : Tape) (s : MachineState) (tile span : Nat) (p : Nat→Nat)
    (limit : absGroup tile span≤699050) (size : span≤66) (sites : ∀ j,j<span → Sites p j full)
    (pc : s.pc=pcAt (p 0)) (begin_ : State o m r (absGroup tile 0) s) (reg : Regs tile (start 0) s)
    (k : Nat) (upto : k≤span) :
    ∃ t,p 0≤p k ∧ MRun o s (p k-p 0) t (p k-p 0+7*(39*k)) (39*k) ∧ t.pc=pcAt (p k) ∧
      State o m r (absGroup tile k) t ∧ Regs tile (start k) t := by
  induction k with
  | zero=>exact ⟨s,le_rfl,by rw [Nat.sub_self];exact DetRun.refl o (R4.submission.image .commit) s,pc,begin_,reg⟩
  | succ k ih=>
    obtain ⟨u,lt,pre,ip,b,regs⟩:=ih (by omega)
    obtain ⟨site,ed,ok,ring⟩:=sites k (by omega)
    have fit:absGroup tile k<699050:=by dsimp [absGroup] at limit ⊢;omega
    obtain ⟨t,last,tp,st,rr⟩:=group o m r u (p k) tile k true (by omega) (by omega)
      (by change min 24 (16777216-24*absGroup tile k)=24;omega) b regs ip site ok
    change t.pc=pcAt (p k+(codeAt k full).length) at tp;rw [ed] at tp
    change Regs tile (arrived k (start k) full) t at rr;rw [ring] at rr
    have run:=pre.trans last
    change MRun o s (p k-p 0+(codeAt k full).length) t (p k-p 0+7*(39*k)+((codeAt k full).length+7*39)) (39*k+39) at run
    refine ⟨t,by omega,?_,tp,st,rr⟩
    exact retime run (by omega) (by omega) (by omega)

def bulkCost (n : Nat) := 7500*n - (if n=10591 then 1 else 0)
theorem bulk (o : Oracle) (m : Message) (r : Tape) (s : MachineState)
    (pc : s.pc=pcAt 131149) (data : State o m r 0 s) (regs : Regs 0 (start 0) s) (b : Nat) (sz : b≤10591) :
    ∃ t,MRun o s (bulkCost b) t (bulkCost b+7*(2574*b)) (2574*b) ∧ t.pc=pcAt (tilePC b) ∧
      State o m r (absGroup b 0) t ∧ Regs b (start 0) t := by
  induction b with
  | zero=>exact ⟨s,DetRun.refl o (R4.submission.image .commit) s,pc,data,regs⟩
  | succ b ih=>
    obtain ⟨u,pre,ip,entry,rp⟩:=ih (by omega);rw [tilePC,if_pos (by omega : b<10591)] at ip
    obtain ⟨v,_,inner,vp,d,reg⟩:=walkFull o m r u b 66 bulkAt (by dsimp [absGroup];omega) le_rfl bulkSites ip entry rp 66 le_rfl
    obtain ⟨t,br,ep,mem,et,rt⟩:=latch o v b (by omega) vp reg d.env
    have st:=d.mem mem et
    rw [show absGroup b 66=absGroup (b+1) 0 by dsimp [absGroup];omega] at st
    have sc : bulkCost b=7500*b:=by unfold bulkCost;rw [if_neg (by omega : b≠10591),Nat.sub_zero]
    change MRun o u 7491 v (7491+7*2574) 2574 at inner
    refine ⟨t,?_,ep,st,rt⟩
    have run:=(pre.trans inner).trans br
    rw [sc] at run
    by_cases more:b+1<10591
    · rw [if_pos more] at run
      unfold bulkCost;rw [if_neg (by omega : b+1≠10591),Nat.sub_zero]
      exact retime run (by omega) (by omega) (by omega)
    · rw [if_neg more] at run
      have e:b+1=10591:=by omega
      unfold bulkCost;rw [if_pos e];exact retime run (by omega) (by omega) (by omega)
end CommitGolfCandidate.RungA.Rot
