import CommitGolfCandidate.S16CheckSystem
import CommitGolfCandidate.S5CapPairs
import CommitGolfCandidate.S5BatchJudge
import CommitGolfCandidate.S5UpperLoop
import CommitGolfCandidate.S5RootJudge
set_option Elab.async false
namespace CommitGolfCandidate.S5Machine.Check
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
theorem batch_checker : BatchChecker := by
  intro o x s card size pc regs mem
  have eqv : S16.Replay.readView x=S16.VerifyAuth.asView (view true x):=by
    unfold S16.Replay.readView;rw [decide_eq_true card]
  have law : S16.Replay.wireValid o.compression x ↔ Consistent o.compression x 128 ∧ rootMatches o.compression x 0 := by
    rw [S16.Replay.wireValid,if_pos card,eqv,batch_condition]
    exact ⟨And.right,fun h=>⟨size,h⟩⟩
  rcases batch_rows o x 0 128 s card rfl pc regs (buckets_initial _ _ _ mem) (fun _ h=>by omega) with good|bad
  · obtain ⟨all,⟨u,k,lim,rows,ep,rr,table⟩⟩:=good
    obtain ⟨v,first,zero⟩:=slot_entry o x u ep rr table
    obtain ⟨w,b,bs,read,slots_⟩:=slots o x 0 180 v (by decide) zero
    obtain ⟨z,entry,start⟩:=pair_entry o x w slots_
    obtain ⟨a,n,q,ns,qs,pair,done_⟩:=pairs o x 0 180 z start (by decide)
    obtain ⟨t,m,ms,up_,tip,env,evidence,cache⟩:=build_upper o x a done_
    obtain ⟨last,j,jl,cmp,ip,_,_⟩:=root_judge o x t false 0 tip env cache
    have end_ : Outcome o t (rootMatches o.compression x 0) 22 0:=by
      by_cases ok:rootMatches o.compression x 0
      · rw [if_pos ok] at ip
        exact ⟨⟨j+3,0,.success,by omega,le_rfl,by decide,⟨fun _=>ok,fun _=>rfl⟩,cmp.finish (verdict o last true ip)⟩⟩
      · rw [if_neg ok] at ip
        exact ⟨⟨j+3,0,.failure,by omega,le_rfl,by decide,reject_iff ok,cmp.finish (verdict o last false ip)⟩⟩
    have flow:=((((rows.trans first).trans read).trans entry).trans pair).trans up_
    exact (Outcome.prefix flow end_).weaken (Iff.trans ⟨fun h=>⟨all,h⟩,And.right⟩ law.symm) (by omega) (by omega)
  · obtain ⟨invalid,⟨k,q,lim,qs,rejected⟩⟩:=bad
    exact ⟨⟨k,q,.failure,by omega,by omega,by decide,reject_iff (fun ok=>invalid (law.mp ok).1),rejected⟩⟩
end CommitGolfCandidate.S5Machine.Check
