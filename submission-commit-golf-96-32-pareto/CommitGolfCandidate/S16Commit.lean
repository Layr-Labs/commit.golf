import CommitGolfCandidate.S16Loop
import CommitGolfCandidate.S16Suffix
import CommitGolfCandidate.S16Trapdoor
import CommitGolfCandidate.RungADraw
set_option Elab.async false
namespace CommitGolfCandidate.S16
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec R4
open RungA (Tape AfterDraw)
set_option maxHeartbeats 500000
set_option maxRecDepth 14000
attribute [local irreducible] execute readBuffer
abbrev issued (s : MachineState) : Execution := ⟨.success,s,808012019,75508990⟩
private theorem extend {o : Oracle} {img : Image} {s w : MachineState} {n c q tail total k : Nat}
    {e : Execution} (pre : R4.DetRun o img s n w c q)
    (post : o.run (execute img tail w true)=pure (e,k)) (split0 : total=n+tail) :
    o.run (execute img total s true)=pure (e.charge c q,q+k) := by
  subst total
  exact (pre tail).trans ((congrArg (fun z : ProbComp (Execution×Nat) =>
    (fun x : Execution×Nat=>(x.1.charge c q,q+x.2)) <$> z) post).trans (by rw [map_pure]))
private theorem charge_draw (t : MachineState) :
    ((⟨.success,t,749290713,75508990⟩ : Execution).charge 58721306 0,0+75508990)=(issued t,75508990) := by
  unfold Execution.charge issued
  simp only [show 58721306+749290713=808012019 by decide,Nat.zero_add]
private theorem uniform {o : Oracle} {image : Image} {init : MachineState} {fuel : Nat}
    (seed end_ : Tape→MachineState)
    (draw : o.run (execute image (16778266+fuel) init true) =ᵈ
      (($ᵗ Tape) >>= fun r=>(fun x : Execution×Nat=>(x.1.charge 58721306 0,x.2)) <$>
        o.run (execute image fuel (seed r) true)))
    (done_ : ∀ r,o.run (execute image fuel (seed r) true)=
      pure ((⟨.success,end_ r,749290713,75508990⟩ : Execution),75508990)) :
    o.run (execute image (16778266+fuel) init true) =ᵈ (($ᵗ Tape) >>= fun r=>pure (issued (end_ r),75508990)) := by
  refine draw.trans ?_
  apply EvalDistEq.bind_right
  intro r
  rw [done_ r,map_pure,charge_draw]

private theorem suffix (o : Oracle) (m : Message) (r : Tape) (s : MachineState) (seed : AfterDraw m r s) :
    ∃ t,Final o m r t ∧ o.run (execute (R4.submission.image .commit) (2^40-16778266) s true)=
      pure ((⟨.success,t,749290713,75508990⟩ : Execution),75508990) := by
  obtain ⟨u,pre,ip,env,input⟩:=RungA.prefixRun o m r s seed
  obtain ⟨v,groups,vp,done⟩:=Fusion.kernel o m r u ip env input
  obtain ⟨w,layers,wp,ew,cache⟩:=Upper.upperRun v vp done.env (Upper.initial input done)
  obtain ⟨z,setup,zp,mem,src,dst⟩:=Exit.setup o w wp ew
  let t:=Exit.haltState (Exit.rootCopy z)
  have certified:=exitContents (cache.mem mem) src dst
  have before : MRun o s 220727772 z 749290702 75508990:=((pre.trans groups).trans layers).trans setup
  let remaining:=2^40-16778266-220727772-11
  have ex:=Exit.commit_exit z zp src dst remaining
  have finalRun : o.run (execute (R4.submission.image .commit) (remaining+11) z true)=
      pure ((⟨.success,t,11,0⟩ : Execution),0) := by rw [ex,oracle_run_pure]
  have total:=extend before finalRun (total:=2^40-16778266) (by decide)
  exact ⟨t,certified,total⟩
theorem commitLaw (o : Oracle) (m : Message) :
    ∃ state : Tape→MachineState,
      (o.run (Late.submission.run .commit m) =ᵈ (($ᵗ Tape) >>= fun r=>pure (issued (state r),75508990))) ∧
      ∀ r,Final o m r (state r) := by
  let fuel:=2^40-16778266
  obtain ⟨u,draw,ok⟩:=RungA.draw o m fuel
  have end_ (r : Tape):=suffix o m r (u r) (ok r)
  refine ⟨fun r=>(end_ r).choose,?_,fun r=>(end_ r).choose_spec.1⟩
  have cut : Late.submission.steps .commit=16778266+fuel := by change 1099511627776=_;decide
  rw [R4.submission_run_commit Late.submission m,cut]
  exact uniform u (fun r=>(end_ r).choose) draw (fun r=>(end_ r).choose_spec.2)
end CommitGolfCandidate.S16
