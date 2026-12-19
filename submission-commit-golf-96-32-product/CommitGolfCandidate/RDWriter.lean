import CommitGolfCandidate.RungAArithmetic
import CommitGolfCandidate.RDBatch
import CommitGolfCandidate.RDNormal
import CommitGolfCandidate.S10Opening
import CommitGolfCandidate.S4NormalFinish
set_option Elab.async false
namespace CommitGolfCandidate.RungD
open RungA (DetRun image WriterEntry perIndex)
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open S4.Open (ReadyAtOne Resumed initial)
private abbrev commit := Late.submission.image .commit
private abbrev sub := RungA.program commit image
def RebuildRun (o : Oracle) (td : Late.Trapdoor) (ps : Positions) : Prop :=
  ∃ s n c after, DetRun o image (initial td ps) n s c (publicCalls 5 ps) ∧
    n≤600*ps.card+64 ∧ (ps.card=BATCH → c≤42546) ∧ ReadyAtOne after ps s ∧
    ∀ m r,Cached 5 o m r td → (ps.card=BATCH → BatchReads o m r after ps) ∧ (ps.card≠BATCH → Reads o m r after ps)
structure Complete (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (e : Execution) : Prop where
  run : o.run (sub.run .opening (td,ps))=pure (e,publicCalls 5 ps)
  exit : e.exit=.success
  succeeded : sub.openingSucceeded e=true
  counted : e.oracleCalls=publicCalls 5 ps
  price : ps.card=BATCH → e.cycles≤98174
  bytes : ∀ m r,Cached 5 o m r td → sub.readProof e=S5.opening (tree o m r) (R4.pairSalts r) ps

private theorem rawABI (td : Late.Trapdoor) (ps : Positions) :
    sub.run .opening (td,ps)=execute image 1099511627776 (initial td ps) true:=by
  have abi (c : Submission) (a : BitVec (8*c.sizes.trapdoor)) :
    c.run .opening (a,ps)=execute (c.image .opening) (c.steps .opening) (c.initialState .opening (a,ps)) true:=rfl
  exact abi sub td

attribute [local irreducible] execute
theorem complete {o td ps} (pre : RebuildRun o td ps) : ∃ e, Complete o td ps e := by
  obtain ⟨s,n,c,after,path,maxSteps,price,entry,built⟩:=pre
  have k : ps.card≤16777216:=by change ps.card≤LENGTH;simpa using Finset.card_le_univ ps
  let remaining:=1099511627776-n
  have fuel : 1099511627776=n+remaining:=by dsimp [remaining];omega
  have suffix : ∃ e,execute image remaining s true=pure e ∧ e.exit=.success ∧ sub.openingSucceeded e=true ∧ e.oracleCalls=0 ∧
      (ps.card=BATCH → e.cycles≤55628) ∧ ∀ m r,Cached 5 o m r td → sub.readProof e=S5.opening (tree o m r) (R4.pairSalts r) ps := by
    by_cases batch:ps.card=BATCH
    · obtain ⟨e,run,ex,ok,q,cy,bytes⟩:=S10.batchResumed after ps _ _ (S10.rawStorage after) batch s entry remaining (by omega)
      exact ⟨e,run,ex,ok,q,fun _=>cy.le,fun _ _ f=>(bytes ⟨rawMasked ((built _ _ f).1 batch) batch,rawCapMasked ((built _ _ f).1 batch)⟩).trans (batchBytes ((built _ _ f).1 batch) batch)⟩
    · obtain ⟨e,run⟩:=S4.Open.ordinaryResumed after ps batch s entry remaining (by omega)
      exact ⟨e,run.run,run.exit,run.success,run.noCalls,fun h=>(batch h).elim,fun _ _ f=>run.bytes.trans (ordinaryBytes ((built _ _ f).2 batch) batch)⟩
  obtain ⟨e,tail,ex,success,calls,cy,bytes⟩:=suffix
  let q:=publicCalls 5 ps
  refine ⟨e.charge c q,⟨?_,ex,success,?_,?_,?_⟩⟩
  · rw [rawABI,fuel,path remaining,tail,oracle_run_pure,map_pure];simp only [Nat.add_zero];rfl
  · change q+e.oracleCalls=q;rw [calls,Nat.add_zero]
  · intro batch;change c+e.cycles≤98174;have:=price batch;have:=cy batch;omega
  · intro m r h;exact bytes m r h

end CommitGolfCandidate.RungD
