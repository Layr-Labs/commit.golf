import CommitGolfCandidate.W64OpeningHandoff
import CommitGolfCandidate.W64WriterStart

set_option pp.maxSteps 180

-- W64OpenRun
namespace CommitGolfCandidate.W64.OpenRun
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.RV64
open TwoPermutationPrototype.GroupedOpening (virtualTd keyOf)
open TwoPermutationPrototype.GroupedOpening.Layout2F (Ready loopTrace loopSteps loopCycles loopCalls)
open ReplayStep Initial Seg
set_option autoImplicit false
set_option Elab.async false
set_option pp.maxSteps 180
set_option maxHeartbeats 400000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode virtualTd loopTrace loopSteps loopCycles loopCalls

def rebuilding (td : TD) (p : Positions) : Trace := do
  let t ← positions p p.card 0 (beginAt td p)
  return returned t
noncomputable def rebuilt (o : Oracle) (td : TD) (p : Positions) := returned (fixedPositions o p p.card 0 (beginAt td p))

theorem counted (o : Oracle) (td : TD) (p : Positions) :
    o.run (rebuilding td p)=pure (rebuilt o td p,62*p.card) := by
  rw [rebuilding,oracle_run_bind,counted_positions,pure_bind];simp only [oracle_run_pure,pure_bind,Nat.add_zero,rebuilt]

def replaySteps (p : Positions) := 36+OpeningCode.dispSteps (p.card%128)+posSteps p.card

theorem replay_run (td : TD) (p : Positions) (nz : 0< p.card) :
    Runs image (orig td p) (rebuilding td p) (replaySteps p) (62*p.card) := by
  let st:=Handoff.start td p nz
  have cm:=cells td p nz
  have ind : IndexWords (beginAt td p) p:=index td p nz
  have a:=run_enter (orig td p) rfl (nonzero td p nz)
  have a2 : Runs image (entered td p) (Pure.pure (beginAt td p)) (OpeningCode.dispSteps (p.card%128)) 0 :=
    deterministic (OpeningCode.dispatch_run _ _ (Nat.mod_lt _ (by decide)) (entered_pc td p nz) (entered_low td p nz))
  have b:=run_positions _ _ p p.card 0 (by omega) st _ cm ind
  have c:=compose (next:=fun t => Pure.pure (returned t)) b (by
    intro t hit
    have done_:=(post_positions _ _ t p p.card 0 (by omega) st _ cm ind hit).1
    exact return_run t done_.pc)
  have d2:=compose (next:=fun _ => rebuilding td p) a2 (by
    intro t hit;simp only [support_pure,Set.mem_singleton_iff] at hit;subst t;exact c)
  have d:=compose (next:=fun _ => rebuilding td p) a (by
    intro t hit;simp only [support_pure,Set.mem_singleton_iff] at hit;subst t
    simpa only [pure_bind,entered] using d2)
  rw [replaySteps,show 36+OpeningCode.dispSteps (p.card%128)+posSteps p.card=25+(OpeningCode.dispSteps (p.card%128)+(posSteps p.card+11)) by omega]
  simpa only [pure_bind,Nat.zero_add,Nat.add_zero] using d

theorem exit (td : TD) (p : Positions) (nz : 0< p.card) (t : MachineState) (hit : t∈support (rebuilding td p)) :
    GroupedOpening.legal WriterFrame.tailRows t ∧ Ready (virtualTd t) p (keyOf (virtualTd t)) (WriterFrame.writerStart t) 0 := by
  simp only [rebuilding,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hit
  obtain ⟨u,ran,rfl⟩:=hit
  obtain ⟨fin,keep,heap,m⟩:=post_positions _ _ u p p.card 0 (by omega) (Handoff.start td p nz) _ (cells td p nz) (index td p nz) ran
  exact WriterFrame.begin (virtualTd (returned u)) p nz _ (Handoff.relation td p nz u heap m keep (Handoff.final_cursor _ _ fin))

def rest (p : Positions) := 549755813888-(replaySteps p+9+loopSteps p p.card 0)
private theorem allowance (p : Positions) :
    W64.actual.steps .opening=replaySteps p+(9+(loopSteps p p.card 0+rest p)) ∧ 5+2^30≤ rest p := by
  have n:=GroupedOpening.Layout2.card_bound p
  have ps:=pos_steps_le p.card
  have ds:=OpeningCode.disp_le (p.card%128)
  have q:=GroupedOpening.Layout2F.loop_steps_bound p p.card 0
  change 549755813888=_ ∧ _;unfold rest replaySteps;omega

def price (p : Positions) := 45+OpeningCode.dispSteps (p.card%128)+posSteps p.card+434*p.card+loopCycles p p.card 0
def calls (p : Positions) := 62*p.card+loopCalls p p.card 0
def writer (t : MachineState) (p : Positions) := loopTrace p p.card 0 (WriterFrame.writerStart t)

private theorem hand (td : TD) (p : Positions) (nz : 0< p.card) (s : MachineState) (h : s∈support (rebuilding td p)) :
    execute image (9+(loopSteps p p.card 0+rest p)) s true =
      (do let u ← writer s p; let z ← execute image (rest p) u true
          return z.charge (9+loopCycles p p.card 0) (loopCalls p p.card 0)) := by
  obtain ⟨legal,ready⟩:=exit td p nz s h
  rw [WriterFrame.run s legal,GroupedOpening.Layout2F.w64_loop_run (virtualTd s) p (keyOf (virtualTd s)) _ p.card 0 _ ready (by omega)]
  simp only [writer,bind_assoc,pure_bind]
  apply bind_congr;intro u;apply bind_congr;intro z;apply congrArg Pure.pure;cases z
  simp [Execution.charge,Nat.add_assoc]

private theorem open_run_from (a : Submission) (td : BitVec (8*a.sizes.trapdoor)) (p : Positions) :
    a.run .opening (td,p)=execute (a.image .opening) (a.steps .opening) (a.initialState .opening (td,p)) true := rfl

private theorem at_loader (td : TD) (p : Positions) (nz : 0< p.card) :
    execute image (replaySteps p+(9+(loopSteps p p.card 0+rest p))) (orig td p) true =
      (do let t ← rebuilding td p;let u ← writer t p;let z ← execute image (rest p) u true
          return z.charge (price p) (calls p)) := by
  rw [replay_run td p nz _]
  apply bind_congr_of_forall_mem_support;intro t hit
  rw [hand td p nz t hit]
  simp only [bind_assoc,pure_bind];apply bind_congr;intro u;apply bind_congr;intro z;apply congrArg Pure.pure
  cases z;simp [Execution.charge,price,calls,replaySteps] <;> omega

theorem exposed (td : TD) (p : Positions) (nz : 0< p.card) :
    W64.actual.run .opening (td,p)=(do
      let t ← rebuilding td p
      let u ← writer t p
      let z ← execute image (rest p) u true
      return z.charge (price p) (calls p)) := by
  have a:=congrArg (fun s => execute image (W64.actual.steps .opening) s true) (OpenLoader.eq td p)
  have b:=congrArg (fun n => execute image n (orig td p) true) (allowance p).1
  exact (open_run_from W64.actual td p).trans (a.trans (b.trans (at_loader td p nz)))

theorem room (p : Positions) : 5+2^30≤ rest p := (allowance p).2

end CommitGolfCandidate.W64.OpenRun
