import CommitGolfCandidate.RDCommit
import CommitGolfCandidate.RDLoop
import CommitGolfCandidate.RDWriter
import CommitGolfCandidate.S5Resources
import CommitGolfCandidate.LateHidingSalts
namespace CommitGolfCandidate.RungD.Assembly
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000
attribute [local irreducible] execute readBuffer List.finRange List.range
abbrev Draw := Tape
abbrev actualTree := RungC.tree
abbrev pairSalts := R4.pairSalts
abbrev issued := RungD.issued
abbrev law := RungD.commitLaw Tile.lowPhase
abbrev Prelude := ∀ o td ps,RebuildRun o td ps
noncomputable def result (pre : Prelude) (o : Oracle) (td : Late.Trapdoor) (ps : Positions) :=
  (complete (pre o td ps)).choose
theorem specification (pre : Prelude) (o : Oracle) (td : Late.Trapdoor) (ps : Positions) :
    Complete o td ps (result pre o td ps) := (complete (pre o td ps)).choose_spec
def rootOf (o : Oracle) (m : Message) (r : Draw) := Late.node (actualTree o m r) LOG_LENGTH 0
variable (ch : S5Machine.CheckerLaw)
private theorem supported {α : Type} {p q : ProbComp α} (h : p =ᵈ q) : support p=support q := support_eq_of_evalDistEq h
theorem saltsAgree (r : Draw) : pairSalts r=LateHiding.unpackTape r := by
  funext i
  simp only [pairSalts,R4.pairSalts,LateHiding.unpackTape,Late.pairSalts,Nat.testBit_eq_decide_div_mod_eq,Nat.pow_zero,Nat.div_one]
  have lor : i.val%2=0 ∨ i.val%2=1:=by omega
  rcases lor with z|z <;> simp only [z,ite_true,ite_false,decide_true,decide_false,Bool.false_eq_true,Nat.one_ne_zero] <;> rfl

private noncomputable def viewOf (o : Oracle) (m : Message) (ps : Positions) (r : Draw) :=
    S5Machine.canonicalInput o m ps (pairSalts r)
private noncomputable def outcome (o : Oracle) (m : Message) (ps : Positions) (r : Draw) : Scheme.HonestResult :=
  let i:=viewOf o m ps r
  let ev:=o.eval (Late.submission.scheme.check i.commitment ps (m.restrict ps) i.proof)
  ⟨ev.1,78430596,RungD.publicCalls 5 ps,ev.2,i.proof.length⟩

private theorem prEvent_uniform_bind_pure_eq_one {α β : Type} [SampleableType α]
    (f : α → β) (p : β → Prop) (h : ∀ a, p (f a)) :
    Pr{let y ← (($ᵗ α) >>= fun a => pure (f a))}[p y] = 1 := by
  have h1 : Pr{let y ← (($ᵗ α) >>= fun a => pure (f a))}[p y] =
      Pr{let y ← (($ᵗ α) >>= fun _ => (pure () : ProbComp Unit))}[True] := by
    apply prEvent_bind_congr ($ᵗ α) (fun a => pure (f a)) (fun _ => pure ()) p (fun _ => True)
    intro a
    classical
    rw [prEvent_pure, prEvent_pure]; simp [h a]
  rw [h1]
  have h2 : (fun _ : Unit => True) <$> (($ᵗ α) >>= fun _ => (pure () : ProbComp Unit)) =
      (($ᵗ α) >>= fun _ => (pure True : ProbComp Prop)) := by
    simp only [map_bind, map_pure]
  change prEvent ((fun _ : Unit => True) <$> (($ᵗ α) >>= fun _ => (pure () : ProbComp Unit))) = 1
  rw [h2, prEvent_def, OracleComp.evalDist_bind_const]
  change prEvent (pure True : ProbComp Prop) = 1
  rw [prEvent_pure_prop]; simp

private theorem distOfEq {α : Type} {p q : ProbComp α} (h : p=q) : p =ᵈ q:=h ▸ EvalDistEq.refl p
private theorem commitView (pre : Prelude)
    (o : Oracle) (m : Message) (ps : Positions) :
    ∃ td : Draw→Late.Trapdoor,
      (o.run (Late.submission.scheme.commit m) =ᵈ (($ᵗ Draw) >>= fun r=>pure ((rootOf o m r,td r),78430596))) ∧
      ∀ r,Late.submission.readProof (result pre o (td r) ps)=S5.opening (actualTree o m r) (pairSalts r) ps := by
  obtain ⟨s,run,works⟩:=law o m
  let td (r : Draw):=(Late.submission.readCommit (issued (s r))).2
  let f (x : Execution×Nat):=(Late.submission.readCommit x.1,x.2)
  refine ⟨td,?_,fun r=>(specification pre o (td r) ps).bytes m r (works r).2⟩
  change (o.run (Late.submission.readCommit <$> Late.submission.run .commit m)) =ᵈ _
  rw [oracle_run_map]
  refine (run.map f).trans (distOfEq ?_)
  rw [map_bind];apply bind_congr;intro r
  rw [map_pure];apply congrArg pure
  exact Prod.ext (Prod.ext (works r).1 rfl) rfl

private theorem openRun (pre : Prelude) (o : Oracle) (td : Late.Trapdoor) (ps : Positions) :
    o.run (Late.submission.run .opening (td,ps))=pure (result pre o td ps,RungD.publicCalls 5 ps) :=(specification pre o td ps).run
private theorem openScheme (pre : Prelude) (o : Oracle) (td : Late.Trapdoor) (ps : Positions) :
    o.run (Late.submission.scheme.opening td ps)=pure (Late.submission.readProof (result pre o td ps),RungD.publicCalls 5 ps) := by
  change o.run (Late.submission.readProof <$> Late.submission.run .opening (td,ps))=_
  rw [oracle_run_map,openRun pre,map_pure]
private theorem honest (pre : Prelude) (o : Oracle) (m : Message) (ps : Positions) :
    Late.submission.scheme.honest o m ps =ᵈ (($ᵗ Draw) >>= fun r=>pure (outcome o m ps r)) := by
  obtain ⟨td,comm,proof⟩:=commitView pre o m ps
  unfold Scheme.honest
  refine (comm.bind_left _).trans (distOfEq ?_)
  rw [bind_assoc];apply bind_congr;intro r
  simp only [pure_bind,openScheme pre]
  rw [proof r];rfl

def transcript (scheme : Scheme) (m : Message) (ps : Positions) : OracleComp World (Commitment × Proof) := do
  let c ← scheme.commit m
  let p ← scheme.opening c.2 ps
  pure (c.1,p)
theorem referenceTranscript (pre : Prelude) (o : Oracle) (m : Message) (ps : Positions) :
    fixedOracleRun o (transcript Late.submission.scheme m ps) =ᵈ
      (($ᵗ Draw) >>= fun r=>pure (Late.node (S5Hiding.tree o.compression m (LateHiding.unpackTape r)) LOG_LENGTH 0,
        S5.opening (S5Hiding.tree o.compression m (LateHiding.unpackTape r)) (LateHiding.unpackTape r) ps)) := by
  obtain ⟨td,comm,proof⟩:=commitView pre o m ps
  unfold transcript
  rw [LateHiding.run_bind]
  unfold fixedOracleRun
  refine ((comm.map Prod.fst).bind_left _).trans (distOfEq ?_)
  rw [map_bind,bind_assoc];apply bind_congr;intro r
  simp only [map_pure,pure_bind,oracle_run_bind,openScheme pre,oracle_run_pure,Nat.zero_add]
  rw [proof r,←saltsAgree];rfl

include ch in
private theorem term (pre : Prelude) : Late.submission.Termination := by
  intro o prog input
  cases prog with
  | commit=>
    obtain ⟨s,run,_⟩:=law o input
    change o.run (Late.submission.run .commit input) =ᵈ
      (($ᵗ Draw) >>= fun r=>pure (issued (s r),78430596)) at run
    rw [run.prEvent_eq (fun x=>x.1.exit≠Riscv.Exit.unfinished)]
    exact prEvent_uniform_bind_pure_eq_one (fun r=>(issued (s r),78430596)) (fun x=>x.1.exit≠Riscv.Exit.unfinished)
      (fun _=>by exact (by decide : Riscv.Exit.success≠.unfinished))
  | opening=>
    rcases input with ⟨td,ps⟩;rw [openRun pre]
    apply (prEvent_eq_one_iff _ _).mpr;intro x hx;rw [support_pure,Set.mem_singleton_iff] at hx;subst x;change (result pre o td ps).exit≠.unfinished;rw [(specification pre o td ps).exit];decide
  | check=>
    have det : o.run (Late.submission.run .check input)=pure (S5Machine.Check.checkEvaluation o (Late.submission.run .check input)) := by
      by_cases fit : input.proof.length≤Late.submission.sizes.proof
      · simp only [Submission.run,fit,decide_true,ite_true];exact S5Machine.Check.execute_check_evaluation ..
      · simp only [Submission.run,fit,decide_false,Bool.false_eq_true,ite_false,oracle_run_pure,S5Machine.Check.check_evaluation_pure]
    rw [det];apply (prEvent_eq_one_iff _ _).mpr;intro x hx
    rw [support_pure,Set.mem_singleton_iff] at hx;subst x;exact ch.terminates o input

private theorem machineProperty (pre : Prelude) (o : Oracle) (m : Message) (ps : Positions) :
    ∃ f : Draw→MachineResult, (o.run (Late.submission.honestMachine m ps) =ᵈ (($ᵗ Draw) >>= fun r=>pure (f r,78430596+RungD.publicCalls 5 ps))) ∧
        ∀ r,(f r).success=true ∧ (f r).commitCycles≤837074395 ∧ (ps.card=BATCH → (f r).openingCycles≤107688) := by
  obtain ⟨s,run,_⟩:=law o m
  let td (r : Draw):=(Late.submission.readCommit (issued (s r))).2
  let oe (r : Draw):=result pre o (td r) ps
  let f (r : Draw) : MachineResult:=⟨true,837074395,(oe r).cycles,(Late.submission.readProof (oe r)).length⟩
  refine ⟨f,?_,fun r=>⟨rfl,le_rfl,(specification pre o _ _).price⟩⟩
  rw [Submission.honestMachine,oracle_run_bind]
  refine (run.bind_left _).trans (distOfEq ?_)
  rw [bind_assoc];apply bind_congr;intro r
  simp only [pure_bind,oracle_run_bind,openRun pre,oracle_run_pure,Nat.add_zero]
  change (pure ((⟨true && Late.submission.openingSucceeded (oe r),837074395,(oe r).cycles,(Late.submission.readProof (oe r)).length⟩ : MachineResult),78430596+RungD.publicCalls 5 ps) : ProbComp (MachineResult×Nat))=_
  rw [show Late.submission.openingSucceeded (oe r)=true from (specification pre o (td r) ps).succeeded];rfl

private theorem honestSupport (pre : Prelude) (o : Oracle) (m : Message) (ps : Positions) (x : Scheme.HonestResult)
    (hx : x∈support (Late.submission.scheme.honest o m ps)) : ∃ r,x=outcome o m ps r:=by
  rw [supported (honest pre o m ps),mem_support_bind_iff] at hx
  obtain ⟨r,_,h⟩:=hx;exact ⟨r,by simpa only [support_pure,Set.mem_singleton_iff] using h⟩

include ch in
theorem certified (pre : Prelude) (hidden : Late.submission.scheme.Hiding HIDING_ERROR) : Certificate Late.submission 69380 837074395 107688 where
  admission:=Late.admission
  termination:=term ch pre
  machineSuccess:=by
    intro o m p;obtain ⟨f,run,ok⟩:=machineProperty pre o m p
    rw [run.prEvent_eq (fun x=>x.1.success=true)]
    exact prEvent_uniform_bind_pure_eq_one (fun r=>(f r,78430596+RungD.publicCalls 5 p)) _ (fun r=>(ok r).1)
  proverCycles:=by
    intro o m p b;obtain ⟨f,run,ok⟩:=machineProperty pre o m p
    rw [run.prEvent_eq (fun x=>x.1.commitCycles≤837074395 ∧ x.1.openingCycles≤107688)]
    exact prEvent_uniform_bind_pure_eq_one (fun r=>(f r,78430596+RungD.publicCalls 5 p)) _ (fun r=>⟨(ok r).2.1,(ok r).2.2 b⟩)
  completeness:=by
    intro o m p;apply (prEvent_eq_one_iff _ _).mpr;intro x hx
    obtain ⟨r,rfl⟩:=honestSupport pre o m p x hx
    exact (ch.honest o m p (pairSalts r)).1
  honestBudgets:=by
    intro o m p;apply (prEvent_eq_one_iff _ _).mpr;intro x hx
    obtain ⟨r,rfl⟩:=honestSupport pre o m p x hx
    exact ⟨by exact (by decide : 78430596≤COMMIT_BUDGET),RungD.calls_le 5 (Or.inr (Or.inl rfl)) p,(ch.honest o m p (pairSalts r)).2⟩
  proofSize:=by
    intro o m p b;apply (prEvent_eq_one_iff _ _).mpr;intro x hx
    obtain ⟨r,rfl⟩:=honestSupport pre o m p x hx
    change (S5.opening _ _ p).length≤69380
    simp only [S5.opening,if_pos b,List.length_map,List.length_range,le_refl]
  binding:=S5.check_binding ch.replay
  hidingProperty:=hidden
end CommitGolfCandidate.RungD.Assembly
