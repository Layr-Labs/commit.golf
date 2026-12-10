import CommitGolfCandidate.S16Commit
import CommitGolfCandidate.S16Opening
import CommitGolfCandidate.S16ReplaySound
import CommitGolfCandidate.S16HidingTransfer
import CommitGolfCandidate.S5CheckEvaluation
namespace CommitGolfCandidate.S16.Assembly
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 650000
attribute [local irreducible] execute readBuffer List.finRange List.range
abbrev Draw:=RungA.Tape
abbrev actualTree:=Fusion.reference
abbrev pairSalts:=R4.pairSalts
abbrev issued:=S16.issued
abbrev law:=S16.commitLaw
noncomputable def result (o : Oracle) (td : Late.Trapdoor) (p : Positions) := (Open.machineOpening o td p).choose
theorem resultLaw (o : Oracle) (td : Late.Trapdoor) (p : Positions) : Open.OpeningLaw o td p (result o td p):=(Open.machineOpening o td p).choose_spec
def rootOf (o : Oracle) (m : Message) (r : Draw) := Late.node (actualTree o m r) top 0
noncomputable def canonicalInput (o : Oracle) (m : Message) (ps : Positions) (salt : Late.SaltTape) : CheckInput :=
  let t:=S16.tree o.compression m salt
  ⟨Late.node t top 0,ps,m.restrict ps,S16.opening t salt ps⟩
def checked (o : Oracle) (x : CheckInput) := o.eval (Late.submission.scheme.check x.commitment x.positions x.values x.proof)
structure CheckerLaw : Prop where
  sound : ∀ o x,(checked o x).1=true → S16.Replay.wireValid o.compression x
  terminates : ∀ o (x : CheckInput),(S5Machine.Check.checkEvaluation o (Late.submission.run .check x)).1.exit≠.unfinished
  honest : ∀ o m ps salt,let x:=canonicalInput o m ps salt
           (checked o x).1=true ∧ (checked o x).2≤CHECK_BUDGET ps.card
variable (ch : CheckerLaw)
private theorem supported {α : Type} {p q : ProbComp α} (h : p =ᵈ q) : support p=support q := support_eq_of_evalDistEq h
theorem saltsAgree (r : Draw) : pairSalts r=LateHiding.unpackTape r := by
  funext i
  simp only [pairSalts,R4.pairSalts,LateHiding.unpackTape,Late.pairSalts,Nat.testBit_eq_decide_div_mod_eq,Nat.pow_zero,Nat.div_one]
  have lor : i.val%2=0 ∨ i.val%2=1:=by omega
  rcases lor with z|z <;> simp only [z,ite_true,ite_false,decide_true,decide_false,Bool.false_eq_true,Nat.one_ne_zero] <;> rfl

private noncomputable def viewOf (o : Oracle) (m : Message) (ps : Positions) (r : Draw) :=
    canonicalInput o m ps (pairSalts r)
private noncomputable def outcome (o : Oracle) (m : Message) (ps : Positions) (r : Draw) : Scheme.HonestResult :=
  let i:=viewOf o m ps r
  let ev:=o.eval (Late.submission.scheme.check i.commitment ps (m.restrict ps) i.proof)
  ⟨ev.1,75508990,Open.publicCalls ps,ev.2,i.proof.length⟩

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
private theorem commitView
    (o : Oracle) (m : Message) (ps : Positions) :
    ∃ td : Draw→Late.Trapdoor,
      (o.run (Late.submission.scheme.commit m) =ᵈ (($ᵗ Draw) >>= fun r=>pure ((rootOf o m r,td r),75508990))) ∧
      ∀ r,Late.submission.readProof (result o (td r) ps)=S16.opening (actualTree o m r) (pairSalts r) ps := by
  obtain ⟨s,run,works⟩:=law o m
  let td (r : Draw):=(Late.submission.readCommit (issued (s r))).2
  let f (x : Execution×Nat):=(Late.submission.readCommit x.1,x.2)
  refine ⟨td,?_,fun r=>(resultLaw o (td r) ps).bytes m r (works r).2⟩
  change (o.run (Late.submission.readCommit <$> Late.submission.run .commit m)) =ᵈ _
  rw [oracle_run_map]
  refine (run.map f).trans (distOfEq ?_)
  rw [map_bind];apply bind_congr;intro r
  rw [map_pure];apply congrArg pure
  exact Prod.ext (Prod.ext (works r).1 rfl) rfl

private theorem openRun (o : Oracle) (td : Late.Trapdoor) (ps : Positions) :
    o.run (Late.submission.run .opening (td,ps))=pure (result o td ps,Open.publicCalls ps) :=(resultLaw o td ps).run
private theorem openScheme (o : Oracle) (td : Late.Trapdoor) (ps : Positions) :
    o.run (Late.submission.scheme.opening td ps)=pure (Late.submission.readProof (result o td ps),Open.publicCalls ps) := by
  change o.run (Late.submission.readProof <$> Late.submission.run .opening (td,ps))=_
  rw [oracle_run_map,openRun,map_pure]
private theorem honest (o : Oracle) (m : Message) (ps : Positions) :
    Late.submission.scheme.honest o m ps =ᵈ (($ᵗ Draw) >>= fun r=>pure (outcome o m ps r)) := by
  obtain ⟨td,comm,proof⟩:=commitView o m ps
  unfold Scheme.honest
  refine (comm.bind_left _).trans (distOfEq ?_)
  rw [bind_assoc];apply bind_congr;intro r
  simp only [pure_bind,openScheme]
  rw [proof r];rfl

theorem referenceTranscript : S16.TranscriptLaw Late.submission.scheme := by
  intro o m ps
  obtain ⟨td,comm,proof⟩:=commitView o m ps
  unfold S16.transcript
  rw [LateHiding.run_bind]
  unfold fixedOracleRun
  refine ((comm.map Prod.fst).bind_left _).trans (distOfEq ?_)
  rw [map_bind,bind_assoc];apply bind_congr;intro r
  simp only [map_pure,pure_bind,oracle_run_bind,openScheme,oracle_run_pure,Nat.zero_add]
  rw [proof r];unfold S16.honestView S16.treeOfWords;rw [←saltsAgree];rfl

include ch in
private theorem term : Late.submission.Termination := by
  intro o prog input
  cases prog with
  | commit=>
    obtain ⟨s,run,_⟩:=law o input
    change o.run (Late.submission.run .commit input) =ᵈ
      (($ᵗ Draw) >>= fun r=>pure (issued (s r),75508990)) at run
    rw [run.prEvent_eq (fun x=>x.1.exit≠Riscv.Exit.unfinished)]
    exact prEvent_uniform_bind_pure_eq_one (fun r=>(issued (s r),75508990)) (fun x=>x.1.exit≠Riscv.Exit.unfinished)
      (fun _=>by exact (by decide : Riscv.Exit.success≠.unfinished))
  | opening=>
    rcases input with ⟨td,ps⟩;rw [openRun]
    apply (prEvent_eq_one_iff _ _).mpr;intro x hx;rw [support_pure,Set.mem_singleton_iff] at hx;subst x;change (result o td ps).exit≠.unfinished;rw [(resultLaw o td ps).success];decide
  | check=>
    have det : o.run (Late.submission.run .check input)=pure (S5Machine.Check.checkEvaluation o (Late.submission.run .check input)) := by
      by_cases fit : input.proof.length≤Late.submission.sizes.proof
      · simp only [Submission.run,fit,decide_true,ite_true];exact S5Machine.Check.execute_check_evaluation ..
      · simp only [Submission.run,fit,decide_false,Bool.false_eq_true,ite_false,oracle_run_pure,S5Machine.Check.check_evaluation_pure]
    rw [det];apply (prEvent_eq_one_iff _ _).mpr;intro x hx
    rw [support_pure,Set.mem_singleton_iff] at hx;subst x;exact ch.terminates o input

private theorem machineProperty (o : Oracle) (m : Message) (ps : Positions) :
    ∃ f : Draw→MachineResult, (o.run (Late.submission.honestMachine m ps) =ᵈ (($ᵗ Draw) >>= fun r=>pure (f r,75508990+Open.publicCalls ps))) ∧
        ∀ r,(f r).success=true ∧ (f r).commitCycles≤808012019 ∧ (ps.card=BATCH → (f r).openingCycles≤194511) := by
  obtain ⟨s,run,_⟩:=law o m
  let td (r : Draw):=(Late.submission.readCommit (issued (s r))).2
  let oe (r : Draw):=result o (td r) ps
  let f (r : Draw) : MachineResult:=⟨true,808012019,(oe r).cycles,(Late.submission.readProof (oe r)).length⟩
  refine ⟨f,?_,fun r=>⟨rfl,le_rfl,(resultLaw o _ _).price⟩⟩
  rw [Submission.honestMachine,oracle_run_bind]
  refine (run.bind_left _).trans (distOfEq ?_)
  rw [bind_assoc];apply bind_congr;intro r
  simp only [pure_bind,oracle_run_bind,openRun,oracle_run_pure,Nat.add_zero]
  change (pure ((⟨true && Late.submission.openingSucceeded (oe r),808012019,(oe r).cycles,(Late.submission.readProof (oe r)).length⟩ : MachineResult),75508990+Open.publicCalls ps) : ProbComp (MachineResult×Nat))=_
  rw [show Late.submission.openingSucceeded (oe r)=true from (resultLaw o _ _).succeeded];rfl

private theorem honestSupport (o : Oracle) (m : Message) (ps : Positions) (x : Scheme.HonestResult)
    (hx : x∈support (Late.submission.scheme.honest o m ps)) : ∃ r,x=outcome o m ps r:=by
  rw [supported (honest o m ps),mem_support_bind_iff] at hx
  obtain ⟨r,_,h⟩:=hx;exact ⟨r,by simpa only [support_pure,Set.mem_singleton_iff] using h⟩

theorem machineHiding : Late.submission.scheme.Hiding HIDING_ERROR :=
  S16Hiding.machine_hiding_of_words Late.submission.scheme referenceTranscript

include ch in
theorem certified : Certificate Late.submission 82560 808012019 194511 where
  admission:=Late.admission
  termination:=term ch
  machineSuccess:=by
    intro o m p;obtain ⟨f,run,ok⟩:=machineProperty o m p
    rw [run.prEvent_eq (fun x=>x.1.success=true)]
    exact prEvent_uniform_bind_pure_eq_one (fun r=>(f r,75508990+Open.publicCalls p)) _ (fun r=>(ok r).1)
  proverCycles:=by
    intro o m p b;obtain ⟨f,run,ok⟩:=machineProperty o m p
    rw [run.prEvent_eq (fun x=>x.1.commitCycles≤808012019 ∧ x.1.openingCycles≤194511)]
    exact prEvent_uniform_bind_pure_eq_one (fun r=>(f r,75508990+Open.publicCalls p)) _ (fun r=>⟨(ok r).2.1,(ok r).2.2 b⟩)
  completeness:=by
    intro o m p;apply (prEvent_eq_one_iff _ _).mpr;intro x hx
    obtain ⟨r,rfl⟩:=honestSupport o m p x hx
    exact (ch.honest o m p (pairSalts r)).1
  honestBudgets:=by
    intro o m p;apply (prEvent_eq_one_iff _ _).mpr;intro x hx
    obtain ⟨r,rfl⟩:=honestSupport o m p x hx
    exact ⟨by exact (by decide : 75508990≤COMMIT_BUDGET),(by change Open.publicCalls p≤OPEN_BUDGET p.card;rw [Open.callCount];unfold OPEN_BUDGET;omega),(ch.honest o m p (pairSalts r)).2⟩
  proofSize:=by
    intro o m p b;apply (prEvent_eq_one_iff _ _).mpr;intro x hx
    obtain ⟨r,rfl⟩:=honestSupport o m p x hx
    change (S16.opening _ _ p).length≤82560
    rw [opening_size,if_pos b]
  binding:=S16.Replay.binding_of_checker ch.sound
  hidingProperty:=machineHiding
end CommitGolfCandidate.S16.Assembly
