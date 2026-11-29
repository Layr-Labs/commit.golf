import CommitGolfCandidate.ReconstructedHonestCapComplete
import CommitGolfCandidate.ReconstructedHonestOpeningScore

namespace CommitGolfCandidate.Reconstruction.TighterCap
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 HonestCapPlan HonestCapState HonestCapPrices
open CommitBlocks (addr)

/- The two depths that pack digits pay 103 cycles for each full header group:
7 to enter, four 19-cycle digit visits, and 20 to flush and advance. -/
def tightLevels : Nat → Nat
  | 0 => 0
  | d+1 => tightLevels d + 58 + 78*2^d + (if 8≤d+1 then 103*groups (2^d) else 0)

def tightPotential (v : Node) : Nat :=
  let d := v.depth
  let endCost := tightLevels (d-1)+2
  let groupCost := fun n j => endCost + 103*(groups n-j)
  let low := fun n => 16+(if 8≤d then groupCost n 0 else endCost)
  let collected := fun n => 26+low n + 60*n
  let scan := fun j => collected (pairs d)+18*(pairs d-j)
  let flush := fun n j => 20+groupCost n (j+1)
  match v.phase with
  | .enter => 19+tightLevels 9
  | .level => 14+scan 0
  | .scan j _ => scan j
  | .scanGuard k _ => 1+scan k
  | .collected n => collected n
  | .emit n j => low n+60*(n-j)
  | .emitGuard n k => 1+low n+60*(n-k)
  | .lowDone n => low n
  | .group n j => groupCost n j
  | .inner n j r => flush n j+19*r
  | .digitGuard n j r => 1+flush n j+19*r
  | .flush n j => flush n j
  | .groupGuard n k => 1+groupCost n k
  | .finish => endCost
  | .returned => 0

private theorem tightLevelEq (d : Nat) (pos : 0 < d) : tightPotential ⟨d,.level⟩ = tightLevels d := by
  cases d with
  | zero => contradiction
  | succ d => simp [tightPotential,tightLevels,pairs]; split_ifs <;> omega

theorem tightEntryCost : tightPotential ⟨9,.enter⟩ = 50287 := by decide

/-- Every transition modelled by the actual cutpoints preserves bounds, and
pays at least its machine segment price from a strictly decreasing potential. -/
theorem tightDecreases (v w : Node) (legalV : legal v) (edge : w ∈ next v.depth v.phase) :
    legal w ∧ fee v.phase + tightPotential w ≤ tightPotential v ∧ tightPotential w < tightPotential v := by
  rcases v with ⟨d,phase⟩
  have posPairs : 0 < pairs d := Nat.two_pow_pos _
  cases phase <;> simp only [next,List.mem_cons,List.not_mem_nil,or_false] at edge
  all_goals try contradiction
  all_goals try (rcases edge with rfl|rfl)
  all_goals try (obtain rfl := edge)
  all_goals simp only [legal,allowed,reduceCtorEq,ite_false] at legalV
  all_goals try split
  all_goals try rw [tightLevelEq (d-1) (by omega)]
  all_goals try rw [tightLevelEq 9 (by decide)]
  all_goals simp only [legal,allowed,reduceCtorEq,ite_false,ite_true,fee,tightPotential,Nat.sub_zero,groups,
    Nat.mul_zero,Nat.add_zero,Nat.zero_le,Nat.zero_lt_succ,true_and,and_true]
  all_goals try split_ifs at *
  all_goals omega

private theorem successor (v : Node) (live : v.phase ≠ .returned) : ∃ w, w ∈ next v.depth v.phase := by
  obtain ⟨d,p⟩ := v
  cases p <;> first | contradiction | exact ⟨_,List.mem_cons_self⟩

/-- For every fuel and every execution supported by the reference interpreter,
the cap consumes its phase potential before the epilogue. No restrictions on
the cap flags, digest memory, or oracle are required. -/
theorem budget_with (extra : Node → MachineState → Prop) (v : Node) (ok : legal v) (s : MachineState) (known : Matches v s)
    (start : extra v s) (coins : Bool) (tail : Nat)
    (preserve : ∀ (v w : Node) (s t : MachineState), legal v → v.phase≠.returned →
      Matches v s → extra v s → Path coins s t → w ∈ next v.depth v.phase → Matches w t → extra w t)
    (exitBound : ∀ (v : Node) (t : MachineState), v.phase=.returned → extra v t → t.pc=addr 1641 → Budget t coins tail) :
    Budget s coins (tightPotential v + tail) := by
  suffices all : ∀ m (v : Node), tightPotential v = m → legal v →
      ∀ s : MachineState, Matches v s → extra v s → Budget s coins (m+tail) from all _ v rfl ok s known start
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro v size ok s known ext
    by_cases ended : v.phase=.returned
    · have price : tightPotential v=0 := by simp [tightPotential,ended]
      have pcEnd : s.pc=addr 1641 := by simpa only [ended,pc] using known.atPc
      rw [← size,price,Nat.zero_add]
      exact exitBound v s ended ext pcEnd
    · obtain ⟨w,edge⟩ := successor v ended
      have feeLe : fee v.phase ≤ m := by have := (tightDecreases _ _ ok edge).2.1; omega
      have bound := segment (pc v.phase) (fee v.phase) (registered _ ended) s coins known.atPc
          (m-fee v.phase+tail) (by
        intro t path
        obtain ⟨w',edge',matched⟩ := HonestCapExecution.advance v ended _ _ _ ok known path
        obtain ⟨ok',cost,less⟩ := tightDecreases v w' ok edge'
        exact mono (by omega) (ih (tightPotential w') (by omega) w' rfl ok' t matched (preserve v w' s t ok ended known ext path edge' matched)))
      exact mono (by omega) bound

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 HonestCapPlan HonestCapState HonestCapInvariant
open HonestCapPrices (Budget)
open HonestRanges HonestProtected
open HonestRecordMemory (context)
open CommitBlocks (addr)

private theorem exact_const {v : Word} {n : Nat} (value : Contains (HonestRecordMemory.constant n) v) :
    v=BitVec.ofNat 64 n := BitVec.eq_of_toNat_eq (Nat.le_antisymm value.2 value.1)

/-- All saved registers and the return PC are read from the very stack used by
the record loop. The nine-level cap and its complete epilogue cost at most 50,310 cycles. -/
theorem run (s : MachineState) (pc0 : s.pc=addr 1429)
    (ready : Holds context (HonestRecordShapes.capStart 128) s) : Budget s true 50310 := by
  let start : Node := ⟨9,.enter⟩
  have ok : legal start := by simp [start,legal,allowed]
  have reg := ready.1
  have size := exact_const (reg .x7 (HonestRecordMemory.constant (3633*128)) (by decide))
  have stack := exact_const (reg .x2 _ List.mem_cons_self)
  have frame := exact_const (reg .x8 _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have know : Matches start s := ⟨pc0,frame,HonestCapStages.holds_nil _⟩
  have extra : Extra start s := ⟨stack,ready.2.2,(by rw [size]; exact HonestCapGrowth.opening_max),
     (by intro h; exact False.elim (h rfl)),trivial⟩
  have bound := budget_with Extra start ok s know extra true 23
    (fun v w s t legalV live known ext path edge matched => maintained v w s t legalV live known ext path edge matched)
    (fun v t _ ext pcEnd => by
      have saved := ext.frozen 68719476328 (by decide +kernel)
      change Contains (HonestRecordMemory.constant 4176) (t.getMem 68719476328) at saved
      exact HonestBudget.epilogue t pcEnd ext.stack (exact_const saved) ((Nat.le_add_right _ _).trans ext.cursor))
  exact bound

open CommitGolf CommitGolf.Riscv OracleComp

set_option maxRecDepth 32768
attribute [local irreducible] ArtifactEncoding.decode execute

private theorem run_opening (s : Submission) (trap : BitVec (8*s.sizes.trapdoor)) (ps : Positions) :
    s.run .opening (trap,ps)=execute (s.image .opening) (s.steps .opening) (s.initialState .opening (trap,ps)) true := rfl

/-- Every possible output of the official 128-position opening ABI costs at
most 205,844 cycles, for arbitrary trapdoor contents and oracle replies. -/
theorem abi (trap : HonestInputs.Trapdoor) (ps : Positions) (batch : ps.card=BATCH)
    (r : Execution) (hr : r∈support (Artifact.submission.run .opening (trap,ps))) :
    r.cycles≤205844 := by
  have b := HonestRecordExecution.batch trap ps batch 50310 run
  rw [run_opening] at hr
  exact b (Artifact.submission.steps .opening) r hr

/-- The same upper bound holds with probability one in the officially scored
commit-then-open game, including any correlations with the commitment's trapdoor. -/
theorem scored (π : Oracle) (msg : Message) (ps : Positions) (batch : ps.card=BATCH) :
    Pr{let out ← π.run (Artifact.submission.honestMachine msg ps)}[out.1.openingCycles≤205844]=1 := by
  apply (OracleComp.prEvent_eq_one_iff _ _).mpr
  intro r hr
  have possible := writer_support (π.world.withAddCost Oracle.callCost) _ r hr
  simp only [Submission.honestMachine,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at possible
  obtain ⟨commit,hc,opening,ho,eq⟩ := possible
  rw [eq]
  exact abi _ ps batch opening ho


end CommitGolfCandidate.Reconstruction.TighterCap
