import CommitGolfCandidate.ReconstructedHonestRecordIteration

/-!
# Alignment-aware record prices

`HonestRecordCost.record` prices one record by a static ranking: the longest
control-flow path from word 143 to the next record or the cap, 1,190 cycles.
That path takes every "the bit field spills into the next word" branch.  Which
of those branches a record really takes is fixed by its bit cursor
`x7 = 3633 * i`, and the existing checkpoint shapes `current i k` already
record this cursor (and the other alignment-dependent registers) exactly.

`walk` is the region-block checker of `HonestRegionBlocks.check` with a
cycle budget.  It follows every decoded successor of every instruction from
the record entry; at each inner checkpoint it first requires the abstract state
to fit that record's checkpoint shape and then continues from the shape itself,
so the abstract state never grows; it stops at the record exit (the next record
or the cap).  Every path must pay its instruction prices out of the budget.
Branches whose operands are known in the abstract state follow only the taken
arm, so the budget only has to cover paths consistent with the record index.
-/

namespace CommitGolfCandidate.Reconstruction.HonestRecordWalk
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp HonestRanges HonestRegionStep HonestProtected HonestCuts
open HonestRecordMemory HonestRecordShapes
open CommitBlocks (addr)

set_option maxRecDepth 65536

/-- One budgeted segment.  `exit` targets end a path.  `stop` targets must fit
their `post` shape and be charged their own table price `price'`; other targets
are followed with the remaining budget. -/
def walk {n : Nat} (c : Context) (packed : ArtifactEncoding.Packed n)
    (stop exit : Word → Bool) (post : Word → Option Shape) (table : Word → Nat) :
    Nat → Word → Abstract → Nat → Bool
  | 0,_,_,_ => false
  | k+1,pc,a,budget =>
    match HonestBlocks.readOp packed pc with
    | none => false
    | some op =>
      HonestRegionBlocks.callable a op && HonestFlow.direct op && safe c a op &&
        decide (HonestFlow.price op ≤ budget) &&
        (HonestAbstract.destinations pc (exactFile a.regs) op).all (fun target =>
          if exit target then true
          else if stop target then
            match post target with
            | none => false
            | some shape => fits (advance a op) shape && decide (table target+HonestFlow.price op ≤ budget)
          else walk c packed stop exit post table k target (advance a op) (budget-HonestFlow.price op))

/-- The smallest budget accepted by `walk` (used only to generate the tables). -/
def need {n : Nat} (c : Context) (packed : ArtifactEncoding.Packed n)
    (stop exit : Word → Bool) (post : Word → Option Shape) (table : Word → Nat) :
    Nat → Word → Abstract → Option Nat
  | 0,_,_ => none
  | k+1,pc,a =>
    match HonestBlocks.readOp packed pc with
    | none => none
    | some op =>
      if HonestRegionBlocks.callable a op && HonestFlow.direct op && safe c a op then
        let rest := (HonestAbstract.destinations pc (exactFile a.regs) op).map (fun target =>
          if exit target then some 0
          else if stop target then
            match post target with
            | none => none
            | some shape => if fits (advance a op) shape then some (table target) else none
          else need c packed stop exit post table k target (advance a op))
        if rest.all Option.isSome then some (HonestFlow.price op + (rest.map (·.getD 0)).foldl max 0) else none
      else none

private theorem unfold_step {im : Image} {coins : Bool} {s : MachineState} {f : Nat} {r : Execution}
    (run : r ∈ support (execute im (f+1) s coins)) : ∃ mid, mid ∈ support (execute im 1 s coins) ∧
      ((mid.exit=.unfinished ∧ ∃ out, out ∈ support (execute im f mid.state coins) ∧ r.cycles=mid.cycles+out.cycles) ∨
       (mid.exit≠.unfinished ∧ r=mid)) := by
  rw [show f+1=1+f by omega,execute_add,mem_support_bind_iff] at run
  obtain ⟨mid,first,rest⟩ := run
  refine ⟨mid,first,?_⟩
  by_cases cont : mid.exit=.unfinished
  · simp only [resume,cont,ite_true,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at rest
    obtain ⟨out,remain,rfl⟩ := rest
    exact Or.inl ⟨cont,out,remain,rfl⟩
  · simp only [resume,cont,ite_false,support_pure,Set.mem_singleton_iff] at rest
    exact Or.inr ⟨cont,rest⟩

/-- Soundness: if every checkpoint segment is certified with its table price,
every real execution from a state described by `a` costs at most the budget
plus whatever any reachable exit state can still cost. -/
theorem sound {n : Nat} (c : Context) (packed : ArtifactEncoding.Packed n) (im : Image)
    (code : im.code=ArtifactEncoding.decode 32 packed) (small : 4096+4*n<2^64)
    (stop exit : Word → Bool) (post : Word → Option Shape) (table : Word → Nat) (height : Nat)
    (cover : ∀ pc shape, post pc=some shape → walk c packed stop exit post table height pc (shape.model c) (table pc)=true)
    (coins : Bool) (tail : Nat) (fuel : Nat) :
    ∀ (clock : Nat) (pc : Word) (a : Abstract) (budget : Nat),
    walk c packed stop exit post table clock pc a budget=true →
    ∀ (s : MachineState), s.pc=pc → Models s a → (∀ q, protects c q=true → a.ram q=c.fixed q) →
    (∀ t, Reaches im coins exit s t → ∀ f r, r ∈ support (execute im f t coins) → r.cycles ≤ tail) →
    ∀ (r : Execution), r ∈ support (execute im fuel s coins) → r.cycles ≤ budget+tail := by
  induction fuel with
  | zero =>
    intro _ _ _ _ _ s _ _ _ _ r run
    simp only [execute,support_pure,Set.mem_singleton_iff] at run; subst r; exact Nat.zero_le _
  | succ f ih =>
    intro clock pc a budget cert s entry meaning frozen boundary r run
    cases clock with
    | zero => simp [walk] at cert
    | succ k =>
      cases opAt : HonestBlocks.readOp packed pc with
      | none => simp [walk,opAt] at cert
      | some op =>
        simp only [walk,opAt,Bool.and_eq_true,decide_eq_true_eq] at cert
        obtain ⟨⟨⟨⟨call,direct⟩,safeOp⟩,priceLe⟩,edges⟩ := cert
        have pub : op=.base .ECALL → s.getReg .x5=0 := by
          rintro rfl
          simp only [HonestRegionBlocks.callable,isQuery,Bool.not_true,Bool.false_or,beq_iff_eq] at call
          exact singleton_ok (meaning.1 _) call
        have fetch := HonestBlocks.fetch_op packed im code small s op (entry ▸ opAt)
        obtain ⟨mid,first,cases⟩ := unfold_step run
        have paid := (HonestFlow.charged_successors im s op coins fetch direct pub mid first).1
        rcases cases with ⟨cont,out,remain,total⟩ | ⟨_,rfl⟩
        · obtain ⟨dest,next⟩ := one im s coins a op meaning fetch direct pub mid first cont
          rw [entry] at dest
          have edge := List.all_eq_true.mp edges _ dest
          have keep (q : Word) (present : protects c q=true) : (advance a op).ram q=c.fixed q :=
            (unchanged c a s op meaning safeOp q present).trans (frozen _ present)
          rw [total]
          cases ex : exit mid.state.pc with
          | true =>
            have b := boundary _ (.hit first cont ex) f out remain
            omega
          | false =>
            simp only [ex,Bool.false_eq_true,ite_false] at edge
            have later : ∀ t, Reaches im coins exit mid.state t →
                ∀ f r, r ∈ support (execute im f t coins) → r.cycles ≤ tail :=
              fun t w => boundary t (.more first cont ex w)
            cases st : stop mid.state.pc with
            | true =>
              simp only [st,ite_true] at edge
              cases shapeAt : post mid.state.pc with
              | none => simp [shapeAt] at edge
              | some sh =>
                simp only [shapeAt,Bool.and_eq_true,decide_eq_true_eq] at edge
                obtain ⟨fit,charge⟩ := edge
                have facts := fits_ok next fit
                have holds : Holds c sh mid.state :=
                  ⟨facts.1,facts.2,fun q present => (keep q present) ▸ next.2 q⟩
                have b := ih height _ _ _ (cover _ _ shapeAt) mid.state rfl (models_shape holds)
                  (fun q h => by simp only [Shape.model,h,ite_true]) later out remain
                omega
            | false =>
              simp only [st,Bool.false_eq_true,ite_false] at edge
              have b := ih k _ _ _ edge mid.state rfl next keep later out remain
              omega
        · omega

end CommitGolfCandidate.Reconstruction.HonestRecordWalk
