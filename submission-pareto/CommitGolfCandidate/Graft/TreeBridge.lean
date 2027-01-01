import CommitGolfCandidate.Graft.CommitGlue
import CommitGolfCandidate.HidingDistribution

/-! Deterministic form of the tree-phase obligation.

After the rival leaf tile the commit image draws no more coins, so for a fixed oracle the rest of the run is a
plain fuelled interpreter `run0` (public calls answered by the oracle, RANDOM refused, halt on `x5 = 1`).
`run0_execute` turns a successful `run0` run into the exact fixed-oracle distribution of `execute`, and
`tree_of_run0` turns the deterministic tree statement `TreeRuns` (root and `GraftInv` read from the final state)
into the `tree` hypothesis of `commit_meaning_of_phases`. The tree proof (f2349aa1 C20A, `follow` with no draws)
only has to land in `TreeRuns`. -/

namespace CommitGolfCandidate.Graft
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp CommitGolfCandidate
open CommitGolfCandidate.Permutation.NonceChain (Key)

set_option autoImplicit false

local instance treeBridgeDiscrete {α : Type} : MeasurableSpace α := ⊤

/-- Coin-free fuelled interpreter; `some fin` exactly when the run halts successfully in state `fin`. -/
def run0 (o : Oracle) (image : Image) : Nat → MachineState → Option MachineState
  | 0, _ => none
  | f+1, s =>
    match fetch image s with
    | none => none
    | some (.base .ECALL) =>
      if s.getReg .x5 = 0 then
        match oracleInput s with
        | none => none
        | some u => run0 o image f (writeOracleAnswer s (s.getReg .x12) u (o.answer (m := Id) u))
      else if s.getReg .x5 = 1 then
        if s.getReg .x10 = 0 then some s else none
      else none
    | some instruction =>
      match ordinaryStep s instruction with
      | none => none
      | some n => run0 o image f n

private theorem charged (o : Oracle) (x : OracleComp World Execution) (e : Execution) (c k : Nat)
    (h : fixedOracleRun o x = pure e) :
    fixedOracleRun o (do let r ← x; return r.charge c k) = pure (e.charge c k) := by
  rw [fixed_oracle_run_bind, h, pure_bind, fixed_oracle_run_pure]

theorem run0_execute (o : Oracle) (image : Image) (f : Nat) (s fin : MachineState)
    (h : run0 o image f s = some fin) :
    ∃ e : Execution, e.state = fin ∧ fixedOracleRun o (execute image f s true) = pure e := by
  induction f generalizing s with
  | zero => simp [run0] at h
  | succ f ih =>
    simp only [run0] at h
    rw [execute]
    split
    · rename_i hf; simp [hf] at h
    · rename_i hf
      simp only [hf] at h
      split
      · rename_i tag
        simp only [tag, ↓reduceIte] at h
        split
        · rename_i hx; simp [hx] at h
        · rename_i u hx
          simp only [hx] at h
          obtain ⟨e, he, run⟩ := ih _ h
          refine ⟨e.charge (oracleCycles u) 1, by cases e; exact he, ?_⟩
          rw [fixed_oracle_run_public]
          exact charged o _ e _ _ run
      · rename_i nz
        simp only [nz, ↓reduceIte] at h
        split
        · rename_i one
          simp only [one, ↓reduceIte] at h
          by_cases z : s.getReg .x10 = 0
          · simp only [z, ↓reduceIte, Option.some.injEq] at h
            exact ⟨_, h, fixed_oracle_run_pure o _⟩
          · rw [if_neg z] at h; cases h
        · rename_i no
          simp only [no, ↓reduceIte] at h
          simp at h
    · rename_i ins ne hf
      simp only [hf] at h
      split
      · rename_i hx; simp [hx] at h
      · rename_i n hn
        simp only [hn] at h
        obtain ⟨e, he, run⟩ := ih _ h
        exact ⟨e.charge (instructionCycles ins) 0, by cases e; exact he, charged o _ e _ _ run⟩

/-- Deterministic tree-phase statement for a commit image `image` and fuel `fuel`: from every `LeafGood` state
the run halts successfully, and the final state holds the graft root at the commitment and a trapdoor with
`GraftInv`. -/
def TreeRuns (s : Submission) (image : Image) (fuel : Nat) : Prop :=
  ∀ (o : Oracle) (m : Message) (k : Key) (st : MachineState), LeafGood o m k st →
    ∃ fin, run0 o image fuel st = some fin ∧
      (s.readCommit ⟨.success, fin, 0, 0⟩).1 = graftRoot o m k ∧
      Inv s o m k (s.readCommit ⟨.success, fin, 0, 0⟩).2

theorem read_state (s : Submission) (e : Execution) (fin : MachineState) (h : e.state = fin) :
    s.readCommit e = s.readCommit ⟨.success, fin, 0, 0⟩ := by
  unfold Submission.readCommit; rw [h]

theorem tree_of_run0_native (s : Submission) (image : Image) (fuel : Nat) (h : TreeRuns s image fuel)
    (o : Oracle) (m : Message) (k : Key) (st : MachineState) (good : LeafGood o m k st) :
    ∃ td : BitVec (8 * s.sizes.trapdoor),
      fixedOracleRun o (s.readCommit <$> execute image fuel st true) = pure (graftRoot o m k, td) ∧
      Inv s o m k td := by
  obtain ⟨fin, run, root, inv⟩ := h o m k st good
  obtain ⟨e, he, exec⟩ := run0_execute o image fuel st fin run
  refine ⟨(s.readCommit ⟨.success, fin, 0, 0⟩).2, ?_, inv⟩
  rw [fixed_oracle_run_map, exec, map_pure, read_state s e fin he, ← root]

theorem tree_of_run0 (s : Submission) (image : Image) (fuel : Nat) (h : TreeRuns s image fuel) :
    ∀ o m k st, LeafGood o m k st → ∃ td : s.scheme.Trapdoor,
      (fixedOracleRun o (s.readCommit <$> execute image fuel st true :
          OracleComp World (Commitment × s.scheme.Trapdoor)) =ᵈ
        (pure (graftRoot o m k, td) : ProbComp (Commitment × s.scheme.Trapdoor))) ∧ Inv s o m k td := by
  intro o m k st good
  obtain ⟨td, eq, inv⟩ := tree_of_run0_native s image fuel h o m k st good
  refine ⟨td, ?_, inv⟩
  have eq' : fixedOracleRun o (s.readCommit <$> execute image fuel st true :
      OracleComp World (Commitment × s.scheme.Trapdoor)) =
      (pure (graftRoot o m k, td) : ProbComp (Commitment × s.scheme.Trapdoor)) := eq
  rw [eq']

end CommitGolfCandidate.Graft
