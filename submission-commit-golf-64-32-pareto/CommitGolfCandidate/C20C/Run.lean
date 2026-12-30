import CommitGolfCandidate.C19B.Residual

/-! # C20-C. Deterministic recorded semantics of the actual check image

`checkObservation candidate o x` is the recorded fixed-oracle evaluation of the trusted
`execute`. This module rewrites it as a pure small-step machine `step1` that returns either a
halt or the next state together with the rows that `recordRows` attaches to that step. Partial
correctness (`WP`) suffices for both semantic goals because termination of the actual run is
already proved by `C19B.observed`. Nothing here idealizes the trace: the row list of a halted
run is exactly `(checkObservation candidate o x).1.2`. -/
namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp GradedParent
open GradedTwoPermutation.Checker GradedTwoPermutation.Sampling
set_option autoImplicit false

abbrev img : Image := Artifact.submission.image .check

/-- Result of one check-mode step. -/
inductive Out where
  | halt (e : Exit)
  | next (s : MachineState) (rows : List PublicRow)

/-- One step of `execute img _ _ false` under the fixed oracle, with its recorded rows. -/
def step1 (o : Oracle) (s : MachineState) : Out :=
  match fetch img s with
  | none => .halt .failure
  | some (.base .ECALL) =>
    if s.getReg .x5 = 0 then
      match oracleInput s with
      | none => .halt .failure
      | some q => .next (writeOracleAnswer s (s.getReg .x12) q (o.answer (m := Id) q))
          (queryRows (.inr q) (o.answer (m := Id) q))
    else if s.getReg .x5 = 1 then .halt (if s.getReg .x10 = 0 then .success else .failure)
    else .halt .failure
  | some i =>
    match ordinaryStep s i with
    | none => .halt .failure
    | some n => .next n []

/-- Fuel-bounded run returning the exit and the recorded rows. -/
def runD (o : Oracle) : Nat → MachineState → Exit × List PublicRow
  | 0, _ => (.unfinished, [])
  | f + 1, s =>
    match step1 o s with
    | .halt e => (e, [])
    | .next n rs => ((runD o f n).1, rs ++ (runD o f n).2)

theorem runD_halt {o : Oracle} {f : Nat} {s : MachineState} {e : Exit}
    (h : step1 o s = .halt e) : runD o (f+1) s = (e, []) := by
  simp only [runD, h]

theorem runD_next {o : Oracle} {f : Nat} {s n : MachineState} {rs : List PublicRow}
    (h : step1 o s = .next n rs) :
    runD o (f+1) s = ((runD o f n).1, rs ++ (runD o f n).2) := by
  simp only [runD, h]

theorem step1_none {o : Oracle} {s : MachineState} (hf : fetch img s = none) :
    step1 o s = .halt .failure := by
  unfold step1; rw [hf]

theorem step1_ord {o : Oracle} {s n : MachineState} {i : Instruction}
    (hf : fetch img s = some i) (hi : i ≠ .base .ECALL) (hn : ordinaryStep s i = some n) :
    step1 o s = .next n [] := by
  unfold step1
  split
  · rename_i h; rw [hf] at h; cases h
  · rename_i h; rw [hf] at h; cases h; exact absurd rfl hi
  · rename_i j _ h; rw [hf] at h; cases h; rw [hn]

theorem step1_ord_fail {o : Oracle} {s : MachineState} {i : Instruction}
    (hf : fetch img s = some i) (hi : i ≠ .base .ECALL) (hn : ordinaryStep s i = none) :
    step1 o s = .halt .failure := by
  unfold step1
  split
  · rfl
  · rename_i h; rw [hf] at h; cases h; exact absurd rfl hi
  · rename_i j _ h; rw [hf] at h; cases h; rw [hn]

private theorem ev_map {α β : Type} (o : Oracle) (g : α → β) (p : OracleComp World α) :
    (checkEvaluation o (recordRows (g <$> p))).1 =
      (g (checkEvaluation o (recordRows p)).1.1, (checkEvaluation o (recordRows p)).1.2) := by
  have e : recordRows (g <$> p) = (fun r => (g r.1, r.2)) <$> recordRows p := by
    rw [map_eq_bind_pure_comp, record_rows_bind]
    simp [record_rows_pure]
  rw [e, check_evaluation_map]

theorem eval_execute (o : Oracle) (f : Nat) (s : MachineState) :
    ((checkEvaluation o (recordRows (execute img f s false))).1.1.exit,
      (checkEvaluation o (recordRows (execute img f s false))).1.2) = runD o f s := by
  induction f generalizing s with
  | zero =>
    simp only [execute, record_rows_pure, check_evaluation_pure, runD]
  | succ f ih =>
    rcases hf : fetch img s with _ | i
    · have e : execute img (f+1) s false = pure ⟨.failure, s, 0, 0⟩ := by
        simp only [execute, hf]
      rw [e, runD_halt (step1_none hf), record_rows_pure, check_evaluation_pure]
    · by_cases hi : i = .base .ECALL
      · subst hi
        by_cases t0 : s.getReg .x5 = 0
        · rcases hq : oracleInput s with _ | q
          · have e : execute img (f+1) s false = pure ⟨.failure, s, 1, 0⟩ := by
              simp only [execute, hf, t0, hq, ite_true]
            have st : step1 o s = .halt .failure := by
              simp only [step1, hf, t0, hq, ite_true]
            rw [e, runD_halt st, record_rows_pure, check_evaluation_pure]
          · have e : execute img (f+1) s false =
                ((liftM (World.query (.inr q)) : OracleComp World _) >>= fun a =>
                  (fun r => r.charge (oracleCycles q) 1) <$>
                    execute img f (writeOracleAnswer s (s.getReg .x12) q a) false) := by
              simp only [execute, hf, t0, hq, ite_true, bind_pure_comp]
            have st : step1 o s = .next (writeOracleAnswer s (s.getReg .x12) q
                (o.answer (m := Id) q)) (queryRows (.inr q) (o.answer (m := Id) q)) := by
              simp only [step1, hf, t0, hq, ite_true]
            rw [e, runD_next st, ← ih, record_rows_query, check_evaluation_public_bind]
            dsimp only
            rw [check_evaluation_map, ev_map]
            rfl
        · have e : execute img (f+1) s false = pure ⟨if s.getReg .x5 = 1 then
                (if s.getReg .x10 = 0 then .success else .failure) else .failure, s, 1, 0⟩ := by
            simp only [execute, hf, t0, ite_false, Bool.false_and, Bool.false_eq_true]
            split <;> rfl
          have st : step1 o s = .halt (if s.getReg .x5 = 1 then
              (if s.getReg .x10 = 0 then .success else .failure) else .failure) := by
            simp only [step1, hf, t0, ite_false]
            split <;> rfl
          rw [e, runD_halt st, record_rows_pure, check_evaluation_pure]
      · rcases hn : ordinaryStep s i with _ | n
        · have e : execute img (f+1) s false = pure ⟨.failure, s, 1, 0⟩ := by
            unfold execute
            split
            · rename_i h; rw [hf] at h; cases h
            · rename_i h; rw [hf] at h; cases h; exact absurd rfl hi
            · rename_i j _ h; rw [hf] at h; cases h; simp only [hn]
          rw [e, runD_halt (step1_ord_fail hf hi hn), record_rows_pure, check_evaluation_pure]
        · rw [GradedParent.execute_ordinary_step img i s n f false hf hn, bind_pure_comp,
            runD_next (step1_ord hf hi hn), ← ih, ev_map]
          rfl

/-! ### Big-step halting and partial correctness -/

inductive Halts (o : Oracle) : MachineState → Exit → List PublicRow → Prop
  | stop {s : MachineState} {e : Exit} : step1 o s = .halt e → Halts o s e []
  | move {s n : MachineState} {rs ts : List PublicRow} {e : Exit} :
      step1 o s = .next n rs → Halts o n e ts → Halts o s e (rs ++ ts)

theorem halts_of_runD {o : Oracle} {f : Nat} {s : MachineState}
    (h : (runD o f s).1 ≠ .unfinished) : Halts o s (runD o f s).1 (runD o f s).2 := by
  induction f generalizing s with
  | zero => exact absurd rfl h
  | succ f ih =>
    rcases hs : step1 o s with e | ⟨n, rs⟩
    · rw [runD_halt hs] at h ⊢
      exact .stop hs
    · rw [runD_next hs] at h ⊢
      exact .move hs (ih h)

/-- Partial correctness: every halting run satisfies `Q`. -/
def WP (o : Oracle) (s : MachineState) (Q : Exit → List PublicRow → Prop) : Prop :=
  ∀ e rs, Halts o s e rs → Q e rs

theorem wp_stop {o : Oracle} {s : MachineState} {e : Exit} {Q : Exit → List PublicRow → Prop}
    (h : step1 o s = .halt e) (q : Q e []) : WP o s Q := by
  intro e' rs hh
  cases hh with
  | stop h' => rw [h] at h'; cases h'; exact q
  | move h' _ => rw [h] at h'; cases h'

theorem wp_move {o : Oracle} {s n : MachineState} {rs : List PublicRow}
    {Q : Exit → List PublicRow → Prop}
    (h : step1 o s = .next n rs) (w : WP o n (fun e ts => Q e (rs ++ ts))) : WP o s Q := by
  intro e' us hh
  cases hh with
  | stop h' => rw [h] at h'; cases h'
  | move h' tail =>
    rw [h] at h'
    cases h'
    exact w _ _ tail

theorem wp_mono {o : Oracle} {s : MachineState} {Q R : Exit → List PublicRow → Prop}
    (w : WP o s Q) (imp : ∀ e rs, Q e rs → R e rs) : WP o s R :=
  fun e rs hh => imp e rs (w e rs hh)

/-- Moving (non-halting) multi-step reachability with emitted rows. -/
inductive Reach (o : Oracle) : MachineState → MachineState → List PublicRow → Prop
  | refl (s : MachineState) : Reach o s s []
  | step {s n t : MachineState} {rs ts : List PublicRow} :
      step1 o s = .next n rs → Reach o n t ts → Reach o s t (rs ++ ts)

theorem Reach.trans {o : Oracle} {s t u : MachineState} {rs ts : List PublicRow}
    (a : Reach o s t rs) (b : Reach o t u ts) : Reach o s u (rs ++ ts) := by
  induction a with
  | refl => simpa using b
  | step h _ ih => rw [List.append_assoc]; exact .step h (ih b)

theorem Reach.one {o : Oracle} {s n : MachineState} {rs : List PublicRow}
    (h : step1 o s = .next n rs) : Reach o s n rs := by
  simpa using Reach.step h (.refl n)

theorem wp_reach {o : Oracle} {s t : MachineState} {rs : List PublicRow}
    {Q : Exit → List PublicRow → Prop}
    (r : Reach o s t rs) (w : WP o t (fun e ts => Q e (rs ++ ts))) : WP o s Q := by
  induction r generalizing Q with
  | refl => simpa using w
  | @step s n t rs ts h _ ih =>
    exact wp_move h (ih (Q := fun e us => Q e (rs ++ us))
      (by simpa [List.append_assoc] using w))

/-! ### Connection to the recorded observation -/

abbrev candidate := Artifact.submission

theorem observation_of_wp (o : Oracle) (x : CheckInput)
    (valid : x.proof.length ≤ candidate.sizes.proof) {Q : Exit → List PublicRow → Prop}
    (w : WP o (candidate.initialState .check x) Q) :
    Q (checkObservation candidate o x).1.1.exit (checkObservation candidate o x).1.2 := by
  have run : candidate.run .check x =
      execute img (candidate.steps .check) (candidate.initialState .check x) false := by
    simp only [Submission.run, valid, decide_true, ite_true]
    rfl
  have e := eval_execute o (candidate.steps .check) (candidate.initialState .check x)
  have obs : ((checkObservation candidate o x).1.1.exit, (checkObservation candidate o x).1.2) =
      runD o (candidate.steps .check) (candidate.initialState .check x) := by
    unfold checkObservation
    rw [run]
    exact e
  have fin := (C19B.observed o x).1
  rw [Prod.ext_iff] at obs
  obtain ⟨o1, o2⟩ := obs
  dsimp only at o1 o2
  rw [o1] at fin ⊢
  rw [o2]
  exact w _ _ (halts_of_runD fin)

end C20C
