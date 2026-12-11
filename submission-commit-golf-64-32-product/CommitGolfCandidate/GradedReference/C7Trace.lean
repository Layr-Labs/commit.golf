import CommitGolfCandidate.GradedReference.C6Budget
import CommitGolfCandidate.GradedReference.TwoPermutationCheckerLowerRun
import CommitGolfCandidate.GradedReference.TwoPermutationCheckerRecording

/-! # C7: recorded traces of the official machine under a fixed oracle

`checkObservation s oracle input` evaluates the check program deterministically under a fixed
oracle and records every public call as a `PublicRow`. This module reduces statements about the
rows of *accepted* checks to an invariant on configurations (machine state, rows recorded so far):

* `dstep` is one official step under the fixed oracle: an ordinary instruction (`ordinaryStep`), or a
  public `ECALL` (`t0 = 0`) that appends exactly the row the official recorder appends and writes the
  official reply (`writeOracleAnswer`). Halts, faults and invalid calls have no successor.
* `trace_goal`: if `Inv` is preserved by `dstep` and every accepting halt (`t0 = 1`, `a0 = 0`) in an
  `Inv` configuration satisfies `Goal`, then the rows of every accepted execution from an `Inv`
  configuration satisfy `Goal`. The execution is the official `execute`, unchanged.

Nothing here depends on the check image; `C7` instantiates it for the frozen C4 checker. -/

namespace GradedParent.C7
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open GradedTwoPermutation.Sampling
open GradedTwoPermutation.Checker (check_recorded_bind check_recorded_map)

set_option autoImplicit false

/-- A configuration: the machine state and the rows recorded so far. -/
abbrev Cfg := MachineState × List PublicRow

/-- The official public reply. -/
abbrev reply (oracle : Oracle) (q : PublicSpec.Domain) : PublicSpec.Range q := oracle.answer (m := Id) q

/-- One official step under a fixed oracle. -/
def dstep (oracle : Oracle) (img : Image) (c : Cfg) : Option Cfg :=
  match fetch img c.1 with
  | none => none
  | some (.base .ECALL) =>
    if c.1.getReg .x5 = 0 then
      match oracleInput c.1 with
      | none => none
      | some q => some (writeOracleAnswer c.1 (c.1.getReg .x12) q (reply oracle q),
          c.2 ++ queryRows (.inr q) (reply oracle q))
    else none
  | some i => (ordinaryStep c.1 i).map (fun s => (s, c.2))

/-- `n` official steps. -/
def dstepN (oracle : Oracle) (img : Image) : Nat → Cfg → Option Cfg
  | 0, c => some c
  | n + 1, c => (dstep oracle img c).bind (dstepN oracle img n)

theorem dstepN_succ {oracle : Oracle} {img : Image} {n : Nat} {c c' : Cfg} :
    dstepN oracle img (n + 1) c = some c' ↔ ∃ c₁, dstep oracle img c = some c₁ ∧ dstepN oracle img n c₁ = some c' := by
  simp only [dstepN, Option.bind_eq_some_iff]

theorem dstepN_add {oracle : Oracle} {img : Image} (m n : Nat) (c : Cfg) :
    dstepN oracle img (m + n) c = (dstepN oracle img m c).bind (dstepN oracle img n) := by
  induction m generalizing c with
  | zero => simp [dstepN]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [dstepN]
    cases dstep oracle img c with
    | none => rfl
    | some c₁ => simp only [Option.bind_some]; exact ih c₁

/-- The recorded evaluation of `fuel` steps from a state. -/
abbrev recorded (oracle : Oracle) (img : Image) (fuel : Nat) (st : MachineState) :=
  checkEvaluation oracle (recordRows (execute img fuel st false))

theorem recorded_pure (oracle : Oracle) (e : Execution) :
    checkEvaluation oracle (recordRows (pure e : OracleComp World Execution)) = ((e, []), 0) := by
  rw [record_rows_pure, check_evaluation_pure]

theorem recorded_charge (oracle : Oracle) (comp : OracleComp World Execution) (a b : Nat) :
    checkEvaluation oracle (recordRows (do let r ← comp; return r.charge a b)) =
      (((checkEvaluation oracle (recordRows comp)).1.1.charge a b, (checkEvaluation oracle (recordRows comp)).1.2),
        (checkEvaluation oracle (recordRows comp)).2) := by
  rw [show (do let r ← comp; return r.charge a b) = (fun r : Execution => r.charge a b) <$> comp from
    bind_pure_comp _ _]
  exact check_recorded_map oracle comp _

theorem charge_exit (e : Execution) (a b : Nat) : (e.charge a b).exit = e.exit := rfl

/-! ### One unfolding of `execute`, per case -/

theorem rec_none {oracle : Oracle} {img : Image} {n : Nat} {st : MachineState} (hf : fetch img st = none) :
    (recorded oracle img (n + 1) st).1.1.exit = .failure := by
  simp only [recorded, execute, hf, recorded_pure]

theorem rec_call {oracle : Oracle} {img : Image} {n : Nat} {st : MachineState} {q : PublicSpec.Domain}
    (hf : fetch img st = some (.base .ECALL)) (h5 : st.getReg .x5 = 0) (hq : oracleInput st = some q) :
    recorded oracle img (n + 1) st =
      (((recorded oracle img n (writeOracleAnswer st (st.getReg .x12) q (reply oracle q))).1.1.charge (oracleCycles q) 1,
        queryRows (.inr q) (reply oracle q) ++
          (recorded oracle img n (writeOracleAnswer st (st.getReg .x12) q (reply oracle q))).1.2),
        1 + (recorded oracle img n (writeOracleAnswer st (st.getReg .x12) q (reply oracle q))).2) := by
  simp only [recorded, execute, hf, h5, ite_true, hq]
  rw [record_rows_query, check_evaluation_public_bind, check_evaluation_map, recorded_charge]

theorem rec_bad_call {oracle : Oracle} {img : Image} {n : Nat} {st : MachineState}
    (hf : fetch img st = some (.base .ECALL)) (h5 : st.getReg .x5 = 0) (hq : oracleInput st = none) :
    (recorded oracle img (n + 1) st).1.1.exit = .failure := by
  simp only [recorded, execute, hf, h5, ite_true, hq, recorded_pure]

theorem rec_halt {oracle : Oracle} {img : Image} {n : Nat} {st : MachineState}
    (hf : fetch img st = some (.base .ECALL)) (h5 : st.getReg .x5 ≠ 0) (h1 : st.getReg .x5 = 1) :
    recorded oracle img (n + 1) st =
      ((⟨if st.getReg .x10 = 0 then .success else .failure, st, 1, 0⟩, []), 0) := by
  simp only [recorded, execute, hf, h5, ite_false]
  simp only [h1, ite_true, recorded_pure]

theorem rec_other {oracle : Oracle} {img : Image} {n : Nat} {st : MachineState}
    (hf : fetch img st = some (.base .ECALL)) (h5 : st.getReg .x5 ≠ 0) (h1 : st.getReg .x5 ≠ 1) :
    (recorded oracle img (n + 1) st).1.1.exit = .failure := by
  simp only [recorded, execute, hf, h5, ite_false, h1, Bool.false_and, Bool.false_eq_true, recorded_pure]

theorem rec_ord {oracle : Oracle} {img : Image} {n : Nat} {st : MachineState} {i : Instruction}
    (hf : fetch img st = some i) (hi : i ≠ .base .ECALL) :
    recorded oracle img (n + 1) st =
      match ordinaryStep st i with
      | none => ((⟨.failure, st, 1, 0⟩, []), 0)
      | some nxt => (((recorded oracle img n nxt).1.1.charge (instructionCycles i) 0,
          (recorded oracle img n nxt).1.2), (recorded oracle img n nxt).2) := by
  simp only [recorded]
  conv_lhs => unfold execute
  simp only [hf]
  cases ordinaryStep st i with
  | none => exact recorded_pure oracle _
  | some nxt => exact recorded_charge oracle _ _ _

theorem dstep_ord {oracle : Oracle} {img : Image} {st nxt : MachineState} {rows : List PublicRow}
    {i : Instruction} (hf : fetch img st = some i) (hi : i ≠ .base .ECALL) (hn : ordinaryStep st i = some nxt) :
    dstep oracle img (st, rows) = some (nxt, rows) := by
  unfold dstep
  simp only [hf, hn, Option.map_some]

theorem dstep_call {oracle : Oracle} {img : Image} {st : MachineState} {rows : List PublicRow}
    {q : PublicSpec.Domain} (hf : fetch img st = some (.base .ECALL)) (h5 : st.getReg .x5 = 0)
    (hq : oracleInput st = some q) :
    dstep oracle img (st, rows) = some (writeOracleAnswer st (st.getReg .x12) q (reply oracle q),
      rows ++ queryRows (.inr q) (reply oracle q)) := by
  simp only [dstep, hf, h5, ite_true, hq]

/-- **Accepted traces.** An invariant preserved by every official step, whose accepting halts
satisfy `Goal`, gives `Goal` for the rows of every accepted execution. -/
theorem trace_goal (oracle : Oracle) (img : Image) (Inv : Cfg → Prop) (Goal : List PublicRow → Prop)
    (step : ∀ c c', Inv c → dstep oracle img c = some c' → Inv c')
    (halt : ∀ c, Inv c → fetch img c.1 = some (.base .ECALL) → c.1.getReg .x5 = 1 →
      c.1.getReg .x10 = 0 → Goal c.2) :
    ∀ (fuel : Nat) (c : Cfg), Inv c → (recorded oracle img fuel c.1).1.1.exit = .success →
      Goal (c.2 ++ (recorded oracle img fuel c.1).1.2) := by
  intro fuel
  induction fuel with
  | zero =>
    intro c _ h
    simp only [recorded, execute, recorded_pure] at h
    exact absurd h (by decide)
  | succ n ih =>
    intro c hinv hsucc
    obtain ⟨st, rows⟩ := c
    dsimp only at hsucc ⊢
    rcases hf : fetch img st with _ | i
    · rw [rec_none hf] at hsucc; exact absurd hsucc (by decide)
    · by_cases hE : i = .base .ECALL
      · subst hE
        by_cases h5 : st.getReg .x5 = 0
        · rcases hq : oracleInput st with _ | q
          · rw [rec_bad_call hf h5 hq] at hsucc; exact absurd hsucc (by decide)
          · rw [rec_call hf h5 hq] at hsucc ⊢
            have hi := step _ _ hinv (dstep_call hf h5 hq)
            have := ih _ hi hsucc
            simpa only [List.append_assoc] using this
        · by_cases h1 : st.getReg .x5 = 1
          · rw [rec_halt hf h5 h1] at hsucc ⊢
            dsimp only at hsucc ⊢
            by_cases h10 : st.getReg .x10 = 0
            · rw [List.append_nil]; exact halt _ hinv hf h1 h10
            · rw [ite_eq_right h10] at hsucc; exact absurd hsucc (by decide)
          · rw [rec_other hf h5 h1] at hsucc; exact absurd hsucc (by decide)
      · rw [rec_ord hf hE] at hsucc ⊢
        rcases hn : ordinaryStep st i with _ | nxt
        · simp only [hn] at hsucc; exact absurd hsucc (by decide)
        · simp only [hn] at hsucc ⊢
          rw [charge_exit] at hsucc
          exact ih _ (step _ _ hinv (dstep_ord hf hE hn)) hsucc

/-! ### Accepted executions are step paths to an accepting halt -/

/-- An accepting halt: `ECALL` with `t0 = 1` and `a0 = 0`. -/
def Acc (img : Image) (c : Cfg) : Prop :=
  fetch img c.1 = some (.base .ECALL) ∧ c.1.getReg .x5 = 1 ∧ c.1.getReg .x10 = 0

/-- A configuration with no successor that is not an accepting halt. -/
def Dead (oracle : Oracle) (img : Image) (c : Cfg) : Prop :=
  dstep oracle img c = none ∧ ¬ Acc img c

theorem acc_stop {oracle : Oracle} {img : Image} {c : Cfg} (h : Acc img c) : dstep oracle img c = none := by
  obtain ⟨st, rows⟩ := c
  obtain ⟨hf, h1, -⟩ := h
  have h5 : st.getReg .x5 ≠ 0 := by rw [h1]; decide
  simp only [dstep, hf, h5, ite_false]

theorem dstepN_none {oracle : Oracle} {img : Image} {c : Cfg} (h : dstep oracle img c = none) :
    ∀ k, 0 < k → dstepN oracle img k c = none := by
  intro k hk
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [dstepN, h, Option.bind_none]

theorem dstepN_one {oracle : Oracle} {img : Image} {c : Cfg} :
    dstepN oracle img 1 c = dstep oracle img c := by
  simp only [dstepN]
  cases dstep oracle img c <;> rfl

/-- Every accepted official execution is a `dstep` path from its initial configuration to an
accepting halt, and the recorded rows are that halt's rows. -/
theorem success_reaches (oracle : Oracle) (img : Image) (fuel : Nat) (st : MachineState)
    (h : (recorded oracle img fuel st).1.1.exit = .success) :
    ∃ m d, dstepN oracle img m (st, []) = some d ∧ Acc img d ∧ d.2 = (recorded oracle img fuel st).1.2 := by
  have := trace_goal oracle img (fun c => ∃ m, dstepN oracle img m (st, []) = some c)
    (fun rows => ∃ m d, dstepN oracle img m (st, []) = some d ∧ Acc img d ∧ d.2 = rows)
    (fun c c' ⟨m, hm⟩ hc => ⟨m + 1, by rw [dstepN_add, hm, Option.bind_some, dstepN_one, hc]⟩)
    (fun c ⟨m, hm⟩ hf h1 h10 => ⟨m, c, hm, ⟨hf, h1, h10⟩, rfl⟩)
    fuel (st, []) ⟨0, rfl⟩ h
  simpa only [List.nil_append] using this

/-- **Cutpoint principle.** If every `Inv` configuration is an accepting halt satisfying `Goal`,
or dead, or reaches another `Inv` configuration in at least one step, then every accepting halt
reachable from an `Inv` configuration satisfies `Goal`. -/
theorem cut_goal (oracle : Oracle) (img : Image) (Inv : Cfg → Prop) (Goal : List PublicRow → Prop)
    (prog : ∀ c, Inv c → (Acc img c ∧ Goal c.2) ∨ Dead oracle img c ∨
      ∃ k d, 0 < k ∧ dstepN oracle img k c = some d ∧ Inv d) :
    ∀ m c d, Inv c → dstepN oracle img m c = some d → Acc img d → Goal d.2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro c d hc hm hacc
    rcases prog c hc with ⟨ha, hg⟩ | ⟨hd, hna⟩ | ⟨k, d', hk, hk', hi⟩
    · cases m with
      | zero => simp only [dstepN, Option.some.injEq] at hm; subst hm; exact hg
      | succ m => rw [dstepN_none (acc_stop ha) _ (by omega)] at hm; exact absurd hm (by simp)
    · cases m with
      | zero => simp only [dstepN, Option.some.injEq] at hm; subst hm; exact absurd hacc hna
      | succ m => rw [dstepN_none hd _ (by omega)] at hm; exact absurd hm (by simp)
    · by_cases hkm : k ≤ m
      · have e := dstepN_add (oracle := oracle) (img := img) k (m - k) c
        rw [show k + (m - k) = m by omega, hk', Option.bind_some] at e
        exact ih (m - k) (by omega) d' d hi (e ▸ hm) hacc
      · have e := dstepN_add (oracle := oracle) (img := img) m (k - m) c
        rw [show m + (k - m) = k by omega, hm, Option.bind_some,
          dstepN_none (acc_stop hacc) _ (by omega)] at e
        rw [hk'] at e
        exact absurd e (by simp)

/-- The rows of every accepted check from an `Inv` initial configuration satisfy `Goal`. -/
theorem accepted_goal (oracle : Oracle) (img : Image) (Inv : Cfg → Prop) (Goal : List PublicRow → Prop)
    (prog : ∀ c, Inv c → (Acc img c ∧ Goal c.2) ∨ Dead oracle img c ∨
      ∃ k d, 0 < k ∧ dstepN oracle img k c = some d ∧ Inv d)
    (fuel : Nat) (st : MachineState) (init : Inv (st, []))
    (h : (recorded oracle img fuel st).1.1.exit = .success) :
    Goal (recorded oracle img fuel st).1.2 := by
  obtain ⟨m, d, hm, hacc, hrows⟩ := success_reaches oracle img fuel st h
  rw [← hrows]
  exact cut_goal oracle img Inv Goal prog m _ d init hm hacc

end GradedParent.C7
