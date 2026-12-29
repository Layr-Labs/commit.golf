import CommitGolfCandidate.D2Chunks
import CommitGolfCandidate.D2CoreFull
import CommitGolfCandidate.D2BumpSites
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 24000000
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4

/- The first 850 actions precede the first level-five pointer. Their only
   variable is the row phase. The suffix also depends on the 42-tile bank. -/
def frontActions := unifiedCore.take 850
def backActions := unifiedCore.drop 850
private def shortPhase : Action → Bool
  | .ptr5 .. => false
  | .turn k => decide (k≤1)
  | _ => true
private theorem onlyRow : frontActions.all shortPhase = true := by decide +kernel
private theorem phaseEq (j : Nat) : rowPhase j = rowPhase (j%7) ∧ rowPhase j = rowPhase (j%42) := by
  unfold rowPhase; omega

theorem frontEq (j : Nat) : instructions j frontActions = instructions (j%7) frontActions := by
  suffices ∀ xs : List Action, xs.all shortPhase = true → instructions j xs = instructions (j%7) xs from
    this _ onlyRow
  intro xs ok
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.all_cons] at ok
    obtain ⟨one,rest⟩:=Bool.and_eq_true_iff.mp ok
    have eq : a.ops j = a.ops (j%7) := by
      cases a
      case entry => simp only [Action.ops,entryOp,(phaseEq j).1]
      case ptr5 => simp [shortPhase] at one
      case turn k =>
        have b : k≤1 := of_decide_eq_true one
        interval_cases k <;> simp [Action.ops,turnOps,(phaseEq j).1]
      all_goals rfl
    exact congrArg₂ List.append eq (ih rest)

theorem backEq (j : Nat) (xs : List Action) : instructions j xs = instructions (j%42) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have eq : a.ops j = a.ops (j%42) := by
      cases a <;> simp only [Action.ops,entryOp,turnOps,(phaseEq j).2,Nat.mod_mod]
    exact congrArg₂ List.append eq ih

theorem fronts : ∀ j : Fin 7, (instructions j.val frontActions).length = 862 ∧
    listedFast (refPC ⟨j.val, by omega⟩) (instructions j.val frontActions) = true := by decide +kernel
end CommitGolfCandidate.RungD.Tile
