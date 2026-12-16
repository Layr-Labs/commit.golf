import CommitGolfCandidate.RungACells
import CommitGolfCandidate.RungAHeadFacts
set_option Elab.async false
namespace CommitGolfCandidate.RungA
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open R4b (Agree)
open S4.Machine (W indexBase)
open Late (pcAt)
def levelSteps (g h : Nat) := headSteps h+sumN (cellSteps g h) (sizeAt h)
def levelCycles (g h : Nat) := headCycles h+sumN (cellCycles g h) (sizeAt h)
def levelCalls (g h : Nat) := sumN (cellCalls g h) (sizeAt h)

theorem sumEq (f g : Nat→Nat) (n : Nat) (eq : ∀ j<n,f j=g j) : sumN f n=sumN g n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [sumN,sumN,ih (fun j hj=>eq j (by omega)),eq n (by omega)]

end CommitGolfCandidate.RungA
