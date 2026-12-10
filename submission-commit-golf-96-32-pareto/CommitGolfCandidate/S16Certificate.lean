import CommitGolfCandidate.S16Assembly
import CommitGolfCandidate.S16BatchJudge
import CommitGolfCandidate.S16HonestCap
namespace CommitGolfCandidate.S16.Assembly
open CommitGolf
open S5Machine.Check
set_option Elab.async false

theorem checkerLaw : CheckerLaw where
  sound o x accepted := by
    change (o.eval (Late.submission.scheme.check x.commitment x.positions x.values x.proof)).1=true at accepted
    rw [scheme_check_evaluation] at accepted
    exact (checker_result batch_checker o x).2.2.mp (beq_iff_eq.mp accepted)
  terminates o x := (checker_result batch_checker o x).1
  honest o m ps salt := by
    let x:=canonicalInput o m ps salt
    have valid : Replay.wireValid o.compression x := VerifyAuth.canonicalValid o.compression m ps salt
    have result:=checker_result batch_checker o x
    change (checked o x).1=true ∧ (checked o x).2≤CHECK_BUDGET ps.card
    rw [checked,scheme_check_evaluation]
    exact ⟨beq_iff_eq.mpr (result.2.2.mpr valid),result.2.1⟩
end CommitGolfCandidate.S16.Assembly
