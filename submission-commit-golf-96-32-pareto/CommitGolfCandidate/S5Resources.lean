import CommitGolfCandidate.S5CheckEvaluation
import CommitGolfCandidate.S5Binding
import CommitGolfCandidate.S5HidingTree
namespace CommitGolfCandidate.S5Machine
open CommitGolf CommitGolf.Riscv OracleComp
noncomputable def canonicalInput (o : Oracle) (m : Message) (ps : Positions) (salt : Late.SaltTape) : CheckInput :=
  let tree:=S5Hiding.tree o.compression m salt
  ⟨Late.node tree LOG_LENGTH 0,ps,m.restrict ps,S5.opening tree salt ps⟩
def checked (o : Oracle) (i : CheckInput) := o.eval (Artifact.submission.scheme.check i.commitment i.positions i.values i.proof)
structure CheckerLaw where
  replay : S5.CheckReplay Artifact.submission.scheme
  terminates : ∀ o (i : CheckInput),(Check.checkEvaluation o (Artifact.submission.run .check i)).1.exit≠.unfinished
  honest : ∀ o m ps salt,let i:=canonicalInput o m ps salt
           (checked o i).1=true ∧ (checked o i).2≤CHECK_BUDGET ps.card

end CommitGolfCandidate.S5Machine
