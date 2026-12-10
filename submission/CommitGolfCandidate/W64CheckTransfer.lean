import CommitGolfCandidate.Layout2Abstract

namespace CommitGolfCandidate.W64
open CommitGolf CommitGolf.Riscv TwoPermutationPrototype OracleComp
set_option autoImplicit false
set_option Elab.async false

theorem checkTransfer (a b : Submission) (sizes : a.sizes=b.sizes) (layout : a.layout=b.layout)
    (im : a.image .check=b.image .check) (fuel : a.steps .check=b.steps .check)
    {enc : Positions → Proof → Proof} (old : QuartetCertificate.CheckerFactsEnc enc b) :
    QuartetCertificate.CheckerFactsEnc enc a := by
  have inputs (i : CheckInput) : a.inputBuffers .check i = b.inputBuffers .check i := by
    simp only [Submission.inputBuffers, layout]
  have init (i : CheckInput) : a.initialState .check i=b.initialState .check i := by
    simp only [Submission.initialState,inputs,im,layout,inputProofLength,inputCount]
  have run (i : CheckInput) : a.run .check i=b.run .check i := by
    simp only [Submission.run,sizes,im,fuel,init]
  have seen (o : Oracle) (i : CheckInput) : Checker.checkObservation a o i = Checker.checkObservation b o i := by
    unfold Checker.checkObservation;rw [run]
  have check : a.scheme.check = b.scheme.check := by
    funext root p values proof
    simp only [Submission.scheme,run]
  constructor
  · intro o i;rw [seen];exact old.terminates o i
  · intro o i;rw [seen];exact old.queryBudget o i
  · simpa only [Scheme.Binding,Scheme.Breaks,check] using old.binding
  · intro o m p salts;rw [seen];exact old.honestAccepted o m p salts

end CommitGolfCandidate.W64
