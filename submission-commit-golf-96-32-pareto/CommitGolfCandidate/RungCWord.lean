import CommitGolfCandidate.S4WideMove
namespace CommitGolfCandidate.S4.Machine
theorem eqNatural (x y : Nat) (bx : x<2^64) (by' : y<2^64) :
    (W x==W y)=decide (x=y) := by
  by_cases same : x=y
  · subst y;simp
  · have ne : W x≠W y:=fun e=>same (wordNumber bx by' e)
    simp [same,ne]

end CommitGolfCandidate.S4.Machine
