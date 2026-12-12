import CommitGolfCandidate.C3PCommitBlock

namespace CommitGolfCandidate.F64.BFirstPairs
open CommitGolf RiscvZkvm.Rv64 TwoPermutationPrototype.RV64 TwoPermutationPrototype.RV64.C3P
set_option Elab.async false

private theorem nextSource (n bias : Nat) :
    wordAddress (E0 n + 64*1024 - bias) = wordAddress (E0 (n+1) + 64*0 - bias) := by
  apply congrArg wordAddress
  unfold E0
  omega

theorem resetLoop1 {t : MachineState} {n : Nat} (r : Loop1 t (E0 n) 1024)
    (bound : E0 (n+1) + 65536 ≤ 2^33) : Loop1 (t.setPC (cpc (p1Index 0))) (E0 (n+1)) 0 :=
  ⟨rfl, r.source.trans (nextSource n 32), by unfold E0; omega, bound, r.selector, r.size, r.primitive⟩

theorem resetLoop2 {t : MachineState} {n : Nat} (r : Loop2 t (E0 n) 1024)
    (bound : E0 (n+1) + 65536 ≤ 2^33) : Loop2 (t.setPC (cpc (p2Index 0))) (E0 (n+1)) 0 :=
  ⟨rfl, r.source.trans (nextSource n 34), by unfold E0; omega, bound, r.selector, r.size⟩

theorem resetLoop3 {t : MachineState} {n : Nat} (r : Loop3 t (E0 n) (D0 n) 1024)
    (bound : E0 (n+1) + 65536 ≤ 2^33) (outBound : D0 (n+1) + 51200 ≤ 2^33) :
    Loop3 (t.setPC (cpc (p3Index 0))) (E0 (n+1)) (D0 (n+1)) 0 := by
  have dest : D0 n + 50*1024 - 25 = D0 (n+1) + 50*0 - 25 := by unfold D0; omega
  exact ⟨rfl, r.source.trans (nextSource n 32), r.target.trans (congrArg wordAddress dest),
    by unfold E0; omega, by unfold D0; omega, bound, outBound, r.selector, r.size, r.primitive⟩

end CommitGolfCandidate.F64.BFirstPairs
