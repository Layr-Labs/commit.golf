import CommitGolfCandidate.C20A.RefLeaf
import CommitGolfCandidate.C20A.Bands
import CommitGolfCandidate.C20A.Rows

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 2048
set_option exponentiation.threshold 2048

open GradedParent GradedParent.C8 GradedTwoPermutation GradedTwoPermutation.Sampling
open GradedTwoPermutation.Sampling.C18 GradedTwoPermutation.Sampling.Wave1B
attribute [local irreducible] rd put

theorem recRef (b : Ctx) (m : Message) {n : Nat} (lo : 0 < n) (hi : n < 16777216) :
    refTree b m n = pairHash b (refTree b m) n := by
  unfold refTree
  exact binHeap_branch _ _ lo hi

theorem refBottom (b : Ctx) (m : Message) : Bottom b (messages m) (refTree b m) := by
  constructor
  · intro n hi
    let i : Index := ⟨n, hi⟩
    have x : messages m n = m i := congrArg m (Fin.ext (Nat.mod_eq_of_lt hi))
    rw [x]
    exact (binHeap_leaf b.o.compression (tape b.o.compression (permOf b) m (tableOf b)) i).trans
      (refDigest b m i).symm
  · intro n lo hi
    exact recRef b m (by omega) hi

theorem refUpper (c : Ctx) (m : Message) : Upper c (refTree c m) :=
  ⟨fun n lo hi => recRef c m lo (by omega)⟩

end C20A
