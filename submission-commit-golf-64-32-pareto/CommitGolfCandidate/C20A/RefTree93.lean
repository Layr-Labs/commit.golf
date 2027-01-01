import CommitGolfCandidate.C20A.RefTree
import CommitGolfCandidate.P93.Spec

/-! # P93: the reference tree of the commit run (`C20A/RefTree.lean` for `gradedHeap93`)

`refTree93` is the P93 graded heap (`P93.gradedHeap93`, schedule `k93`/`b93`) over the R1 leaf tape.
It satisfies the same lower-band law (`Bottom`) as R1's reference tree and the upper law `Upper`
with the P93 `reps`/`width` (C20A/Bands.lean). -/

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 2048
set_option exponentiation.threshold 2048

open GradedParent GradedParent.C8 GradedTwoPermutation GradedTwoPermutation.Sampling
open GradedTwoPermutation.Sampling.C18
attribute [local irreducible] rd put

open GradedParent.C2.T GradedParent.C2.T.Rows

def refTree93 (b : Ctx) (m : Message) : Tree :=
  GradedParent.P93.gradedHeap93 b.o.compression (tape b.o.compression (permOf b) m (tableOf b))

theorem hardStore93_eq (j : Fin 8) (v : Dg) : GradedParent.P93.hardStore93 j v = keepLow (width j) v := by
  have hw : GradedParent.P93.b93 j = width j := by fin_cases j <;> rfl
  unfold GradedParent.P93.hardStore93 keepLow C2.T.low
  rw [hw]

theorem hardStore93_canonical (h : H) (final : State) : Canonical (GradedParent.P93.hardStore93 h final) := by
  apply canonical_of_lt
  unfold GradedParent.P93.hardStore93 low
  rw [swapW23_involutive, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
    (lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
      (Nat.pow_le_pow_right (by norm_num) ((GradedParent.P93.b93_le h).trans (by norm_num))))]
  exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
    (Nat.pow_le_pow_right (by norm_num) ((GradedParent.P93.b93_le h).trans (by norm_num)))

theorem recRef93 (b : Ctx) (m : Message) {n : Nat} (lo : 0 < n) (hi : n < 16777216) :
    refTree93 b m n =
      if 256 ≤ n ∧ n < 65536 then
        GradedParent.P93.hardParent93 b.o.compression (hardIndex n) (refTree93 b m (2*n)) (refTree93 b m (2*n+1))
      else if n < LENGTH / 2 then
        if n < 524288 then
          narrowStore (pairHash b (refTree93 b m) n)
        else wideStore (pairHash b (refTree93 b m) n)
      else pairHash b (refTree93 b m) n := by
  unfold refTree93
  rw [GradedParent.P93.gradedHeap93,dite_eq_left (show 0 < n ∧ n < LENGTH from ⟨lo,hi⟩)]
  rfl

theorem projected93 (b : Ctx) (m : Message) {n : Nat} (lo : 0 < n) (hi : n < 524288)
    (skip' : n < 256 ∨ 65536 ≤ n) : refTree93 b m n = keepLow 238 (pairHash b (refTree93 b m) n) := by
  rw [recRef93 b m lo (by omega),ite_eq_right (by omega),
    ite_eq_left (show n < LENGTH / 2 from show n < 8388608 by omega),
    ite_eq_left hi,narrowStore_eq]

theorem refBottom93 (b : Ctx) (m : Message) : Bottom b (messages m) (refTree93 b m) := by
  constructor
  · intro n hi
    let i : Index := ⟨n,hi⟩
    have x : messages m n = m i := congrArg m (Fin.ext (Nat.mod_eq_of_lt hi))
    rw [x]
    exact (GradedParent.P93.gradedHeap93_leaf b.o.compression
      (tape b.o.compression (permOf b) m (tableOf b)) i).trans (refDigest b m i).symm
  · intro n lo hi
    rw [recRef93 b m (by omega) hi,ite_eq_right (by omega),
      ite_eq_right (show ¬n<LENGTH/2 from show ¬n<8388608 by omega)]
  · intro n lo hi
    rw [recRef93 b m (by omega) (by omega),ite_eq_right (by omega),
      ite_eq_left (show n<LENGTH/2 from show n<8388608 by omega),
      ite_eq_right (by omega),wideStore_eq]
  · intro n lo hi
    exact projected93 b m (by omega) hi (by omega)

theorem fits238_93 (b : Ctx) (m : Message) {n : Nat} (lo : 512 ≤ n) (hi : n < 131072) :
    Canonical (refTree93 b m n) := by
  by_cases lt : n < 65536
  · rw [recRef93 b m (by omega) (by omega),ite_eq_left (by omega)]
    exact hardStore93_canonical _ _
  · rw [recRef93 b m (by omega) (by omega),ite_eq_right (by omega),
      ite_eq_left (show n < LENGTH/2 from show n<8388608 by omega),
      ite_eq_left (by omega)]
    exact narrowStore_canonical _

theorem refUpper93 (c : Ctx) (m : Message) : Upper c (refTree93 c m) := by
  constructor
  · intro n l h t;exact projected93 c m l (by omega) t
  intro j n lo hi
  obtain ⟨l,h,e⟩ := indexBand j n lo hi
  have left := fits238_93 c m (n:=2*n) (by omega) (by omega)
  have right := fits238_93 c m (n:=2*n+1) (by omega) (by omega)
  rw [recRef93 c m (by omega) (by omega),ite_eq_left ⟨l,h⟩,e]
  unfold GradedParent.P93.hardParent93 hardValue first
  have hrep : GradedParent.P93.k93 j = reps j := by fin_cases j <;> rfl
  unfold Canonical at left
  rw [left, embedTag_of_canonical _ _ right, ← firstTag_abs, hrep]
  erw [hardTail_eq c j, hardStore93_eq j]

end C20A
