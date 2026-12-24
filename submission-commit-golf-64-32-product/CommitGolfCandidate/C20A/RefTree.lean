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
open GradedTwoPermutation.Sampling.C18
attribute [local irreducible] rd put

open GradedParent.C2.T GradedParent.C2.T.Rows

theorem pad240_eq (v : Dg) : ShortTree.padLow v = keepLow 240 v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [bit_keepLow _ _ _ hj,ShortTree.padLow,BitVec.getLsbD_append,low240]
  split <;> rename_i h <;> simp [h]

theorem pad239_eq (v : Dg) : ((0 : BitVec 17) ++ v.extractLsb' 0 239 : Dg) = keepLow 239 v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [bit_keepLow _ _ _ hj,BitVec.getLsbD_append,BitVec.getLsbD_extractLsb']
  by_cases h : j < 239 <;> simp [h]

theorem recRef (b : Ctx) (m : Message) {n : Nat} (lo : 0 < n) (hi : n < 16777216) :
    refTree b m n =
      if 256 ≤ n ∧ n < 65536 then
        hardParent b.o.compression (hardIndex n) (refTree b m (2*n)) (refTree b m (2*n+1))
      else if n < LENGTH / 2 then
        if n < 524288 then
          ((0 : BitVec 17) ++ (pairHash b (refTree b m) n).extractLsb' 0 239 : Dg)
        else ShortTree.padLow (pairHash b (refTree b m) n)
      else pairHash b (refTree b m) n := by
  unfold refTree
  rw [gradedHeap,dite_eq_left (show 0 < n ∧ n < LENGTH from ⟨lo,hi⟩)]
  rfl

theorem projected (b : Ctx) (m : Message) {n : Nat} (lo : 0 < n) (hi : n < 524288)
    (skip' : n < 256 ∨ 65536 ≤ n) : refTree b m n = keepLow 239 (pairHash b (refTree b m) n) := by
  rw [recRef b m lo (by omega),ite_eq_right (by omega),
    ite_eq_left (show n < LENGTH / 2 from show n < 8388608 by omega),
    ite_eq_left hi,pad239_eq]

theorem refBottom (b : Ctx) (m : Message) : Bottom b (messages m) (refTree b m) := by
  constructor
  · intro n hi
    let i : Index := ⟨n,hi⟩
    have x : messages m n = m i := congrArg m (Fin.ext (Nat.mod_eq_of_lt hi))
    rw [x]
    exact (gradedHeap_leaf b.o.compression (tape b.o.compression (permOf b) m (tableOf b)) i).trans
      (refDigest b m i).symm
  · intro n lo hi
    rw [recRef b m (by omega) hi,ite_eq_right (by omega),
      ite_eq_right (show ¬n<LENGTH/2 from show ¬n<8388608 by omega)]
  · intro n lo hi
    rw [recRef b m (by omega) (by omega),ite_eq_right (by omega),
      ite_eq_left (show n<LENGTH/2 from show n<8388608 by omega),
      ite_eq_right (by omega),pad240_eq]
  · intro n lo hi
    exact projected b m (by omega) hi (by omega)

theorem fits238 (b : Ctx) (m : Message) {n : Nat} (lo : 512 ≤ n) (hi : n < 131072) :
    ((0 : BitVec 17) ++ c238 (refTree b m n)) = refTree b m n := by
  change Canonical (refTree b m n)
  by_cases lt : n < 65536
  · rw [recRef b m (by omega) (by omega),ite_eq_left (by omega)]
    exact hardStore_canonical _ _
  · rw [recRef b m (by omega) (by omega),ite_eq_right (by omega),
      ite_eq_left (show n < LENGTH/2 from show n<8388608 by omega),
      ite_eq_left (by omega)]
    exact narrowStore_canonical _

theorem highPart (v : Dg) (h : ((0 : BitVec 17) ++ c238 v) = v) :
    v.extractLsb' 0 240 = (0 : BitVec 1) ++ c238 v := by
  conv_lhs => rw [←h]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_extractLsb',decide_eq_true hj,Bool.true_and,zero_add,
    BitVec.getLsbD_append,BitVec.getLsbD_append]
  simp

theorem indexBand (j : Fin 8) (n : Nat) (lo : rowCount j ≤ n) (hi : n < 2*rowCount j) :
    256 ≤ n ∧ n < 65536 ∧ hardIndex n = j := by
  fin_cases j <;> norm_num [rowCount,hardIndex] at lo hi ⊢ <;>
    (repeat' split) <;> first | omega | exact ⟨by omega, by omega, rfl⟩

theorem hardTail_eq (c : Ctx) (j : Fin 8) (v : Dg) (n : Nat) :
    hardTail c (BitVec.ofNat 16 (9+j.val+257)) n v = chainFrom c.o.compression j n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [hardTail,chainFrom,cont,C2.T.pad,contTag_abs]
    exact ih _

theorem refUpper (c : Ctx) (m : Message) : Upper c (refTree c m) := by
  constructor
  · intro n l h t;exact projected c m l (by omega) t
  intro j n lo hi
  obtain ⟨l,h,e⟩ := indexBand j n lo hi
  have left := fits238 c m (n:=2*n) (by omega) (by omega)
  have right := highPart _ (fits238 c m (n:=2*n+1) (by omega) (by omega))
  rw [recRef c m (by omega) (by omega),ite_eq_left ⟨l,h⟩,e]
  unfold hardParent hardValue first
  rw [left,firstTag_abs,right]
  erw [hardTail_eq c j]
  rfl

end C20A
