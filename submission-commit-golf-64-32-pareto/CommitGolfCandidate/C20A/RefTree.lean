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

theorem wideStore_eq (v : Dg) : wideStore v = keepLow 240 v := by
  unfold wideStore keepLow drop240
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat,
    decide_eq_true hj, Bool.true_and, Nat.testBit_mod_two_pow, BitVec.testBit_toNat, Nat.zero_add]
  by_cases h : j < 240 <;> simp [h]

theorem narrowStore_eq (v : Dg) : narrowStore v = keepLow 238 v := by
  unfold narrowStore keepLow
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat,
    decide_eq_true hj, Bool.true_and, Nat.testBit_mod_two_pow, BitVec.testBit_toNat, Nat.zero_add]
  by_cases h : j < 238 <;> simp [h]

theorem hardStore_eq (j : Fin 8) (v : Dg) : hardStore j v = keepLow (width j) v := by
  have hw : C2.T.b j = width j := by fin_cases j <;> rfl
  unfold hardStore keepLow C2.T.low
  rw [hw]

theorem recRef (b : Ctx) (m : Message) {n : Nat} (lo : 0 < n) (hi : n < 16777216) :
    refTree b m n =
      if 256 ≤ n ∧ n < 65536 then
        hardParent b.o.compression (hardIndex n) (refTree b m (2*n)) (refTree b m (2*n+1))
      else if n < LENGTH then
        if n < 4194304 then
          narrowStore (pairHash b (refTree b m) n)
        else wideStore (pairHash b (refTree b m) n)
      else pairHash b (refTree b m) n := by
  unfold refTree
  rw [gradedHeap,dite_eq_left (show 0 < n ∧ n < LENGTH from ⟨lo,hi⟩)]
  rfl

theorem projected (b : Ctx) (m : Message) {n : Nat} (lo : 0 < n) (hi : n < 4194304)
    (skip' : n < 256 ∨ 65536 ≤ n) : refTree b m n = keepLow 238 (pairHash b (refTree b m) n) := by
  rw [recRef b m lo (by omega),ite_eq_right (by omega),
    ite_eq_left (show n < LENGTH from show n < 16777216 by omega),
    ite_eq_left hi,narrowStore_eq]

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
      ite_eq_left (show n<LENGTH from hi), ite_eq_right (show ¬n<4194304 by omega),wideStore_eq]
  · intro n lo hi
    rw [recRef b m (by omega) (by omega),ite_eq_right (by omega),
      ite_eq_left (show n<LENGTH from show n<16777216 by omega),
      ite_eq_right (by omega),wideStore_eq]
  · intro n lo hi
    exact projected b m (by omega) hi (by omega)

theorem fits238 (b : Ctx) (m : Message) {n : Nat} (lo : 512 ≤ n) (hi : n < 131072) :
    Canonical (refTree b m n) := by
  by_cases lt : n < 65536
  · rw [recRef b m (by omega) (by omega),ite_eq_left (by omega)]
    exact hardStore_canonical _ _
  · rw [recRef b m (by omega) (by omega),ite_eq_right (by omega),
      ite_eq_left (show n < LENGTH from show n<16777216 by omega),
      ite_eq_left (by omega)]
    exact narrowStore_canonical _

theorem embedTag_of_canonical (t : BitVec 16) (v : Dg) (h : Canonical v) :
    embedTag t v = swapW23 (t ++ ((0 : BitVec 2) ++ c238 v)) := by
  have hv : swapW23 v = ((0 : BitVec 18) ++ c238 v : BitVec 256) := by
    have := congrArg swapW23 h
    rw [swapW23_involutive] at this
    exact this.symm
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [embedTag, swapW23_getLsbD _ j hj]
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h1 : j < 128
  · simp only [h1, show j < 192 by omega, show j < 176 by omega, show j < 240 by omega,
      show j < 238 by omega, ↓reduceIte, decide_true, Bool.true_and, Nat.zero_add]
    have := congrArg (fun u : BitVec 256 => u.getLsbD j) hv
    rw [swapW23_getLsbD _ j hj, BitVec.getLsbD_append] at this
    simpa [h1, show j < 238 by omega] using this
  · by_cases h2 : j < 176
    · simp only [h1, h2, show j < 192 by omega, show j + 64 < 240 by omega,
        ↓reduceIte, decide_true, Bool.true_and, Nat.zero_add]
      have := congrArg (fun u : BitVec 256 => u.getLsbD (j + 64)) hv
      rw [swapW23_getLsbD _ (j + 64) (by omega), BitVec.getLsbD_append] at this
      simp only [show ¬(j + 64 < 128) by omega, show ¬(j + 64 < 192) by omega,
        show j + 64 - 64 = j by omega, ↓reduceIte] at this
      by_cases h3 : j + 64 < 238
      · simpa [h3] using this
      · simpa [h3] using this
    · by_cases h3 : j < 192
      · simp only [h1, h2, h3, show ¬(j + 64 < 240) by omega, show j + 64 - 240 = j - 176 by omega,
          ↓reduceIte]
      · simp only [h1, h3, show j - 192 < 64 by omega, show 192 + (j - 192) = j by omega,
          show j - 64 < 240 by omega, show j - 64 < 238 by omega, ↓reduceIte, decide_true, Bool.true_and]
        have := congrArg (fun u : BitVec 256 => u.getLsbD (j - 64)) hv
        rw [swapW23_getLsbD _ (j - 64) (by omega), BitVec.getLsbD_append] at this
        simp only [show ¬(j - 64 < 128) by omega, show j - 64 < 192 by omega,
          show j - 64 + 64 = j by omega, ↓reduceIte] at this
        simpa [show j - 64 < 238 by omega] using this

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
  have right := fits238 c m (n:=2*n+1) (by omega) (by omega)
  rw [recRef c m (by omega) (by omega),ite_eq_left ⟨l,h⟩,e]
  unfold hardParent hardValue first
  have hrep : C2.T.k j = reps j := by fin_cases j <;> rfl
  unfold Canonical at left
  rw [left, embedTag_of_canonical _ _ right, ← firstTag_abs, hrep]
  erw [hardTail_eq c j, hardStore_eq j]

end C20A
