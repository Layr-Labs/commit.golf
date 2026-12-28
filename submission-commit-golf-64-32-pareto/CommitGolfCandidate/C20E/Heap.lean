import CommitGolfCandidate.C20E.Honest
namespace C20E
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (fastBits slowBits proofBase slowBase)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

open GradedParent.C2 GradedTwoPermutation.Hybrid

def storedWidth (n : Nat) : Nat :=
  if 256 ≤ n ∧ n < 65536 then T.b (hardIndex n)
  else if n < 16777216 then if n < 8388608 then 238 else 240 else 256

theorem hard_nat (c : Compression) (h : T.H) (l r : Digest) :
    (hardParent c h l r).toNat =
    (chainFrom c h (T.k h - 1) (c (T.first h (T.Rows.c238 l) (T.Rows.c238 r)))).toNat % 2^T.b h := by
  rw [hardParent,T.Rows.hardStore_toNat];rfl

theorem heap_bound (c : Compression) (d : DigestTape) (n : Nat) (pos : 0 < n) :
    (gradedHeap c d n).toNat < 2 ^ storedWidth n := by
  by_cases internal : n < LENGTH
  · rw [gradedHeap,dite_eq_left (And.intro pos internal),storedWidth]
    split
    · rw [hard_nat]; exact Nat.mod_lt _ (by positivity)
    · rw [ite_eq_left (show n < 16777216 from internal)]
      unfold GradedTwoPermutation.Hybrid.normalize
      simp only [show LENGTH/2 = 8388608 from rfl]
      by_cases h : n < 8388608
      · simp only [h, ↓reduceIte]
        rw [show pad238 = T.Rows.narrowStore from rfl,narrowStore_toNat]
        exact Nat.mod_lt _ (by positivity)
      · simp only [h, ↓reduceIte]
        rw [padLow_toNat]; exact Nat.mod_lt _ (by positivity)
  · change ¬ n < 16777216 at internal
    rw [storedWidth,ite_eq_right (by omega),ite_eq_right (by omega)]
    exact BitVec.isLt _

theorem cap_stored (c : Compression) (d : DigestTape) (n : Nat) (pos : 0 < n) (lim : n < 1024) :
    (gradedHeap c d n).toNat < 2 ^ capWidth n := by
  have e : storedWidth n = capWidth n := by
    unfold storedWidth capWidth
    by_cases h : 256 ≤ n
    · by_cases h5 : n < 512
      · rw [ite_eq_left ⟨h,by omega⟩,hardIndex,ite_eq_left h5,ite_eq_left h];rfl
      · rw [ite_eq_left ⟨h,by omega⟩,hardIndex,ite_eq_right h5,ite_eq_left lim,ite_eq_left h];rfl
    · rw [ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_right h]
  rw [← e];exact heap_bound c d n pos

theorem indices (n : Nat) :
    (n%2=0 ∧ 2*(n/2)=n ∧ 2*(n/2)+1=n ^^^ 1) ∨
    (n%2≠0 ∧ 2*(n/2)=n ^^^ 1 ∧ 2*(n/2)+1=n) := by
  by_cases h : n%2=0
  · left;rw [Nat.xor_one_of_even (Nat.even_iff.mpr h)];omega
  · right;rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr (by omega : n%2=1))];omega

theorem oriented_children (f : Nat → Digest) (n : Nat) :
    oriented n (f n).toNat (f (n ^^^ 1)).toNat =
      (f (2*(n/2))).toNat + 2^256*(f (2*(n/2)+1)).toNat := by
  unfold oriented
  rcases indices n with ⟨e,a,b⟩|⟨e,a,b⟩
  · rw [ite_eq_left e,b,a]
  · rw [ite_eq_right e,b,a]

theorem chain_ck (c : Compression) (h : T.H) (key : T.Key) (n : Nat) :
    chainFrom c h n (c key) = c (ck c (padN h) key n) := by
  rw [← keyAt_ck c h key n]
  have gen (j : Nat) : chainFrom c h n (c (T.keyAt c h key j)) =
      c (T.keyAt c h key (j+n)) := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      rw [show j+(n+1)=j+1+n by omega]
      exact ih (j+1)
  simpa [T.keyAt] using gen 0

theorem norm_value (m : Nat) (x : Digest) :
    (GradedTwoPermutation.Hybrid.normalize m x).toNat =
      x.toNat % 2 ^ (if m < 8388608 then if m < 8388608 then 238 else 240 else 240) := by
  unfold GradedTwoPermutation.Hybrid.normalize
  simp only [show LENGTH/2 = 8388608 from rfl]
  split
  · exact narrowStore_toNat _
  · exact padLow_toNat _

theorem simple_parent (c : Compression) (d : DigestTape) (n : Nat)
    (pos : 0 < n/2) (inside : n/2 < LENGTH) (soft : ¬ (256 ≤ n/2 ∧ n/2 < 65536))
    (K : T.Key) (key : K.toNat =
      oriented n (gradedHeap c d n).toNat (gradedHeap c d (n ^^^ 1)).toNat) :
    (gradedHeap c d (n/2)).toNat = (c K).toNat % 2^storedWidth (n/2) := by
  have eq : K = gradedHeap c d (2*(n/2)+1) ++ gradedHeap c d (2*(n/2)) := by
    apply BitVec.eq_of_toNat_eq;rw [app_toNat,key,oriented_children]
  rw [gradedHeap,dite_eq_left ⟨pos,inside⟩,ite_eq_right soft,combine,← eq,storedWidth,ite_eq_right soft,
    ite_eq_left (show n/2 < 16777216 from inside)]
  refine (norm_value _ (c K)).trans ?_
  by_cases h : n/2 < 8388608 <;> simp only [h, ↓reduceIte] <;> rfl

theorem hard_parent (c : Compression) (d : DigestTape) (n : Nat) (h : T.H)
    (range : 256 ≤ n/2 ∧ n/2 < 65536) (idx : hardIndex (n/2) = h)
    (K : T.Key) (key : K.toNat =
      oriented n (gradedHeap c d n).toNat (gradedHeap c d (n ^^^ 1)).toNat + 2^496*(h.val+10)) :
    (gradedHeap c d (n/2)).toNat =
      (c (ck c (padN h) K (T.k h-1))).toNat % 2^T.b h := by
  have tr (m : Nat) (lo : 512 ≤ m) (hi : m < 131072) :
      (T.Rows.c238 (gradedHeap c d m)).toNat = (gradedHeap c d m).toNat := by
    have e : storedWidth m ≤ 238 := by
      unfold storedWidth T.b;split_ifs <;> omega
    unfold T.Rows.c238
    rw [BitVec.extractLsb'_toNat,Nat.shiftRight_zero,Nat.mod_eq_of_lt
      ((heap_bound c d m (by omega)).trans_le (Nat.pow_le_pow_right (by decide) e))]
  have eq : K = T.first h (T.Rows.c238 (gradedHeap c d (2*(n/2))))
      (T.Rows.c238 (gradedHeap c d (2*(n/2)+1))) := by
    apply BitVec.eq_of_toNat_eq
    rw [first_toNat,tr _ (by omega) (by omega),tr _ (by omega) (by omega),key,oriented_children]
    ring
  have ok : 0 < n/2 ∧ n/2 < LENGTH := by change 0 < n/2 ∧ n/2 < 16777216;omega
  rw [gradedHeap,dite_eq_left ok,ite_eq_left range,idx,hard_nat,← eq,chain_ck];rfl

end C20E
