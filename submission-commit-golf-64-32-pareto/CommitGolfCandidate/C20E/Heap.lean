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
  else if n < 8388608 then if n < 524288 then 238 else 240 else 256

theorem hard_nat (c : Compression) (h : T.H) (l r : Digest) :
    (hardParent c h l r).toNat =
    maskW2 (chainFrom c h (T.k h - 1) (c (T.first h (T.Rows.c238 l) (T.Rows.c238 r)))).toNat (T.b h - 192) := by
  rw [hardParent, hardStore_toNat']

theorem heap_bound (c : Compression) (d : DigestTape) (n : Nat) (pos : 0 < n) :
    w2Bound (gradedHeap c d n).toNat (storedWidth n - 192) := by
  by_cases internal : n < LENGTH
  · rw [gradedHeap,dite_eq_left (And.intro pos internal),storedWidth]
    split
    · rw [hard_nat]; exact w2Bound_maskW2 _ _ (by have := T.b_le (hardIndex n); omega)
    · simp only [show LENGTH/2 = 8388608 from rfl]
      split
      · split
        · rw [narrowStore_toNat]; exact w2Bound_maskW2 _ 46 (by decide)
        · rw [wideStore_toNat]; exact w2Bound_maskW2 _ 48 (by decide)
      · exact ⟨BitVec.isLt _, Nat.mod_lt _ (by positivity)⟩
  · change ¬ n < 16777216 at internal
    rw [storedWidth,ite_eq_right (by omega),ite_eq_right (by omega)]
    exact ⟨BitVec.isLt _, Nat.mod_lt _ (by positivity)⟩

theorem cap_stored (c : Compression) (d : DigestTape) (n : Nat) (pos : 0 < n) (lim : n < 1024) :
    w2Bound (gradedHeap c d n).toNat (capWidth n - 192) := by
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
    (if m < LENGTH / 2 then
      if m < 524288 then T.Rows.narrowStore x
      else T.wideStore x
    else x).toNat =
      maskW2 x.toNat ((if m < 8388608 then if m < 524288 then 238 else 240 else 256) - 192) := by
  simp only [show LENGTH/2 = 8388608 from rfl]
  split
  · split
    · exact narrowStore_toNat x
    · exact wideStore_toNat x
  · unfold maskW2
    have hx := x.isLt
    have h1 : x.toNat / 2^192 % 2^64 = x.toNat / 2^192 := Nat.mod_eq_of_lt (by omega)
    rw [h1]; omega

theorem simple_parent (c : Compression) (d : DigestTape) (n : Nat)
    (pos : 0 < n/2) (inside : n/2 < LENGTH) (soft : ¬ (256 ≤ n/2 ∧ n/2 < 65536))
    (K : T.Key) (key : K.toNat =
      oriented n (gradedHeap c d n).toNat (gradedHeap c d (n ^^^ 1)).toNat) :
    (gradedHeap c d (n/2)).toNat = maskW2 (c K).toNat (storedWidth (n/2) - 192) := by
  have eq : K = gradedHeap c d (2*(n/2)+1) ++ gradedHeap c d (2*(n/2)) := by
    apply BitVec.eq_of_toNat_eq;rw [app_toNat,key,oriented_children]
  rw [gradedHeap,dite_eq_left ⟨pos,inside⟩,ite_eq_right soft,combine,← eq,storedWidth,ite_eq_right soft]
  exact norm_value _ (c K)

theorem hard_parent (c : Compression) (d : DigestTape) (n : Nat) (h : T.H)
    (range : 256 ≤ n/2 ∧ n/2 < 65536) (idx : hardIndex (n/2) = h)
    (K : T.Key) (key : K.toNat =
      oriented n (gradedHeap c d n).toNat (gradedHeap c d (n ^^^ 1)).toNat + 2^432*(h.val+10)) :
    (gradedHeap c d (n/2)).toNat =
      maskW2 (c (ck c (padN h) K (T.k h-1))).toNat (T.b h - 192) := by
  have tr (m : Nat) (lo : 512 ≤ m) (hi : m < 131072) :
      T.Rows.Canonical (gradedHeap c d m) := by
    have hb : ∀ q : T.H, T.b q ≤ 235 := T.b_le
    have e : storedWidth m - 192 ≤ 46 := by
      unfold storedWidth
      split_ifs
      · have := hb (hardIndex m); omega
      · omega
      · omega
      · omega
    exact T.Rows.canonical_of_lt ((w2Bound_iff_swap _ 46 (by decide)).mpr
      (w2Bound_mono (heap_bound c d m (by omega)) e))
  have eq : K = T.first h (T.Rows.c238 (gradedHeap c d (2*(n/2))))
      (T.Rows.c238 (gradedHeap c d (2*(n/2)+1))) := by
    have c1 := tr (2*(n/2)) (by omega) (by omega)
    have c2 := tr (2*(n/2)+1) (by omega) (by omega)
    unfold T.Rows.Canonical at c1 c2
    apply BitVec.eq_of_toNat_eq
    rw [first_toNat, c1, c2, key, oriented_children]
    ring
  have ok : 0 < n/2 ∧ n/2 < LENGTH := by change 0 < n/2 ∧ n/2 < 16777216;omega
  rw [gradedHeap,dite_eq_left ok,ite_eq_left range,idx,hard_nat,← eq,chain_ck];rfl

end C20E
