import CommitGolfCandidate.C20E.Heap
import CommitGolfCandidate.A93.CapLoopH

/-! # ACC: the honest P93 heap satisfies the cap-loop parent equations (`hpar` of `tail_honest`/`border93`).

`gradedHeap = gradedHeap93` everywhere (BIND's in-place schedule patch makes `T.k`, `T.b` the P93
schedule), then R1's `C20E.hard_parent` / `cap_parent` arguments give `parA` (height 16) and `parL`
(height 17). -/
namespace A93
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open GradedParent.C2 GradedTwoPermutation.Hybrid
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

theorem hardParent_eq93 (c : Compression) (h : T.H) (l r : Digest) :
    hardParent c h l r = GradedParent.P93.hardParent93 c h l r := by
  fin_cases h <;> rfl

theorem gradedHeap_eq_93_aux (c : Compression) (D : DigestTape) :
    ∀ k n, 2*LENGTH - n = k → gradedHeap c D n = GradedParent.P93.gradedHeap93 c D n := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro n hk
    rw [gradedHeap, GradedParent.P93.gradedHeap93]
    by_cases br : 0 < n ∧ n < LENGTH
    · have size : LENGTH = 16777216 := rfl
      rw [dif_pos br, dif_pos br, ih _ (by omega) (2*n) rfl, ih _ (by omega) (2*n+1) rfl]
      split_ifs
      · exact hardParent_eq93 _ _ _ _
      all_goals rfl
    · rw [dif_neg br, dif_neg br]

theorem gradedHeap_eq_93 (c : Compression) (D : DigestTape) (n : Nat) :
    gradedHeap c D n = GradedParent.P93.gradedHeap93 c D n :=
  gradedHeap_eq_93_aux c D _ n rfl

/-- Height-17 slots: the narrow graded parent. -/
theorem parL_heap (o : Oracle) (D : DigestTape) {k : Nat} (lo : 128 ≤ k) (hi : k < 256) :
    parL o (GradedParent.P93.gradedHeap93 o.compression D (2 * k)).toNat
      (GradedParent.P93.gradedHeap93 o.compression D (2 * k + 1)).toNat =
      (GradedParent.P93.gradedHeap93 o.compression D k).toNat := by
  simp only [← gradedHeap_eq_93]
  unfold parL
  have pair : BitVec.ofNat 512 ((gradedHeap o.compression D (2*k)).toNat +
      2^256 * (gradedHeap o.compression D (2*k+1)).toNat) =
      gradedHeap o.compression D (2*k+1) ++ gradedHeap o.compression D (2*k) := by
    apply BitVec.eq_of_toNat_eq
    rw [app_toNat, BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    have a := (gradedHeap o.compression D (2*k)).isLt
    have b := (gradedHeap o.compression D (2*k+1)).isLt
    change _ < 2^512
    have : 2^256 * (gradedHeap o.compression D (2*k+1)).toNat ≤ 2^256 * (2^256 - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    norm_num at *; omega
  have ok : 0 < k ∧ k < LENGTH := ⟨by omega, lt_trans hi (by decide)⟩
  conv_rhs => rw [gradedHeap]
  have size : LENGTH = 16777216 := rfl
  rw [pair, dite_eq_left ok, ite_eq_right (by omega),
    ite_eq_left (by omega : k < LENGTH / 2), ite_eq_left (by omega : k < 524288), combine]
  exact (narrowStore_toNat _).symm

/-- Height-16 slots: the 17-call hardened parent (`hardIndex = 7`, 230-bit store). -/
theorem parA_heap (o : Oracle) (D : DigestTape) {k : Nat} (lo : 256 ≤ k) (hi : k < 512) :
    parA o (GradedParent.P93.gradedHeap93 o.compression D (2 * k)).toNat
      (GradedParent.P93.gradedHeap93 o.compression D (2 * k + 1)).toNat =
      (GradedParent.P93.gradedHeap93 o.compression D k).toNat := by
  simp only [← gradedHeap_eq_93]
  set a := (gradedHeap o.compression D (2*k)).toNat with ha
  set b := (gradedHeap o.compression D (2*k+1)).toNat with hb
  have aLt : a < 2^256 := (gradedHeap o.compression D (2*k)).isLt
  have bnd : w2Bound b 38 := by
    have h := C20E.heap_bound o.compression D (2*k+1) (by omega)
    have e : C20E.storedWidth (2*k+1) = 230 := by
      unfold C20E.storedWidth hardIndex
      rw [if_pos ⟨by omega, by omega⟩, if_neg (by omega), if_pos (by omega)]; rfl
    rw [e] at h; exact h
  have bLt : b + 2^176 * 17 < 2^256 := by
    obtain ⟨b1, b2⟩ := bnd
    have dec : b = b % 2^128 + 2^128 * (b / 2^128 % 2^64) + 2^192 * (b / 2^192) := by omega
    omega
  have sumLt : a + 2^256 * (b + 2^176 * 17) < 2^512 := by
    have h1 : 2^256 * (b + 2^176 * 17 + 1) ≤ 2^256 * 2^256 := Nat.mul_le_mul_left _ (by omega)
    have h2 : (2:Nat)^256 * 2^256 = 2^512 := by rw [← pow_add]
    rw [Nat.mul_add, Nat.mul_one, h2] at h1
    generalize 2^256 * (b + 2^176 * 17) = X at h1 ⊢
    generalize (2:Nat)^512 = Y at h1 ⊢
    generalize (2:Nat)^256 = Z at h1 aLt ⊢
    omega
  have key : (BitVec.ofNat 512 (a + 2^256 * (b + 2^176 * 17))).toNat =
      oriented (2*k) (gradedHeap o.compression D (2*k)).toNat
        (gradedHeap o.compression D ((2*k) ^^^ 1)).toNat + 2^432 * ((7 : T.H).val + 10) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt sumLt]
    have x1 : (2*k) ^^^ 1 = 2*k+1 := by
      rcases C20E.indices (2*k) with ⟨_, _, e⟩ | ⟨h, _, _⟩
      · rw [← e]; omega
      · omega
    unfold oriented
    rw [if_pos (by omega), x1, ← ha, ← hb]
    show _ = a + 2^256 * b + 2^432 * 17
    ring
  have hp := C20E.hard_parent o.compression D (2*k) 7 ⟨by omega, by omega⟩
    (by rw [show 2*k/2 = k by omega]; unfold hardIndex; rw [if_pos (by omega)]) _ key
  rw [show 2*k/2 = k by omega] at hp
  rw [hp]
  rfl

end A93
