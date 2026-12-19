import CommitGolfCandidate.C19B.CommitCode

/-! Whole-payload comparison for interior chunks. Only the chunks intersecting
the endpoints require individual reads. The payload templates themselves are
checked for every word position and every residue. -/
namespace C19B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Prover


open ArtifactEncoding

def templateOK (p w : Nat) (lib : Nat → Nat) : Prop :=
  ∀ j : Fin w, ∀ i : Fin 64,
    BitVec.ofNat 32 (lib j.val >>> (32*i.val)) = word (p+(j.val+i.val)%w)

def verifyTree (p w stop : Nat) (lib : Nat → Nat) :
    {n : Nat} → Packed n → Nat → Bool
  | _, .chunk n z, base =>
    if base+n ≤ p ∨ stop ≤ base then true else
    if p ≤ base ∧ base+n ≤ stop ∧ n = 64 then decide (z = lib ((base-p)%w)) else
      (List.range n).all fun i =>
        if p ≤ base+i ∧ base+i < stop then
          decide (BitVec.ofNat 32 (z >>> (32*i)) = word (p+(base+i-p)%w)) else true
  | _, @Packed.join l _ a b, base =>
    verifyTree p w stop lib a base && verifyTree p w stop lib b (base+l)

theorem verify_tree {p w stop : Nat} {lib : Nat → Nat} (hw : 0 < w) (tpl : templateOK p w lib)
    {n : Nat} (a : Packed n) (base : Nat) (v : verifyTree p w stop lib a base = true) :
    ∀ i : Fin n, p ≤ base+i.val → base+i.val < stop →
      a.get 32 i = word (p+(base+i.val-p)%w) := by
  induction a generalizing base with
  | chunk n z =>
    intro i lo hi
    rw [ArtifactEncoding.get_chunk]
    simp only [verifyTree] at v
    split at v
    · omega
    split at v
    · rename_i interior
      have e := of_decide_eq_true v
      have h := tpl ⟨(base-p)%w,Nat.mod_lt _ hw⟩ ⟨i.val,by omega⟩
      dsimp only at h
      rw [Nat.mod_add_mod,show base-p+i.val=base+i.val-p by omega] at h
      rw [e]; exact h
    · have h := List.all_eq_true.mp v _ (List.mem_range.mpr i.isLt)
      rw [ite_eq_left (And.intro lo hi)] at h
      exact of_decide_eq_true h
  | @join l r a b ha hb =>
    intro i lo hi
    rw [verifyTree,Bool.and_eq_true] at v
    by_cases h : i.val < l
    · rw [ArtifactEncoding.get_join_left _ _ _ _ h]
      exact ha base v.1 ⟨i.val,h⟩ lo hi
    · rw [ArtifactEncoding.get_join_right _ _ _ _ h]
      have j := hb (base+l) v.2 ⟨i.val-l,by omega⟩ (by dsimp; omega) (by dsimp; omega)
      dsimp only at j
      rw [show base+l+(i.val-l)=base+i.val by omega] at j
      exact j

theorem from_chunks {p w m : Nat} {lib : Nat → Nat}
    (hw : 0 < w) (bd : p+w*(m+1) ≤ 260868) (tpl : templateOK p w lib)
    (v : verifyTree p w (p+w*(m+1)) lib Artifact.commitCode 0 = true) :
    Periodic p w m := by
  intro j hj i hi
  have le : p+w*j+i < p+w*(m+1) := by
    have := Nat.mul_le_mul_left w hj
    rw [Nat.mul_succ]; omega
  have lt : p+w*j+i < 260868 := lt_of_lt_of_le le bd
  have r := verify_tree hw tpl _ _ v ⟨_,lt⟩ (by dsimp; omega) (by simpa using le)
  simp only [zero_add] at r
  rw [show p+w*j+i-p=i+w*j by omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi] at r
  have z : word (p+w*j+i) = word (p+i) := by
    unfold word at *
    rw [dite_eq_left lt]
    exact r
  unfold read; rw [z]


def verifySlice (p1 p2 stop : Nat) : {n : Nat} → Packed n → Nat → Bool
  | _, .chunk n z, base =>
    if base+n ≤ p2 ∨ stop ≤ base then true else
      (List.range n).all fun i =>
        if p2 ≤ base+i ∧ base+i < stop then
          decide (BitVec.ofNat 32 (z >>> (32*i)) = word (p1+(base+i-p2))) else true
  | _, @Packed.join l _ a b, base =>
    verifySlice p1 p2 stop a base && verifySlice p1 p2 stop b (base+l)

theorem verify_slice {p1 p2 stop : Nat} {n : Nat} (a : Packed n) (base : Nat)
    (v : verifySlice p1 p2 stop a base = true) :
    ∀ i : Fin n, p2 ≤ base+i.val → base+i.val < stop →
      a.get 32 i = word (p1+(base+i.val-p2)) := by
  induction a generalizing base with
  | chunk n z =>
    intro i lo hi
    rw [ArtifactEncoding.get_chunk]
    simp only [verifySlice] at v
    split at v
    · omega
    · have h := List.all_eq_true.mp v _ (List.mem_range.mpr i.isLt)
      rw [ite_eq_left (And.intro lo hi)] at h
      exact of_decide_eq_true h
  | @join l r a b ha hb =>
    intro i lo hi
    rw [verifySlice,Bool.and_eq_true] at v
    by_cases h : i.val < l
    · rw [ArtifactEncoding.get_join_left _ _ _ _ h]
      exact ha base v.1 ⟨i.val,h⟩ lo hi
    · rw [ArtifactEncoding.get_join_right _ _ _ _ h]
      have j := hb (base+l) v.2 ⟨i.val-l,by omega⟩ (by dsimp; omega) (by dsimp; omega)
      dsimp only at j
      rw [show base+l+(i.val-l)=base+i.val by omega] at j
      exact j

theorem from_slice {p1 p2 len : Nat} (bd : p2+len ≤ 260868)
    (v : verifySlice p1 p2 (p2+len) Artifact.commitCode 0 = true) :
    ∀ i, i < len → read (p2+i) = read (p1+i) := by
  intro i hi
  have lt2 : p2+i < 260868 := by omega
  have r := verify_slice _ 0 v ⟨p2+i,lt2⟩ (by dsimp; omega) (by dsimp; omega)
  dsimp only at r
  rw [show 0+(p2+i)-p2 = i by omega] at r
  have z : word (p2+i) = word (p1+i) := by
    unfold word
    rw [dite_eq_left lt2]
    exact r
  unfold read; rw [z]

theorem periodic_zero (p w : Nat) : Periodic p w 0 := by
  intro j hj i _
  obtain rfl : j = 0 := by omega
  simp

theorem periodic_of_shift {p w m : Nat}
    (h : ∀ k, k < w*m → read (p+w+k) = read (p+k)) : Periodic p w m := by
  intro j hj i hi
  induction j with
  | zero => simp
  | succ j ih =>
    have hk : w*j+i < w*m := by
      have u := Nat.mul_le_mul_left w hj
      rw [Nat.mul_succ] at u; omega
    rw [Nat.mul_succ, show p+(w*j+w)+i = p+w+(w*j+i) by omega, h _ hk, ← Nat.add_assoc]
    exact ih (by omega)

theorem same_of_periodic {p1 p2 w m : Nat} (hw : 0 < w)
    (h1 : Periodic p1 w m) (h2 : Periodic p2 w m)
    (head : ∀ r, r < w → read (p2+r) = read (p1+r)) :
    ∀ i, i < w*(m+1) → read (p2+i) = read (p1+i) := by
  intro i hi
  have hq : i / w ≤ m := by
    have : i / w < m + 1 := (Nat.div_lt_iff_lt_mul hw).mpr (by rw [Nat.mul_comm]; exact hi)
    omega
  have hr : i % w < w := Nat.mod_lt i hw
  have eqi : w * (i / w) + i % w = i := Nat.div_add_mod i w
  rw [show p2+i = p2+w*(i/w)+i%w by omega, show p1+i = p1+w*(i/w)+i%w by omega]
  rw [h2 (i/w) hq (i%w) hr, h1 (i/w) hq (i%w) hr, head (i%w) hr]

end Prover
end C19B
