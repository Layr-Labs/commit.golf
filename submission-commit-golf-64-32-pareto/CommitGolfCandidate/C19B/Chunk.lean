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
    (hw : 0 < w) (bd : p+w*(m+1) ≤ 88661) (tpl : templateOK p w lib)
    (v : verifyTree p w (p+w*(m+1)) lib Artifact.commitCode 0 = true) :
    Periodic p w m := by
  intro j hj i hi
  have le : p+w*j+i < p+w*(m+1) := by
    have := Nat.mul_le_mul_left w hj
    rw [Nat.mul_succ]; omega
  have lt : p+w*j+i < 88661 := lt_of_lt_of_le le bd
  have r := verify_tree hw tpl _ _ v ⟨_,lt⟩ (by dsimp; omega) (by simpa using le)
  simp only [zero_add] at r
  rw [show p+w*j+i-p=i+w*j by omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi] at r
  have z : word (p+w*j+i) = word (p+i) := by
    unfold word at *
    rw [dite_eq_left lt]
    exact r
  unfold read; rw [z]

end Prover
end C19B
