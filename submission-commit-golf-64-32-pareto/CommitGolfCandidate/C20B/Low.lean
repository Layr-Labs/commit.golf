import CommitGolfCandidate.C20B.FieldCutM
import CommitGolfCandidate.C20B.Scratch
import CommitGolfCandidate.C20B.EmitK

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048


def remBits (h : Nat) := if h ≤ 1 then 48 else 46

theorem gradeIndex (i : Index) {h : Nat} (lo : 1 ≤ h) (hi : h ≤ 5) :
    remBits h = if (((LENGTH+i.val)/2^h) ^^^ 1) < 8388608 then 46 else 48 := by
  have half : (((LENGTH+i.val)/2^h) ^^^ 1) / 2 = ((LENGTH+i.val)/2^h) / 2 := by
    have := Nat.shiftRight_xor_distrib (a := (LENGTH+i.val)/2^h) (b := 1) (i := 1)
    simpa [Nat.shiftRight_eq_div_pow] using this
  have il : i.val < 16777216 := i.isLt
  have size : LENGTH = 16777216 := rfl
  have : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;> norm_num [remBits] at * <;> omega

/-- The residual word has exactly the grade expected by its writer. -/
theorem local_top (o : Oracle) (td : TD) (i : Index) {h : Nat} (lo : 1 ≤ h) (hi : h ≤ 5) :
    (GradedParent.C2.T.swapW23 (nodes (sparse td) o.compression (((LENGTH+i.val)/2^h) ^^^ 1))).toNat < 2^(192+remBits h) := by
  have size : LENGTH = 16777216 := rfl
  have il : i.val < LENGTH := i.isLt
  have p2 : 2 ≤ 2^h := by
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^h := Nat.pow_le_pow_right (by norm_num) lo
  have p5 : 2^h ≤ 32 := by
    calc 2^h ≤ 2^5 := Nat.pow_le_pow_right (by norm_num) hi
      _ = 32 := by norm_num
  have up : (LENGTH+i.val)/2^h < 16777216 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
  have dn : 524288 ≤ (LENGTH+i.val)/2^h := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    calc 524288 * 2^h ≤ 524288*32 := Nat.mul_le_mul_left _ p5
      _ ≤ LENGTH+i.val := by omega
  have xu : ((LENGTH+i.val)/2^h) ^^^ 1 < 16777216 := Nat.xor_lt_two_pow (n := 24) up (by decide)
  have xl : 524288 ≤ ((LENGTH+i.val)/2^h) ^^^ 1 := by
    have half : (((LENGTH+i.val)/2^h) ^^^ 1) / 2 = ((LENGTH+i.val)/2^h) / 2 := by
      have := Nat.shiftRight_xor_distrib (a := (LENGTH+i.val)/2^h) (b := 1) (i := 1)
      simpa [Nat.shiftRight_eq_div_pow] using this
    omega
  rw [rebuild_node o td _ xl (by omega), gradeIndex i lo hi]
  split
  · rw [projected, ite_eq_right (by decide : (5:Nat) ≠ 0), ite_eq_left (show (5:Nat) = 5 from rfl),
      GradedParent.C2.T.Rows.narrowStore, GradedParent.C2.T.swapW23_involutive, BitVec.toNat_append]
    simp
    exact Nat.mod_lt _ (by decide)
  · simp only [projected, ite_eq_right (by decide : (1:Nat) ≠ 0), ite_eq_right (by decide : (1:Nat) ≠ 5),
      GradedParent.C2.T.wideStore, GradedParent.C2.T.swapW23_involutive, BitVec.toNat_append]
    simp
    exact BitVec.isLt _

theorem node_emit (o : Oracle) (td : TD) (i : Index) :
    Stage 48 72 o td (fun s => (Located td o i 2048 32 1 s ∧ s.getReg .x27 = bv (2048+32*localIndex i 1 32)) ∧ Consts s)
      (fun s => Layer td o i 2048 32 s ∧ Consts s) 2965 2983 [sibling td o i 1] := by
  intro s b fs pc pre _ stream room
  obtain ⟨⟨⟨layer,y,src,al,lim,read⟩,_⟩,consts⟩ := pre
  have fit := mask48_fit (r := 48) (by decide) (by decide) al read rfl (local_top o td i (h := 1) (by decide) (by decide))
  apply (emitM o (r := 48) pc (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    layer.ready.bytes stream room src al (by unfold proofBase; omega) read
    (by rw [show s.getReg .x14 = tagMask from consts.2.1];exact fit)).imp
  rintro t ⟨pt,st,wt,keep⟩
  exact ⟨pt,⟨layer.move st (by decide) (by decide) keep,consts.move st.rest⟩,⟨st.rest,fun z _ hi => keep z hi⟩,wt⟩

theorem restore_key (o : Oracle) (td : TD) (i : Index) :
    Stage 72 72 o td (Layer td o i 2048 32) (fun s => Layer td o i 2048 32 s ∧
      s.getReg .x27 = bv (2048+32*localIndex i 1 32)) 2983 2987 [] := by
  intro s b fs pc pre stored stream room
  apply (locate_stageL o td i (p := 2983) (n := 32) (x := 2048) (h := 1) loc1c rfl
    (by decide +kernel) (by decide) (by decide) rfl (by decide) (by decide) pc pre stored stream room).imp
  rintro t ⟨pt,⟨lt,kt⟩,fr,wt⟩
  exact ⟨pt,⟨lt.1,kt⟩,fr,wt⟩

theorem height1 (o : Oracle) (td : TD) (i : Index) :
    Stage 48 72 o td (fun s => (Chosen i s ∧ Hole s) ∧ Consts s) (fun s => (Layer td o i 2048 32 s ∧
      s.getReg .x27 = bv (2048+32*localIndex i 1 32)) ∧ Consts s) 2826 2987 [sibling td o i 1] :=
  Stage.join (configure_stage o td i) (Stage.join (Stage.keep
    (Stage.join (build_stage o td i (p := 2834) (n := 31) (y := 2048) (d := 416) (e := 1) (z := 2961)
      (by decide) (by decide) (by decide) (by decide) first_block (by decide) (by decide) (by decide))
    (locate_stageL o td i (p := 2961) (n := 32) (x := 2048) (h := 1) loc1c rfl
      (by decide +kernel) (by decide) (by decide) rfl (by decide) (by decide))))
    (Stage.join (node_emit o td i) (Stage.keep (restore_key o td i))))

end C20B
