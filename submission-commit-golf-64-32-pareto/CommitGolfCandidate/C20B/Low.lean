import CommitGolfCandidate.C20B.Scratch
import CommitGolfCandidate.C20B.EmitK

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048


theorem node_emit (o : Oracle) (td : TD) (i : Index) :
    Stage o td (fun s => Located td o i 2048 32 1 s ∧ s.getReg .x27 = bv (2048+32*localIndex i 1 32))
      (fun s => Layer td o i 2048 32 s ∧ s.getReg .x27 = bv (2048+32*localIndex i 1 32))
      3083 3092 [sibling td o i 1] := by
  intro s b fs pc pre _ stream room
  obtain ⟨⟨layer,y,src,al,lim,read⟩,key⟩ := pre
  have aw := room.left.fast
  apply (nodeWords_cut o pc (by decide +kernel) stream.cursor src (by omega) al aw
    (le_trans (by omega : y+32 ≤ 34359738368) aw.1)).reaches.imp
  rintro t ⟨pt,ct,kt⟩
  have keep : ∀ z : Word, z.toNat < proofBase → t.mem z = s.mem z :=
    fun z hi => ct.keep z (Or.inl (hi.trans_le aw.1))
  refine ⟨pt,⟨layer.move ct.stable (by decide) (by decide) keep,kt.trans key⟩,ct.frame aw.1,?_⟩
  apply ct.streams (v := nodes (sparse td) o.compression (((LENGTH+i.val)/2^1) ^^^ 1))
    stream (by decide) room
  intro k hk
  rw [← read]
  exact (read_digest_word _ _ _ al (by omega)).symm

theorem local_emit (o : Oracle) (td : TD) (i : Index) {p x n h : Nat}
    (code : covers p (field 48) = true) (bd : p+21 ≤ 4937)
    (lo : 2 ≤ h) (hi : h ≤ 5) (al : x%8=0) (lim : x+32*n ≤ 8192) :
    Stage o td (Located td o i x n h) (Layer td o i x n) p (p+21) [sibling td o i h] := by
  intro s b fs pc pre _ stream room
  obtain ⟨layer,y,src,ay,sz,read⟩ := pre
  have w : levelWidth h = 192+48 := by
    simp [levelWidth,hi,show ¬ h ≤ 1 by omega]
  simp only [sibling,w,ite_eq_right (by omega : h ≠ 0)] at room ⊢
  apply (emit o pc code bd (by decide) (by decide) stream room src ay
    (by unfold proofBase;omega) read).imp
  rintro t ⟨pt,st,wt,keep⟩
  exact ⟨pt,layer.move st al lim keep,⟨st.rest,fun z _ hi => keep z hi⟩,wt⟩

/-- Rebuilt nodes at heights two to five are trimmed to 240 bits. -/
theorem local_top (o : Oracle) (td : TD) (i : Index) {h : Nat} (lo : 2 ≤ h) (hi : h ≤ 5) :
    (nodes (sparse td) o.compression (((LENGTH+i.val)/2^h) ^^^ 1)).toNat < 2^(192+48) := by
  have size : LENGTH = 16777216 := rfl
  have il : i.val < LENGTH := i.isLt
  have p2 : 4 ≤ 2^h := by
    calc 4 = 2^2 := by norm_num
      _ ≤ 2^h := Nat.pow_le_pow_right (by norm_num) lo
  have p5 : 2^h ≤ 32 := by
    calc 2^h ≤ 2^5 := Nat.pow_le_pow_right (by norm_num) hi
      _ = 32 := by norm_num
  have up : (LENGTH+i.val)/2^h < 8388608 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
  have dn : 524288 ≤ (LENGTH+i.val)/2^h := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    calc 524288 * 2^h ≤ 524288*32 := Nat.mul_le_mul_left _ p5
      _ ≤ LENGTH+i.val := by omega
  have xu : ((LENGTH+i.val)/2^h) ^^^ 1 < 8388608 := Nat.xor_lt_two_pow (n := 23) up (by decide)
  have xl : 524288 ≤ ((LENGTH+i.val)/2^h) ^^^ 1 := by
    have half : (((LENGTH+i.val)/2^h) ^^^ 1) / 2 = ((LENGTH+i.val)/2^h) / 2 := by
      have := Nat.shiftRight_xor_distrib (a := (LENGTH+i.val)/2^h) (b := 1) (i := 1)
      simpa [Nat.shiftRight_eq_div_pow] using this
    omega
  rw [rebuild_node o td _ xl (by omega), if_pos (by omega)]
  simp only [projected, if_neg (by decide : (1:Nat) ≠ 0), GradedParent.ShortTree.padLow,
    BitVec.toNat_append]
  simp
  exact BitVec.isLt _

theorem local_emitN (o : Oracle) (td : TD) (i : Index) {p x n h : Nat}
    (code : covers p (fieldN 48) = true) (bd : p+18 ≤ 4937)
    (lo : 2 ≤ h) (hi : h ≤ 5) (al : x%8=0) (lim : x+32*n ≤ 8192) :
    Stage o td (Located td o i x n h) (Layer td o i x n) p (p+18) [sibling td o i h] := by
  intro s b fs pc pre _ stream room
  obtain ⟨layer,y,src,ay,sz,read⟩ := pre
  have w : levelWidth h = 192+48 := by
    simp [levelWidth,hi,show ¬ h ≤ 1 by omega]
  have top := local_top o td i lo hi
  simp only [sibling,w,ite_eq_right (by omega : h ≠ 0)] at room ⊢
  apply (emitN o pc code bd (by decide) (by decide) layer.ready.bytes stream room src ay
    (by unfold proofBase;omega) read top).imp
  rintro t ⟨pt,st,wt,keep⟩
  exact ⟨pt,layer.move st al lim keep,⟨st.rest,fun z _ hi => keep z hi⟩,wt⟩

theorem height1 (o : Oracle) (td : TD) (i : Index) :
    Stage o td (Chosen i) (fun s => Layer td o i 2048 32 s ∧
      s.getReg .x27 = bv (2048+32*localIndex i 1 32)) 4433 3092 [sibling td o i 1] :=
  Stage.join (configure_stage o td i)
    (Stage.join (jump_stage o td (P := Config td o i 2048 32 416 0) (p := 4445) (q := 2984) (off := 2091308) (by decide +kernel) (by decide +kernel)
      (fun s h => Config.jump h 2091308))
    (Stage.join (build_stage o td i (p := 2984) (n := 31) (y := 2048) (d := 416) (e := 0) (z := 3079)
      (by decide) (by decide) (by decide) (by decide) first_block (by decide) (by decide) (by decide))
    (Stage.join (locate_stageL o td i (p := 3079) (n := 32) (x := 2048) (h := 1) loc1c rfl
      (by decide +kernel) (by decide) (by decide) rfl (by decide) (by decide))
      (node_emit o td i))))

end C20B
