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
    Stage o td (Located td o i 2048 32 1) (Layer td o i 2048 32) 3071 3080 [sibling td o i 1] := by
  intro s b fs pc pre _ stream room
  obtain ⟨layer,y,src,al,lim,read⟩ := pre
  have aw := room.left.fast
  apply (nodeWords_cut o pc (by decide +kernel) stream.cursor src (by omega) al aw
    (le_trans (by omega : y+32 ≤ 34359738368) aw.1)).reaches.imp
  rintro t ⟨pt,ct⟩
  have keep : ∀ z : Word, z.toNat < proofBase → t.mem z = s.mem z :=
    fun z hi => ct.keep z (Or.inl (hi.trans_le aw.1))
  refine ⟨pt,layer.move ct.stable (by decide) (by decide) keep,ct.frame aw.1,?_⟩
  apply ct.streams (v := nodes (sparse td) o.compression (((LENGTH+i.val)/2^1) ^^^ 1))
    stream (by decide) room
  intro k hk
  rw [← read]
  exact (read_digest_word _ _ _ al (by omega)).symm

theorem local_emit (o : Oracle) (td : TD) (i : Index) {p x n h : Nat}
    (code : covers p (field 48) = true) (bd : p+21 ≤ 4919)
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
    (code : covers p (fieldN 48) = true) (bd : p+18 ≤ 4919)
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
    Stage o td (Chosen i) (Layer td o i 2048 32) 4433 3080 [sibling td o i 1] :=
  Stage.join (configure_stage o td i)
    (Stage.join (jump_stage o td (P := Config td o i 2048 32 416 0) (p := 4445) (q := 2851) (off := 2090776) (by decide +kernel) (by decide +kernel)
      (fun s h => Config.jump h 2090776))
    (Stage.join (build_stage o td i (p := 2851) (n := 31) (y := 2048) (d := 416) (e := 0) (z := 2946)
      (by decide) (by decide) (by decide) (by decide) first_block (by decide) (by decide) (by decide))
    (Stage.join (jump_stage o td (P := Layer td o i 2048 32) (p := 2946) (q := 3067) (off := 484) (by decide +kernel) (by decide +kernel)
      (fun s h => Layer.jump h (by decide) (by decide) 484))
    (Stage.join (locate_stageL o td i (p := 3067) (n := 32) (x := 2048) (h := 1) loc1c rfl
      (by decide +kernel) (by decide) (by decide) rfl (by decide) (by decide))
      (node_emit o td i)))))

/-- One lower level laid out straight-line: moves, rows, locator, unmasked field. -/
theorem heightN (o : Oracle) (td : TD) (i : Index) {p x y n L : Nat} {hb : BitVec 6}
    {loc : List Instr} (lc : LocCode loc hb ((n+1)-1)) (ln : loc.length = L)
    (prep : covers p prepJ = true) (rows : covers (p+2) (rowsU 64 1 n) = true)
    (cov : covers (p+4*n+5) loc = true)
    (code : covers (p+4*n+5+L) (fieldN 48) = true) (bd : p+4*n+5+L+18 ≤ 4919)
    (lo : 2 ≤ hb.toNat) (hi : hb.toNat ≤ 5) (width : n+1 = 2^(6-hb.toNat))
    (size : n+1 ≤ 16) (nlo : 2 ≤ n+1) (al : x%8=0) (adj : x+64*(n+1)=y) (lim : y+32*(n+1) ≤ 8192) :
    Stage o td (Layer td o i x (2*(n+1))) (Layer td o i y (n+1)) p (p+4*n+5+L+18)
      [sibling td o i hb.toNat] :=
  Stage.join (l := []) (prepare_stage o td i (p := p) (x := x) (y := y) (n := n+1) prep size nlo al adj (by omega))
    (Stage.join (l := []) (build_stage o td i (p := p+2) (n := n) (y := y) (d := 64) (e := 1) (z := p+4*n+5)
      (by decide) (by decide) (by decide) (by decide) rows (by ring) (by omega) lim)
    (Stage.join (l := []) (locate_stageL o td i (p := p+4*n+5) (n := n+1) (x := y) (h := hb)
      lc ln cov (by omega) hi width (by omega) lim)
    (local_emitN o td i (p := p+4*n+5+L) (n := n+1) (x := y) (h := hb.toNat)
      code bd lo hi (by omega) lim)))

theorem height2 (o : Oracle) (td : TD) (i : Index) :
    Stage o td (Layer td o i 2048 32) (Layer td o i 3072 16) 3080 3167 [sibling td o i 2] :=
  heightN o td i (p := 3080) (n := 15) (hb := 2) loc2c rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem height3 (o : Oracle) (td : TD) (i : Index) :
    Stage o td (Layer td o i 3072 16) (Layer td o i 3584 8) 3167 3222 [sibling td o i 3] :=
  heightN o td i (p := 3167) (n := 7) (hb := 3) loc3c rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem height4 (o : Oracle) (td : TD) (i : Index) :
    Stage o td (Layer td o i 3584 8) (Layer td o i 3840 4) 3222 3261 [sibling td o i 4] :=
  heightN o td i (p := 3222) (n := 3) (hb := 4) loc4c rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem height5 (o : Oracle) (td : TD) (i : Index) :
    Stage o td (Layer td o i 3840 4) (Layer td o i 3968 2) 3261 3291 [sibling td o i 5] :=
  heightN o td i (p := 3261) (n := 1) (hb := 5) loc5c rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

end C20B
