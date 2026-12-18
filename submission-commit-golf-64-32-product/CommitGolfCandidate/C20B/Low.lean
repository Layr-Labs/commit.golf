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
    Stage o td (Located td o i 2048 32 1) (Layer td o i 2048 32) 3072 3081 [sibling td o i 1] := by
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
    Stage o td (Chosen i) (Layer td o i 2048 32) 4436 3081 [sibling td o i 1] :=
  Stage.join (configure_stage o td i)
    (Stage.join (jump_stage o td (P := Config td o i 2048 32 416 0) (p := 4447) (q := 2972) (off := 2091252) (by decide +kernel) (by decide +kernel)
      (fun s h => Config.jump h 2091252))
    (Stage.join (build_stage o td i (p := 2972) (n := 31) (y := 2048) (d := 416) (e := 0) (z := 3067)
      (by decide) (by decide) (by decide) (by decide) first_block (by decide) (by decide) (by decide))
    (Stage.join (locate_stage o td i (p := 3067) (n := 32) (x := 2048) (h := 1)
      (by decide +kernel) (by decide) (by decide) rfl (by decide) (by decide))
      (node_emit o td i))))

/-- One lower level laid out straight-line: moves, rows, locator, unmasked field. -/
theorem heightN (o : Oracle) (td : TD) (i : Index) {p x y n : Nat} {hb : BitVec 6}
    (prep : covers p prepJ = true) (rows : covers (p+2) (rowsU 64 1 n) = true)
    (loc : covers (p+4*n+5) (scratchAt hb ((n+1)-1)) = true)
    (code : covers (p+4*n+5+5) (fieldN 48) = true) (bd : p+4*n+5+5+18 ≤ 4919)
    (lo : 2 ≤ hb.toNat) (hi : hb.toNat ≤ 5) (width : n+1 = 2^(6-hb.toNat))
    (size : n+1 ≤ 16) (nlo : 2 ≤ n+1) (al : x%8=0) (adj : x+64*(n+1)=y) (lim : y+32*(n+1) ≤ 8192) :
    Stage o td (Layer td o i x (2*(n+1))) (Layer td o i y (n+1)) p (p+4*n+5+5+18)
      [sibling td o i hb.toNat] :=
  Stage.join (l := []) (prepare_stage o td i (p := p) (x := x) (y := y) (n := n+1) prep size nlo al adj (by omega))
    (Stage.join (l := []) (build_stage o td i (p := p+2) (n := n) (y := y) (d := 64) (e := 1) (z := p+4*n+5)
      (by decide) (by decide) (by decide) (by decide) rows (by ring) (by omega) lim)
    (Stage.join (l := []) (locate_stage o td i (p := p+4*n+5) (n := n+1) (x := y) (h := hb)
      loc (by omega) hi width (by omega) lim)
    (local_emitN o td i (p := p+4*n+5+5) (n := n+1) (x := y) (h := hb.toNat)
      code bd lo hi (by omega) lim)))

theorem height2 (o : Oracle) (td : TD) (i : Index) :
    Stage o td (Layer td o i 2048 32) (Layer td o i 3072 16) 3081 3169 [sibling td o i 2] :=
  heightN o td i (p := 3081) (n := 15) (hb := 2) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem height3 (o : Oracle) (td : TD) (i : Index) :
    Stage o td (Layer td o i 3072 16) (Layer td o i 3584 8) 3169 3225 [sibling td o i 3] :=
  heightN o td i (p := 3169) (n := 7) (hb := 3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem height4 (o : Oracle) (td : TD) (i : Index) :
    Stage o td (Layer td o i 3584 8) (Layer td o i 3840 4) 3225 3265 [sibling td o i 4] :=
  heightN o td i (p := 3225) (n := 3) (hb := 4) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem sib5_children (i : Index) :
    let b5 := ((i.val / 32) % 2) ^^^ 1
    let n5 := ((LENGTH + i.val) / 2^5) ^^^ 1
    524288 ≤ n5 ∧ n5 < LENGTH ∧ n5 < LENGTH / 2 ∧
      groupBase i 4 + 2 * b5 = 2 * n5 ∧ 2 * b5 + 1 < 4 := by
  dsimp only
  have hi : i.val < 16777216 := i.isLt
  have hL : LENGTH = 16777216 := rfl
  have h25 : (2 : Nat)^5 = 32 := rfl
  rw [h25]
  unfold groupBase
  by_cases hpar : (i.val / 32) % 2 = 0
  · have hev : ((LENGTH + i.val) / 32) % 2 = 0 := by omega
    rw [hpar, show (0 ^^^ 1) = 1 from rfl, Nat.xor_one_of_even (Nat.even_iff.mpr hev)]
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  · have hodd : (i.val / 32) % 2 = 1 := by omega
    have hodd2 : ((LENGTH + i.val) / 32) % 2 = 1 := by omega
    rw [hodd, show (1 ^^^ 1) = 0 from rfl, Nat.xor_one_of_odd (Nat.odd_iff.mpr hodd2)]
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem height5 (o : Oracle) (td : TD) (i : Index) :
    Stage o td (Layer td o i 3840 4) (Layer td o i 3840 4) 3265 3291 [sibling td o i 5] := by
  intro s b fs pc pre stored stream room
  have prepCov : covers 3265 prep5Single = true := by decide +kernel
  have callOp : atWord 3271 = some .ECALL := by decide +kernel
  have trimCov : trimOp 3272 1 := Or.inr ⟨rfl, by decide +kernel⟩
  have fieldCov : covers 3273 (fieldN 48) = true := by decide +kernel
  have ok : linearOK s prep5Single := by
    simp only [prep5Single,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have hi : i.val < 16777216 := i.isLt
  let b5w := ((s.getReg .x19 >>> (5 : Nat)) &&& signExtend12 1) ^^^ signExtend12 1
  have b5eq : b5w.toNat = ((i.val / 32) % 2) ^^^ 1 := by
    unfold b5w
    rw [BitVec.toNat_xor, BitVec.toNat_and, BitVec.toNat_ushiftRight, pre.pick.idx,
        bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i.val < 2^64),
        Nat.shiftRight_eq_div_pow]
    have : (signExtend12 1 : Word).toNat = 1 := by decide
    rw [this, Nat.and_one_is_mod]
  obtain ⟨n5lo, n5hi, n5half, eq2n, b5lt4⟩ := sib5_children i
  let b5 := ((i.val / 32) % 2) ^^^ 1
  let n5 := ((LENGTH + i.val) / 2^5) ^^^ 1
  let x := 3840 + 64 * b5
  let v := seq s prep5Single
  have vx10 : v.getReg .x10 = bv x := by
    change s.getReg .x26 + (b5w <<< (6 : Nat)) = bv x
    rw [pre.ready.base, shift6, b5eq, Nat.mod_eq_of_lt (by omega : b5 < 288230376151711744)]
    exact BitVec.ofNat_add_ofNat _ _
  have vx27 : v.getReg .x27 = bv 3968 := by
    change s.getReg .x12 + signExtend12 0 = bv 3968
    rw [pre.ready.dst, show signExtend12 0 = 0#64 by rfl, BitVec.add_zero]
  have vrow : Row x 3968 (v.getReg .x6).toNat v :=
    row_any x 3968 pre.ready.tag vx10 pre.ready.bytes pre.ready.dst pre.ready.kind
  have leftEq : readBuffer v x 32 = nodes (sparse td) o.compression (2 * n5) := by
    have h0 := pre.row (2 * b5) (by omega)
    rw [show 3840 + 32 * (2 * b5) = x by omega, eq2n] at h0
    exact h0
  have rightEq : readBuffer v (x + 32) 32 = nodes (sparse td) o.compression (2 * n5 + 1) := by
    have h1 := pre.row (2 * b5 + 1) b5lt4
    rw [show 3840 + 32 * (2 * b5 + 1) = x + 32 by omega,
        show groupBase i 4 + (2 * b5 + 1) = (groupBase i 4 + 2 * b5) + 1 by omega, eq2n] at h1
    exact h1
  have c := stream.cursor
  refine (fixedStraight pc prepCov ok).reaches.bind ?_
  rintro _ ⟨pv, rfl⟩
  refine (rebuild_cut o td (n := n5) (e := 1) pv callOp trimCov vrow
    (by omega) (by decide) (by omega) (by decide) n5lo n5hi
    (by rw [if_pos n5half]) leftEq rightEq).reaches.bind ?_
  rintro z ⟨pz, zval, zregs, zmem⟩
  have away : Away s z 3968 32 := zmem
  have zcur : Cursor (fastEnd fs) (slowEnd b fs) (fill fs) z :=
    ⟨(zregs .x15).trans c.fast, (zregs .x22).trans c.slow, (zregs .x23).trans c.used⟩
  have zstream : Streams z b fs :=
    stream.move room.left (fun q lo => away q (Or.inr (by unfold proofBase at lo; omega)))
      zcur (zregs .x24)
  have zlayer : Layer td o i 3840 4 z := by
    refine ⟨⟨⟨(zregs .x5).trans pre.ready.tag, (zregs .x9).trans pre.ready.trap,
              (zregs .x28).trans pre.pick.env.pairs,
              by rw [zregs .x19]; exact pre.ready.idx⟩,
             (zregs .x19).trans pre.pick.idx⟩,
            ⟨(zregs .x5).trans pre.ready.tag, (zregs .x9).trans pre.ready.trap,
             by rw [zregs .x19]; exact pre.ready.idx,
             (zregs .x11).trans pre.ready.bytes, (zregs .x13).trans pre.ready.kind,
             (zregs .x26).trans pre.ready.base, (zregs .x12).trans pre.ready.dst⟩,
            ?_⟩
    intro k hk
    rw [away.digest (x := 3840 + 32 * k) (by omega) (by omega) (Or.inl (by omega))]
    exact pre.row k hk
  have w5 : levelWidth 5 = 192 + 48 := rfl
  have top5 := local_top o td i (h := 5) (by decide) (by decide)
  simp only [sibling, w5, ite_eq_right (by decide : (5 : Nat) ≠ 0)] at room ⊢
  apply (emitN o (p := 3273) pz fieldCov (by decide) (by decide) (by decide)
    ((zregs .x11).trans pre.ready.bytes) zstream room ((zregs .x27).trans vx27)
    (by decide) (by unfold proofBase; decide) zval top5).imp
  rintro w ⟨pw, sw, ww, keepw⟩
  have keepAll : ∀ q : Word, 8192 ≤ q.toNat → q.toNat < proofBase → w.mem q = s.mem q :=
    fun q hlo hhi => (keepw q hhi).trans (zmem q (Or.inr (by omega)))
  have restz : Rest s z :=
    ⟨away.protect (by decide), zregs .x5, zregs .x9, zregs .x16, zregs .x18,
     zregs .x20, zregs .x21, zregs .x25, zregs .x28⟩
  exact ⟨pw, zlayer.move sw (by decide) (by decide) keepw, ⟨restz.trans sw.rest, keepAll⟩, ww⟩

end C20B
