import CommitGolfCandidate.C20B.Scratch

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


theorem node_emit (o : Oracle) (td : TD) (i : Index) :
    Stage o td (Located td o i 2048 32 1) (Layer td o i 2048 32) 4458 4467 [sibling td o i 1] := by
  intro s b fs pc pre _ stream room
  obtain ⟨layer,y,src,al,lim,read⟩ := pre
  have aw := room.left.fast
  apply (nodeWords_cut o pc stream.cursor src (by omega) al aw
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

theorem height1 (o : Oracle) (td : TD) (i : Index) :
    Stage o td (Chosen i) (Layer td o i 2048 32) 4436 4467 [sibling td o i 1] :=
  Stage.join (configure_stage o td i)
    (Stage.join (build_stage o td i (n := 31) (y := 2048) first_code (by decide) (by decide) (by decide))
    (Stage.join (locate_stage o td i (p := 4453) (n := 32) (x := 2048) (h := 1)
      (by decide +kernel) (by decide) (by decide) rfl (by decide) (by decide))
      (node_emit o td i)))

theorem height2 (o : Oracle) (td : TD) (i : Index) :
    Stage o td (Layer td o i 2048 32) (Layer td o i 3072 16) 4467 4502 [sibling td o i 2] :=
  Stage.join (prepare_stage o td i (p := 4467) (x := 2048) (y := 3072) (n := 16)
    (by decide +kernel) (by decide) (by decide) (by decide) rfl (by decide))
  (Stage.join (build_stage o td i (p := 4470) (n := 15) (y := 3072) (d := 64) (e := 1) (off := 8172)
    ⟨rfl,Or.inr ⟨rfl,rfl⟩,by decide +kernel,rfl,rfl,by decide,by decide,by decide⟩
    (by decide) (by decide) (by decide))
  (Stage.join (locate_stage o td i (p := 4476) (n := 16) (x := 3072) (h := 2)
    (by decide +kernel) (by decide) (by decide) rfl (by decide) (by decide))
  (local_emit o td i (p := 4481) (n := 16) (x := 3072) (h := 2)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide))))

theorem height3 (o : Oracle) (td : TD) (i : Index) :
    Stage o td (Layer td o i 3072 16) (Layer td o i 3584 8) 4502 4537 [sibling td o i 3] :=
  Stage.join (prepare_stage o td i (p := 4502) (x := 3072) (y := 3584) (n := 8)
    (by decide +kernel) (by decide) (by decide) (by decide) rfl (by decide))
  (Stage.join (build_stage o td i (p := 4505) (n := 7) (y := 3584) (d := 64) (e := 1) (off := 8172)
    ⟨rfl,Or.inr ⟨rfl,rfl⟩,by decide +kernel,rfl,rfl,by decide,by decide,by decide⟩
    (by decide) (by decide) (by decide))
  (Stage.join (locate_stage o td i (p := 4511) (n := 8) (x := 3584) (h := 3)
    (by decide +kernel) (by decide) (by decide) rfl (by decide) (by decide))
  (local_emit o td i (p := 4516) (n := 8) (x := 3584) (h := 3)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide))))

theorem height4 (o : Oracle) (td : TD) (i : Index) :
    Stage o td (Layer td o i 3584 8) (Layer td o i 3840 4) 4537 4572 [sibling td o i 4] :=
  Stage.join (prepare_stage o td i (p := 4537) (x := 3584) (y := 3840) (n := 4)
    (by decide +kernel) (by decide) (by decide) (by decide) rfl (by decide))
  (Stage.join (build_stage o td i (p := 4540) (n := 3) (y := 3840) (d := 64) (e := 1) (off := 8172)
    ⟨rfl,Or.inr ⟨rfl,rfl⟩,by decide +kernel,rfl,rfl,by decide,by decide,by decide⟩
    (by decide) (by decide) (by decide))
  (Stage.join (locate_stage o td i (p := 4546) (n := 4) (x := 3840) (h := 4)
    (by decide +kernel) (by decide) (by decide) rfl (by decide) (by decide))
  (local_emit o td i (p := 4551) (n := 4) (x := 3840) (h := 4)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide))))

theorem height5 (o : Oracle) (td : TD) (i : Index) :
    Stage o td (Layer td o i 3840 4) (Layer td o i 3968 2) 4572 4607 [sibling td o i 5] :=
  Stage.join (prepare_stage o td i (p := 4572) (x := 3840) (y := 3968) (n := 2)
    (by decide +kernel) (by decide) (by decide) (by decide) rfl (by decide))
  (Stage.join (build_stage o td i (p := 4575) (n := 1) (y := 3968) (d := 64) (e := 1) (off := 8172)
    ⟨rfl,Or.inr ⟨rfl,rfl⟩,by decide +kernel,rfl,rfl,by decide,by decide,by decide⟩
    (by decide) (by decide) (by decide))
  (Stage.join (locate_stage o td i (p := 4581) (n := 2) (x := 3968) (h := 5)
    (by decide +kernel) (by decide) (by decide) rfl (by decide) (by decide))
  (local_emit o td i (p := 4586) (n := 2) (x := 3968) (h := 5)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide))))

end C20B
