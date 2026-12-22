import CommitGolfCandidate.C20B.Stage

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


structure Tagged (i : Index) (s : MachineState) : Prop where
  trap : s.getReg .x9 = 8589934592
  idx : s.getReg .x26 = bv (LENGTH+i.val)

theorem tag_stage (o : Oracle) (td : TD) (i : Index) :
    Stage o td (Chosen i) (Tagged i) 4607 4609 [] := by
  intro s b fs pc pre _ stream _
  have ok : linearOK s tagPath := by
    simp only [tagPath,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  apply (fixedStraight pc tagPath_code ok).reaches.imp
  rintro _ ⟨p,rfl⟩
  rw [List.append_nil]
  have c := stream.cursor
  refine ⟨p,⟨pre.env.trap,?_⟩,⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,fun _ _ _ => rfl⟩,
    stream.fast,stream.slow,stream.carry,c.fast,c.slow,c.used⟩
  change bv LENGTH + s.getReg .x19 = _
  rw [pre.idx]; exact BitVec.ofNat_add_ofNat _ _

theorem high_stage (o : Oracle) (td : TD) (i : Index) {p r : Nat} {h : BitVec 6}
    (loc : covers p (highAt h) = true) (code : covers (p+4) (field r) = true)
    (bd : p+25 ≤ 4937) (ge : 6 ≤ h.toNat) (width : levelWidth h.toNat = 192+r)
    (hr : 0 < r) (sm : r < 64) :
    Stage o td (Tagged i) (Tagged i) p (p+25) [sibling td o i h.toNat] := by
  intro s b fs pc pre stored stream room
  have ok : linearOK s (highAt h) := by
    simp only [highAt,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  let t := seq s (highAt h)
  let x := (s.getReg .x26 >>> h.toNat) ^^^ signExtend12 1
  let j := ((LENGTH+i.val)/2^h.toNat) ^^^ 1
  have size : LENGTH = 16777216 := rfl
  have hi : i.val < LENGTH := i.isLt
  have val : x.toNat = j := by
    unfold x
    rw [BitVec.toNat_xor,BitVec.toNat_ushiftRight,pre.idx,bv,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : LENGTH+i.val < 2^64),Nat.shiftRight_eq_div_pow]
    rfl
  have small : j < 524288 := by
    have bound : (LENGTH+i.val)/2^h.toNat < 524288 :=
      lt_of_le_of_lt (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide : 0 < 2) ge)
        (by decide : 0 < 2^6)) (by omega)
    exact Nat.xor_lt_two_pow (n := 19) bound (by decide)
  have ptr : t.getReg .x27 = bv (8589934592+32*j) := by
    change s.getReg .x9 + (x <<< (5 : Nat)) = _
    rw [show s.getReg .x9 = bv 8589934592 from pre.trap,shift5,val]
    exact BitVec.ofNat_add_ofNat _ _
  have st : Stable s t := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have fr : Frame s t := ⟨st.rest,fun _ _ _ => rfl⟩
  have c := stream.cursor
  have ts : Streams t b fs := ⟨stream.fast,stream.slow,stream.carry,c.fast,c.slow,c.used⟩
  simp only [sibling,width,ite_eq_right (by omega : h.toNat ≠ 0)] at room ⊢
  refine (fixedStraight pc loc ok).reaches.bind ?_
  rintro _ ⟨pt,rfl⟩
  apply (emit o pt code bd hr sm ts room ptr (by omega) (by unfold proofBase;omega)
    ((fr.stored stored).heap o.compression j small)).imp
  rintro v ⟨pv,sv,wv,keep⟩
  exact ⟨pv,⟨(st.trans sv).x9.trans pre.trap,(st.trans sv).x26.trans pre.idx⟩,
    fr.trans ⟨sv.rest,fun z _ hi => keep z hi⟩,wv⟩

theorem retained6 (o : Oracle) (td : TD) (i : Index) :
    Stage o td (Tagged i) (Tagged i) 4609 4634 [sibling td o i 6] :=
  high_stage o td i (h := 6) (r := 46) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) rfl (by decide) (by decide)

theorem retained7 (o : Oracle) (td : TD) (i : Index) :
    Stage o td (Tagged i) (Tagged i) 4634 4659 [sibling td o i 7] :=
  high_stage o td i (h := 7) (r := 46) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) rfl (by decide) (by decide)

theorem retained8 (o : Oracle) (td : TD) (i : Index) :
    Stage o td (Tagged i) (Tagged i) 4659 4684 [sibling td o i 8] :=
  high_stage o td i (h := 8) (r := 46) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) rfl (by decide) (by decide)

theorem retained9 (o : Oracle) (td : TD) (i : Index) :
    Stage o td (Tagged i) (Tagged i) 4684 4709 [sibling td o i 9] :=
  high_stage o td i (h := 9) (r := 43) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) rfl (by decide) (by decide)

theorem retained10 (o : Oracle) (td : TD) (i : Index) :
    Stage o td (Tagged i) (Tagged i) 4709 4734 [sibling td o i 10] :=
  high_stage o td i (h := 10) (r := 41) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) rfl (by decide) (by decide)

theorem retained11 (o : Oracle) (td : TD) (i : Index) :
    Stage o td (Tagged i) (Tagged i) 4734 4759 [sibling td o i 11] :=
  high_stage o td i (h := 11) (r := 39) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) rfl (by decide) (by decide)

theorem retained12 (o : Oracle) (td : TD) (i : Index) :
    Stage o td (Tagged i) (Tagged i) 4759 4784 [sibling td o i 12] :=
  high_stage o td i (h := 12) (r := 39) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) rfl (by decide) (by decide)

theorem retained13 (o : Oracle) (td : TD) (i : Index) :
    Stage o td (Tagged i) (Tagged i) 4784 4809 [sibling td o i 13] :=
  high_stage o td i (h := 13) (r := 39) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) rfl (by decide) (by decide)

theorem retained14 (o : Oracle) (td : TD) (i : Index) :
    Stage o td (Tagged i) (Tagged i) 4809 4834 [sibling td o i 14] :=
  high_stage o td i (h := 14) (r := 39) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) rfl (by decide) (by decide)

theorem retained15 (o : Oracle) (td : TD) (i : Index) :
    Stage o td (Tagged i) (Tagged i) 4834 4859 [sibling td o i 15] :=
  high_stage o td i (h := 15) (r := 39) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) rfl (by decide) (by decide)

theorem retained_path (o : Oracle) (td : TD) (i : Index) :
    Stage o td (Chosen i) (Tagged i) 4607 4859
      ([6,7,8,9,10,11,12,13,14,15].map (sibling td o i)) :=
  Stage.join (tag_stage o td i) (Stage.join (retained6 o td i) (Stage.join (retained7 o td i) (Stage.join (retained8 o td i) (Stage.join (retained9 o td i) (Stage.join (retained10 o td i) (Stage.join (retained11 o td i) (Stage.join (retained12 o td i) (Stage.join (retained13 o td i) (Stage.join (retained14 o td i) ((retained15 o td i)))))))))))

end C20B
