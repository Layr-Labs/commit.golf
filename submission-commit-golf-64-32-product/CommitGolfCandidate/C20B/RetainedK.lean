import CommitGolfCandidate.C20B.Retained
import CommitGolfCandidate.C20B.EmitK
import CommitGolfCandidate.C20B.BuildRows
import CommitGolfCandidate.C19B.OpenPath

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

/-! The relocated upper path: ten retained siblings written by the `x11`-compared
split-field writer, followed by the jump back to the record tail. -/

def TaggedK (i : Index) (s : MachineState) : Prop := Tagged i s ∧ s.getReg .x11 = 64

theorem tag_stageK (o : Oracle) (td : TD) (i : Index) :
    Stage o td (Layer td o i 3968 2) (TaggedK i) 3297 3299 [] := by
  intro s b fs pc pre _ stream _
  have ok : linearOK s tagPath := by
    simp only [tagPath,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have code : covers 3297 tagPath = true := by decide +kernel
  apply (fixedStraight pc code ok).reaches.imp
  rintro _ ⟨p,rfl⟩
  rw [List.append_nil]
  have c := stream.cursor
  refine ⟨p,⟨⟨pre.pick.env.trap,?_⟩,pre.ready.bytes⟩,⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,fun _ _ _ => rfl⟩,
    stream.fast,stream.slow,stream.carry,c.fast,c.slow,c.used⟩
  change bv LENGTH + s.getReg .x19 = _
  rw [pre.pick.idx]; exact BitVec.ofNat_add_ofNat _ _

theorem high_stageK (o : Oracle) (td : TD) (i : Index) {p r : Nat} {h : BitVec 6}
    (loc : covers p (highAt h) = true) (code : covers (p+4) (fieldK r) = true)
    (bd : p+24 ≤ 4919) (ge : 6 ≤ h.toNat) (width : levelWidth h.toNat = 192+r)
    (hr : 0 < r) (sm : r < 64) :
    Stage o td (TaggedK i) (TaggedK i) p (p+4+20) [sibling td o i h.toNat] := by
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
    rw [BitVec.toNat_xor,BitVec.toNat_ushiftRight,pre.1.idx,bv,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : LENGTH+i.val < 2^64),Nat.shiftRight_eq_div_pow]
    rfl
  have small : j < 524288 := by
    have bound : (LENGTH+i.val)/2^h.toNat < 524288 :=
      lt_of_le_of_lt (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide : 0 < 2) ge)
        (by decide : 0 < 2^6)) (by omega)
    exact Nat.xor_lt_two_pow (n := 19) bound (by decide)
  have ptr : t.getReg .x27 = bv (8589934592+32*j) := by
    change s.getReg .x9 + (x <<< (5 : Nat)) = _
    rw [show s.getReg .x9 = bv 8589934592 from pre.1.trap,shift5,val]
    exact BitVec.ofNat_add_ofNat _ _
  have st : Stable s t := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have fr : Frame s t := ⟨st.rest,fun _ _ _ => rfl⟩
  have c := stream.cursor
  have ts : Streams t b fs := ⟨stream.fast,stream.slow,stream.carry,c.fast,c.slow,c.used⟩
  simp only [sibling,width,ite_eq_right (by omega : h.toNat ≠ 0)] at room ⊢
  refine (fixedStraight pc loc ok).reaches.bind ?_
  rintro _ ⟨pt,rfl⟩
  apply (emitK o pt code bd hr sm (st.x11.trans pre.2) ts room ptr (by omega) (by unfold proofBase;omega)
    ((fr.stored stored).heap o.compression j small)).imp
  rintro v ⟨pv,sv,wv,keep⟩
  have sv' := st.trans sv
  exact ⟨pv,⟨⟨sv'.x9.trans pre.1.trap,sv'.x26.trans pre.1.idx⟩,sv'.x11.trans pre.2⟩,
    fr.trans ⟨sv.rest,fun z _ hi => keep z hi⟩,wv⟩

theorem retainedK6 (o : Oracle) (td : TD) (i : Index) :
    Stage o td (TaggedK i) (TaggedK i) 3299 3323 [sibling td o i 6] :=
  high_stageK o td i (h := 6) (r := 46) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) rfl (by decide) (by decide)
theorem retainedK7 (o : Oracle) (td : TD) (i : Index) :
    Stage o td (TaggedK i) (TaggedK i) 3323 3347 [sibling td o i 7] :=
  high_stageK o td i (h := 7) (r := 46) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) rfl (by decide) (by decide)
theorem retainedK8 (o : Oracle) (td : TD) (i : Index) :
    Stage o td (TaggedK i) (TaggedK i) 3347 3371 [sibling td o i 8] :=
  high_stageK o td i (h := 8) (r := 46) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) rfl (by decide) (by decide)
theorem retainedK9 (o : Oracle) (td : TD) (i : Index) :
    Stage o td (TaggedK i) (TaggedK i) 3371 3395 [sibling td o i 9] :=
  high_stageK o td i (h := 9) (r := 43) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) rfl (by decide) (by decide)
theorem retainedK10 (o : Oracle) (td : TD) (i : Index) :
    Stage o td (TaggedK i) (TaggedK i) 3395 3419 [sibling td o i 10] :=
  high_stageK o td i (h := 10) (r := 41) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) rfl (by decide) (by decide)
theorem retainedK11 (o : Oracle) (td : TD) (i : Index) :
    Stage o td (TaggedK i) (TaggedK i) 3419 3443 [sibling td o i 11] :=
  high_stageK o td i (h := 11) (r := 40) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) rfl (by decide) (by decide)
theorem retainedK12 (o : Oracle) (td : TD) (i : Index) :
    Stage o td (TaggedK i) (TaggedK i) 3443 3467 [sibling td o i 12] :=
  high_stageK o td i (h := 12) (r := 39) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) rfl (by decide) (by decide)
theorem retainedK13 (o : Oracle) (td : TD) (i : Index) :
    Stage o td (TaggedK i) (TaggedK i) 3467 3491 [sibling td o i 13] :=
  high_stageK o td i (h := 13) (r := 39) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) rfl (by decide) (by decide)
theorem retainedK14 (o : Oracle) (td : TD) (i : Index) :
    Stage o td (TaggedK i) (TaggedK i) 3491 3515 [sibling td o i 14] :=
  high_stageK o td i (h := 14) (r := 39) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) rfl (by decide) (by decide)
theorem retainedK15 (o : Oracle) (td : TD) (i : Index) :
    Stage o td (TaggedK i) (TaggedK i) 3515 3539 [sibling td o i 15] :=
  high_stageK o td i (h := 15) (r := 39) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) rfl (by decide) (by decide)

theorem exit_stage (o : Oracle) (td : TD) (i : Index) :
    Stage o td (TaggedK i) (Tagged i) 3539 4859 [] := by
  intro s b fs pc pre stored stream room
  have e := jump_stage o td (P := TaggedK i) (p := 3539) (q := 4859) (off := 5280)
    (by decide +kernel) (by decide +kernel)
    (fun s h => ⟨⟨((jal_same s 5280).reg _).trans h.1.trap,((jal_same s 5280).reg _).trans h.1.idx⟩,
      ((jal_same s 5280).reg _).trans h.2⟩) pc pre stored stream room
  exact e.imp fun t ⟨a,b,c,d⟩ => ⟨a,b.1,c,d⟩

theorem retained_pathK (o : Oracle) (td : TD) (i : Index) :
    Stage o td (Layer td o i 3968 2) (Tagged i) 3297 4859
      ([6,7,8,9,10,11,12,13,14,15].map (sibling td o i)) :=
  Stage.join (l := []) (tag_stageK o td i) (Stage.join (retainedK6 o td i) (Stage.join (retainedK7 o td i)
  (Stage.join (retainedK8 o td i) (Stage.join (retainedK9 o td i) (Stage.join (retainedK10 o td i)
  (Stage.join (retainedK11 o td i) (Stage.join (retainedK12 o td i) (Stage.join (retainedK13 o td i)
  (Stage.join (retainedK14 o td i) (Stage.join (retainedK15 o td i) (exit_stage o td i)))))))))))

end C20B
