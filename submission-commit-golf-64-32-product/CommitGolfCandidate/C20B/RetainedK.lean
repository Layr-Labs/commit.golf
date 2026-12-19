import CommitGolfCandidate.C20B.Retained
import CommitGolfCandidate.C20B.HeapTop
import CommitGolfCandidate.C20B.EmitK
import CommitGolfCandidate.C20B.FieldCutAB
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
    Stage o td (fun s => Chosen i s ∧ s.getReg .x11 = 64) (TaggedK i) 3268 3270 [] := by
  intro s b fs pc pre _ stream _
  have ok : linearOK s tagPath := by
    simp only [tagPath,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have code : covers 3268 tagPath = true := by decide +kernel
  apply (fixedStraight pc code ok).reaches.imp
  rintro _ ⟨p,rfl⟩
  rw [List.append_nil]
  have c := stream.cursor
  refine ⟨p,⟨⟨pre.1.env.trap,?_⟩,pre.2⟩,⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,fun _ _ _ => rfl⟩,
    stream.fast,stream.slow,stream.carry,c.fast,c.slow,c.used⟩
  change bv LENGTH + s.getReg .x19 = _
  rw [pre.1.idx]; exact BitVec.ofNat_add_ofNat _ _

theorem high_stageK (o : Oracle) (td : TD) (i : Index) {p r : Nat} {h : BitVec 6}
    (loc : covers p (highAt h) = true) (code : covers (p+4) (fieldK r) = true)
    (bd : p+24 ≤ 4937) (ge : 6 ≤ h.toNat) (width : levelWidth h.toNat = 192+r)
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

/-- Unmasked upper writer: the stored node of an honest trapdoor already fits. -/
theorem high_stageN {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) {p w : Nat} {h : BitVec 6}
    (loc : covers p (highAt h) = true) (code : covers (p+4) (fieldN w) = true)
    (bd : p+22 ≤ 4937) (ge : 6 ≤ h.toNat) (le : h.toNat ≤ 15) (width : levelWidth h.toNat = 192+w)
    (hr : 0 < w) (sm : w < 64) :
    Stage o r.2 (TaggedK i) (TaggedK i) p (p+4+18) [sibling r.2 o i h.toNat] := by
  intro s b fs pc pre stored stream room
  have ok' : linearOK s (highAt h) := by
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
  have top := upper_top ok i ge le
  rw [width] at top
  simp only [sibling,width,ite_eq_right (by omega : h.toNat ≠ 0)] at room ⊢
  refine (fixedStraight pc loc ok').reaches.bind ?_
  rintro _ ⟨pt,rfl⟩
  apply (emitN o pt code bd hr sm (st.x11.trans pre.2) ts room ptr (by omega) (by unfold proofBase;omega)
    ((fr.stored stored).heap o.compression j small) top).imp
  rintro v ⟨pv,sv,wv,keep⟩
  have sv' := st.trans sv
  exact ⟨pv,⟨⟨sv'.x9.trans pre.1.trap,sv'.x26.trans pre.1.idx⟩,sv'.x11.trans pre.2⟩,
    fr.trans ⟨sv.rest,fun z _ hi => keep z hi⟩,wv⟩

/-- The heap pointer computed by a retained-height locator. -/
theorem high_ptr {i : Index} {h : BitVec 6} {s : MachineState} (pre : TaggedK i s) (ge : 6 ≤ h.toNat) :
    ((LENGTH+i.val)/2^h.toNat) ^^^ 1 < 524288 ∧
    (seq s (highAt h)).getReg .x27 = bv (8589934592+32*(((LENGTH+i.val)/2^h.toNat) ^^^ 1)) := by
  let x := (s.getReg .x26 >>> h.toNat) ^^^ signExtend12 1
  let j := ((LENGTH+i.val)/2^h.toNat) ^^^ 1
  have size : LENGTH = 16777216 := rfl
  have hi : i.val < LENGTH := i.isLt
  have val : x.toNat = j := by
    unfold x
    rw [BitVec.toNat_xor,BitVec.toNat_ushiftRight,pre.1.idx,bv,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : LENGTH+i.val < 2^64),Nat.shiftRight_eq_div_pow]
    rfl
  refine ⟨?_,?_⟩
  · have bound : (LENGTH+i.val)/2^h.toNat < 524288 :=
      lt_of_le_of_lt (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide : 0 < 2) ge)
        (by decide : 0 < 2^6)) (by omega)
    exact Nat.xor_lt_two_pow (n := 19) bound (by decide)
  · change s.getReg .x9 + (x <<< (5 : Nat)) = _
    rw [show s.getReg .x9 = bv 8589934592 from pre.1.trap,shift5,val]
    exact BitVec.ofNat_add_ofNat _ _

/-- A locator does not disturb the shadow stream. -/
theorem shadow_locate {s : MachineState} {b : Nat} {fs : Fields} {h : BitVec 6}
    (w : Streams (shadow s) b fs) : Streams (shadow (seq s (highAt h))) b fs := by
  let t := seq s (highAt h)
  have c := w.cursor
  have e (r : Reg) (hr : Reg.x23 ≠ r) (k : t.getReg r = s.getReg r) :
      (shadow t).getReg r = (shadow s).getReg r := by
    rw [shadow_reg t hr,shadow_reg s hr]; exact k
  exact ⟨w.fast,w.slow,by rw [e .x24 (by decide) rfl]; exact w.carry,
    (e .x15 (by decide) rfl).trans c.fast,(e .x22 (by decide) rfl).trans c.slow,
    ((shadow_x23 t).trans ((show t.getReg .x2 = s.getReg .x2 from rfl).trans
      (shadow_x23 s).symm)).trans c.used⟩

/-- Two retained heights written by the paired writers. -/
theorem pair_stageN {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) {p w1 w2 : Nat} {h1 h2 : BitVec 6}
    (loc1 : covers p (highAt h1) = true) (code1 : covers (p+4) (fieldA w1) = true)
    (loc2 : covers (p+21) (highAt h2) = true) (code2 : covers (p+25) (fieldB w2) = true)
    (bd : p+42 ≤ 4937) (ge1 : 6 ≤ h1.toNat) (le1 : h1.toNat ≤ 15)
    (ge2 : 6 ≤ h2.toNat) (le2 : h2.toNat ≤ 15)
    (width1 : levelWidth h1.toNat = 192+w1) (width2 : levelWidth h2.toNat = 192+w2)
    (hr1 : 0 < w1) (sm1 : w1 < 64) (hr2 : 0 < w2) (sm2 : w2 < 64) :
    Stage o r.2 (TaggedK i) (TaggedK i) p (p+42)
      [sibling r.2 o i h1.toNat, sibling r.2 o i h2.toNat] := by
  intro s b fs pc pre stored stream room
  have ok1 : linearOK s (highAt h1) := by
    simp only [highAt,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  obtain ⟨small1,ptr1⟩ := high_ptr (s := s) pre ge1
  let t := seq s (highAt h1)
  have st : Stable s t := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have fr : Frame s t := ⟨st.rest,fun _ _ _ => rfl⟩
  have c := stream.cursor
  have ts : Streams t b fs := ⟨stream.fast,stream.slow,stream.carry,c.fast,c.slow,c.used⟩
  have top1 := upper_top ok i ge1 le1
  have top2 := upper_top ok i ge2 le2
  rw [width1] at top1
  rw [width2] at top2
  simp only [sibling,width1,width2,ite_eq_right (by omega : h1.toNat ≠ 0),
    ite_eq_right (by omega : h2.toNat ≠ 0)] at room ⊢
  rw [show ∀ (x y : Nat × Digest), fs ++ [x,y] = (fs ++ [x]) ++ [y] from fun _ _ => by simp] at room ⊢
  refine (fixedStraight pc loc1 ok1).reaches.bind ?_
  rintro _ ⟨pt,rfl⟩
  replace pt : At (p+4) t := pt
  refine (emitA o pt code1 (by omega) hr1 sm1 (st.x11.trans pre.2) ts room.left ptr1 (by omega)
    (by unfold proofBase;omega) ((fr.stored stored).heap o.compression _ small1) top1).bind ?_
  rintro v ⟨pv,sv,wv,keep1⟩
  rw [show p+4+17 = p+21 by omega] at pv
  have sv' := st.trans sv
  have prev : TaggedK i v := ⟨⟨sv'.x9.trans pre.1.trap,sv'.x26.trans pre.1.idx⟩,sv'.x11.trans pre.2⟩
  have frv : Frame s v := fr.trans ⟨sv.rest,fun z _ hi => keep1 z hi⟩
  have ok2 : linearOK v (highAt h2) := by
    simp only [highAt,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  obtain ⟨small2,ptr2⟩ := high_ptr (s := v) prev ge2
  let t2 := seq v (highAt h2)
  have st2 : Stable v t2 := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have fr2 : Frame s t2 := frv.trans ⟨st2.rest,fun _ _ _ => rfl⟩
  refine (fixedStraight pv loc2 ok2).reaches.bind ?_
  rintro _ ⟨pt2,rfl⟩
  replace pt2 : At (p+21+4) t2 := pt2
  apply (emitB o pt2 code2 (by omega) hr2 sm2 (st2.x11.trans prev.2) (shadow_locate wv) room ptr2
    (by omega) (by unfold proofBase;omega) ((fr2.stored stored).heap o.compression _ small2) top2).imp
  rintro z ⟨pz,sz,wz,keep2⟩
  rw [show p+21+4+17 = p+42 by omega] at pz
  have sz' := (sv'.trans st2).trans sz
  exact ⟨pz,⟨⟨sz'.x9.trans pre.1.trap,sz'.x26.trans pre.1.idx⟩,sz'.x11.trans pre.2⟩,
    fr2.trans ⟨sz.rest,fun y _ hi => keep2 y hi⟩,wz⟩

theorem retainedP6 {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) :
    Stage o r.2 (TaggedK i) (TaggedK i) 3270 3312 [sibling r.2 o i 6, sibling r.2 o i 7] :=
  pair_stageN ok i (h1 := 6) (h2 := 7) (w1 := 46) (w2 := 46) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl (by decide) (by decide) (by decide) (by decide)
theorem retainedP8 {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) :
    Stage o r.2 (TaggedK i) (TaggedK i) 3312 3354 [sibling r.2 o i 8, sibling r.2 o i 9] :=
  pair_stageN ok i (h1 := 8) (h2 := 9) (w1 := 46) (w2 := 43) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl (by decide) (by decide) (by decide) (by decide)
theorem retainedP10 {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) :
    Stage o r.2 (TaggedK i) (TaggedK i) 3354 3396 [sibling r.2 o i 10, sibling r.2 o i 11] :=
  pair_stageN ok i (h1 := 10) (h2 := 11) (w1 := 41) (w2 := 39) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl (by decide) (by decide) (by decide) (by decide)
theorem retainedP12 {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) :
    Stage o r.2 (TaggedK i) (TaggedK i) 3396 3438 [sibling r.2 o i 12, sibling r.2 o i 13] :=
  pair_stageN ok i (h1 := 12) (h2 := 13) (w1 := 39) (w2 := 39) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl (by decide) (by decide) (by decide) (by decide)
theorem retainedP14 {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) :
    Stage o r.2 (TaggedK i) (TaggedK i) 3438 3480 [sibling r.2 o i 14, sibling r.2 o i 15] :=
  pair_stageN ok i (h1 := 14) (h2 := 15) (w1 := 39) (w2 := 39) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl (by decide) (by decide) (by decide) (by decide)

theorem retained_pathK {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) :
    Stage o r.2 (fun s => Chosen i s ∧ s.getReg .x11 = 64) (TaggedK i) 3268 3480
      ([6,7,8,9,10,11,12,13,14,15].map (sibling r.2 o i)) :=
  Stage.join (l := []) (tag_stageK o r.2 i) (Stage.join (retainedP6 ok i) (Stage.join (retainedP8 ok i)
  (Stage.join (retainedP10 ok i) (Stage.join (retainedP12 ok i) (retainedP14 ok i)))))

end C20B
