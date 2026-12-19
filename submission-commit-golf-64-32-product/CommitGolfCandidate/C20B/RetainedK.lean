import CommitGolfCandidate.C20B.Retained
import CommitGolfCandidate.C20B.HeapTop
import CommitGolfCandidate.C20B.EmitK
import CommitGolfCandidate.C20B.FieldCutAB
import CommitGolfCandidate.C20B.BuildRows
import CommitGolfCandidate.C20B.SubPath
import CommitGolfCandidate.C19B.OpenPath

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

def TaggedK (i : Index) (s : MachineState) : Prop := Tagged i s ∧ s.getReg .x11 = 64

theorem tag_stageKD (d : Nat) (o : Oracle) (td : TD) (i : Index) :
    StageD d o td (fun s => Chosen i s ∧ s.getReg .x11 = 64) (TaggedK i) 4657 4659 [] := by
  intro s a0 b fs pc pre _ f0 _ _ stream room
  rw [List.append_nil] at room ⊢
  have ok : linearOK s tagPath := by
    simp only [tagPath,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have code : covers 4657 tagPath = true := by decide +kernel
  apply (fixedStraight pc code ok).reaches.imp
  rintro _ ⟨p,rfl⟩
  have c := stream.cursor
  have hw0 : d + 8 * widths (· / 64) [] = d := rfl
  rw [hw0]
  let u := seq s tagPath
  have cur : Cursor (fastEnd fs) (slowEnd b fs) (fill fs) (shiftF d u) :=
    ⟨by rw [shiftF_x15]; change s.getReg .x15 + bv d = _; rw [← shiftF_x15]; exact c.fast,
     by rw [shiftF_reg d u (by decide), ← c.slow, shiftF_reg d s (by decide)]; rfl,
     by rw [shiftF_reg d u (by decide), ← c.used, shiftF_reg d s (by decide)]; rfl⟩
  have carry : (shiftF d u).getReg .x24 = (shiftF d s).getReg .x24 := by
    rw [shiftF_reg d u (by decide), shiftF_reg d s (by decide)]; rfl
  refine ⟨p, ⟨⟨pre.1.env.trap, ?_⟩, pre.2⟩,
    ⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, fun _ _ _ => rfl⟩,
    f0, stream.move room (fun _ _ => rfl) cur carry⟩
  change bv LENGTH + s.getReg .x19 = _
  rw [pre.1.idx]; exact BitVec.ofNat_add_ofNat _ _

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

theorem locate_streamD {d : Nat} {s : MachineState} {b : Nat} {fs : Fields} {h : BitVec 6}
    (w : Streams (shiftF d s) b fs) : Streams (shiftF d (seq s (highAt h))) b fs := by
  let t := seq s (highAt h)
  have c := w.cursor
  have e24 : (shiftF d t).getReg .x24 = (shiftF d s).getReg .x24 := by
    rw [shiftF_reg d t (by decide), shiftF_reg d s (by decide)]; rfl
  have e15 : (shiftF d t).getReg .x15 = (shiftF d s).getReg .x15 := by
    rw [shiftF_x15, shiftF_x15]; rfl
  have e22 : (shiftF d t).getReg .x22 = (shiftF d s).getReg .x22 := by
    rw [shiftF_reg d t (by decide), shiftF_reg d s (by decide)]; rfl
  have e23 : (shiftF d t).getReg .x23 = (shiftF d s).getReg .x23 := by
    rw [shiftF_reg d t (by decide), shiftF_reg d s (by decide)]; rfl
  exact ⟨w.fast, w.slow, e24 ▸ w.carry, ⟨e15.trans c.fast, e22.trans c.slow, e23.trans c.used⟩⟩

theorem shadow_locateD {d : Nat} {s : MachineState} {b : Nat} {fs : Fields} {h : BitVec 6}
    (w : Streams (shadow (shiftF d s)) b fs) : Streams (shadow (shiftF d (seq s (highAt h)))) b fs := by
  let t := seq s (highAt h)
  have c := w.cursor
  have e24 : (shadow (shiftF d t)).getReg .x24 = (shadow (shiftF d s)).getReg .x24 := by
    rw [shadow_reg _ (by decide), shiftF_reg d t (by decide),
        shadow_reg _ (by decide), shiftF_reg d s (by decide)]; rfl
  have e15 : (shadow (shiftF d t)).getReg .x15 = (shadow (shiftF d s)).getReg .x15 := by
    rw [shadow_reg _ (by decide), shiftF_x15, shadow_reg _ (by decide), shiftF_x15]; rfl
  have e22 : (shadow (shiftF d t)).getReg .x22 = (shadow (shiftF d s)).getReg .x22 := by
    rw [shadow_reg _ (by decide), shiftF_reg d t (by decide),
        shadow_reg _ (by decide), shiftF_reg d s (by decide)]; rfl
  have e23 : (shadow (shiftF d t)).getReg .x23 = (shadow (shiftF d s)).getReg .x23 := by
    rw [shadow_x23, shiftF_reg d t (by decide), shadow_x23, shiftF_reg d s (by decide)]; rfl
  exact ⟨w.fast, w.slow, e24 ▸ w.carry, ⟨e15.trans c.fast, e22.trans c.slow, e23.trans c.used⟩⟩

theorem pair_stageND {o : Oracle} {m : Message} {salts : CompleteSaltTape} {r : Published}
    (ok : Matches o m salts r) (i : Index) {d p w1 w2 : Nat} {h1 h2 : BitVec 6}
    (loc1 : covers p (highAt h1) = true) (code1 : covers (p+4) (fieldAD d w1) = true)
    (loc2 : covers (p+20) (highAt h2) = true) (code2 : covers (p+24) (fieldBD (d+24) w2) = true)
    (bd : p+40 ≤ 4919) (hd : d+40 < 2048) (dal : d%8=0)
    (ge1 : 6 ≤ h1.toNat) (le1 : h1.toNat ≤ 15)
    (ge2 : 6 ≤ h2.toNat) (le2 : h2.toNat ≤ 15)
    (width1 : levelWidth h1.toNat = 192+w1) (width2 : levelWidth h2.toNat = 192+w2)
    (hr1 : 0 < w1) (sm1 : w1 < 64) (hr2 : 0 < w2) (sm2 : w2 < 64) :
    StageD d o r.2 (TaggedK i) (TaggedK i) p (p+40)
      [sibling r.2 o i h1.toNat, sibling r.2 o i h2.toNat] := by
  intro s a0 b fs pc pre stored f0 hlo ha0 stream room
  have ok1 : linearOK s (highAt h1) := by
    simp only [highAt,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  obtain ⟨small1,ptr1⟩ := high_ptr (s := s) pre ge1
  let t := seq s (highAt h1)
  have st : Stable s t := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have fr : Frame s t := ⟨st.rest,fun _ _ _ => rfl⟩
  have ts : Streams (shiftF d t) b fs := locate_streamD stream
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
  refine (emitAD o pt code1 (by omega) (by omega) dal hr1 sm1 (st.x11.trans pre.2) f0 hlo ha0 ts room.left
    ptr1 (by omega) (by unfold proofBase;omega) ((fr.stored stored).heap o.compression _ small1) top1).bind ?_
  rintro v ⟨pv,sv,fv,wv,keep1⟩
  rw [show p+4+16 = p+20 by omega] at pv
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
  have ha1 : a0 + (d + 24) = cursorAt proofBase (fastBits (fs ++ [(192+w1, nodes (sparse r.2) o.compression (((LENGTH+i.val)/2^h1.toNat) ^^^ 1))])) := by
    change a0 + (d + 24) = fastEnd (fs ++ [(192+w1, _)])
    rw [fastEnd_append]; simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega
  refine (fixedStraight pv loc2 ok2).reaches.bind ?_
  rintro _ ⟨pt2,rfl⟩
  replace pt2 : At (p+20+4) t2 := pt2
  apply (emitBD o pt2 code2 (by omega) (by omega) (by omega) hr2 sm2 (st2.x11.trans prev.2)
    fv hlo ha1 (shadow_locateD wv) room ptr2
    (by omega) (by unfold proofBase;omega) ((fr2.stored stored).heap o.compression _ small2) top2).imp
  rintro z ⟨pz,sz,fz,wz,keep2⟩
  rw [show p+20+4+16 = p+40 by omega] at pz
  have sz' := (sv'.trans st2).trans sz
  have hw48 : d + 8 * widths (· / 64)
      [(192+w1, nodes (sparse r.2) o.compression (((LENGTH+i.val)/2^h1.toNat) ^^^ 1)),
       (192+w2, nodes (sparse r.2) o.compression (((LENGTH+i.val)/2^h2.toNat) ^^^ 1))] = (d + 24) + 24 := by
    simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega
  rw [hw48]
  exact ⟨pz, ⟨⟨sz'.x9.trans pre.1.trap,sz'.x26.trans pre.1.idx⟩,sz'.x11.trans pre.2⟩,
    fr2.trans ⟨sz.rest,fun y _ hi => keep2 y hi⟩, fz, wz⟩

theorem retainedP6D {o : Oracle} {m : Message} {salts : CompleteSaltTape} {r : Published}
    (ok : Matches o m salts r) (i : Index) :
    StageD 96 o r.2 (TaggedK i) (TaggedK i) 4659 4699 [sibling r.2 o i 6, sibling r.2 o i 7] :=
  pair_stageND ok i (d := 96) (h1 := 6) (h2 := 7) (w1 := 46) (w2 := 46)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl (by decide) (by decide) (by decide) (by decide)
theorem retainedP8D {o : Oracle} {m : Message} {salts : CompleteSaltTape} {r : Published}
    (ok : Matches o m salts r) (i : Index) :
    StageD 144 o r.2 (TaggedK i) (TaggedK i) 4699 4739 [sibling r.2 o i 8, sibling r.2 o i 9] :=
  pair_stageND ok i (d := 144) (h1 := 8) (h2 := 9) (w1 := 46) (w2 := 43)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl (by decide) (by decide) (by decide) (by decide)
theorem retainedP10D {o : Oracle} {m : Message} {salts : CompleteSaltTape} {r : Published}
    (ok : Matches o m salts r) (i : Index) :
    StageD 192 o r.2 (TaggedK i) (TaggedK i) 4739 4779 [sibling r.2 o i 10, sibling r.2 o i 11] :=
  pair_stageND ok i (d := 192) (h1 := 10) (h2 := 11) (w1 := 41) (w2 := 39)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl (by decide) (by decide) (by decide) (by decide)
theorem retainedP12D {o : Oracle} {m : Message} {salts : CompleteSaltTape} {r : Published}
    (ok : Matches o m salts r) (i : Index) :
    StageD 240 o r.2 (TaggedK i) (TaggedK i) 4779 4819 [sibling r.2 o i 12, sibling r.2 o i 13] :=
  pair_stageND ok i (d := 240) (h1 := 12) (h2 := 13) (w1 := 39) (w2 := 39)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl (by decide) (by decide) (by decide) (by decide)
theorem retainedP14D {o : Oracle} {m : Message} {salts : CompleteSaltTape} {r : Published}
    (ok : Matches o m salts r) (i : Index) :
    StageD 288 o r.2 (TaggedK i) (TaggedK i) 4819 4859 [sibling r.2 o i 14, sibling r.2 o i 15] :=
  pair_stageND ok i (d := 288) (h1 := 14) (h2 := 15) (w1 := 39) (w2 := 39)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl (by decide) (by decide) (by decide) (by decide)

theorem emit14_stageD {o : Oracle} {m : Message} {salts : CompleteSaltTape} {r : Published}
    (ok : Matches o m salts r) (i : Index) :
    StageD 0 o r.2 (Built r.2 o i 3904 (l4 i)) (TaggedK i) 4593 4859
      ([2,3,4,5,6,7,8,9,10,11,12,13,14,15].map (sibling r.2 o i)) :=
  StageD.join (pairs25_stageD o r.2 i)
    (StageD.join (l := []) (tag_stageKD 96 o r.2 i)
      (StageD.join (retainedP6D ok i)
        (StageD.join (retainedP8D ok i)
          (StageD.join (retainedP10D ok i)
            (StageD.join (retainedP12D ok i) (retainedP14D ok i))))))

theorem emit14_stage {o : Oracle} {m : Message} {salts : CompleteSaltTape} {r : Published}
    (ok : Matches o m salts r) (i : Index) :
    Stage o r.2 (Built r.2 o i 3904 (l4 i)) (TaggedK i) 4593 4860
      ([2,3,4,5,6,7,8,9,10,11,12,13,14,15].map (sibling r.2 o i)) := by
  intro s b fs pc pre stored stream room
  let a0 := fastEnd fs
  have f0 : s.getReg .x15 = bv a0 := stream.cursor.fast
  have stream0 : Streams (shiftF 0 s) b fs :=
    stream.move room.left (fun _ _ => rfl)
      ⟨by rw [shiftF_x15, stream.cursor.fast]; exact BitVec.add_zero _,
       (shiftF_reg 0 s (by decide)).trans stream.cursor.slow,
       (shiftF_reg 0 s (by decide)).trans stream.cursor.used⟩
      (shiftF_reg 0 s (by decide))
  refine (emit14_stageD ok i pc pre stored f0 room.left.fast.1 (Nat.add_zero a0) stream0 room).bind ?_
  rintro t ⟨pt,qt,fr,ft,wt⟩
  have hw14 : 0 + 8 * widths (· / 64)
      ([2,3,4,5,6,7,8,9,10,11,12,13,14,15].map (sibling r.2 o i)) = 336 := by
    simp [widths, sibling, levelWidth]
  rw [hw14] at wt
  have cov : covers 4859 (bumpFast 336) = true := by decide +kernel
  have okb : linearOK t (bumpFast 336) := by
    simp only [bumpFast,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  apply (fixedStraight pt cov okb).reaches.imp
  rintro _ ⟨pu,rfl⟩
  let u := seq t (bumpFast 336)
  have fu : u.getReg .x15 = (shiftF 336 t).getReg .x15 := by
    rw [shiftF_x15]; rfl
  have cur : Cursor (fastEnd (fs ++ [2,3,4,5,6,7,8,9,10,11,12,13,14,15].map (sibling r.2 o i)))
      (slowEnd b (fs ++ [2,3,4,5,6,7,8,9,10,11,12,13,14,15].map (sibling r.2 o i)))
      (fill (fs ++ [2,3,4,5,6,7,8,9,10,11,12,13,14,15].map (sibling r.2 o i))) u :=
    ⟨fu.trans wt.cursor.fast,
     (show u.getReg .x22 = t.getReg .x22 from rfl).trans ((shiftF_reg 336 t (by decide)).symm.trans wt.cursor.slow),
     (show u.getReg .x23 = t.getReg .x23 from rfl).trans ((shiftF_reg 336 t (by decide)).symm.trans wt.cursor.used)⟩
  have carry : u.getReg .x24 = (shiftF 336 t).getReg .x24 :=
    (show u.getReg .x24 = t.getReg .x24 from rfl).trans (shiftF_reg 336 t (by decide)).symm
  exact ⟨pu, ⟨⟨qt.1.trap, qt.1.idx⟩, qt.2⟩,
    fr.trans ⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, fun _ _ _ => rfl⟩,
    wt.move room (fun _ _ => rfl) cur carry⟩

end C20B
