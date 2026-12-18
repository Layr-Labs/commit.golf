import CommitGolfCandidate.C20B.Retained
import CommitGolfCandidate.C20B.HeapTop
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

/-- Unmasked upper writer: the stored node of an honest trapdoor already fits. -/
theorem high_stageN {o : Oracle} {m : Message} {salts : CompleteSaltTape} {r : Published}
    (ok : Matches o m salts r) (i : Index) {p w : Nat} {h : BitVec 6}
    (loc : covers p (highAt h) = true) (code : covers (p+4) (fieldN w) = true)
    (bd : p+22 ≤ 4919) (ge : 6 ≤ h.toNat) (le : h.toNat ≤ 15) (width : levelWidth h.toNat = 192+w)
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

theorem retainedN6 {o : Oracle} {m : Message} {salts : CompleteSaltTape} {r : Published}
    (ok : Matches o m salts r) (i : Index) :
    Stage o r.2 (TaggedK i) (TaggedK i) 3299 3321 [sibling r.2 o i 6] :=
  high_stageN ok i (h := 6) (w := 46) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) rfl (by decide) (by decide)
theorem retainedN7 {o : Oracle} {m : Message} {salts : CompleteSaltTape} {r : Published}
    (ok : Matches o m salts r) (i : Index) :
    Stage o r.2 (TaggedK i) (TaggedK i) 3321 3343 [sibling r.2 o i 7] :=
  high_stageN ok i (h := 7) (w := 46) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) rfl (by decide) (by decide)
theorem retainedN8 {o : Oracle} {m : Message} {salts : CompleteSaltTape} {r : Published}
    (ok : Matches o m salts r) (i : Index) :
    Stage o r.2 (TaggedK i) (TaggedK i) 3343 3365 [sibling r.2 o i 8] :=
  high_stageN ok i (h := 8) (w := 46) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) rfl (by decide) (by decide)
theorem retainedN9 {o : Oracle} {m : Message} {salts : CompleteSaltTape} {r : Published}
    (ok : Matches o m salts r) (i : Index) :
    Stage o r.2 (TaggedK i) (TaggedK i) 3365 3387 [sibling r.2 o i 9] :=
  high_stageN ok i (h := 9) (w := 43) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) rfl (by decide) (by decide)
theorem retainedN10 {o : Oracle} {m : Message} {salts : CompleteSaltTape} {r : Published}
    (ok : Matches o m salts r) (i : Index) :
    Stage o r.2 (TaggedK i) (TaggedK i) 3387 3409 [sibling r.2 o i 10] :=
  high_stageN ok i (h := 10) (w := 41) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) rfl (by decide) (by decide)
theorem retainedN11 {o : Oracle} {m : Message} {salts : CompleteSaltTape} {r : Published}
    (ok : Matches o m salts r) (i : Index) :
    Stage o r.2 (TaggedK i) (TaggedK i) 3409 3431 [sibling r.2 o i 11] :=
  high_stageN ok i (h := 11) (w := 40) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) rfl (by decide) (by decide)
theorem retainedN12 {o : Oracle} {m : Message} {salts : CompleteSaltTape} {r : Published}
    (ok : Matches o m salts r) (i : Index) :
    Stage o r.2 (TaggedK i) (TaggedK i) 3431 3453 [sibling r.2 o i 12] :=
  high_stageN ok i (h := 12) (w := 39) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) rfl (by decide) (by decide)
theorem retainedN13 {o : Oracle} {m : Message} {salts : CompleteSaltTape} {r : Published}
    (ok : Matches o m salts r) (i : Index) :
    Stage o r.2 (TaggedK i) (TaggedK i) 3453 3475 [sibling r.2 o i 13] :=
  high_stageN ok i (h := 13) (w := 39) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) rfl (by decide) (by decide)
theorem retainedN14 {o : Oracle} {m : Message} {salts : CompleteSaltTape} {r : Published}
    (ok : Matches o m salts r) (i : Index) :
    Stage o r.2 (TaggedK i) (TaggedK i) 3475 3497 [sibling r.2 o i 14] :=
  high_stageN ok i (h := 14) (w := 39) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) rfl (by decide) (by decide)
theorem retainedN15 {o : Oracle} {m : Message} {salts : CompleteSaltTape} {r : Published}
    (ok : Matches o m salts r) (i : Index) :
    Stage o r.2 (TaggedK i) (TaggedK i) 3497 3519 [sibling r.2 o i 15] :=
  high_stageN ok i (h := 15) (w := 39) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) rfl (by decide) (by decide)

theorem retained_pathK {o : Oracle} {m : Message} {salts : CompleteSaltTape} {r : Published}
    (ok : Matches o m salts r) (i : Index) :
    Stage o r.2 (Layer r.2 o i 3968 2) (TaggedK i) 3297 3519
      ([6,7,8,9,10,11,12,13,14,15].map (sibling r.2 o i)) :=
  Stage.join (l := []) (tag_stageK o r.2 i) (Stage.join (retainedN6 ok i) (Stage.join (retainedN7 ok i)
  (Stage.join (retainedN8 ok i) (Stage.join (retainedN9 ok i) (Stage.join (retainedN10 ok i)
  (Stage.join (retainedN11 ok i) (Stage.join (retainedN12 ok i) (Stage.join (retainedN13 ok i)
  (Stage.join (retainedN14 ok i) (retainedN15 ok i))))))))))

end C20B
