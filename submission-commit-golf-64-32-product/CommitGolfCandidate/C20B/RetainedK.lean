import CommitGolfCandidate.C20B.Retained
import CommitGolfCandidate.C20B.EmitK
import CommitGolfCandidate.C20B.BuildRows
import CommitGolfCandidate.C19B.OpenPath
import CommitGolfCandidate.C20C.Grade

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open GradedParent.C2 GradedTwoPermutation.Hybrid
open C20C (narrowStore_toNat padLow_toNat)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

def storedWidth' (n : Nat) : Nat :=
  if 256 ≤ n ∧ n < 65536 then T.b (hardIndex n)
  else if n < 8388608 then if n < 524288 then 238 else 240 else 256

private theorem hard_nat' (c : Compression) (h : T.H) (l r : Digest) :
    (hardParent c h l r).toNat =
    (chainFrom c h (T.k h - 1) (c (T.first h (T.Rows.c238 l) (T.Rows.c238 r)))).toNat % 2^T.b h := by
  rw [hardParent,T.Rows.hardStore_toNat];rfl

private theorem heap_bound' (c : Compression) (d : DigestTape) (n : Nat) (pos : 0 < n) :
    (gradedHeap c d n).toNat < 2 ^ storedWidth' n := by
  by_cases internal : n < LENGTH
  · rw [gradedHeap,dite_eq_left (And.intro pos internal),storedWidth']
    split
    · rw [hard_nat']; exact Nat.mod_lt _ (by positivity)
    · unfold GradedTwoPermutation.Hybrid.normalize
      simp only [show LENGTH/2 = 8388608 from rfl]
      split
      · split
        · rw [show pad238 = T.Rows.narrowStore from rfl,narrowStore_toNat]
          exact Nat.mod_lt _ (by positivity)
        · rw [padLow_toNat]; exact Nat.mod_lt _ (by positivity)
      · exact BitVec.isLt _
  · change ¬ n < 16777216 at internal
    rw [storedWidth',ite_eq_right (by omega),ite_eq_right (by omega)]
    exact BitVec.isLt _

private def band' (k n : Nat) : Prop := 2^(24-k) ≤ n ∧ n < 2^(25-k)

private theorem band_sib (i : Index) (h : Nat) (ge : 6 ≤ h) (le15 : h ≤ 15) :
    band' h (((LENGTH + i.val) / 2^h) ^^^ 1) := by
  have hi : i.val < 16777216 := i.isLt
  have hL : LENGTH = 16777216 := rfl
  have xor_band (x lo hi_b : Nat) (h1 : 2 * lo ≤ x) (h2 : x < 2 * hi_b) :
      2 * lo ≤ (x ^^^ 1) ∧ (x ^^^ 1) < 2 * hi_b := by
    rcases Nat.even_or_odd x with ev | od
    · have := Nat.even_iff.mp ev; rw [Nat.xor_one_of_even ev]; omega
    · have := Nat.odd_iff.mp od; rw [Nat.xor_one_of_odd od]; omega
  have xh := xor_band ((16777216 + i.val) / 2^h) (2^(23 - h)) (2^(24 - h))
  change 2^(24 - h) ≤ ((16777216 + i.val) / 2^h) ^^^ 1 ∧ ((16777216 + i.val) / 2^h) ^^^ 1 < 2^(25 - h)
  interval_cases h <;> norm_num at xh ⊢ <;> omega

private theorem band_hard' (k n : Nat) (lo : 9 ≤ k) (hi : k ≤ 15) (b : band' k n) :
    256 ≤ n ∧ n < 65536 ∧ (hardIndex n).val + 9 = k := by
  unfold band' at b
  interval_cases k <;> norm_num at b <;> unfold hardIndex <;> split_ifs <;> omega

private theorem storedWidth_level (i : Index) (h : Nat) (ge : 6 ≤ h) (le15 : h ≤ 15) :
    let j := ((LENGTH + i.val) / 2^h) ^^^ 1
    0 < j ∧ storedWidth' j = levelWidth h := by
  dsimp only
  have b := band_sib i h ge le15
  have jpos : 0 < ((LENGTH + i.val) / 2^h) ^^^ 1 :=
    lt_of_lt_of_le (by positivity) b.1
  refine ⟨jpos, ?_⟩
  unfold storedWidth'
  by_cases hh : 9 ≤ h
  · obtain ⟨l, r, e⟩ := band_hard' h _ hh le15 b
    rw [ite_eq_left ⟨l, r⟩]
    unfold T.b levelWidth; split_ifs <;> omega
  · unfold band' at b
    have le8 : h ≤ 8 := by omega
    interval_cases h <;> norm_num [levelWidth] at b ⊢ <;> split_ifs <;> omega

def TaggedK (i : Index) (s : MachineState) : Prop := Tagged i s ∧ s.getReg .x11 = 64

theorem tag_stageK (o : Oracle) (td : TD) (i : Index) :
    Stage o td (Layer td o i 3840 4) (TaggedK i) 3291 3293 [] := by
  intro s b fs pc pre _ stream _
  have ok : linearOK s tagPath := by
    simp only [tagPath,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have code : covers 3291 tagPath = true := by decide +kernel
  apply (fixedStraight pc code ok).reaches.imp
  rintro _ ⟨p,rfl⟩
  rw [List.append_nil]
  have c := stream.cursor
  refine ⟨p,⟨⟨pre.pick.env.trap,?_⟩,pre.ready.bytes⟩,⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,fun _ _ _ => rfl⟩,
    stream.fast,stream.slow,stream.carry,c.fast,c.slow,c.used⟩
  change bv LENGTH + s.getReg .x19 = _
  rw [pre.pick.idx]; exact BitVec.ofNat_add_ofNat _ _

theorem high_stageN {o : Oracle} {m : Message} {salts : CompleteSaltTape} {res : Published}
    (okM : Matches o m salts res) (i : Index) {p r : Nat} {h : BitVec 6}
    (loc : covers p (highAt h) = true) (code : covers (p+4) (fieldN r) = true)
    (bd : p+22 ≤ 4919) (ge : 6 ≤ h.toNat) (le15 : h.toNat ≤ 15)
    (width : levelWidth h.toNat = 192+r) (hr : 0 < r) (sm : r < 64) :
    Stage o res.2 (TaggedK i) (TaggedK i) p (p+4+18) [sibling res.2 o i h.toNat] := by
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
  obtain ⟨jpos, swEq⟩ := storedWidth_level i h.toNat ge le15
  have top : (nodes (sparse res.2) o.compression j).toNat < 2^(192+r) := by
    rw [read_node okM.2 j jpos, ← width, ← swEq]
    exact heap_bound' _ _ j jpos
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
  apply (emitN o pt code bd hr sm (st.x11.trans pre.2) ts room ptr
    (by omega) (by unfold proofBase;omega)
    ((fr.stored stored).heap o.compression j small) top).imp
  rintro v ⟨pv,sv,wv,keep⟩
  have sv' := st.trans sv
  exact ⟨pv,⟨⟨sv'.x9.trans pre.1.trap,sv'.x26.trans pre.1.idx⟩,sv'.x11.trans pre.2⟩,
    fr.trans ⟨sv.rest,fun z _ hi => keep z hi⟩,wv⟩

theorem retainedN6 {o : Oracle} {m : Message} {salts : CompleteSaltTape} {res : Published}
    (okM : Matches o m salts res) (i : Index) :
    Stage o res.2 (TaggedK i) (TaggedK i) 3293 3315 [sibling res.2 o i 6] :=
  high_stageN okM i (h := 6) (r := 46) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) rfl (by decide) (by decide)
theorem retainedN7 {o : Oracle} {m : Message} {salts : CompleteSaltTape} {res : Published}
    (okM : Matches o m salts res) (i : Index) :
    Stage o res.2 (TaggedK i) (TaggedK i) 3315 3337 [sibling res.2 o i 7] :=
  high_stageN okM i (h := 7) (r := 46) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) rfl (by decide) (by decide)
theorem retainedN8 {o : Oracle} {m : Message} {salts : CompleteSaltTape} {res : Published}
    (okM : Matches o m salts res) (i : Index) :
    Stage o res.2 (TaggedK i) (TaggedK i) 3337 3359 [sibling res.2 o i 8] :=
  high_stageN okM i (h := 8) (r := 46) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) rfl (by decide) (by decide)
theorem retainedN9 {o : Oracle} {m : Message} {salts : CompleteSaltTape} {res : Published}
    (okM : Matches o m salts res) (i : Index) :
    Stage o res.2 (TaggedK i) (TaggedK i) 3359 3381 [sibling res.2 o i 9] :=
  high_stageN okM i (h := 9) (r := 43) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) rfl (by decide) (by decide)
theorem retainedN10 {o : Oracle} {m : Message} {salts : CompleteSaltTape} {res : Published}
    (okM : Matches o m salts res) (i : Index) :
    Stage o res.2 (TaggedK i) (TaggedK i) 3381 3403 [sibling res.2 o i 10] :=
  high_stageN okM i (h := 10) (r := 41) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) rfl (by decide) (by decide)
theorem retainedN11 {o : Oracle} {m : Message} {salts : CompleteSaltTape} {res : Published}
    (okM : Matches o m salts res) (i : Index) :
    Stage o res.2 (TaggedK i) (TaggedK i) 3403 3425 [sibling res.2 o i 11] :=
  high_stageN okM i (h := 11) (r := 40) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) rfl (by decide) (by decide)
theorem retainedN12 {o : Oracle} {m : Message} {salts : CompleteSaltTape} {res : Published}
    (okM : Matches o m salts res) (i : Index) :
    Stage o res.2 (TaggedK i) (TaggedK i) 3425 3447 [sibling res.2 o i 12] :=
  high_stageN okM i (h := 12) (r := 39) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) rfl (by decide) (by decide)
theorem retainedN13 {o : Oracle} {m : Message} {salts : CompleteSaltTape} {res : Published}
    (okM : Matches o m salts res) (i : Index) :
    Stage o res.2 (TaggedK i) (TaggedK i) 3447 3469 [sibling res.2 o i 13] :=
  high_stageN okM i (h := 13) (r := 39) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) rfl (by decide) (by decide)
theorem retainedN14 {o : Oracle} {m : Message} {salts : CompleteSaltTape} {res : Published}
    (okM : Matches o m salts res) (i : Index) :
    Stage o res.2 (TaggedK i) (TaggedK i) 3469 3491 [sibling res.2 o i 14] :=
  high_stageN okM i (h := 14) (r := 39) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) rfl (by decide) (by decide)
theorem retainedN15 {o : Oracle} {m : Message} {salts : CompleteSaltTape} {res : Published}
    (okM : Matches o m salts res) (i : Index) :
    Stage o res.2 (TaggedK i) (TaggedK i) 3491 3513 [sibling res.2 o i 15] :=
  high_stageN okM i (h := 15) (r := 39) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) rfl (by decide) (by decide)

theorem exit_stage (o : Oracle) (td : TD) (i : Index) :
    Stage o td (TaggedK i) (Tagged i) 3513 4859 [] := by
  intro s b fs pc pre stored stream room
  have e := jump_stage o td (P := TaggedK i) (p := 3513) (q := 4859) (off := 5384)
    (by decide +kernel) (by decide +kernel)
    (fun s h => ⟨⟨((jal_same s 5384).reg _).trans h.1.trap,((jal_same s 5384).reg _).trans h.1.idx⟩,
      ((jal_same s 5384).reg _).trans h.2⟩) pc pre stored stream room
  exact e.imp fun t ⟨a,b,c,d⟩ => ⟨a,b.1,c,d⟩

theorem retained_pathK {o : Oracle} {m : Message} {salts : CompleteSaltTape} {res : Published}
    (okM : Matches o m salts res) (i : Index) :
    Stage o res.2 (Layer res.2 o i 3840 4) (Tagged i) 3291 4859
      ([6,7,8,9,10,11,12,13,14,15].map (sibling res.2 o i)) :=
  Stage.join (l := []) (tag_stageK o res.2 i) (Stage.join (retainedN6 okM i) (Stage.join (retainedN7 okM i)
  (Stage.join (retainedN8 okM i) (Stage.join (retainedN9 okM i) (Stage.join (retainedN10 okM i)
  (Stage.join (retainedN11 okM i) (Stage.join (retainedN12 okM i) (Stage.join (retainedN13 okM i)
  (Stage.join (retainedN14 okM i) (Stage.join (retainedN15 okM i) (exit_stage o res.2 i)))))))))))

end C20B
