import CommitGolfCandidate.C20B.Retained
import CommitGolfCandidate.C20B.HeapTop
import CommitGolfCandidate.C20B.EmitK
import CommitGolfCandidate.C20B.FieldCutAB
import CommitGolfCandidate.C20B.FieldCutM
import CommitGolfCandidate.C20B.BuildRows
import CommitGolfCandidate.C19B.OpenPath
import CommitGolfCandidate.C20B.Nodes93

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

/-! The relocated upper path: nine retained siblings. Heights six and seven use the
unmasked paired writer; heights eight to fourteen use the masked single writer, since
their stored nodes may still carry a commitment tag in the top sixteen bits. -/

def TaggedK (i : Index) (s : MachineState) : Prop :=
  Tagged i s ∧ s.getReg .x11 = 64 ∧ s.getReg .x17 = 4311744544 ∧ s.getReg .x14 = tagMask ∧
    s.getReg .x7 = 25#64

theorem Stable.taggedK {i : Index} {s t : MachineState} (st : Stable s t) (g : TaggedK i s) :
    TaggedK i t :=
  ⟨⟨st.x9.trans g.1.trap,st.x26.trans g.1.idx⟩,st.x11.trans g.2.1,st.x17.trans g.2.2.1,
    st.x14.trans g.2.2.2.1,(stable_x7 st).trans g.2.2.2.2⟩

/-- Entry of the height-6 locator: the index and the two block constants are still live. -/
def TaggedS (i : Index) (s : MachineState) : Prop :=
  TaggedK i s ∧ s.getReg .x19 = bv i.val ∧ s.getReg .x4 = 92160#64 ∧ s.getReg .x8 = 4848661488#64

theorem tag_stageK {lag : Nat} (o : Oracle) (td : TD) (i : Index) :
    Stage lag lag o td (fun s => (Chosen i s ∧ s.getReg .x11 = 64) ∧ Consts s) (TaggedS i) 3246 3247 [] := by
  intro s b fs pc pre _ stream _
  have ok : linearOK s tagPathC := by
    simp only [tagPathC,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have code : covers 3246 tagPathC = true := by decide +kernel
  apply (fixedStraight pc code ok).reaches.imp
  rintro _ ⟨p,rfl⟩
  rw [List.append_nil]
  have c := stream.cursor
  obtain ⟨pre,k⟩ := pre
  refine ⟨p,⟨⟨⟨pre.1.env.trap,?_⟩,pre.2,k.1,k.2.1,k.x7⟩,pre.1.idx,k.x4,k.x8⟩,⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,fun _ _ _ => rfl⟩,
    stream.fast,stream.slow,stream.carry,c.fast,c.slow,c.used⟩
  change s.getReg .x30 + s.getReg .x19 = _
  rw [k.x30, pre.1.idx]; exact BitVec.ofNat_add_ofNat _ _

/-- The heap pointer computed by a retained-height locator. -/
theorem high_ptr {i : Index} {h : BitVec 6} {s : MachineState} (pre : TaggedK i s) (ge : 7 ≤ h.toNat) :
    ((LENGTH+i.val)/2^h.toNat) ^^^ 1 < 262144 ∧
    (seq s (highX h)).getReg .x27 = bv (4311744512+32*(((LENGTH+i.val)/2^h.toNat) ^^^ 1)) := by
  let x := s.getReg .x26 >>> h.toNat
  have size : LENGTH = 16777216 := rfl
  have hi : i.val < LENGTH := i.isLt
  have val : x.toNat = (LENGTH+i.val)/2^h.toNat := by
    unfold x
    rw [BitVec.toNat_ushiftRight,pre.1.idx,bv,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : LENGTH+i.val < 2^64),Nat.shiftRight_eq_div_pow]
  have bound : (LENGTH+i.val)/2^h.toNat < 262144 :=
    lt_of_le_of_lt (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide : 0 < 2) ge)
      (by decide : 0 < 2^7)) (by omega)
  refine ⟨Nat.xor_lt_two_pow (n := 18) bound (by decide),?_⟩
  change (x <<< (5 : Nat)) ^^^ s.getReg .x17 = _
  have eq : x = bv x.toNat := by unfold bv; simp
  rw [pre.2.2.1,← val]; conv_lhs => rw [eq]
  exact xor_slot _ (by omega)

theorem highX_stable (s : MachineState) (h : BitVec 6) : Stable s (seq s (highX h)) :=
  ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- A locator does not disturb the shadow stream. -/
theorem shadow_locate {s : MachineState} {b : Nat} {fs : Fields} {h : BitVec 6} {lag : Nat}
    (w : StreamsL lag (shadow s) b fs) : StreamsL lag (shadow (seq s (highX h))) b fs := by
  let t := seq s (highX h)
  have c := w.cursor
  have e (r : Reg) (hr : Reg.x23 ≠ r) (k : t.getReg r = s.getReg r) :
      (shadow t).getReg r = (shadow s).getReg r := by
    rw [shadow_reg t hr,shadow_reg s hr]; exact k
  exact ⟨w.fast,w.slow,by rw [e .x24 (by decide) rfl]; exact w.carry,
    (e .x15 (by decide) rfl).trans c.fast,(e .x22 (by decide) rfl).trans c.slow,
    ((shadow_x23 t).trans ((show t.getReg .x2 = s.getReg .x2 from rfl).trans
      (shadow_x23 s).symm)).trans c.used⟩

theorem sibling_ge (i : Index) {h k : Nat} (h1 : 1 ≤ h) (h2 : h ≤ 23) (hk : k ≤ 24 - h) :
    2^k ≤ ((LENGTH+i.val)/2^h) ^^^ 1 := by
  have size : LENGTH = 16777216 := rfl
  have il : i.val < LENGTH := i.isLt
  generalize hn : (LENGTH+i.val)/2^h = n
  have lo : 2^(24-h) ≤ n := by
    rw [← hn, Nat.le_div_iff_mul_le (by positivity), ← Nat.pow_add, show 24-h+h = 24 by omega]; omega
  have half : (n ^^^ 1) / 2 = n / 2 := by
    have := Nat.shiftRight_xor_distrib (a := n) (b := 1) (i := 1)
    simpa [Nat.shiftRight_eq_div_pow] using this
  have even : 2^(24-h) % 2 = 0 := by
    rw [show 24-h = (23-h)+1 by omega,Nat.pow_succ]; omega
  have k2 : 2^k ≤ 2^(24-h) := Nat.pow_le_pow_right (by decide) hk
  omega

/-- P93: the retained sibling of leaf `i` at height `h`. -/
def sibling93 (td : TD) (o : Oracle) (i : Index) (h : Nat) : Nat × Digest :=
  (GradedParent.P93.levelWidth93 h, if h = 0 then leaves (sparse td) (mate i)
    else GradedParent.P93.nodes93 (sparse td) o.compression (((LENGTH+i.val)/2^h) ^^^ 1))

/-- Honest P93 nodes at the retained heights fit their field width. -/
theorem sibling_fits (c : Compression) (T : DigestTape) (i : Index) {h : Nat} (ge : 6 ≤ h)
    (le : h ≤ 14) :
    (GradedParent.C2.T.swapW23 (GradedParent.P93.gradedHeap93 c T (((LENGTH+i.val)/2^h) ^^^ 1))).toNat <
      2^(GradedParent.P93.levelWidth93 h) := by
  have size : LENGTH = 16777216 := rfl
  have il : i.val < LENGTH := i.isLt
  generalize hn : (LENGTH+i.val)/2^h = n
  have lo : 2^(24-h) ≤ n := by
    rw [← hn, Nat.le_div_iff_mul_le (by positivity), ← Nat.pow_add, show 24-h+h = 24 by omega]; omega
  have hi : n < 2^(25-h) := by
    rw [← hn, Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add, show 25-h+h = 25 by omega]; omega
  have flip : ∀ k, 1 ≤ k → 2^k ≤ n → n < 2^(k+1) → 2^k ≤ n ^^^ 1 ∧ n ^^^ 1 < 2^(k+1) := by
    intro k k1 a b
    have half : (n ^^^ 1) / 2 = n / 2 := by
      have := Nat.shiftRight_xor_distrib (a := n) (b := 1) (i := 1)
      simpa [Nat.shiftRight_eq_div_pow] using this
    have even : 2^k % 2 = 0 := by
      rw [show k = (k-1)+1 by omega,Nat.pow_succ]; omega
    have e2 : 2^(k+1) = 2*2^k := by rw [Nat.pow_succ]; omega
    omega
  have range := flip (24-h) (by omega) lo (by rw [show 24-h+1 = 25-h by omega]; exact hi)
  interval_cases h
  · norm_num at range
    exact soft93 _ _ (by omega) (by omega) (by omega)
  · norm_num at range
    exact soft93 _ _ (by omega) (by omega) (by omega)
  · norm_num at range
    exact soft93 _ _ (by omega) (by omega) (by omega)
  all_goals
    refine lt_of_lt_of_le (hard93 _ _ (by norm_num at range; omega) (by norm_num at range; omega))
      (Nat.pow_le_pow_right (by decide) ?_)
    unfold hardIndex
    norm_num at range
    split_ifs <;> first | omega | decide

/-- P93 retained siblings at heights six and seven are never tagged and fit 238 bits. -/
theorem upper_top93 {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches93 o m salts r) (i : Index) {h : Nat} (ge : 6 ≤ h) (le : h ≤ 7) :
    (GradedParent.C2.T.swapW23 (GradedParent.P93.nodes93 (sparse r.2) o.compression
      (((LENGTH+i.val)/2^h) ^^^ 1))).toNat < 2^(GradedParent.P93.levelWidth93 h) := by
  have size : LENGTH = 16777216 := rfl
  have il : i.val < LENGTH := i.isLt
  have big : 131072 ≤ ((LENGTH+i.val)/2^h) ^^^ 1 := by
    have := sibling_ge i (h := h) (k := 17) (by omega) (by omega) (by omega); simpa using this
  rw [GradedParent.P93.read_node93 ok.2 _ (by omega) (Or.inr (Or.inr (Or.inr (by omega))))
    (by unfold TagClass; omega), GradedParent.P93.heap93_high _ _ _ _ (by omega)]
  exact sibling_fits _ _ i ge (by omega)

/-- The 48-bit mask agrees with the field mask on every retained sibling of an honest trapdoor. -/
theorem sibling_mask {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches93 o m salts r) (i : Index) {s : MachineState} {h w y : Nat}
    (ge : 8 ≤ h) (le : h ≤ 14) (width : GradedParent.P93.levelWidth93 h = 192+w) (hr : 0 < w) (sm : w ≤ 48)
    (al : y%8=0)
    (read : readBuffer s y 32 = GradedParent.P93.nodes93 (sparse r.2) o.compression (((LENGTH+i.val)/2^h) ^^^ 1)) :
    s.getMem (bv (y+16)) &&& tagMask = maskRemainder (s.getMem (bv (y+16))) w := by
  have size : LENGTH = 16777216 := rfl
  have il : i.val < LENGTH := i.isLt
  have pos : 0 < ((LENGTH+i.val)/2^h) ^^^ 1 := by
    have : 2^10 ≤ (LENGTH+i.val)/2^h := by
      rw [Nat.le_div_iff_mul_le (by positivity),← Nat.pow_add]
      exact (Nat.pow_le_pow_right (by decide) (by omega : 10+h ≤ 24)).trans (by omega)
    rcases Nat.eq_zero_or_pos (((LENGTH+i.val)/2^h) ^^^ 1) with z | z
    · have e := congrArg (· ^^^ 1) z
      simp [Nat.xor_assoc] at e
      omega
    · exact z
  have pos128 : 128 ≤ ((LENGTH+i.val)/2^h) ^^^ 1 := by
    have := sibling_ge i (h := h) (k := 7) (by omega) (by omega) (by omega); simpa using this
  exact mask48_fit hr sm al read (GradedParent.P93.read_low93 ok.2 _ pos (Or.inr (Or.inr (Or.inr pos128))))
    (by rw [GradedParent.P93.heap93_high _ _ _ _ pos128, ← width]; exact sibling_fits o.compression _ i (by omega) le)

theorem xor_one_parts (n : Nat) : (n ^^^ 1) / 2 = n / 2 ∧ (n ^^^ 1) % 2 = 1 - n % 2 := by
  have half : (n ^^^ 1) / 2 = n / 2 := by
    have := Nat.shiftRight_xor_distrib (a := n) (b := 1) (i := 1)
    simpa [Nat.shiftRight_eq_div_pow] using this
  have md : (n ^^^ 1) % 2^1 = (n % 2^1) ^^^ (1 % 2^1) := Nat.xor_mod_two_pow
  rw [Nat.pow_one] at md
  refine ⟨half,?_⟩
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [md,h]; rfl
  · rw [md,h]; rfl

/-- The height-6 sibling of leaf `i` is the other root in the hole of its 128-leaf block. -/
theorem six_sibling (i : Index) {h : Nat} (e : h = 6) :
    ((LENGTH+i.val)/2^h) ^^^ 1 < 524288 ∧
    4848661488 + 92160*(i.val/128) - 32*(i.val/64%2) =
      4311744512 + nodeOff (((LENGTH+i.val)/2^h) ^^^ 1) := by
  subst e
  have size : LENGTH = 16777216 := rfl
  have il : i.val < 16777216 := i.isLt
  have hn : (LENGTH+i.val)/2^6 = 262144 + i.val/64 := by
    change (16777216+i.val)/64 = _; omega
  rw [hn]
  obtain ⟨half,md⟩ := xor_one_parts (262144 + i.val/64)
  generalize (262144 + i.val/64) ^^^ 1 = m at half md
  unfold nodeOff
  constructor <;> omega

/-- Heights six and seven, written by the paired writers. The height-6 sibling is located in
the block hole by the patch block at 3441; height seven is an ordinary heap slot. -/
theorem pair_stageN {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches93 o m salts r) (i : Index) {d w1 w2 : Nat} {h1 h2 : BitVec 6}
    (code1 : covers (3247+3) (fieldA d w1) = true)
    (loc2 : covers (3247+19) (highX h2) = true) (code2 : covers (3247+22) (fieldB (d+24) w2) = true)
    (dal : d%8=0) (ds : d+48 < 2048) (e1 : h1.toNat = 6)
    (ge2 : 7 ≤ h2.toNat) (le2 : h2.toNat ≤ 7)
    (width1 : GradedParent.P93.levelWidth93 h1.toNat = 192+w1) (width2 : GradedParent.P93.levelWidth93 h2.toNat = 192+w2)
    (hr1 : 0 < w1) (sm1 : w1 < 64) (hr2 : 0 < w2) (sm2 : w2 < 64) :
    Stage d (d+48) o r.2 (TaggedS i) (TaggedK i) 3247 (3247+38)
      [sibling93 r.2 o i h1.toNat, sibling93 r.2 o i h2.toNat] := by
  intro s b fs pc pre stored stream room
  obtain ⟨pre,x19,x4,x8⟩ := pre
  have il : i.val < 16777216 := i.isLt
  have iz : (s.getReg .x19).toNat = i.val := by
    rw [x19,bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨small1,addr⟩ := six_sibling i e1
  have ok1 : linearOK (s.setPC (s.pc + signExtend21 776)) sixLoc := by
    simp only [sixLoc,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  let t0 := seq (s.setPC (s.pc + signExtend21 776)) sixLoc
  let t := t0.setPC (t0.pc + signExtend21 2096360)
  have ptr1 : t.getReg .x27 = bv (4311744512 + nodeOff (((LENGTH+i.val)/2^h1.toNat) ^^^ 1)) := by
    change ((s.getReg .x19 >>> (7 : Nat)) * s.getReg .x4 + s.getReg .x8) -
      (((s.getReg .x19 >>> (6 : Nat)) &&& signExtend12 1) <<< (5 : Nat)) = _
    rw [x4,x8,six_addr (by omega),iz,addr]
  have st : Stable s t :=
    ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have fr : Frame s t := ⟨st.rest,fun _ _ _ => rfl⟩
  have c := stream.cursor
  have ts : StreamsL d t b fs := ⟨stream.fast,stream.slow,stream.carry,c.fast,c.slow,c.used⟩
  have top1 := upper_top93 ok i (h := h1.toNat) (by omega) (by omega)
  have top2 := upper_top93 ok i (h := h2.toNat) (by omega) le2
  rw [width1] at top1
  rw [width2] at top2
  simp only [sibling93,width1,width2,ite_eq_right (by omega : h1.toNat ≠ 0),
    ite_eq_right (by omega : h2.toNat ≠ 0)] at room ⊢
  rw [show ∀ (x y : Nat × Digest), fs ++ [x,y] = (fs ++ [x]) ++ [y] from fun _ _ => by simp] at room ⊢
  have cut : FixedCut o s (1+(sixLoc.length+1)) (1+(price sixLoc+1)) (0+(0+0))
      (fun v => At (3247+3) v ∧ v = t) := by
    refine (fixedJumpB o (q := 3441) (off := 776) pc (by decide +kernel) (by decide +kernel)).bind ?_
    rintro _ ⟨p1,rfl⟩
    refine (fixedStraight p1 sixLoc_code ok1).bind ?_
    rintro _ ⟨p2,rfl⟩
    exact fixedJumpB o (q := 3247+3) (off := 2096360) p2 (by decide +kernel) (by decide +kernel)
  refine cut.reaches.bind ?_
  rintro _ ⟨pt,rfl⟩
  refine (emitA o pt code1 (by omega) dal (by omega) hr1 sm1 (st.x11.trans pre.2.1) ts room.left ptr1
    (by unfold nodeOff; omega) (by unfold proofBase nodeOff;omega)
    ((fr.stored stored).heapAt93 o.compression _ small1) top1).bind ?_
  rintro v ⟨pv,sv,wv,keep1⟩
  rw [show 3247+3+16 = 3247+19 by omega] at pv
  have sv' := st.trans sv
  have prev : TaggedK i v := Stable.taggedK sv' pre
  have frv : Frame s v := fr.trans ⟨sv.rest,fun z _ hi => keep1 z hi⟩
  have ok2 : linearOK v (highX h2) := highX_ok v h2
  obtain ⟨small2,ptr2⟩ := high_ptr (s := v) prev ge2
  let t2 := seq v (highX h2)
  have st2 : Stable v t2 := highX_stable v h2
  have fr2 : Frame s t2 := frv.trans ⟨st2.rest,fun _ _ _ => rfl⟩
  refine (fixedStraight pv loc2 ok2).reaches.bind ?_
  rintro _ ⟨pt2,rfl⟩
  replace pt2 : At (3247+19+3) t2 := pt2
  apply (emitB o pt2 code2 (by omega) (by omega) (by omega) hr2 sm2 (st2.x11.trans prev.2.1) (shadow_locate wv) room ptr2
    (by omega) (by unfold proofBase;omega) ((fr2.stored stored).heap93 o.compression _ small2) top2).imp
  rintro z ⟨pz,sz,wz,keep2⟩
  rw [show 3247+19+3+16 = 3247+38 by omega] at pz
  have sz' := (sv'.trans st2).trans sz
  exact ⟨pz,Stable.taggedK sz' pre,
    fr2.trans ⟨sz.rest,fun y _ hi => keep2 y hi⟩,wz⟩

/-- Two retained heights whose stored nodes may carry the tag. -/
theorem pair_stageM {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches93 o m salts r) (i : Index) {d p w1 w2 : Nat} {h1 h2 : BitVec 6}
    (loc1 : covers p (highX h1) = true) (code1 : covers (p+3) (fieldAM d w1) = true)
    (loc2 : covers (p+20) (highX h2) = true) (code2 : covers (p+23) (fieldBM (d+24) w2) = true)
    (bd : p+40 ≤ 4937) (dal : d%8=0) (ds : d+48 < 2048) (ge1 : 8 ≤ h1.toNat) (le1 : h1.toNat ≤ 14)
    (ge2 : 8 ≤ h2.toNat) (le2 : h2.toNat ≤ 14)
    (width1 : GradedParent.P93.levelWidth93 h1.toNat = 192+w1) (width2 : GradedParent.P93.levelWidth93 h2.toNat = 192+w2)
    (hr1 : 0 < w1) (sm1 : w1 ≤ 48) (hr2 : 0 < w2) (sm2 : w2 ≤ 48) :
    Stage d (d+48) o r.2 (TaggedK i) (TaggedK i) p (p+40)
      [sibling93 r.2 o i h1.toNat, sibling93 r.2 o i h2.toNat] := by
  intro s b fs pc pre stored stream room
  obtain ⟨small1,ptr1⟩ := high_ptr (s := s) pre (h := h1) (by omega)
  let t := seq s (highX h1)
  have st : Stable s t := highX_stable s h1
  have fr : Frame s t := ⟨st.rest,fun _ _ _ => rfl⟩
  have c := stream.cursor
  have ts : StreamsL d t b fs := ⟨stream.fast,stream.slow,stream.carry,c.fast,c.slow,c.used⟩
  simp only [sibling93,width1,width2,ite_eq_right (by omega : h1.toNat ≠ 0),
    ite_eq_right (by omega : h2.toNat ≠ 0)] at room ⊢
  rw [show ∀ (x y : Nat × Digest), fs ++ [x,y] = (fs ++ [x]) ++ [y] from fun _ _ => by simp] at room ⊢
  refine (fixedStraight pc loc1 (highX_ok s h1)).reaches.bind ?_
  rintro _ ⟨pt,rfl⟩
  replace pt : At (p+3) t := pt
  have read1 := (fr.stored stored).heap93 o.compression _ small1
  have fit1 := sibling_mask ok i (s := t) ge1 le1 width1 hr1 sm1 (by omega) read1
  refine (emitAM o pt code1 (by omega) dal (by omega) hr1 (by omega) (st.x11.trans pre.2.1) ts room.left ptr1 (by omega)
    (by unfold proofBase;omega) read1 (by rw [show t.getReg .x14 = tagMask from st.x14.trans pre.2.2.2.1]; exact fit1)).bind ?_
  rintro v ⟨pv,sv,wv,keep1⟩
  rw [show p+3+17 = p+20 by omega] at pv
  have sv' := st.trans sv
  have prev : TaggedK i v := Stable.taggedK sv' pre
  have frv : Frame s v := fr.trans ⟨sv.rest,fun z _ hi => keep1 z hi⟩
  obtain ⟨small2,ptr2⟩ := high_ptr (s := v) prev (h := h2) (by omega)
  let t2 := seq v (highX h2)
  have st2 : Stable v t2 := highX_stable v h2
  have fr2 : Frame s t2 := frv.trans ⟨st2.rest,fun _ _ _ => rfl⟩
  refine (fixedStraight pv loc2 (highX_ok v h2)).reaches.bind ?_
  rintro _ ⟨pt2,rfl⟩
  replace pt2 : At (p+20+3) t2 := pt2
  have read2 := (fr2.stored stored).heap93 o.compression _ small2
  have fit2 := sibling_mask ok i (s := t2) ge2 le2 width2 hr2 sm2 (by omega) read2
  apply (emitBM o pt2 code2 (by omega) (by omega) (by omega) hr2 (by omega) (st2.x11.trans prev.2.1) (shadow_locate wv) room ptr2
    (by omega) (by unfold proofBase;omega) read2
    (by rw [show t2.getReg .x14 = tagMask from st2.x14.trans prev.2.2.2.1]; exact fit2)).imp
  rintro z ⟨pz,sz,wz,keep2⟩
  rw [show p+20+3+17 = p+40 by omega] at pz
  have sz' := (sv'.trans st2).trans sz
  exact ⟨pz,Stable.taggedK sz' pre,fr2.trans ⟨sz.rest,fun y _ hi => keep2 y hi⟩,wz⟩

/-- One masked retained height. -/
theorem high_stageM {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches93 o m salts r) (i : Index) {d p w : Nat} {h : BitVec 6}
    (loc : covers p (highX h) = true) (code : covers (p+3) (fieldM d w) = true)
    (bd : p+21 ≤ 4937) (dal : d%8=0) (ds : d+24 < 2048) (ge : 8 ≤ h.toNat) (le : h.toNat ≤ 14) (width : GradedParent.P93.levelWidth93 h.toNat = 192+w)
    (hr : 0 < w) (sm : w ≤ 48) :
    Stage d (d+24) o r.2 (TaggedK i) (TaggedK i) p (p+21) [sibling93 r.2 o i h.toNat] := by
  intro s b fs pc pre stored stream room
  obtain ⟨small,ptr⟩ := high_ptr (s := s) pre (h := h) (by omega)
  let t := seq s (highX h)
  have st : Stable s t := highX_stable s h
  have fr : Frame s t := ⟨st.rest,fun _ _ _ => rfl⟩
  have c := stream.cursor
  have ts : StreamsL d t b fs := ⟨stream.fast,stream.slow,stream.carry,c.fast,c.slow,c.used⟩
  simp only [sibling93,width,ite_eq_right (by omega : h.toNat ≠ 0)] at room ⊢
  refine (fixedStraight pc loc (highX_ok s h)).reaches.bind ?_
  rintro _ ⟨pt,rfl⟩
  replace pt : At (p+3) t := pt
  have read := (fr.stored stored).heap93 o.compression _ small
  have fit := sibling_mask ok i (s := t) ge le width hr sm (by omega) read
  apply (emitM o pt code (by omega) dal ds hr (by omega) (st.x11.trans pre.2.1) ts room ptr (by omega)
    (by unfold proofBase;omega) read
    (by rw [show t.getReg .x14 = tagMask from st.x14.trans pre.2.2.2.1]; exact fit)).imp
  rintro v ⟨pv,sv,wv,keep⟩
  rw [show p+3+18 = p+21 by omega] at pv
  have sv' := st.trans sv
  exact ⟨pv,Stable.taggedK sv' pre,fr.trans ⟨sv.rest,fun z _ hi => keep z hi⟩,wv⟩

/-- The last masked retained height, counted against the loop constant `x7 = 64 - w`. -/
theorem high_stageMZ {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches93 o m salts r) (i : Index) {d p w : Nat} {h : BitVec 6}
    (loc : covers p (highX h) = true) (code : covers (p+3) (fieldMZ d w) = true)
    (bd : p+20 ≤ 4937) (dal : d%8=0) (ds : d+24 < 2048) (ge : 8 ≤ h.toNat) (le : h.toNat ≤ 14) (width : GradedParent.P93.levelWidth93 h.toNat = 192+w)
    (hr : 0 < w) (sm : w ≤ 48) (k7 : (25#64 : Word) = bv (64-w)) :
    Stage d (d+24) o r.2 (TaggedK i) (TaggedK i) p (p+20) [sibling93 r.2 o i h.toNat] := by
  intro s b fs pc pre stored stream room
  obtain ⟨small,ptr⟩ := high_ptr (s := s) pre (h := h) (by omega)
  let t := seq s (highX h)
  have st : Stable s t := highX_stable s h
  have fr : Frame s t := ⟨st.rest,fun _ _ _ => rfl⟩
  have c := stream.cursor
  have ts : StreamsL d t b fs := ⟨stream.fast,stream.slow,stream.carry,c.fast,c.slow,c.used⟩
  simp only [sibling93,width,ite_eq_right (by omega : h.toNat ≠ 0)] at room ⊢
  refine (fixedStraight pc loc (highX_ok s h)).reaches.bind ?_
  rintro _ ⟨pt,rfl⟩
  replace pt : At (p+3) t := pt
  have read := (fr.stored stored).heap93 o.compression _ small
  have fit := sibling_mask ok i (s := t) ge le width hr sm (by omega) read
  have x7 : t.getReg .x7 = bv (64-w) :=
    ((stable_x7 st).trans pre.2.2.2.2).trans k7
  apply (emitMZ o pt code (by omega) dal ds hr (by omega) x7 ts room ptr (by omega)
    (by unfold proofBase;omega) read
    (by rw [show t.getReg .x14 = tagMask from st.x14.trans pre.2.2.2.1]; exact fit)).imp
  rintro v ⟨pv,sv,wv,keep⟩
  rw [show p+3+17 = p+20 by omega] at pv
  have sv' := st.trans sv
  exact ⟨pv,Stable.taggedK sv' pre,fr.trans ⟨sv.rest,fun z _ hi => keep z hi⟩,wv⟩

theorem retainedP6 {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches93 o m salts r) (i : Index) :
    Stage 176 224 o r.2 (TaggedS i) (TaggedK i) 3247 3285 [sibling93 r.2 o i 6, sibling93 r.2 o i 7] :=
  pair_stageN ok i (h1 := 6) (h2 := 7) (w1 := 46) (w2 := 46) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl (by decide) (by decide) (by decide) (by decide)
theorem retainedM8 {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches93 o m salts r) (i : Index) :
    Stage 224 272 o r.2 (TaggedK i) (TaggedK i) 3285 3325 [sibling93 r.2 o i 8, sibling93 r.2 o i 9] :=
  pair_stageM ok i (h1 := 8) (h2 := 9) (w1 := 46) (w2 := 43) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl (by decide) (by decide) (by decide) (by decide)
theorem retainedM10 {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches93 o m salts r) (i : Index) :
    Stage 272 320 o r.2 (TaggedK i) (TaggedK i) 3325 3365 [sibling93 r.2 o i 10, sibling93 r.2 o i 11] :=
  pair_stageM ok i (h1 := 10) (h2 := 11) (w1 := 41) (w2 := 41) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl (by decide) (by decide) (by decide) (by decide)
theorem retainedM12 {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches93 o m salts r) (i : Index) :
    Stage 320 368 o r.2 (TaggedK i) (TaggedK i) 3365 3405 [sibling93 r.2 o i 12, sibling93 r.2 o i 13] :=
  pair_stageM ok i (h1 := 12) (h2 := 13) (w1 := 39) (w2 := 39) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl (by decide) (by decide) (by decide) (by decide)
theorem retainedM14 {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches93 o m salts r) (i : Index) :
    Stage 368 392 o r.2 (TaggedK i) (TaggedK i) 3405 3425 [sibling93 r.2 o i 14] :=
  high_stageMZ ok i (h := 14) (w := 39) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) (by decide) rfl

theorem retained_pathK {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches93 o m salts r) (i : Index) :
    Stage 176 392 o r.2 (fun s => (Chosen i s ∧ s.getReg .x11 = 64) ∧ Consts s) (TaggedK i) 3246 3425
      ([6,7,8,9,10,11,12,13,14].map (sibling93 r.2 o i)) :=
  Stage.join (l := []) (tag_stageK o r.2 i) (Stage.join (retainedP6 ok i) (Stage.join (retainedM8 ok i)
  (Stage.join (retainedM10 ok i) (Stage.join (retainedM12 ok i) (retainedM14 ok i)))))

end C20B
