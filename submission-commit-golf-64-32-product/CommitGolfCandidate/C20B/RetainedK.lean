import CommitGolfCandidate.C20B.CachedPath
import CommitGolfCandidate.C20B.SubPath
import CommitGolfCandidate.C20B.Retained
import CommitGolfCandidate.C20B.HeapTop
import CommitGolfCandidate.C20B.EmitK
import CommitGolfCandidate.C20B.FieldCutAB
import CommitGolfCandidate.C20B.FieldCutM
import CommitGolfCandidate.C20B.BuildRows
import CommitGolfCandidate.C19B.OpenPath

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

/-! The upper path: nine retained siblings, written by one of 64 tails specialised by the
slow-stream position. Height seven is rebuilt in place and trimmed directly. Heights eight to
fourteen are masked since their stored nodes may still carry a commitment tag in the top
sixteen bits. -/

def TaggedK (i : Index) (s : MachineState) : Prop :=
  Tagged i s ∧ s.getReg .x11 = 64 ∧ s.getReg .x17 = 4311744544 ∧ s.getReg .x14 = tagMask ∧
    s.getReg .x7 = 26#64

theorem Stable.taggedK {i : Index} {s t : MachineState} (st : Stable s t) (g : TaggedK i s) :
    TaggedK i t :=
  ⟨⟨st.x9.trans g.1.trap,st.x26.trans g.1.idx⟩,st.x11.trans g.2.1,st.x17.trans g.2.2.1,
    st.x14.trans g.2.2.2.1,(stable_x7 st).trans g.2.2.2.2⟩

/-- Entry of the height-6 locator: the index and the two block constants are still live. -/
def TaggedS (i : Index) (s : MachineState) : Prop :=
  TaggedK i s ∧ CachedCursors s ∧ s.getReg .x19 = bv i.val ∧ s.getReg .x4 = 92160#64 ∧ s.getReg .x8 = 4848661456#64 ∧
    s.getReg .x5 = 0 ∧ s.getReg .x13 = 0

theorem tag_stageK {lag : Nat} (o : Oracle) (td : TD) (i : Index) :
    Stage lag lag o td (fun s => ((Chosen i s ∧ s.getReg .x11 = 64 ∧ s.getReg .x13 = 0) ∧ Consts s) ∧ CachedCursors s) (TaggedS i) 3251 3252 [] := by
  intro s b fs pc pre _ stream _
  have ok : linearOK s tagPathC := by
    simp only [tagPathC,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have code : covers 3251 tagPathC = true := by decide +kernel
  apply (fixedStraight pc code ok).reaches.imp
  rintro _ ⟨p,rfl⟩
  rw [List.append_nil]
  have c := stream.cursor
  obtain ⟨⟨pre,k⟩,base⟩ := pre
  refine ⟨p,⟨⟨⟨pre.1.env.trap,?_⟩,pre.2.1,k.1,k.2.1,k.x7⟩,base,pre.1.idx,k.x4,k.x8,pre.1.env.tag,pre.2.2⟩,⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,fun _ _ _ => rfl⟩,
    stream.fast,stream.slow,stream.carry,c.fast,c.slow,c.used⟩
  change s.getReg .x30 + s.getReg .x19 = _
  rw [k.x30, pre.1.idx]; exact BitVec.ofNat_add_ofNat _ _

/-- The heap pointer computed by a retained-height locator. -/
theorem high_ptr {i : Index} {h : BitVec 6} {s : MachineState} (pre : TaggedK i s) (ge : 8 ≤ h.toNat) :
    ((LENGTH+i.val)/2^h.toNat) ^^^ 1 < 131072 ∧
    (seq s (highX h)).getReg .x27 = bv (4311744512+32*(((LENGTH+i.val)/2^h.toNat) ^^^ 1)) := by
  let x := s.getReg .x26 >>> h.toNat
  have size : LENGTH = 16777216 := rfl
  have hi : i.val < LENGTH := i.isLt
  have val : x.toNat = (LENGTH+i.val)/2^h.toNat := by
    unfold x
    rw [BitVec.toNat_ushiftRight,pre.1.idx,bv,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : LENGTH+i.val < 2^64),Nat.shiftRight_eq_div_pow]
  have bound : (LENGTH+i.val)/2^h.toNat < 131072 :=
    lt_of_le_of_lt (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide : 0 < 2) ge)
      (by decide : 0 < 2^8)) (by omega)
  refine ⟨Nat.xor_lt_two_pow (n := 17) bound (by decide),?_⟩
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

/-- Honest nodes at the tagged heights fit their field width. -/
theorem sibling_fits (c : Compression) (T : DigestTape) (i : Index) {h : Nat} (ge : 8 ≤ h)
    (le : h ≤ 14) :
    (GradedParent.C2.T.swapW23 (gradedHeap c T (((LENGTH+i.val)/2^h) ^^^ 1))).toNat < 2^(levelWidth h) := by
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
  · have w : levelWidth 8 = 238 := by decide
    rw [w]; exact heap_soft _ _ (by omega) (by omega)
  all_goals
    refine lt_of_lt_of_le (heap_hard _ _ (by omega) (by omega)) (Nat.pow_le_pow_right (by decide) ?_)
    unfold hardIndex
    norm_num at range
    split_ifs <;> first | omega | decide

/-- The 46-bit mask agrees with the field mask on every retained sibling of an honest trapdoor. -/
theorem sibling_mask {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) {s : MachineState} {h w y : Nat}
    (ge : 8 ≤ h) (le : h ≤ 14) (width : levelWidth h = 192+w) (hr : 0 < w) (sm : w ≤ 46)
    (al : y%8=0)
    (read : readBuffer s y 32 = nodes (sparse r.2) o.compression (((LENGTH+i.val)/2^h) ^^^ 1)) :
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
  exact mask46_fit hr sm al read (read_low ok.2 _ pos)
    (width ▸ sibling_fits o.compression _ i ge le)

/-- The height-6 sibling of leaf `i` is the other root in the hole of its 128-leaf block. -/
theorem six_sibling (i : Index) {h : Nat} (e : h = 6) :
    ((LENGTH+i.val)/2^h) ^^^ 1 < 524288 ∧ 262144 ≤ ((LENGTH+i.val)/2^h) ^^^ 1 ∧
    4848661456 + 92160*(i.val/128) - 32*(i.val/64%2) =
      4311744512 + nodeOff (((LENGTH+i.val)/2^h) ^^^ 1) - 32 := by
  subst e
  have size : LENGTH = 16777216 := rfl
  have il : i.val < 16777216 := i.isLt
  have hn : (LENGTH+i.val)/2^6 = 262144 + i.val/64 := by
    change (16777216+i.val)/64 = _; omega
  rw [hn]
  obtain ⟨half,md⟩ := xor_parts (262144 + i.val/64)
  generalize (262144 + i.val/64) ^^^ 1 = m at half md
  unfold nodeOff
  refine ⟨by omega,by omega,by omega⟩

section
open GradedParent.C2.T

/-- The height-seven node has the same 238 serialized bits before and
after narrowing. The writer can therefore consume the raw scratch digest. -/
private theorem trimmed_field (v : Digest) :
    fieldBits 238 (Rows.narrowStore v) = fieldBits 238 v := by
  unfold fieldBits
  apply List.map_congr_left
  intro j hj
  have lt : j < 238 := List.mem_range.mp hj
  simp only [encodeVal, if_pos (by decide : 192 ≤ (238 : Nat) ∧ 238 < 256),
    Rows.narrowStore,swapW23_involutive,BitVec.getLsbD_append,lt,↓reduceIte,
    BitVec.getLsbD_extractLsb',Nat.zero_add,decide_true,Bool.true_and]

private theorem streams_trim {r lag b : Nat} {t : MachineState} {fs : Fields} {v : Digest}
    (width : 192+r = 238) (h : StreamsL lag t b (fs++[(192+r,v)])) :
    StreamsL lag t b (fs++[(192+r,Rows.narrowStore v)]) := by
  rw [width] at h ⊢
  have fast : fastBits (fs++[(238,Rows.narrowStore v)]) = fastBits (fs++[(238,v)]) := by
    simp [fastBits,wordPart,trimmed_field]
  have slow : slowBits (fs++[(238,Rows.narrowStore v)]) = slowBits (fs++[(238,v)]) := by
    simp [slowBits,restPart,trimmed_field]
  constructor
  · rw [fast]; exact h.fast
  · rw [slow]; exact h.slow
  · rw [slow]; exact h.carry
  · rw [fast,slow]; exact h.cursor
end

/-! ### The position-specialised record tail

Inside a tail `x23` is stale and `x22` remains at the tail-entry pointer. A ghost state
sets the logical bit position and virtual slow cursor, transferring the generic writer lemmas.
Each physical spill uses the corresponding immediate byte offset. -/
def withPos (u : Nat) (s : MachineState) : MachineState := s.setReg .x23 (bv u)
def withCur (u b : Nat) (s : MachineState) : MachineState := (withPos u s).setReg .x22 (bv b)

theorem ghost_reg (u : Nat) (s : MachineState) {r : Reg} (h : Reg.x23 ≠ r) :
    (withPos u s).getReg r = s.getReg r := MachineState.getReg_setReg_ne s .x23 r _ h

theorem cur_reg (u b : Nat) (s : MachineState) {r : Reg} (h : Reg.x23 ≠ r) (k : Reg.x22 ≠ r) :
    (withCur u b s).getReg r = s.getReg r := by
  rw [withCur,MachineState.getReg_setReg_ne _ _ _ _ k,ghost_reg _ _ h]

theorem cur_x23 (u b : Nat) (s : MachineState) : (withCur u b s).getReg .x23 = bv u :=
  (MachineState.getReg_setReg_ne (withPos u s) .x22 .x23 _ (by decide)).trans (ghost_x23 u s)
where
  ghost_x23 (u : Nat) (s : MachineState) : (withPos u s).getReg .x23 = bv u :=
    MachineState.getReg_setReg_eq (by decide)

theorem cur_x22 (u b : Nat) (s : MachineState) : (withCur u b s).getReg .x22 = bv b :=
  MachineState.getReg_setReg_eq (by decide)

theorem cur_stable {s v : MachineState} (u u' b b' : Nat) (h : Stable s v) :
    Stable (withCur u b s) (withCur u' b' v) :=
  ⟨h.frame,
   ((cur_reg u' b' v (by decide) (by decide)).trans h.x5).trans (cur_reg u b s (by decide) (by decide)).symm,
   ((cur_reg u' b' v (by decide) (by decide)).trans h.x9).trans (cur_reg u b s (by decide) (by decide)).symm,
   ((cur_reg u' b' v (by decide) (by decide)).trans h.x11).trans (cur_reg u b s (by decide) (by decide)).symm,
   ((cur_reg u' b' v (by decide) (by decide)).trans h.x12).trans (cur_reg u b s (by decide) (by decide)).symm,
   ((cur_reg u' b' v (by decide) (by decide)).trans h.x13).trans (cur_reg u b s (by decide) (by decide)).symm,
   ((cur_reg u' b' v (by decide) (by decide)).trans h.x14).trans (cur_reg u b s (by decide) (by decide)).symm,
   ((cur_reg u' b' v (by decide) (by decide)).trans h.x16).trans (cur_reg u b s (by decide) (by decide)).symm,
   ((cur_reg u' b' v (by decide) (by decide)).trans h.x17).trans (cur_reg u b s (by decide) (by decide)).symm,
   ((cur_reg u' b' v (by decide) (by decide)).trans h.x18).trans (cur_reg u b s (by decide) (by decide)).symm,
   ((cur_reg u' b' v (by decide) (by decide)).trans h.x19).trans (cur_reg u b s (by decide) (by decide)).symm,
   ((cur_reg u' b' v (by decide) (by decide)).trans h.x20).trans (cur_reg u b s (by decide) (by decide)).symm,
   ((cur_reg u' b' v (by decide) (by decide)).trans h.x21).trans (cur_reg u b s (by decide) (by decide)).symm,
   ((cur_reg u' b' v (by decide) (by decide)).trans h.x25).trans (cur_reg u b s (by decide) (by decide)).symm,
   ((cur_reg u' b' v (by decide) (by decide)).trans h.x26).trans (cur_reg u b s (by decide) (by decide)).symm,
   ((cur_reg u' b' v (by decide) (by decide)).trans h.x28).trans (cur_reg u b s (by decide) (by decide)).symm,
   by
    unfold Hi
    rw [cur_reg u' b' v (r := .x4) (by decide) (by decide),cur_reg u b s (r := .x4) (by decide) (by decide),
      cur_reg u' b' v (r := .x29) (by decide) (by decide),cur_reg u b s (r := .x29) (by decide) (by decide),
      cur_reg u' b' v (r := .x31) (by decide) (by decide),cur_reg u b s (r := .x31) (by decide) (by decide),
      cur_reg u' b' v (r := .x8) (by decide) (by decide),cur_reg u b s (r := .x8) (by decide) (by decide),
      cur_reg u' b' v (r := .x30) (by decide) (by decide),cur_reg u b s (r := .x30) (by decide) (by decide),
      cur_reg u' b' v (r := .x7) (by decide) (by decide),cur_reg u b s (r := .x7) (by decide) (by decide)]
    exact h.hi⟩

/-- Real `x22` is the anchor; `seen` measures bits since the original position. -/
structure StreamsS (lag : Nat) {seen anchor : Nat} (s : MachineState) (base : Nat) (fs : Fields) : Prop where
  fast : Written s proofBase (fastBits fs)
  slow : Written s base (slowBits fs)
  carry : WordBits (s.getReg .x24) (remainder (slowBits fs))
  x15 : s.getReg .x15 = bv (cursorAt proofBase (fastBits fs) - lag)
  alo : 34359738368 ≤ anchor
  x22 : s.getReg .x22 = bv anchor
  located : cursorAt base (slowBits fs) = anchor+8*(seen/64)
  position : fill fs = seen%64

theorem StreamsS.ofL {lag b : Nat} {s : MachineState} {fs : Fields} (seen : Nat)
    (pos : seen = fill fs) (low : 34359738368 ≤ cursorAt b (slowBits fs)) (h : StreamsL lag s b fs) : StreamsS lag (seen := seen) (anchor := cursorAt b (slowBits fs)) s b fs :=
  ⟨h.fast,h.slow,h.carry,h.cursor.fast,low,h.cursor.slow,
    by
      have hz : seen/64 = 0 := by
        rw [pos,fill]
        exact Nat.div_eq_of_lt (Nat.mod_lt _ (by decide))
      omega,
    by simp [pos,fill]⟩

theorem StreamsS.move {lag b seen anchor : Nat} {s t : MachineState} {fs : Fields} (h : StreamsS lag (seen := seen) (anchor := anchor) s b fs)
    (mem : t.mem = s.mem) (x24 : t.getReg .x24 = s.getReg .x24)
    (x15 : t.getReg .x15 = s.getReg .x15) (x22 : t.getReg .x22 = s.getReg .x22) :
    StreamsS lag (seen := seen) (anchor := anchor) t b fs := by
  have e : ∀ x, wordAt t x = wordAt s x := fun x => by
    unfold wordAt MachineState.getMem; rw [mem]
  exact ⟨h.fast.move (fun x _ _ => e x),h.slow.move (fun x _ _ => e x),by rw [x24]; exact h.carry,
    x15.trans h.x15,h.alo,x22.trans h.x22,h.located,h.position⟩

theorem StreamsS.ghost {lag b seen anchor : Nat} {s : MachineState} {fs : Fields} (h : StreamsS lag (seen := seen) (anchor := anchor) s b fs) :
    StreamsL lag (withCur (fill fs) (anchor+8*(seen/64)) s) b fs := by
  refine ⟨h.fast,h.slow,by rw [cur_reg _ _ _ (by decide) (by decide)]; exact h.carry,
    (cur_reg _ _ _ (by decide) (by decide)).trans h.x15,?_,?_⟩
  · rw [cur_x22,h.located]
  · exact cur_x23 _ _ _

theorem StreamsS.ofGhost {lag b : Nat} {s : MachineState} {fs : Fields} {anchor seen : Nat}
    (cur : s.getReg .x22 = bv anchor) (low : 34359738368 ≤ anchor) (loc : cursorAt b (slowBits fs) = anchor+8*(seen/64))
    (pos : fill fs = seen%64) {u k : Nat}
    (h : StreamsL lag (withCur u (anchor+8*k) s) b fs) : StreamsS lag (seen := seen) (anchor := anchor) s b fs := by
  refine ⟨h.fast,h.slow,by rw [← cur_reg _ _ _ (by decide) (by decide)]; exact h.carry,
    ?_,low,cur,loc,pos⟩
  rw [← cur_reg _ _ _ (by decide) (by decide)]; exact h.cursor.fast

theorem fill_append (fs : Fields) {r n : Nat} (v : Digest) (bound : r < 64)
    (pos : fill fs = n%64) : fill (fs ++ [(192+r,v)]) = (n+r)%64 := by
  have wb : slowBits (fs ++ [(192+r,v)]) = slowBits fs ++ restPart (192+r) v := by simp [slowBits]
  have tail : (restPart (192+r) v).length = r := by rw [reference_remainder _ _ bound]; simp
  change (slowBits fs).length % 64 = n % 64 at pos
  change (slowBits (fs ++ [(192+r,v)])).length % 64 = (n+r)%64
  rw [wb,List.length_append,tail]; omega

theorem slowCursor_append {b r : Nat} (fs : Fields) (v : Digest) (bound : r < 64) :
    cursorAt b (slowBits (fs++[(192+r,v)])) =
      cursorAt b (slowBits fs)+8*((fill fs+r)/64) := by
  have wb : slowBits (fs ++ [(192+r,v)]) = slowBits fs ++ restPart (192+r) v := by simp [slowBits]
  have tail : (restPart (192+r) v).length = r := by rw [reference_remainder _ _ bound]; simp
  unfold cursorAt fill
  rw [wb,List.length_append,tail]
  omega

/-- Static output has the same memory effect as `Emitted`; `x22` never moves. -/
structure EmittedS (e : Nat) (s v : MachineState) (a b u y r : Nat) : Prop where
  x15 : v.getReg .x15 = bv e
  x22 : v.getReg .x22 = s.getReg .x22
  stable : Stable s v
  small : u+r < 64 →
    v.mem = (storeFast s a y).mem ∧
    v.getReg .x24 = s.getReg .x24 ||| (maskRemainder (s.getMem (bv (y+16))) r <<< u)
  full : 64 ≤ u+r →
    v.mem = ((storeFast s a y).setMem (bv b)
      (s.getReg .x24 ||| (maskRemainder (s.getMem (bv (y+16))) r <<< u))).mem ∧
    v.getReg .x24 = maskRemainder (s.getMem (bv (y+16))) r >>> (64-u)

theorem EmittedS.ghost {s v : MachineState} {e₀ a b u y r : Nat} (h : EmittedS e₀ s v a b u y r) :
    Emitted e₀ (withCur u b s) (withCur ((u+r)%64) (b+8*((u+r)/64)) v) a b u y r := by
  have gm (z : Word) : (withCur u b s).getMem z = s.getMem z := rfl
  refine ⟨⟨(cur_reg _ _ _ (by decide) (by decide)).trans h.x15,cur_x22 _ _ _,cur_x23 _ _ _⟩,
    cur_stable _ _ _ _ h.stable,fun lt => ?_,fun ge => ?_⟩
  · obtain ⟨m,c⟩ := h.small lt
    exact ⟨m,by rw [cur_reg _ _ _ (by decide) (by decide),c,cur_reg _ _ _ (by decide) (by decide)]; simp only [gm]⟩
  · obtain ⟨m,c⟩ := h.full ge
    refine ⟨m,?_⟩
    rw [cur_reg ((u+r)%64) (b+8*((u+r)/64)) v (r := .x24) (by decide) (by decide),c]
    rfl

theorem extend_fieldS {lag lag' e₀ seen anchor : Nat} {s t : MachineState} {base y r : Nat} {fs : Fields}
    (h : StreamsS lag (seen := seen) (anchor := anchor) s base fs) (he : e₀+lag' = cursorAt proofBase (fastBits fs) + 24)
    (hr : 0 < r) (bound : r < 64) (apart : cursorAt proofBase (fastBits fs) + 24 ≤ base)
    (high : cursorAt base (slowBits fs) < 2^64) (al : y%8=0)
    (e : EmittedS e₀ s t (cursorAt proofBase (fastBits fs)) (cursorAt base (slowBits fs))
      ((slowBits fs).length%64) y r) :
    StreamsS lag' (seen := seen+r) (anchor := anchor) t base (fs ++ [(192+r,readBuffer s y 32)]) := by
  have hg := h.ghost
  rw [← h.located] at hg
  have gh := extend_field hg he hr bound apart high al e.ghost
  have rb : readBuffer (withCur (fill fs) (cursorAt base (slowBits fs)) s) y 32 = readBuffer s y 32 := rfl
  rw [rb] at gh
  have hpos : fill fs = seen%64 := h.position
  have newpos : fill (fs++[(192+r,readBuffer s y 32)]) = (seen+r)%64 :=
    fill_append fs _ bound hpos
  have newloc : cursorAt base (slowBits (fs++[(192+r,readBuffer s y 32)])) =
      anchor+8*((seen+r)/64) := by
    rw [slowCursor_append fs _ bound,hpos,h.located]
    omega
  have hpos' : (slowBits fs).length % 64 = seen % 64 := hpos
  rw [hpos',h.located] at gh
  have gh' : StreamsL lag'
      (withCur ((seen+r)%64) (anchor+8*((seen+r)/64)) t) base
      (fs ++ [(192+r,readBuffer s y 32)]) := by
    have pe : (seen%64+r)%64 = (seen+r)%64 := by omega
    have ce : anchor+8*(seen/64)+8*((seen%64+r)/64) = anchor+8*((seen+r)/64) := by omega
    rw [pe,ce] at gh
    exact gh
  exact StreamsS.ofGhost (e.x22.trans h.x22) h.alo newloc newpos gh'

theorem EmittedS.frame {s t : MachineState} {e₀ a b u y r : Nat}
    (h : EmittedS e₀ s t a b u y r) (aw : Window a) (bw : Window b) :
    ∀ z : Word, z.toNat < proofBase → t.mem z = s.mem z :=
  fun z hz => h.ghost.frame aw bw z hz


/-- Values of the static deposit. `x1` holds the payload. -/
theorem put_cutS (o : Oracle) {s : MachineState} {p b u r k : Nat} (pc : At p s)
    (cov : covers p (putS u ++ slotS u r k) = true) (hu : u < 64) (hr : r < 64)
    (sl : s.getReg .x22 = bv b) (bw : Window (b+8*(k+(u+r)/64)))
    (bl : 34359738368 ≤ b) (ks : k ≤ 9) :
    FixedCut o s (2+2*((u+r)/64)) (2+2*((u+r)/64)) 0 (fun v =>
      At (p+(2+2*((u+r)/64))) v ∧ Stable s v ∧ v.getReg .x15 = s.getReg .x15 ∧
      v.getReg .x10 = s.getReg .x10 ∧ v.getReg .x22 = bv b ∧
      (u+r < 64 → v.mem = s.mem ∧ v.getReg .x24 = s.getReg .x24 ||| (s.getReg .x1 <<< u)) ∧
      (64 ≤ u+r → v.mem = (s.setMem (bv (b+8*k)) (s.getReg .x24 ||| (s.getReg .x1 <<< u))).mem ∧
        v.getReg .x24 = s.getReg .x1 >>> (64-u))) := by
  have sh : (BitVec.ofNat 6 u).toNat = u := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (lt_of_lt_of_le hu (by decide))
  by_cases lt : u + r < 64
  · have cov' : covers p (putS u) = true := by
      rw [slotS,if_pos lt,List.append_nil] at cov; exact cov
    have ok : linearOK s (putS u) := by
      simp only [putS,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
        instructionCycles,↓reduceIte,pcSet]; simp
    have zero : (u+r)/64 = 0 := Nat.div_eq_of_lt lt
    rw [zero]
    apply (fixedStraight (o := o) pc cov' ok).imp
    rintro _ ⟨pt,rfl⟩
    refine ⟨pt,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      rfl,rfl,sl,fun _ => ⟨rfl,?_⟩,fun ge => absurd lt (by omega)⟩
    show s.getReg .x24 ||| (s.getReg .x1 <<< (BitVec.ofNat 6 u).toNat) = _
    rw [sh]
  · have one : (u+r)/64 = 1 := by omega
    have cov' : covers p (putS u ++ spillS u k) = true := by
      rw [slotS,if_neg lt] at cov; exact cov
    have off : signExtend12 (BitVec.ofNat 12 (8*k)) = bv (8*k) := smallOff (by omega)
    have al : (b+8*k)%8 = 0 := by have := bw.2.2; omega
    have okS := offset8 (i := BitVec.ofNat 12 (8*k)) (x := 8*k) sl off
      (by have := bw.2.1; omega) (by simpa only [Nat.add_mul_mod_self_left] using al) (by omega)
    have ok : linearOK s (putS u ++ spillS u k) := by
      simp (disch := decide) only [putS,spillS,List.cons_append,List.nil_append,linearOK,
        ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,pcSet,instructionCycles,
        MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
        getReg_setMem,okS,↓reduceIte]
      simp
    have sh2 : (BitVec.ofNat 6 (64-u)).toNat = 64-u := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (lt_of_lt_of_le (by omega : 64-u < 64) (by decide))
    rw [one]
    apply (fixedStraight (o := o) pc cov' ok).imp
    rintro _ ⟨pt,rfl⟩
    have st : Protect s (s.setMem (s.getReg .x22 + signExtend12 (BitVec.ofNat 12 (8*k)))
      (s.getReg .x24 ||| (s.getReg .x1 <<< (BitVec.ofNat 6 u).toNat))) :=
      store8 (x := 8*k) (i := BitVec.ofNat 12 (8*k)) sl off
        (by have := bw.2.1; omega) (by omega) _
    refine ⟨pt,⟨st,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      rfl,rfl,sl,fun lt' => absurd lt' lt,fun _ => ⟨?_,?_⟩⟩
    · show (s.setMem (s.getReg .x22 + signExtend12 (BitVec.ofNat 12 (8*k)))
        (s.getReg .x24 ||| (s.getReg .x1 <<< (BitVec.ofNat 6 u).toNat))).mem = _
      rw [sl,off,sh,BitVec.ofNat_add_ofNat]
    · show s.getReg .x1 >>> (BitVec.ofNat 6 (64-u)).toNat = _
      rw [sh2]

/-- A static field: the loader leaves the three full words in place and the payload in `x1`. -/
theorem field_cutS (o : Oracle) {s : MachineState} {p e a b u y r n k : Nat} {load : List Instr}
    (pc : At p s) (cov : covers p (load ++ (putS u ++ slotS u r k)) = true)
    (len : load.length = n) (cost : price load = n) (ok : linearOK s load)
    (st : Stable s (seq s load)) (k15 : (seq s load).getReg .x15 = bv e)
    (k22 : (seq s load).getReg .x22 = bv b)
    (k24 : (seq s load).getReg .x24 = s.getReg .x24)
    (mem : (seq s load).mem = (storeFast s a y).mem)
    (x1 : (seq s load).getReg .x1 = maskRemainder (s.getMem (bv (y+16))) r)
    (hu : u < 64) (hr : r < 64) (bw : Window (b+8*(k+(u+r)/64)))
    (sl : s.getReg .x22 = bv b) (bl : 34359738368 ≤ b) (ks : k ≤ 9) :
    FixedCut o s (n+(2+2*((u+r)/64))) (n+(2+2*((u+r)/64))) 0
      (fun v => At (p+n+(2+2*((u+r)/64))) v ∧ EmittedS e s v a (b+8*k) u y r ∧
        v.getReg .x10 = (seq s load).getReg .x10) := by
  rw [covers_append,len] at cov
  have run := fixedStraight (o := o) pc cov.1 ok
  rw [cost,len] at run
  refine run.bind (m := 2+2*((u+r)/64)) (d := 2+2*((u+r)/64)) (r := 0) ?_
  rintro _ ⟨pt,rfl⟩
  apply (put_cutS o pt cov.2 hu hr k22 bw bl ks).imp
  rintro v ⟨pv,sv,v15,v10,v22,small,full⟩
  refine ⟨pv,⟨v15.trans k15,v22.trans sl.symm,st.trans sv,fun lt => ?_,fun ge => ?_⟩,v10⟩
  · obtain ⟨m,c⟩ := small lt
    exact ⟨m.trans mem,by rw [c,k24,x1]⟩
  · obtain ⟨m,c⟩ := full ge
    refine ⟨?_,by rw [c,x1]⟩
    rw [m,k24,x1]
    simp only [MachineState.setMem,mem]


theorem loadM_values {s : MachineState} {e a y d : Nat}
    (f : s.getReg .x15 = bv e) (ha : e+d = a) (ds : d+24 < 2048) (src : s.getReg .x27 = bv y)
    (hi : a+24 < 2^64) (sep : y+32 ≤ a) :
    let t := seq s (loadM d)
    t.mem = (storeFast s a y).mem ∧
    t.getReg .x1 = s.getMem (bv (y+16)) &&& s.getReg .x14 := by
  have addOff (base : Nat) (off : Nat) (h : off < 2048) :
      bv base + signExtend12 (BitVec.ofNat 12 off) = bv (base+off) := by
    rw [smallOff h]
    exact BitVec.ofNat_add_ofNat _ _
  have d8 : bv (y+8) ≠ bv a := address_ne (by omega) (by omega) (by omega)
  have d16 : bv (y+16) ≠ bv a := address_ne (by omega) (by omega) (by omega)
  have d16' : bv (y+16) ≠ bv (a+8) := address_ne (by omega) (by omega) (by omega)
  have d16'' : bv (y+16) ≠ bv (a+16) := address_ne (by omega) (by omega) (by omega)
  have d24 : bv (y+24) ≠ bv a := address_ne (by omega) (by omega) (by omega)
  have d24' : bv (y+24) ≠ bv (a+8) := address_ne (by omega) (by omega) (by omega)
  have add0 (base : Nat) : bv base + signExtend12 0 = bv base := by
    simpa using addOff base 0 (by decide)
  have add8 (base : Nat) : bv base + signExtend12 8 = bv (base+8) := addOff base 8 (by decide)
  have add16 (base : Nat) : bv base + signExtend12 16 = bv (base+16) := addOff base 16 (by decide)
  have add24 (base : Nat) : bv base + signExtend12 24 = bv (base+24) := addOff base 24 (by decide)
  have s0 : bv e + signExtend12 (BitVec.ofNat 12 d) = bv a := by
    rw [addOff e d (by omega),ha]
  have s8 : bv e + signExtend12 (BitVec.ofNat 12 (d+8)) = bv (a+8) := by
    rw [addOff e (d+8) (by omega),← ha,Nat.add_assoc]
  have s16 : bv e + signExtend12 (BitVec.ofNat 12 (d+16)) = bv (a+16) := by
    rw [addOff e (d+16) (by omega),← ha,Nat.add_assoc]
  simp (disch := decide) only [seq, loadM, List.foldl_cons, List.foldl_nil, execInstrBr,
    MachineState.getReg_setPC, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq,
    getReg_setMem, MachineState.getMem_setPC, MachineState.getMem_setReg, memPC, memReg,
    f, src, add0, add8, add16, add24, s0, s8, s16, BitVec.toNat_ofNat,
    MachineState.getMem_setMem_ne d8, MachineState.getMem_setMem_ne d16,
    MachineState.getMem_setMem_ne d16', MachineState.getMem_setMem_ne d16'',
    MachineState.getMem_setMem_ne d24, MachineState.getMem_setMem_ne d24',
    storeFast, Nat.reducePow, and_true]
  rfl

theorem loadA_values {s : MachineState} {e a y d : Nat}
    (f : s.getReg .x15 = bv e) (ha : e+d = a) (ds : d+24 < 2048) (src : s.getReg .x27 = bv y)
    (hi : a+24 < 2^64) (sep : y+64 ≤ a) :
    let t := seq s (loadA d)
    t.mem = (storeFast s a (y+32)).mem ∧
    t.getReg .x1 = s.getMem (bv (y+48)) := by
  have addOff (base : Nat) (off : Nat) (h : off < 2048) :
      bv base + signExtend12 (BitVec.ofNat 12 off) = bv (base+off) := by
    rw [smallOff h]
    exact BitVec.ofNat_add_ofNat _ _
  have d40a : bv (y+40) ≠ bv a := address_ne (by omega) (by omega) (by omega)
  have d56a : bv (y+56) ≠ bv a := address_ne (by omega) (by omega) (by omega)
  have d568 : bv (y+56) ≠ bv (a+8) := address_ne (by omega) (by omega) (by omega)
  have d48a : bv (y+48) ≠ bv a := address_ne (by omega) (by omega) (by omega)
  have d488 : bv (y+48) ≠ bv (a+8) := address_ne (by omega) (by omega) (by omega)
  have d4816 : bv (y+48) ≠ bv (a+16) := address_ne (by omega) (by omega) (by omega)
  have add32 (base : Nat) : bv base + signExtend12 32 = bv (base+32) := addOff base 32 (by decide)
  have add40 (base : Nat) : bv base + signExtend12 40 = bv (base+40) := addOff base 40 (by decide)
  have add48 (base : Nat) : bv base + signExtend12 48 = bv (base+48) := addOff base 48 (by decide)
  have add56 (base : Nat) : bv base + signExtend12 56 = bv (base+56) := addOff base 56 (by decide)
  have s0 : bv e + signExtend12 (BitVec.ofNat 12 d) = bv a := by
    rw [addOff e d (by omega),ha]
  have s8 : bv e + signExtend12 (BitVec.ofNat 12 (d+8)) = bv (a+8) := by
    rw [addOff e (d+8) (by omega),← ha,Nat.add_assoc]
  have s16 : bv e + signExtend12 (BitVec.ofNat 12 (d+16)) = bv (a+16) := by
    rw [addOff e (d+16) (by omega),← ha,Nat.add_assoc]
  simp (disch := decide) only [seq, loadA, List.foldl_cons, List.foldl_nil, execInstrBr,
    MachineState.getReg_setPC, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq,
    getReg_setMem, MachineState.getMem_setPC, MachineState.getMem_setReg, memPC, memReg,
    f, src, add32, add40, add48, add56, s0, s8, s16, BitVec.toNat_ofNat,
    MachineState.getMem_setMem_ne d40a, MachineState.getMem_setMem_ne d56a,
    MachineState.getMem_setMem_ne d568, MachineState.getMem_setMem_ne d48a,
    MachineState.getMem_setMem_ne d488, MachineState.getMem_setMem_ne d4816,
    storeFast, Nat.reducePow, and_true]
  rfl

theorem loadT_values {s : MachineState} {a : Nat} (dst : s.getReg .x12 = bv a) :
    (seq s loadT).mem = (storeFast s a a).mem ∧
    (seq s loadT).getReg .x1 = (s.getMem (bv (a+16)) &&& s.getReg .x14) := by
  have addOff (base : Nat) (off : Nat) (h : off < 2048) :
      bv base + signExtend12 (BitVec.ofNat 12 off) = bv (base+off) := by
    rw [smallOff h]
    exact BitVec.ofNat_add_ofNat _ _
  have add16 : bv a + signExtend12 (BitVec.ofNat 12 16) = bv (a+16) := addOff a 16 (by decide)
  have add24 : bv a + signExtend12 (BitVec.ofNat 12 24) = bv (a+24) := addOff a 24 (by decide)
  have memeq : (seq s loadT).mem =
      (s.setMem (bv (a+16)) (s.getMem (bv (a+24)))).mem := by
    simp (disch := decide) only [seq,loadT,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      getReg_setMem,MachineState.getMem_setPC,MachineState.getMem_setReg,memPC,memReg,
      dst]
    rw [show bv a + signExtend12 16 = bv (a+16) from add16,
        show bv a + signExtend12 24 = bv (a+24) from add24]
    rfl
  have x1eq : (seq s loadT).getReg .x1 =
      (s.getMem (bv (a+16)) &&& s.getReg .x14) := by
    simp (disch := decide) only [seq,loadT,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      getReg_setMem,MachineState.getMem_setPC,MachineState.getMem_setReg,memPC,memReg,
      dst]
    rw [show bv a + signExtend12 16 = bv (a+16) from add16]
  exact ⟨memeq.trans (storeFast_selfBT s a).symm,x1eq⟩

/-! Stream-level statements for the static writers. -/

theorem emitSM (o : Oracle) {s : MachineState} {lag b p y r seen anchor : Nat} {fs : Fields} {val : Digest}
    (pc : At p s) (cov : covers p (loadM lag ++ (putS (fill fs) ++ slotS (fill fs) r (seen/64))) = true)
    (dal : lag%8=0) (ds : lag+24 < 2048)
    (hr : 0 < r) (small : r < 64) (hs : seen < 640) (h : StreamsS lag (seen := seen) (anchor := anchor) s b fs)
    (room : Room b (fs++[(192+r,val)])) (hy : s.getReg .x27 = bv y)
    (al : y%8=0) (sep : y+32 ≤ proofBase) (read : readBuffer s y 32 = val)
    (fit : s.getMem (bv (y+16)) &&& s.getReg .x14 = maskRemainder (s.getMem (bv (y+16))) r) :
    Reaches o s (fun t => At (p+8+(2+2*((fill fs+r)/64))) t ∧ Stable s t ∧
      StreamsS (lag+24) (seen := seen+r) (anchor := anchor) t b (fs++[(192+r,val)]) ∧
      ∀ z : Word, z.toNat < proofBase → t.mem z = s.mem z) := by
  have aw := room.left.fast
  have bw := room.left.slow
  have low := aw.1
  have back : fastEnd fs - lag + lag = fastEnd fs := Nat.sub_add_cancel (by omega)
  have space : fastEnd fs + 24 ≤ b := by
    have step := room.fits
    rw [fastEnd_append] at step
    simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at step
    omega
  have aw' : Window (fastEnd fs - lag + lag) := by rw [back]; exact aw
  have vals := loadM_values (d := lag) h.x15 back ds hy (by have := aw.2.1; omega) (sep.trans aw.1)
  apply (field_cutS o (n := 8) (a := fastEnd fs) (y := y) pc cov rfl rfl
    (loadM_ok h.x15 hy aw' dal ds ⟨by unfold proofBase at sep;omega,al⟩)
    ⟨frameLM h.x15 aw' ds,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    h.x15 h.x22 rfl vals.1 (vals.2.trans fit) (Nat.mod_lt _ (by decide)) small (by
      have rw := room.slow
      change Window (cursorAt b (slowBits (fs++[(192+r,val)]))) at rw
      rw [slowCursor_append fs _ small,h.located] at rw
      exact ⟨by have := rw.1; have := h.alo; omega, by have := rw.2.1; omega, by simpa only [Nat.add_mul_mod_self_left] using rw.2.2⟩)
    h.x22 h.alo (by omega)).reaches.imp
  rintro t ⟨pt,e,_⟩
  refine ⟨pt,e.stable,?_,e.frame aw (by rw [← h.located]; exact bw)⟩
  rw [← read]
  rw [← h.located] at e
  exact extend_fieldS h (by change fastEnd fs - lag + (lag+24) = fastEnd fs + 24; omega) hr small
    space (by have := bw.2.1; unfold slowEnd at *; omega) al e

theorem emitSA (o : Oracle) {s : MachineState} {lag b p y r seen anchor : Nat} {fs : Fields} {val : Digest}
    (pc : At p s) (cov : covers p (loadA lag ++ (putS (fill fs) ++ slotS (fill fs) r (seen/64))) = true)
    (dal : lag%8=0) (ds : lag+24 < 2048)
    (hr : 0 < r) (small : r < 64) (hs : seen ≤ 575) (h : StreamsS lag (seen := seen) (anchor := anchor) s b fs)
    (room : Room b (fs++[(192+r,val)])) (hy : s.getReg .x27 = bv y)
    (al : y%8=0) (sep : y+64 ≤ proofBase) (read : readBuffer s (y+32) 32 = val)
    (top : (GradedParent.C2.T.swapW23 val).toNat < 2^(192+r)) :
    Reaches o s (fun t => At (p+7+(2+2*((fill fs+r)/64))) t ∧
      (Stable s t ∧ t.getReg .x10 = s.getReg .x10) ∧
      StreamsS (lag+24) (seen := seen+r) (anchor := anchor) t b (fs++[(192+r,val)]) ∧
      ∀ z : Word, z.toNat < proofBase → t.mem z = s.mem z) := by
  have aw := room.left.fast
  have bw := room.left.slow
  have low := aw.1
  have back : fastEnd fs - lag + lag = fastEnd fs := Nat.sub_add_cancel (by omega)
  have space : fastEnd fs + 24 ≤ b := by
    have step := room.fits
    rw [fastEnd_append] at step
    simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at step
    omega
  have al32 : (y+32)%8=0 := by omega
  have fit0 := top_fit hr small al32 read top
  have hreadable : Readable (y+32) := ⟨by unfold proofBase at sep; omega, al32⟩
  have aw' : Window (fastEnd fs - lag + lag) := by rw [back]; exact aw
  have vals := loadA_values (d := lag) h.x15 back ds hy (by have := aw.2.1; omega)
    (by have := aw.1; unfold proofBase at sep; omega)
  have x1v : (seq s (loadA lag)).getReg .x1 = maskRemainder (s.getMem (bv ((y+32)+16))) r := by
    rw [fit0,show (y+32)+16 = y+48 by omega]; exact vals.2
  apply (field_cutS o (n := 7) (a := fastEnd fs) (y := y+32) pc cov rfl rfl
    (loadA_ok h.x15 hy aw' dal ds hreadable)
    ⟨frameLA h.x15 aw' ds,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    h.x15 h.x22 rfl vals.1 x1v (Nat.mod_lt _ (by decide)) small (by
      have rw := room.slow
      change Window (cursorAt b (slowBits (fs++[(192+r,val)]))) at rw
      rw [slowCursor_append fs _ small,h.located] at rw
      exact ⟨by have := rw.1; have := h.alo; omega, by have := rw.2.1; omega, by simpa only [Nat.add_mul_mod_self_left] using rw.2.2⟩)
    h.x22 h.alo (by omega)).reaches.imp
  rintro t ⟨pt,e,r10⟩
  refine ⟨pt,⟨e.stable,r10⟩,?_,e.frame aw (by rw [← h.located]; exact bw)⟩
  rw [← read]
  rw [← h.located] at e
  exact extend_fieldS h (by change fastEnd fs - lag + (lag+24) = fastEnd fs + 24; omega) hr small
    space (by have := bw.2.1; unfold slowEnd at *; omega) al32 e

section
open GradedParent.C2.T

private theorem streams_trimS {r lag b seen anchor : Nat} {t : MachineState} {fs : Fields} {v : Digest}
    (width : 192+r = 238) (h : StreamsS lag (seen := seen) (anchor := anchor) t b (fs++[(192+r,v)])) :
    StreamsS lag (seen := seen) (anchor := anchor) t b (fs++[(192+r,Rows.narrowStore v)]) := by
  rw [width] at h ⊢
  have fast : fastBits (fs++[(238,Rows.narrowStore v)]) = fastBits (fs++[(238,v)]) := by
    simp [fastBits,wordPart,trimmed_field]
  have slow : slowBits (fs++[(238,Rows.narrowStore v)]) = slowBits (fs++[(238,v)]) := by
    simp [slowBits,restPart,trimmed_field]
  constructor
  · rw [fast]; exact h.fast
  · rw [slow]; exact h.slow
  · rw [slow]; exact h.carry
  · rw [fast]; exact h.x15
  · exact h.alo
  · exact h.x22
  · unfold cursorAt; rw [slow]; exact h.located
  · unfold fill; rw [slow]; exact h.position
end

theorem emitST (o : Oracle) {s : MachineState} {lag b p r seen anchor : Nat} {fs : Fields} {val : Digest}
    (pc : At p s) (cov : covers p (loadT ++ (putS (fill fs) ++ slotS (fill fs) r (seen/64))) = true)
    (ds : lag+24 < 2048) (hr : 0 < r) (small : r < 64) (mask : s.getReg .x14 = tagMask)
    (hs : seen < 640) (h : StreamsS lag (seen := seen) (anchor := anchor) s b fs)
    (room : Room b (fs++[(192+r,val)]))
    (dst : s.getReg .x12 = bv (fastEnd fs))
    (read : GradedParent.C2.T.Rows.narrowStore (readBuffer s (fastEnd fs) 32) = val)
    (width : 192+r = 238) :
    Reaches o s (fun t => At (p+4+(2+2*((fill fs+r)/64))) t ∧ Stable s t ∧
      StreamsS (lag+24) (seen := seen+r) (anchor := anchor) t b (fs++[(192+r,val)]) ∧
      ∀ z : Word, z.toNat < proofBase → t.mem z = s.mem z) := by
  have aw := room.left.fast
  have bw := room.left.slow
  have low := aw.1
  have space : fastEnd fs + 24 ≤ b := by
    have step := room.fits
    rw [fastEnd_append] at step
    simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at step
    omega
  have back : lag ≤ fastEnd fs := by omega
  have fit (x : Word) : x &&& s.getReg .x14 = maskRemainder x r := by
    rw [mask,show r = 46 by omega]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_and,mask_remainder_bits x 46 j (by decide) (by decide)]
    rw [Bool.and_comm]
    have bit : tagMask.getLsbD j = decide (j < 46) := by
      interval_cases j <;> decide
    rw [bit]
  have vals := loadT_values (s := s) dst
  apply (field_cutS o (n := 4) (a := fastEnd fs) (y := fastEnd fs) pc cov rfl rfl
    (loadT_ok dst aw)
    ⟨frameLT dst aw,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    h.x15 h.x22 rfl vals.1 (vals.2.trans (fit _)) (Nat.mod_lt _ (by decide)) small (by
      have rw := room.slow
      change Window (cursorAt b (slowBits (fs++[(192+r,val)]))) at rw
      rw [slowCursor_append fs _ small,h.located] at rw
      exact ⟨by have := rw.1; have := h.alo; omega, by have := rw.2.1; omega, by simpa only [Nat.add_mul_mod_self_left] using rw.2.2⟩)
    h.x22 h.alo (by omega)).reaches.imp
  rintro t ⟨pt,e,_⟩
  refine ⟨pt,e.stable,?_,e.frame aw (by rw [← h.located]; exact bw)⟩
  rw [← read]
  apply streams_trimS width
  rw [← h.located] at e
  exact extend_fieldS h (by change fastEnd fs - lag + (lag+24) = fastEnd fs + 24; omega) hr small
    space (by have := bw.2.1; unfold slowEnd at *; omega) aw.2.2 e

theorem Reload.streamS {s t : MachineState} {y : Nat} (k : Reload s t y) {lag b seen anchor : Nat} {fs : Fields}
    (str : StreamsS lag (seen := seen) (anchor := anchor) s b fs) (room : Room b fs)
    (hfast : fastEnd fs ≤ y) (hslow : y+32 ≤ b) : StreamsS lag (seen := seen) (anchor := anchor) t b fs := by
  have hfast_mem (x : Nat) (lo : proofBase ≤ x) (hi : x < fastEnd fs) :
      wordAt t x = wordAt s x := by
    have hyx : x < y := by omega
    have hx64 : x < 2^64 := by
      have h := room.fast
      unfold Window at h
      omega
    unfold wordAt MachineState.getMem
    exact k.mem (bv x) (Or.inl (by rw [bv,BitVec.toNat_ofNat,two_pow_64,Nat.mod_eq_of_lt (by omega)]; exact hyx))
  have hslow_mem (x : Nat) (lo : b ≤ x) (hi : x < cursorAt b (slowBits fs)) :
      wordAt t x = wordAt s x := by
    have hyx : y+32 ≤ x := by omega
    have hx64 : x < 2^64 := by
      have h := room.slow
      unfold Window slowEnd at h
      omega
    unfold wordAt MachineState.getMem
    exact k.mem (bv x) (Or.inr (by rw [bv,BitVec.toNat_ofNat,two_pow_64,Nat.mod_eq_of_lt (by omega)]; exact hyx))
  exact ⟨str.fast.move (fun x lo hi => hfast_mem x lo hi),
    str.slow.move (fun x lo hi => hslow_mem x lo hi),
    by rw [k.x24]; exact str.carry,k.x15.trans str.x15,str.alo,k.x22.trans str.x22,str.located,str.position⟩

/-- A stage of a specialised tail. `n` counts the slow bits modulo 64; the code depends on it. -/
def StageS (k l l' : Nat) (o : Oracle) (td : TD) (P Q : MachineState → Prop) (p q n n' : Nat)
    (more : Fields) : Prop :=
  ∀ {s : MachineState} {b anchor : Nat} {fs : Fields}, At p s → P s → Stored td s →
    StreamsS l (seen := n) (anchor := anchor) s b fs → fill fs = n%64 → Room b (fs++more) → fastEnd (fs++more) + k ≤ b →
    Reaches o s (fun t => At q t ∧ Q t ∧ Frame s t ∧ StreamsS l' (seen := n') (anchor := anchor) t b (fs++more) ∧
      fill (fs++more) = n'%64)

theorem StageS.join {k k' l₁ l₂ l₃ : Nat} {o : Oracle} {td : TD} {P Q R : MachineState → Prop}
    {p q z n₁ n₂ n₃ : Nat} {l r : Fields}
    (h : StageS k l₁ l₂ o td P Q p q n₁ n₂ l) (g : StageS k' l₂ l₃ o td Q R q z n₂ n₃ r)
    (wide : k ≤ 8*widths (· / 64) r + k') :
    StageS k' l₁ l₃ o td P R p z n₁ n₃ (l++r) := by
  intro s b anchor fs pc pre stored stream pos room extra'
  rw [← List.append_assoc] at room extra' ⊢
  have extra : fastEnd (fs++l) + k ≤ b := by
    have f := extra'
    rw [fastEnd_append] at f
    omega
  refine (h pc pre stored stream pos room.left extra).bind ?_
  rintro t ⟨pt,qt,fr,wt,pos'⟩
  apply (g pt qt (fr.stored stored) wt pos' room extra').imp
  rintro v ⟨pv,rv,gv,wv,pos''⟩
  exact ⟨pv,rv,fr.trans gv,wv,pos''⟩

/-- One masked retained height of a specialised tail. -/
theorem high_stageS {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) {d p q n w : Nat} {h : BitVec 6}
    (code : covers p (highX h ++ (loadM d ++ (putS (n%64) ++ slotS (n%64) w (n/64)))) = true)
    (hq : q = p+13+2*((n%64+w)/64))
    (dal : d%8=0) (ds : d+24 < 2048) (ge : 8 ≤ h.toNat) (le : h.toNat ≤ 14)
    (width : levelWidth h.toNat = 192+w) (hr : 0 < w) (sm : w ≤ 46) (hn : n < 640) :
    StageS 0 d (d+24) o r.2 (TaggedK i) (TaggedK i) p q n (n+w) [sibling r.2 o i h.toNat] := by
  intro s b anchor fs pc pre stored stream pos room _
  subst hq
  rw [covers_append] at code
  obtain ⟨small,ptr⟩ := high_ptr (s := s) pre (h := h) (by omega)
  let t := seq s (highX h)
  have st : Stable s t := highX_stable s h
  have fr : Frame s t := ⟨st.rest,fun _ _ _ => rfl⟩
  have ts : StreamsS d t b fs := ⟨stream.fast,stream.slow,stream.carry,stream.x15,stream.alo,stream.x22,stream.located,stream.position⟩
  simp only [sibling,width,ite_eq_right (by omega : h.toNat ≠ 0)] at room ⊢
  refine (fixedStraight pc code.1 (highX_ok s h)).reaches.bind ?_
  rintro _ ⟨pt,rfl⟩
  replace pt : At (p+3) t := pt
  have read := (fr.stored stored).heap o.compression _ small
  have fit := sibling_mask ok i (s := t) ge le width hr sm (by omega) read
  have cov2 : covers (p+3) (loadM d ++ (putS (fill fs) ++ slotS (fill fs) w (n/64))) = true := by
    rw [pos]; exact code.2
  apply (emitSM o pt cov2 dal ds hr (by omega) (by omega) ts room ptr (by omega)
    (by unfold proofBase;omega) read
    (by rw [show t.getReg .x14 = tagMask from st.x14.trans pre.2.2.2.1]; exact fit)).imp
  rintro v ⟨pv,sv,wv,keep⟩
  have sv' := st.trans sv
  refine ⟨?_,Stable.taggedK sv' pre,fr.trans ⟨sv.rest,fun z _ hi => keep z hi⟩,wv,
    fill_append fs _ (by omega) pos⟩
  rw [show p+13+2*((n%64+w)/64) = p+3+8+(2+2*((fill fs+w)/64)) by omega]
  exact pv

/-- Heights six and seven of a specialised tail. The height-6 sibling is located in the block
hole using the carried block base; height seven comes from the neighboring pair. -/
theorem pair_stageS {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) {d w1 w2 p p2 p3 q n : Nat} {h1 h2 : BitVec 6}
    (code1 : covers p (loadA d ++ (putS (n%64) ++ slotS (n%64) w1 (n/64))) = true)
    (hp2 : p2 = p+9+2*((n%64+w1)/64)) (op : atWord p2 = some .ECALL) (hp3 : p3 = p2+1)
    (code2 : covers p3 (loadT ++ (putS ((n+w1)%64) ++ slotS ((n+w1)%64) w2 ((n+w1)/64))) = true)
    (hq : q = p3+6+2*(((n+w1)%64+w2)/64))
    (dal : d%8=0) (ds : d+48 < 2048) (e1 : h1.toNat = 6)
    (ge2 : 7 ≤ h2.toNat) (le2 : h2.toNat ≤ 7)
    (width1 : levelWidth h1.toNat = 192+w1) (width2 : levelWidth h2.toNat = 192+w2)
    (hr1 : 0 < w1) (sm1 : w1 < 64) (hr2 : 0 < w2) (sm2 : w2 < 64) (hd : d = 176) (hn : n ≤ 575) :
    StageS 8 d (d+48) o r.2 (TaggedS i) (TaggedK i) p q n (n+(w1+w2))
      [sibling r.2 o i h1.toNat, sibling r.2 o i h2.toNat] := by
  intro s b anchor fs pc pre stored stream pos room extra
  subst hq
  subst hp3
  subst hp2
  obtain ⟨pre,base,x19,x4,x8,tag,kind⟩ := pre
  have il : i.val < 16777216 := i.isLt
  have iz : (s.getReg .x19).toNat = i.val := by
    rw [x19,bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨small1,live,addr⟩ := six_sibling i e1
  have ptr1 : s.getReg .x27 = bv (4311744512 + nodeOff (((LENGTH+i.val)/2^h1.toNat) ^^^ 1) - 32) := by
    rw [base.2,iz,sixPtr,addr]
  have top1 := upper_top ok i (h := h1.toNat) (by omega) (by omega)
  rw [width1] at top1
  simp only [sibling,width1,width2,ite_eq_right (by omega : h1.toNat ≠ 0),
    ite_eq_right (by omega : h2.toNat ≠ 0)] at room extra ⊢
  rw [show ∀ (x y : Nat × Digest), fs ++ [x,y] = (fs ++ [x]) ++ [y] from fun _ _ => by simp] at room extra ⊢
  let xf : Nat × Digest := (192+w1, nodes (sparse r.2) o.compression (((LENGTH+i.val)/2^h1.toNat) ^^^ 1))
  let yf : Nat × Digest := (192+w2, nodes (sparse r.2) o.compression (((LENGTH+i.val)/2^h2.toNat) ^^^ 1))
  have room_xy : Room b ((fs++[xf])++[yf]) := by
    simpa only [xf,yf] using room
  have extra_xy : fastEnd ((fs++[xf])++[yf]) + 8 ≤ b := by
    simpa only [xf,yf] using extra
  replace room := room_xy
  replace extra := extra_xy
  have hread1 := stored.heapAt o.compression _ small1 (Or.inr live)
  have hread1' : readBuffer s (4311744512 + nodeOff (((LENGTH+i.val)/2^h1.toNat) ^^^ 1) - 32 + 32) 32 =
      nodes (sparse r.2) o.compression (((LENGTH+i.val)/2^h1.toNat) ^^^ 1) := by
    simpa only [Nat.sub_add_cancel (by omega : 32 ≤ 4311744512 + nodeOff (((LENGTH+i.val)/2^h1.toNat) ^^^ 1))] using hread1
  have cov1 : covers p (loadA d ++ (putS (fill fs) ++ slotS (fill fs) w1 (n/64))) = true := by
    rw [pos]; exact code1
  refine (emitSA o pc cov1 dal (by omega) hr1 sm1 (by omega) stream room.left ptr1
    (by unfold nodeOff; omega) (by unfold proofBase nodeOff;omega)
    hread1' top1).bind ?_
  rintro v ⟨pv,⟨sv',x10⟩,wv,keep1⟩
  have pos1 : fill (fs++[xf]) = (n+w1)%64 := fill_append fs _ sm1 pos
  replace pv : At (p+9+2*((n%64+w1)/64)) v := by
    rw [show p+9+2*((n%64+w1)/64) = p+7+(2+2*((fill fs+w1)/64)) by omega]; exact pv
  have prev : TaggedK i v := Stable.taggedK sv' pre
  have frv : Frame s v := ⟨sv'.rest,fun z _ hi => keep1 z hi⟩
  have h7 : h2.toNat = 7 := by omega
  have x4v := (congrArg (fun w : Word × Word × Word × Word × Word × Word => w.1) sv'.hi).trans x4
  have x8v := (congrArg (fun w : Word × Word × Word × Word × Word × Word => w.2.2.2.1) sv'.hi).trans x8
  let e := fastEnd (fs++[xf]) - 200
  have he : e + 200 = fastEnd (fs++[xf]) := by
    dsimp [e]
    have hbase : 200 ≤ fastEnd (fs++[xf]) := by
      unfold fastEnd cursorAt proofBase
      omega
    omega
  have hd24 : d + 24 = 200 := by omega
  have h15 : v.getReg .x15 = bv e := by
    have hc := wv.x15
    have eeq : fastEnd (fs++[xf]) - (d+24) = e := by
      dsimp [e]; rw [hd24]
    rw [eeq] at hc
    exact hc
  have hs15 : v.getReg .x15 = s.getReg .x15 := by
    have hc : s.getReg .x15 = bv (fastEnd fs - d) := stream.x15
    have hxq : xf.1 / 64 = 3 := by dsimp [xf]; omega
    have fa := fastEnd_append fs [xf]
    simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at fa
    rw [hxq] at fa
    rw [h15,hc]
    congr 1
    omega
  have hslow : e+200+32 ≤ b := by
    rw [he]
    have h := extra
    rw [fastEnd_append] at h
    have hyq : yf.1 / 64 = 3 := by dsimp [yf]; omega
    simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at h
    rw [hyq] at h
    omega
  have aw200 : Window (e+200) := by rw [he]; exact room.left.fast
  refine (reload_seven ok i pv op (base.1.move sv' x10 hs15) (frv.stored stored) (sv'.x5.trans tag) prev.2.1
    (sv'.x13.trans kind) x4v x8v (sv'.x19.trans x19) h15 aw200).bind ?_
  rintro w ⟨pw,kw,h0w,h12w,read⟩
  rw [← h7] at read
  have st2 := kw.keep.save
  have gw : TaggedK i w := ⟨⟨st2.rest.x9.trans prev.1.trap,st2.x26.trans prev.1.idx⟩,
    st2.x11.trans prev.2.1,st2.rest.x17.trans prev.2.2.1,st2.rest.x14.trans prev.2.2.2.1,
    (congrArg (fun h : Word × Word × Word × Word × Word × Word => h.2.2.2.2.2) st2.rest.hi).trans prev.2.2.2.2⟩
  have width7 : 192+w2 = 238 := width2.symm.trans (by rw [h7]; rfl)
  have hw1 : w1 = 46 := by
    have hw := width1
    rw [e1] at hw
    dsimp [levelWidth] at hw
    omega
  have h12t : w.getReg .x12 = bv (fastEnd (fs++[xf])) := by
    rw [← he]; exact h12w
  have readt : GradedParent.C2.T.Rows.narrowStore (readBuffer w (fastEnd (fs++[xf])) 32) =
      nodes (sparse r.2) o.compression (((LENGTH+i.val)/2^h2.toNat) ^^^ 1) := by
    simpa only [he] using read
  have hstream : StreamsS (d+24) w b (fs++[xf]) :=
    kw.streamS wv room.left (le_of_eq he.symm) hslow
  have cov2 : covers (p+9+2*((n%64+w1)/64)+1)
      (loadT ++ (putS (fill (fs++[xf])) ++ slotS (fill (fs++[xf])) w2 ((n+w1)/64))) = true := by
    rw [pos1]; exact code2
  apply (emitST o pw cov2 (by omega) hr2 sm2 gw.2.2.2.1 (by omega) hstream room h12t readt width7).imp
  rintro z ⟨pz,sz,wz,keep2⟩
  have kwf : Frame v w := kw.frame (by simpa only [proofBase] using aw200.1)
  refine ⟨?_,Stable.taggedK sz gw,(frv.trans kwf).trans ⟨sz.rest,fun y _ hi => keep2 y hi⟩,
    (by simpa only [Nat.add_assoc] using wz),?_⟩
  · rw [show p+9+2*((n%64+w1)/64)+1+6+2*(((n+w1)%64+w2)/64) =
      p+9+2*((n%64+w1)/64)+1+4+(2+2*((fill (fs++[xf])+w2)/64)) by omega]
    exact pz
  · rw [show n+(w1+w2) = n+w1+w2 by omega]
    exact fill_append _ _ sm2 pos1

theorem retainedS6 {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) (u : Nat) (hu : u < 64) :
    StageS 8 176 224 o r.2 (TaggedS i) (TaggedK i) (tailAt u 0 0) (tailAt u 16 92) (u+192) (u+192+(46+46))
      [sibling r.2 o i 6, sibling r.2 o i 7] :=
  pair_stageS ok i (h1 := 6) (h2 := 7) (w1 := 46) (w2 := 46) (p2 := tailAt u 9 46)
    (p3 := tailAt u 10 46) (tail6_code u hu) (by unfold tailAt; omega) (tail7_call u hu)
    (by unfold tailAt; omega) (tail7_code u hu) (by unfold tailAt; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl (by decide) (by decide) (by decide) (by decide) rfl (by omega)
theorem retainedS8 {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) (u : Nat) (hu : u < 64) :
    StageS 0 224 248 o r.2 (TaggedK i) (TaggedK i) (tailAt u 16 92) (tailAt u 29 138) (u+192+(46+46)) (u+192+(46+46)+46)
      [sibling r.2 o i 8] :=
  high_stageS ok i (h := 8) (w := 46) (tail8_code u hu) (by unfold tailAt; omega)
    (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by omega)
theorem retainedS9 {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) (u : Nat) (hu : u < 64) :
    StageS 0 248 272 o r.2 (TaggedK i) (TaggedK i) (tailAt u 29 138) (tailAt u 42 181) (u+192+(46+46)+46) (u+192+(46+46)+46+43)
      [sibling r.2 o i 9] :=
  high_stageS ok i (h := 9) (w := 43) (tail9_code u hu) (by unfold tailAt; omega)
    (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by omega)
theorem retainedS10 {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) (u : Nat) (hu : u < 64) :
    StageS 0 272 296 o r.2 (TaggedK i) (TaggedK i) (tailAt u 42 181) (tailAt u 55 224) (u+192+(46+46)+46+43) (u+192+(46+46)+46+43+43)
      [sibling r.2 o i 10] :=
  high_stageS ok i (h := 10) (w := 43) (tail10_code u hu) (by unfold tailAt; omega)
    (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by omega)
theorem retainedS11 {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) (u : Nat) (hu : u < 64) :
    StageS 0 296 320 o r.2 (TaggedK i) (TaggedK i) (tailAt u 55 224) (tailAt u 68 265) (u+192+(46+46)+46+43+43) (u+192+(46+46)+46+43+43+41)
      [sibling r.2 o i 11] :=
  high_stageS ok i (h := 11) (w := 41) (tail11_code u hu) (by unfold tailAt; omega)
    (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by omega)
theorem retainedS12 {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) (u : Nat) (hu : u < 64) :
    StageS 0 320 344 o r.2 (TaggedK i) (TaggedK i) (tailAt u 68 265) (tailAt u 81 306) (u+192+(46+46)+46+43+43+41) (u+192+(46+46)+46+43+43+41+41)
      [sibling r.2 o i 12] :=
  high_stageS ok i (h := 12) (w := 41) (tail12_code u hu) (by unfold tailAt; omega)
    (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by omega)
theorem retainedS13 {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) (u : Nat) (hu : u < 64) :
    StageS 0 344 368 o r.2 (TaggedK i) (TaggedK i) (tailAt u 81 306) (tailAt u 94 345) (u+192+(46+46)+46+43+43+41+41) (u+192+(46+46)+46+43+43+41+41+39)
      [sibling r.2 o i 13] :=
  high_stageS ok i (h := 13) (w := 39) (tail13_code u hu) (by unfold tailAt; omega)
    (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by omega)
theorem retainedS14 {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) (u : Nat) (hu : u < 64) :
    StageS 0 368 392 o r.2 (TaggedK i) (TaggedK i) (tailAt u 94 345) (tailAt u 107 383) (u+192+(46+46)+46+43+43+41+41+39) (u+192+(46+46)+46+43+43+41+41+39+38)
      [sibling r.2 o i 14] :=
  high_stageS ok i (h := 14) (w := 38) (tail14_code u hu) (by unfold tailAt; omega)
    (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by omega)
/-- The nine retained heights of the tail for position `u`. -/
theorem tail_stageS {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) (u : Nat) (hu : u < 64) :
    StageS 0 176 392 o r.2 (TaggedS i) (TaggedK i) (tailAt u 0 0) (tailAt u 107 383) (u+192)
      (u+192+(46+46)+46+43+43+41+41+39+38) ([6,7,8,9,10,11,12,13,14].map (sibling r.2 o i)) :=
  StageS.join (retainedS6 ok i u hu)
    (StageS.join (retainedS8 ok i u hu) (StageS.join (retainedS9 ok i u hu)
      (StageS.join (retainedS10 ok i u hu) (StageS.join (retainedS11 ok i u hu)
        (StageS.join (retainedS12 ok i u hu) (StageS.join (retainedS13 ok i u hu)
          (retainedS14 ok i u hu) (Nat.zero_le _)) (Nat.zero_le _)) (Nat.zero_le _))
        (Nat.zero_le _)) (Nat.zero_le _)) (Nat.zero_le _))
    (by
      have e8 : (sibling r.2 o i 8).1 / 64 = 3 := by dsimp [sibling]; decide +kernel
      have e9 : (sibling r.2 o i 9).1 / 64 = 3 := by dsimp [sibling]; decide +kernel
      have e10 : (sibling r.2 o i 10).1 / 64 = 3 := by dsimp [sibling]; decide +kernel
      have e11 : (sibling r.2 o i 11).1 / 64 = 3 := by dsimp [sibling]; decide +kernel
      have e12 : (sibling r.2 o i 12).1 / 64 = 3 := by dsimp [sibling]; decide +kernel
      have e13 : (sibling r.2 o i 13).1 / 64 = 3 := by dsimp [sibling]; decide +kernel
      have e14 : (sibling r.2 o i 14).1 / 64 = 3 := by dsimp [sibling]; decide +kernel
      simp only [widths,List.map_append,List.map_cons,List.map_nil,List.sum_append,
        List.sum_cons,List.sum_nil]
      rw [e8,e9,e10,e11,e12,e13,e14]
      omega)

/-! ### The position-specialised lower fields

The dispatch on the slow position happens before height two, so the three rebuilt roots and the
cached height-five field use the static stream invariant as well. -/

theorem RowResult.streamS {s t : MachineState} {y : Nat} {d : Digest} (h : RowResult s t y d)
    (lo : 34359738368 ≤ y) {lag b seen anchor : Nat} {fs : Fields} (str : StreamsS lag (seen := seen) (anchor := anchor) s b fs) (room : Room b fs)
    (hfast : fastEnd fs ≤ y) (hslow : y+32 ≤ b) : StreamsS lag (seen := seen) (anchor := anchor) t b fs :=
  Reload.streamS (⟨h.keepR lo,fun z hz => h.2.2 z hz,h.2.1 _,h.2.1 _,h.2.1 _,h.2.1 _⟩ : Reload s t y)
    str room hfast hslow

theorem StageS.shift {k l l' : Nat} {o : Oracle} {td : TD} {P Q : MachineState → Prop}
    {p q n n' m : Nat} {more : Fields} (h : StageS k l l' o td P Q p q n n' more)
    (e : m = n) : StageS k l l' o td P Q p q m n' more := by
  intro s b anchor fs pc pre stored stream pos room extra
  subst m; exact h pc pre stored stream pos room extra

/-- A static field whose straight part already deposited the payload: only the spill, present
exactly when the slow word fills, remains. -/
theorem field_cutG (o : Oracle) {s : MachineState} {p e a b u y r n k : Nat} {top : List Instr}
    (pc : At p s) (cov : covers p (top ++ slotS u r k) = true)
    (len : top.length = n) (ok : linearOK s top)
    (st : Stable s (seq s top)) (k15 : (seq s top).getReg .x15 = bv e)
    (k22 : (seq s top).getReg .x22 = bv b)
    (k24 : (seq s top).getReg .x24 =
      s.getReg .x24 ||| (maskRemainder (s.getMem (bv (y+16))) r <<< u))
    (mem : (seq s top).mem = (storeFast s a y).mem)
    (x1 : (seq s top).getReg .x1 = maskRemainder (s.getMem (bv (y+16))) r)
    (hu : u < 64) (hr : r < 64) (bw : Window (b+8*(k+(u+r)/64)))
    (sl : s.getReg .x22 = bv b) (bl : 34359738368 ≤ b) (ks : k ≤ 9) :
    Reaches o s (fun v => At (p+n+2*((u+r)/64)) v ∧ EmittedS e s v a (b+8*k) u y r ∧
        v.getReg .x10 = (seq s top).getReg .x10 ∧ v.getReg .x2 = (seq s top).getReg .x2 ∧
        v.getReg .x27 = (seq s top).getReg .x27) := by
  by_cases lt : u + r < 64
  · have cov' : covers p top = true := by rw [slotS,if_pos lt,List.append_nil] at cov; exact cov
    have zero : (u+r)/64 = 0 := Nat.div_eq_of_lt lt
    apply (fixedStraight (o := o) pc cov' ok).reaches.imp
    rintro _ ⟨pt,rfl⟩
    rw [len] at pt
    exact ⟨by rw [zero]; exact pt,⟨k15,k22.trans sl.symm,st,fun _ => ⟨mem,k24⟩,
      fun ge => absurd lt (by omega)⟩,rfl,rfl,rfl⟩
  · have one : (u+r)/64 = 1 := by omega
    rw [covers_append,len] at cov
    have cs : covers (p+n) (spillS u k) = true := by
      have c2 := cov.2
      rw [slotS,if_neg lt] at c2
      exact c2
    have off : signExtend12 (BitVec.ofNat 12 (8*k)) = bv (8*k) := smallOff (by omega)
    let q := seq s top
    have al : (b+8*k)%8 = 0 := by simpa only [Nat.add_mul_mod_self_left] using bw.2.2
    have okS := offset8 (i := BitVec.ofNat 12 (8*k)) (x := 8*k) k22 off
      (by have := bw.2.1; omega) (by simpa only [Nat.add_mul_mod_self_left] using al) (by omega)
    have valid : linearOK q (spillS u k) := by
      simp (disch := decide) only [q,spillS,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
        execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem,okS,↓reduceIte]
      simp
    refine (fixedStraight (o := o) pc cov.1 ok).reaches.bind ?_
    rintro _ ⟨pt,rfl⟩
    rw [len] at pt
    apply (fixedStraight (o := o) pt cs valid).reaches.imp
    rintro _ ⟨pv,rfl⟩
    have stp : Protect q (q.setMem (q.getReg .x22 + signExtend12 (BitVec.ofNat 12 (8*k))) (q.getReg .x24)) :=
      store8 (x := 8*k) (i := BitVec.ofNat 12 (8*k)) k22 off
        (by have := bw.2.1; omega) (by omega) _
    have steady : Stable q (seq q (spillS u k)) :=
      ⟨stp,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have at0 : q.getReg .x22 + signExtend12 (BitVec.ofNat 12 (8*k)) = bv (b+8*k) := by
      rw [k22,off]
      exact BitVec.ofNat_add_ofNat _ _
    have sh2 : (BitVec.ofNat 6 (64-u)).toNat = 64-u := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (lt_of_lt_of_le (by omega : 64-u < 64) (by decide))
    refine ⟨by rw [one]; exact pv,⟨k15,k22.trans sl.symm,st.trans steady,
      fun lt' => absurd lt' lt,fun _ => ⟨?_,?_⟩⟩,rfl,rfl,rfl⟩
    · show (q.setMem (q.getReg .x22 + signExtend12 (BitVec.ofNat 12 (8*k))) (q.getReg .x24)).mem = _
      rw [at0,k24]
      simp only [MachineState.setMem,show q.mem = (storeFast s a y).mem from mem]
    · show q.getReg .x1 >>> (BitVec.ofNat 6 (64-u)).toNat = _
      rw [sh2,x1]

theorem topT_values {s : MachineState} {y u : Nat} (dst : s.getReg .x12 = bv y) (hu : u < 64) :
    (seq s (topT u)).mem = (storeFast s y y).mem ∧
    (seq s (topT u)).getReg .x1 = s.getMem (bv (y+16)) ∧
    (seq s (topT u)).getReg .x24 = (s.getReg .x24 ||| (s.getMem (bv (y+16)) <<< u)) := by
  have sh : (BitVec.ofNat 6 u).toNat = u := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (lt_of_lt_of_le hu (by decide))
  have a16 : bv y + signExtend12 16 = bv (y+16) := BitVec.ofNat_add_ofNat y 16
  have a24 : bv y + signExtend12 24 = bv (y+24) := BitVec.ofNat_add_ofNat y 24
  rw [storeFast_self]
  simp (disch := decide) only [seq, topT, List.foldl_cons, List.foldl_nil, execInstrBr,
    MachineState.getReg_setPC, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq,
    getReg_setMem, MachineState.getMem_setPC, MachineState.getMem_setReg, memPC, memReg,
    dst, a16, a24, sh, and_true]
  rfl

theorem topC_values {s : MachineState} {e a y d u : Nat}
    (f : s.getReg .x15 = bv e) (ha : e+d = a) (ds : d+24 < 2048) (src : s.getReg .x3 = bv y)
    (hi : a+24 < 2^64) (sep : y+32 ≤ a ∨ (a+24 ≤ y ∧ y+32 < 2^64)) (hu : u < 64) :
    (seq s (topC d u)).mem = (storeFast s a y).mem ∧
    (seq s (topC d u)).getReg .x1 = s.getMem (bv (y+16)) ∧
    (seq s (topC d u)).getReg .x24 = (s.getReg .x24 ||| (s.getMem (bv (y+16)) <<< u)) := by
  have addOff (base : Nat) (off : Nat) (h : off < 2048) :
      bv base + signExtend12 (BitVec.ofNat 12 off) = bv (base+off) := by
    rw [smallOff h]
    exact BitVec.ofNat_add_ofNat _ _
  have d8 : bv (y+8) ≠ bv a := address_ne (by omega) (by omega) (by omega)
  have d16 : bv (y+16) ≠ bv a := address_ne (by omega) (by omega) (by omega)
  have d16' : bv (y+16) ≠ bv (a+8) := address_ne (by omega) (by omega) (by omega)
  have d16'' : bv (y+16) ≠ bv (a+16) := address_ne (by omega) (by omega) (by omega)
  have d24 : bv (y+24) ≠ bv a := address_ne (by omega) (by omega) (by omega)
  have d24' : bv (y+24) ≠ bv (a+8) := address_ne (by omega) (by omega) (by omega)
  have sh : (BitVec.ofNat 6 u).toNat = u := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (lt_of_lt_of_le hu (by decide))
  have add0 (base : Nat) : bv base + signExtend12 0 = bv base := by
    simpa using addOff base 0 (by decide)
  have add8 (base : Nat) : bv base + signExtend12 8 = bv (base+8) := addOff base 8 (by decide)
  have add16 (base : Nat) : bv base + signExtend12 16 = bv (base+16) := addOff base 16 (by decide)
  have add24 (base : Nat) : bv base + signExtend12 24 = bv (base+24) := addOff base 24 (by decide)
  have s0 : bv e + signExtend12 (BitVec.ofNat 12 d) = bv a := by
    rw [addOff e d (by omega),ha]
  have s8 : bv e + signExtend12 (BitVec.ofNat 12 (d+8)) = bv (a+8) := by
    rw [addOff e (d+8) (by omega),← ha,Nat.add_assoc]
  have s16 : bv e + signExtend12 (BitVec.ofNat 12 (d+16)) = bv (a+16) := by
    rw [addOff e (d+16) (by omega),← ha,Nat.add_assoc]
  simp (disch := decide) only [seq, topC, List.foldl_cons, List.foldl_nil, execInstrBr,
    MachineState.getReg_setPC, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq,
    getReg_setMem, MachineState.getMem_setPC, MachineState.getMem_setReg, memPC, memReg,
    f, src, add0, add8, add16, add24, s0, s8, s16, sh,
    MachineState.getMem_setMem_ne d8, MachineState.getMem_setMem_ne d16,
    MachineState.getMem_setMem_ne d16', MachineState.getMem_setMem_ne d16'',
    MachineState.getMem_setMem_ne d24, MachineState.getMem_setMem_ne d24',
    storeFast, and_true]
  rfl

/-- The top-word reader of a root and its static deposit, at stream level. -/
theorem emitSR (o : Oracle) {s : MachineState} {lag b p seen anchor : Nat} {fs : Fields} {val : Digest}
    (pc : At p s) (cov : covers p (topT (fill fs) ++ slotS (fill fs) 48 (seen/64)) = true)
    (ds : lag+24 < 2048) (hs : seen ≤ 575) (h : StreamsS lag (seen := seen) (anchor := anchor) s b fs) (room : Room b (fs++[(192+48,val)]))
    (dst : s.getReg .x12 = bv (fastEnd fs)) (read : readBuffer s (fastEnd fs) 32 = val)
    (top : (GradedParent.C2.T.swapW23 val).toNat < 2^(192+48)) :
    Reaches o s (fun t => At (p+5+2*((fill fs+48)/64)) t ∧
      (Stable s t ∧ t.getReg .x2 = s.getReg .x2) ∧
      StreamsS (lag+24) (seen := seen+48) (anchor := anchor) t b (fs++[(192+48,val)]) ∧
      ∀ z : Word, z.toNat < proofBase → t.mem z = s.mem z) := by
  have aw := room.left.fast
  have bw := room.left.slow
  have low := aw.1
  have hu : fill fs < 64 := Nat.mod_lt _ (by decide)
  have space : fastEnd fs + 24 ≤ b := by
    have step := room.fits
    rw [fastEnd_append] at step
    simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at step
    omega
  have fit := top_fit (r := 48) (by decide) (by decide) aw.2.2 read top
  have vals := topT_values (s := s) (u := fill fs) dst hu
  apply (field_cutG o (n := 5) (a := fastEnd fs) (y := fastEnd fs) (r := 48) pc cov rfl
    (topT_ok (fill fs) dst aw)
    ⟨topT_frame (fill fs) dst aw,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    h.x15 h.x22 (by rw [fit]; exact vals.2.2) vals.1 (by rw [fit]; exact vals.2.1) hu (by decide) (by
      have rw := room.slow
      change Window (cursorAt b (slowBits (fs++[(192+48,val)]))) at rw
      rw [slowCursor_append fs _ (by decide),h.located] at rw
      exact ⟨by have := rw.1; have := h.alo; omega, by have := rw.2.1; omega, by simpa only [Nat.add_mul_mod_self_left] using rw.2.2⟩)
    h.x22 h.alo (by omega)).imp
  rintro t ⟨pt,e,_,r2,_⟩
  refine ⟨pt,⟨e.stable,r2⟩,?_,e.frame aw (by rw [← h.located]; exact bw)⟩
  rw [← read]
  rw [← h.located] at e
  exact extend_fieldS h (by change fastEnd fs - lag + (lag+24) = fastEnd fs + 24; omega)
    (by decide) (by decide) space (by have := bw.2.1; unfold slowEnd at *; omega) aw.2.2 e

/-- The copy of the cached node through `x3` and its static deposit, at stream level. -/
theorem emitSC (o : Oracle) {s : MachineState} {lag b p y r seen anchor : Nat} {fs : Fields} {val : Digest}
    (pc : At p s) (cov : covers p (topC lag (fill fs) ++ slotS (fill fs) r (seen/64)) = true)
    (dal : lag%8=0) (ds : lag+24 < 2048) (hr : 0 < r) (small : r < 64)
    (hs : seen ≤ 575) (h : StreamsS lag (seen := seen) (anchor := anchor) s b fs) (room : Room b (fs++[(192+r,val)])) (hy : s.getReg .x3 = bv y)
    (al : y%8=0) (sep : y+32 ≤ proofBase ∨ (fastEnd fs + 24 ≤ y ∧ y+32 ≤ 68719476736))
    (read : readBuffer s y 32 = val)
    (top : (GradedParent.C2.T.swapW23 val).toNat < 2^(192+r)) :
    Reaches o s (fun t => At (p+9+2*((fill fs+r)/64)) t ∧
      (Stable s t ∧ t.getReg .x10 = s.getReg .x10 ∧ t.getReg .x27 = s.getReg .x27) ∧
      StreamsS (lag+24) (seen := seen+r) (anchor := anchor) t b (fs++[(192+r,val)]) ∧
      ∀ z : Word, z.toNat < proofBase → t.mem z = s.mem z) := by
  have aw := room.left.fast
  have bw := room.left.slow
  have low := aw.1
  have hu : fill fs < 64 := Nat.mod_lt _ (by decide)
  have back : fastEnd fs - lag + lag = fastEnd fs := Nat.sub_add_cancel (by omega)
  have space : fastEnd fs + 24 ≤ b := by
    have step := room.fits
    rw [fastEnd_append] at step
    simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at step
    omega
  have aw' : Window (fastEnd fs - lag + lag) := by rw [back]; exact aw
  have fit := top_fit hr small al read top
  have vals := topC_values (d := lag) (u := fill fs) h.x15 back ds hy (by have := aw.2.1; omega)
    (by
      rcases sep with h|h
      · exact Or.inl (h.trans aw.1)
      · exact Or.inr ⟨h.1,by omega⟩) hu
  apply (field_cutG o (n := 9) (a := fastEnd fs) (y := y) pc cov rfl
    (topC_ok (fill fs) h.x15 hy aw' dal ds ⟨by unfold proofBase at sep;omega,al⟩)
    ⟨topC_frame (fill fs) h.x15 aw' ds,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    h.x15 h.x22 (by rw [fit]; exact vals.2.2) vals.1 (by rw [fit]; exact vals.2.1) hu small (by
      have rw := room.slow
      change Window (cursorAt b (slowBits (fs++[(192+r,val)]))) at rw
      rw [slowCursor_append fs _ small,h.located] at rw
      exact ⟨by have := rw.1; have := h.alo; omega, by have := rw.2.1; omega, by simpa only [Nat.add_mul_mod_self_left] using rw.2.2⟩)
    h.x22 h.alo (by omega)).imp
  rintro t ⟨pt,e,r10,_,r27⟩
  refine ⟨pt,⟨e.stable,r10,r27⟩,?_,e.frame aw (by rw [← h.located]; exact bw)⟩
  rw [← read]
  rw [← h.located] at e
  exact extend_fieldS h (by change fastEnd fs - lag + (lag+24) = fastEnd fs + 24; omega) hr small
    space (by have := bw.2.1; unfold slowEnd at *; omega) al e

/-- A rebuilt root of a specialised suffix: compress the children at `x` into the slot at the
fast end, then append the field with a static deposit. `x2` is kept. -/
theorem root_emitS (o : Oracle) (td : TD) {s : MachineState} {lag b p x j seen anchor : Nat} {fs : Fields}
    (pc : At p s) (c1 : covers p (slotA lag) = true) (op : atWord (p+1) = some .ECALL)
    (tr : atWord (p+2) = some (.SH .x12 .x0 22))
    (c2 : covers (p+3) (topT (fill fs) ++ slotS (fill fs) 48 (seen/64)) = true) (ds : lag+24 < 2048)
    (hs : seen ≤ 575) (h : StreamsS lag (seen := seen) (anchor := anchor) s b fs) (inp : RootIn x s)
    (room : Room b (fs++[(192+48,nodes (sparse td) o.compression j)]))
    (extra : fastEnd fs + 32 ≤ b) (lo : 524288 ≤ j) (hi : j < LENGTH/2)
    (left : readBuffer s x 32 = nodes (sparse td) o.compression (2*j))
    (right : readBuffer s (x+32) 32 = nodes (sparse td) o.compression (2*j+1))
    (top : (GradedParent.C2.T.swapW23 (nodes (sparse td) o.compression j)).toNat < 2^(192+48)) :
    Reaches o s (fun t => At (p+8+2*((fill fs+48)/64)) t ∧ Keep s t ∧
      t.getReg .x2 = s.getReg .x2 ∧
      StreamsS (lag+24) (seen := seen+48) (anchor := anchor) t b (fs++[(192+48,nodes (sparse td) o.compression j)]) ∧
      ∀ z : Word, z.toNat < proofBase → t.mem z = s.mem z) := by
  have aw := room.left.fast
  have low := aw.1
  have back : fastEnd fs - lag + lag = fastEnd fs := Nat.sub_add_cancel (by omega)
  have ok1 : linearOK s (slotA lag) := by
    simp only [slotA,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  refine (fixedStraight pc c1 ok1).reaches.bind ?_
  rintro t1 ⟨pt1,rfl⟩
  have y12 : (seq s (slotA lag)).getReg .x12 = bv (fastEnd fs) := by
    have v := slot_value (d := lag) h.x15 (by omega)
    rw [back] at v
    exact v
  have inp1 : RootIn x (seq s (slotA lag)) := ⟨inp.tag,inp.src,inp.bytes,inp.kind,inp.xa,inp.xb⟩
  have pt1' : At (p+1) (seq s (slotA lag)) := by simpa [slotA] using pt1
  refine (root_node o td (p := p+1) pt1' op tr inp1 y12 aw.2.2 (by have := aw.2.1; omega) lo hi
    left right).reaches.bind ?_
  rintro t2 ⟨pt2,rr⟩
  have h1 : StreamsS lag (seen := seen) (anchor := anchor) (seq s (slotA lag)) b fs := ⟨h.fast,h.slow,h.carry,h.x15,h.alo,h.x22,h.located,h.position⟩
  have h2 : StreamsS lag (seen := seen) (anchor := anchor) t2 b fs := rr.streamS (by omega) h1 room.left (le_refl _) extra
  have dst2 : t2.getReg .x12 = bv (fastEnd fs) := (rr.2.1 _).trans y12
  refine (emitSR o (p := p+3) (by simpa using pt2) c2 ds (by omega) h2 room dst2 rr.1 top).imp ?_
  rintro v ⟨pv,⟨sv,v2⟩,wv,mv⟩
  refine ⟨?_,(keep_slotA s lag).trans ((rr.keepR (by omega)).trans sv.keepR),
    v2.trans (rr.2.1 _),wv,fun z hz => (mv z hz).trans (rr.low (by omega) z hz)⟩
  rw [show p+8+2*((fill fs+48)/64) = p+3+5+2*((fill fs+48)/64) by omega]
  exact pv

/-- Before a root of the suffix for position `u`: the two children sit at `x10`. -/
def PreU (td : TD) (o : Oracle) (i : Index) (u j : Nat) (s : MachineState) : Prop :=
  (PreRoot td o i 1792 (l4 i) j s ∧ Consts s) ∧ BaseU u s
/-- Between the roots of the suffix for position `u`. -/
def LoweredU (td : TD) (o : Oracle) (i : Index) (u : Nat) (s : MachineState) : Prop :=
  (Lowered td o i 1792 (l4 i) s ∧ Consts s) ∧ BaseU u s

theorem root_stageS (o : Oracle) (td : TD) (i : Index) {u p q n d h : Nat}
    (c1 : covers p (slotA d) = true) (op : atWord (p+1) = some .ECALL)
    (tr : atWord (p+2) = some (.SH .x12 .x0 22))
    (c2 : covers (p+3) (topT (n%64) ++ slotS (n%64) 48 (n/64)) = true)
    (hq : q = p+8+2*((n%64+48)/64)) (ds : d+24 < 2048) (lo : 2 ≤ h) (hi : h ≤ 5) (hn : n ≤ 575)
    (j : 524288 ≤ ((LENGTH+i.val)/2^h) ^^^ 1 ∧ ((LENGTH+i.val)/2^h) ^^^ 1 < LENGTH/2) :
    StageS 8 d (d+24) o td (PreU td o i u (((LENGTH+i.val)/2^h) ^^^ 1)) (LoweredU td o i u)
      p q n (n+48) [sibling td o i h] := by
  intro s b anchor fs pc pre stored stream pos room extra
  subst hq
  obtain ⟨⟨⟨L,x,hx,row,xa,xb⟩,k⟩,base⟩ := pre
  rw [sibling_root td o i lo hi] at room extra ⊢
  have f := extra
  rw [fastEnd_append] at f
  simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at f
  have left1 : readBuffer s x 32 = nodes (sparse td) o.compression (2*(((LENGTH+i.val)/2^h) ^^^ 1)) := by
    simpa using row 0 (by norm_num)
  have right1 : readBuffer s (x+32) 32 =
      nodes (sparse td) o.compression (2*(((LENGTH+i.val)/2^h) ^^^ 1)+1) := by
    simpa using row 1 (by norm_num)
  have c2' : covers (p+3) (topT (fill fs) ++ slotS (fill fs) 48 (n/64)) = true := by
    rw [pos]; exact c2
  apply (root_emitS o td pc c1 op tr c2' ds (by omega) stream ⟨L.low.tag,hx,L.low.bytes,L.low.kind,xa,xb⟩
    room (by omega) j.1 j.2 left1 right1 (local_top o td i lo hi)).imp
  rintro t ⟨pt,kt,t2,wt,mt⟩
  rw [pos] at pt
  exact ⟨pt,⟨⟨L.move kt mt,k.move kt.save.rest⟩,t2.trans base⟩,
    ⟨kt.save.rest,fun z _ hz => mt z hz⟩,wt,fill_append fs _ (by decide) pos⟩

theorem set_stageS (o : Oracle) (td : TD) (i : Index) {u lag p q n c j : Nat}
    (cov : covers p (setX c) = true) (hq : q = p+1) (cs : c%8=0) (cb : 0+c+64 ≤ 8192)
    (cl : c < 2048) (m : (0+c,2*j,2) ∈ l4 i) :
    StageS 0 lag lag o td (LoweredU td o i u) (PreU td o i u j) p q n n [] := by
  intro s b anchor fs pc pre stored stream pos room _
  subst hq
  obtain ⟨⟨L,k⟩,base⟩ := pre
  rw [List.append_nil]
  have ok : linearOK s (setX c) := by
    simp only [setX,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have st : Stable s (seq s (setX c)) :=
    ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have keep : ∀ z : Word, z.toNat < proofBase → (seq s (setX c)).mem z = s.mem z := fun _ _ => rfl
  have x10 : (seq s (setX c)).getReg .x10 = bv (0+c) := by
    change s.getReg .x0 + signExtend12 (BitVec.ofNat 12 c) = _
    rw [L.low.base,smallOff cl]; exact BitVec.ofNat_add_ofNat _ _
  have L' := L.move st.keepR keep
  obtain ⟨row,_,_⟩ := L'.rows _ m
  apply (fixedStraight pc cov ok).reaches.imp
  rintro _ ⟨pt,rfl⟩
  exact ⟨by simpa [setX] using pt,⟨⟨⟨L',_,x10,row,by omega,cb⟩,k.move st.rest⟩,base⟩,
    ⟨st.rest,fun _ _ _ => rfl⟩,⟨stream.fast,stream.slow,stream.carry,stream.x15,stream.alo,stream.x22,stream.located,stream.position⟩,pos⟩

theorem route_read (q : Nat) (s : MachineState) (a n : Nat) :
    readBuffer (sevenRoute q s) a n = readBuffer s a n := rfl

/-- The cached height-five field of the suffix for position `u`: the cache dispatch, the arm
with its hash, the return through `x2` and the static writer. -/
theorem cached_emitS (o : Oracle) (td : TD) (i : Index) {s : MachineState} {b u seen anchor : Nat} {fs : Fields}
    (p : Nat) (hu : u < 64) (pc : At p s) (code : covers p cacheCode = true)
    (jump : atWord (p+6) = some (.JALR .x0 .x1 0)) (low : Low s) (k : Consts s) (pick : Chosen i s)
    (base : BaseU u s) (stored : Stored td s) (hint : CachedPath td o i)
    (seeq : seen = u+144) (stream : StreamsS 152 (seen := seen) (anchor := anchor) s b fs) (pos : fill fs = (u+144)%64)
    (room : Room b (fs++[(192+48,nodes (sparse td) o.compression (((LENGTH+i.val)/2^5) ^^^ 1))]))
    (ahead : fastEnd fs + 80 ≤ b) :
    Reaches o s (fun t => At (tagAt u) t ∧ Keep s t ∧ Frame s t ∧ CachedCursors t ∧
      StreamsS 176 (seen := seen+48) (anchor := anchor) t b (fs++[(192+48,nodes (sparse td) o.compression (((LENGTH+i.val)/2^5) ^^^ 1))])) := by
  let g := i.val/64
  have hi : i.val < 16777216 := i.isLt
  have gl : g < 262144 := by unfold g; omega
  have ix : (s.getReg .x19).toNat = i.val := by
    rw [pick.idx,bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have aw := room.left.fast
  have alo := aw.1
  have ahi := aw.2.1
  have aal := aw.2.2
  have bhi : b + 40 ≤ 68719476736 := by
    have h := room.left.hi
    unfold slowEnd cursorAt at h
    omega
  have h15 : s.getReg .x15 = bv (fastEnd fs - 152) := stream.x15
  have args := cache_regs low k h15
  dsimp only at args
  rw [ix] at args
  refine (cache_fixed o pc code jump k.x4).reaches.bind ?_
  rintro _ rfl
  let t := cacheState s
  have pt : At (armHash i.val) t := by
    have h := cache_at s
    rw [ix] at h
    exact h
  have row : Row (twins g) (fastEnd fs - 152 + 200) (t.getReg .x6).toNat t :=
    row_any _ _ low.tag args.1 low.bytes args.2.1 low.kind
  have st : Stored td t := stored
  have l := st.hint (twins g) (by unfold twins; omega) (by unfold twins; omega) (by unfold twins; omega)
  have r := st.hint (twins g+32) (by unfold twins; omega) (by unfold twins; omega) (by unfold twins; omega)
  have len : LENGTH = 16777216 := rfl
  refine (compress_cutWide o pt (arm_hash _) row (by unfold twins;omega) (by omega)
    (by unfold twins;omega) (by omega)).reaches.bind ?_
  rintro v1 ⟨pv1,res1⟩
  rw [l.trans hint.1,r.trans hint.2.1] at res1
  refine (trim_cutP o pv1 (arm_sh _) ((res1.2.1 _).trans row.dst) (by omega) (by omega) res1).reaches.bind ?_
  rintro v0 ⟨pv0,res0⟩
  have res : RowResult t v0 (fastEnd fs - 152 + 200) (nodes (sparse td) o.compression (rebuilt g)) := by
    rw [rebuild_node o td (rebuilt g) (by unfold rebuilt;omega) (by unfold rebuilt;omega),
      if_pos (show rebuilt g < LENGTH/2 by unfold rebuilt;omega),projected,
      if_neg (show ¬ ((1:Nat) = 0) by decide)]
    exact res0
  have same : SameRegs t v0 := ⟨fun x lo hi => res.2.2 x (Or.inl (by omega)),res.2.1⟩
  have e19 : (v0.getReg .x19).toNat = i.val := (congrArg BitVec.toNat (same.reg .x19)).trans ix
  have pv1' : At (armHash (v0.getReg .x19).toNat + 2) v0 := by rw [e19]; exact pv0
  have x2v : v0.getReg .x2 = (bv u <<< (10:Nat)) + 92160#64 := (same.reg .x2).trans base
  refine (cache_fixed_walk o (arm_tail hu pv1' x2v)).reaches.bind ?_
  rintro _ rfl
  let v := sevenRoute (contAt u) v0
  have pv : At (contAt u) v := sevenRoute_at _ (by unfold contAt; omega) v0
  have kr : Keep v0 v :=
    ⟨⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,rfl⟩
  have keep := ((cache_keep s).trans same.keepR).trans kr
  have fr : Frame s v :=
    ⟨keep.save.rest,fun x lo hi => res.2.2 x (Or.inl (by unfold proofBase at hi; omega))⟩
  have val : readBuffer v (chosenAt (fastEnd fs - 152 + 200) i.val) 32 = nodes (sparse td) o.compression (((LENGTH+i.val)/2^5) ^^^ 1) := by
    rw [cached_target,chosenAt]; split
    · exact (route_read _ v0 _ _).trans res.1
    · exact ((fr.stored stored).hint (spare g) (by unfold spare; omega) (by unfold spare; omega)
        (by unfold spare; omega)).trans hint.2.2
  have r15 : v.getReg .x15 = s.getReg .x15 := same.reg .x15
  have r22 : v.getReg .x22 = s.getReg .x22 := same.reg .x22
  have r2 : v.getReg .x2 = s.getReg .x2 := same.reg .x2
  have r24 : v.getReg .x24 = s.getReg .x24 := same.reg .x24
  have r3 : v.getReg .x3 = t.getReg .x3 := same.reg .x3
  have rl : Reload s v (fastEnd fs - 152 + 200) := ⟨keep,fun z hz => res.2.2 z hz,r2,r15,r22,r24⟩
  have moved : StreamsS 152 v b fs := rl.streamS stream room.left (by omega) (by omega)
  have sep : chosenAt (fastEnd fs - 152 + 200) i.val + 32 ≤ proofBase ∨
      (fastEnd fs + 24 ≤ chosenAt (fastEnd fs - 152 + 200) i.val ∧ chosenAt (fastEnd fs - 152 + 200) i.val + 32 ≤ 68719476736) := by
    unfold chosenAt
    by_cases c : i.val/32%2 = i.val/64%2
    · rw [if_pos c]; exact Or.inr ⟨by omega,by omega⟩
    · rw [if_neg c]; exact Or.inl (by unfold spare proofBase; omega)
  have fa := fastEnd_append fs [(192+48,nodes (sparse td) o.compression (((LENGTH+i.val)/2^5) ^^^ 1))]
  simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at fa
  have cov : covers (contAt u) (topC 152 (fill fs) ++ slotS (fill fs) 48 (seen/64)) = true := by
    rw [pos,seeq]; exact cont_code u hu
  apply (emitSC o (p := contAt u) pv cov (by decide) (by decide) (by decide) (by decide)
    (by omega) moved room (r3.trans args.2.2)
    (by unfold chosenAt spare;split <;> omega) sep
    val (local_top o td i (h := 5) (by decide) (by decide))).imp
  rintro z ⟨pz,⟨kz,k10,k27⟩,wz,mz⟩
  have x15z : z.getReg .x15 = v.getReg .x15 := by
    have a1 : z.getReg .x15 = bv (fastEnd (fs++[(192+48,nodes (sparse td) o.compression (((LENGTH+i.val)/2^5) ^^^ 1))]) - (152+24)) := wz.x15
    rw [a1,r15,h15]
    congr 1
    omega
  rw [pos] at pz
  refine ⟨?_,keep.trans kz.keepR,fr.trans ⟨kz.rest,fun x _ h => mz x h⟩,
    cached_cursors low k same kz k10 k27 x15z,wz⟩
  rw [show tagAt u = contAt u + 9 + 2*(((u+144)%64+48)/64) by unfold tagAt contAt; omega]
  exact pz

theorem cached_stageS (o : Oracle) (td : TD) (i : Index) {u n : Nat} (hu : u < 64)
    (hn : n = u+144) (hint : CachedPath td o i) :
    StageS 56 152 176 o td (LoweredU td o i u)
      (fun s => ((Chosen i s ∧ s.getReg .x11 = 64 ∧ s.getReg .x13 = 0) ∧ Consts s) ∧ CachedCursors s)
      (suffAt u 26 144) (tagAt u) n (n+48) [sibling td o i 5] := by
  intro s b anchor fs pc pre stored stream pos room extra
  obtain ⟨⟨L,k⟩,base⟩ := pre
  rw [sibling_root td o i (h := 5) (by decide) (by decide)] at room extra ⊢
  have f := extra
  rw [fastEnd_append] at f
  simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at f
  apply (cached_emitS o td i _ hu pc (suffC_code u hu) (suffC_jump u hu) L.low k L.pick base
    stored hint hn stream (by simpa only [hn] using pos) room (by omega)).imp
  rintro v ⟨pv,kv,fv,cc,wv⟩
  exact ⟨pv,⟨⟨⟨⟨L.pick.env.move fv.rest kv.save.x19,kv.save.x19.trans L.pick.idx⟩,
    (L.low.keep kv).bytes,(L.low.keep kv).kind⟩,k.move fv.rest⟩,cc⟩,fv,wv,
    fill_append fs _ (by decide) pos⟩

theorem tag_stageS {lag : Nat} (o : Oracle) (td : TD) (i : Index) {u n : Nat} (hu : u < 64) :
    StageS 0 lag lag o td
      (fun s => ((Chosen i s ∧ s.getReg .x11 = 64 ∧ s.getReg .x13 = 0) ∧ Consts s) ∧ CachedCursors s)
      (TaggedS i) (tagAt u) (tailAt u 0 0) n n [] := by
  intro s b anchor fs pc pre _ stream pos _ _
  have ok : linearOK s tagPathC := by
    simp only [tagPathC,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  apply (fixedStraight pc (tag_code u hu) ok).reaches.imp
  rintro _ ⟨p,rfl⟩
  rw [List.append_nil]
  obtain ⟨⟨pre,k⟩,base⟩ := pre
  refine ⟨?_,⟨⟨⟨pre.1.env.trap,?_⟩,pre.2.1,k.1,k.2.1,k.x7⟩,base,pre.1.idx,k.x4,k.x8,pre.1.env.tag,pre.2.2⟩,
    ⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,fun _ _ _ => rfl⟩,
    ⟨stream.fast,stream.slow,stream.carry,stream.x15,stream.alo,stream.x22,stream.located,stream.position⟩,pos⟩
  · rw [show tailAt u 0 0 = tagAt u + 1 by unfold tailAt tagAt; omega]; exact p
  · change s.getReg .x30 + s.getReg .x19 = _
    rw [k.x30, pre.1.idx]; exact BitVec.ofNat_add_ofNat _ _

/-- The whole suffix for position `u`: heights two to fourteen. -/
theorem suffix_stageS {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) (u : Nat) (hu : u < 64) :
    StageS 0 80 392 o r.2 (PreU r.2 o i u (((LENGTH+i.val)/2^2) ^^^ 1)) (TaggedK i)
      (suffAt u 0 0) (tailAt u 107 383) u (u+192+(46+46)+46+43+43+41+41+39+38)
      ([2,3,4,5,6,7,8,9,10,11,12,13,14].map (sibling r.2 o i)) := by
  have len : LENGTH = 16777216 := rfl
  intro s b anchor fs pc pre stored stream pos room extra
  exact
    (StageS.join (l := [sibling r.2 o i 2]) (r := ([3,4,5,6,7,8,9,10,11,12,13,14].map (sibling r.2 o i)))
      (root_stageS o r.2 i (u := u) (p := suffAt u 0 0) (q := suffAt u 8 48) (n := u)
        (d := 80) (h := 2) (suff1_slot u hu) (suff1_call u hu) (suff1_trim u hu) (suff1_top u hu)
        (by unfold suffAt; omega) (by decide) (by decide) (by decide) (by omega)
        (by have := tgt2 i; omega))
    (StageS.join (l := []) (r := ([3,4,5,6,7,8,9,10,11,12,13,14].map (sibling r.2 o i)))
      (set_stageS o r.2 i (u := u) (p := suffAt u 8 48) (q := suffAt u 9 48) (n := u+48)
        (c := 1536) (j := ((LENGTH+i.val)/2^3) ^^^ 1) (suff2_set u hu) (by unfold suffAt; omega)
        (by decide) (by decide) (by decide) (by simp [l4,l3,T]))
    (StageS.join (l := [sibling r.2 o i 3]) (r := ([4,5,6,7,8,9,10,11,12,13,14].map (sibling r.2 o i)))
      (root_stageS o r.2 i (u := u) (p := suffAt u 9 48) (q := suffAt u 17 96) (n := u+48)
        (d := 104) (h := 3) (suff2_slot u hu) (suff2_call u hu) (suff2_trim u hu) (suff2_top u hu)
        (by unfold suffAt; omega) (by decide) (by decide) (by decide) (by omega)
        (by have := tgt3 i; omega))
    (StageS.join (l := []) (r := ([4,5,6,7,8,9,10,11,12,13,14].map (sibling r.2 o i)))
      (set_stageS o r.2 i (u := u) (p := suffAt u 17 96) (q := suffAt u 18 96) (n := u+48+48)
        (c := 1728) (j := ((LENGTH+i.val)/2^4) ^^^ 1) (suff3_set u hu) (by unfold suffAt; omega)
        (by decide) (by decide) (by decide) (by simp [l4,T]))
    (StageS.join (l := [sibling r.2 o i 4]) (r := ([5,6,7,8,9,10,11,12,13,14].map (sibling r.2 o i)))
      (root_stageS o r.2 i (u := u) (p := suffAt u 18 96) (q := suffAt u 26 144) (n := u+48+48)
        (d := 128) (h := 4) (suff3_slot u hu) (suff3_call u hu) (suff3_trim u hu)
        (by rw [show (u+48+48)%64 = (u+96)%64 by omega]; exact suff3_top u hu)
        (by unfold suffAt; omega) (by decide) (by decide) (by decide) (by omega)
        (by have := tgt4 i; omega))
    (StageS.join (l := [sibling r.2 o i 5]) (r := ([6,7,8,9,10,11,12,13,14].map (sibling r.2 o i)))
      (cached_stageS o r.2 i (u := u) (n := u+48+48+48) hu (by omega) (cached_path ok i))
    (StageS.join (l := []) (r := ([6,7,8,9,10,11,12,13,14].map (sibling r.2 o i)))
      (tag_stageS (lag := 176) o r.2 i (u := u) (n := u+48+48+48+48) hu)
      (StageS.shift (m := u+48+48+48+48) (tail_stageS ok i u hu) (by omega))
      (Nat.zero_le _))
      (Nat.le_add_right_of_le (sibling_wide56 r.2 o i [9,10,11,12,13,14] 6 7 8)))
      (Nat.le_add_right_of_le (sibling_wide r.2 o i [6,7,8,9,10,11,12,13,14] 5)))
      (Nat.zero_le _))
      (Nat.le_add_right_of_le (sibling_wide r.2 o i [5,6,7,8,9,10,11,12,13,14] 4)))
      (Nat.zero_le _))
      (Nat.le_add_right_of_le (sibling_wide r.2 o i [4,5,6,7,8,9,10,11,12,13,14] 3)))
      pc pre stored stream pos room extra

/-- Everything after the level-one variant: the dispatch on the slow position, the suffix for
that position and the closing position constant. -/
theorem suffix_pathK {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) :
    Stage 80 392 o r.2
      (fun s => PreRoot r.2 o i 1792 (l4 i) (((LENGTH+i.val)/2^2) ^^^ 1) s ∧ Consts s)
      (TaggedK i) (postAt (i.val%32)) 3422
      ([2,3,4,5,6,7,8,9,10,11,12,13,14].map (sibling r.2 o i)) := by
  intro s b fs pc pre stored stream room
  have hu : fill fs < 64 := Nat.mod_lt _ (by decide)
  have hr := rlt i
  obtain ⟨⟨L,x,hx,row,xa,xb⟩,k⟩ := pre
  have x2 : (seq s selU).getReg .x2 = (bv (fill fs) <<< (10:Nat)) + 92160#64 := by
    change (s.getReg .x23 <<< (10:Nat)) + s.getReg .x4 = _
    rw [stream.cursor.used,k.x4]
  obtain ⟨w,step,hw⟩ := selU_step (seq s selU) (fill fs) hu x2
  let v := (seq s selU).setPC w
  have disp : Reaches o s (· = v) := by
    refine (fixedStraight (o := o) pc (selU_code _ hr) (selU_ok s)).reaches.bind ?_
    rintro _ ⟨pq,rfl⟩
    exact (fixedOrd (o := o) pq (selU_jump _ hr) (by simp) step).reaches
  refine disp.bind ?_
  rintro _ rfl
  have pv : At (suffAt (fill fs) 0 0) v := by
    rw [show suffAt (fill fs) 0 0 = 22240+256*fill fs by unfold suffAt; omega]; exact hw
  have kv : Keep s v :=
    ⟨⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,rfl⟩
  have frv : Frame s v := ⟨kv.save.rest,fun _ _ _ => rfl⟩
  have gv : PreU r.2 o i (fill fs) (((LENGTH+i.val)/2^2) ^^^ 1) v :=
    ⟨⟨⟨L.move kv (fun _ _ => rfl),x,hx,row,xa,xb⟩,k.move kv.save.rest⟩,x2⟩
  have wv : StreamsS 80 v b fs := (StreamsS.ofL (fill fs) rfl (by have := room.left.slow.1; simpa using this) stream).move rfl rfl rfl rfl
  refine (suffix_stageS ok i (fill fs) hu pv gv (frv.stored stored) wv
    (Nat.mod_eq_of_lt hu).symm room (by have := room.fits; omega)).bind ?_
  rintro z ⟨pz,gz,frz,wz,posz⟩
  let y := execInstrBr z (ptrS (fill fs))
  refine (fixedOrd (o := o) pz (tailPtr_code (fill fs) hu) (by simp [ptrS]) (t := y) rfl).reaches.bind ?_
  rintro _ rfl
  have py : At (tailAt (fill fs) 108 383) y := by
    have nx : At (tailAt (fill fs) 107 383 + 1) y := pc_next pz (by unfold tailAt; omega)
    rw [show tailAt (fill fs) 108 383 = tailAt (fill fs) 107 383 + 1 by unfold tailAt; omega]
    exact nx
  let y2 := execInstrBr y (endS (fill fs))
  refine (fixedOrd (o := o) py (tailEnd_code (fill fs) hu) (by simp) (t := y2) rfl).reaches.bind ?_
  rintro _ rfl
  have py2 : At (tailAt (fill fs) 109 383) y2 := by
    have nx : At (tailAt (fill fs) 108 383 + 1) y2 := pc_next py (by unfold tailAt; omega)
    rw [show tailAt (fill fs) 109 383 = tailAt (fill fs) 108 383 + 1 by unfold tailAt; omega]
    exact nx
  apply (fixedJumpB o py2 (tailEnd_jump (fill fs) hu) (tailEnd_destB (fill fs) hu)).reaches.imp
  rintro f ⟨pe,hf⟩
  have sy : Stable z y := ptrS_stable z (fill fs)
  have sy2 : Stable z y2 := sy.trans (endS_stable y (fill fs))
  have sf : Stable y2 f := by
    rw [hf]; exact ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have stf : Stable z f := sy2.trans sf
  have memf : f.mem = z.mem := by rw [hf]; rfl
  have x24f : f.getReg .x24 = z.getReg .x24 := by rw [hf]; rfl
  have x15f : f.getReg .x15 = z.getReg .x15 := by rw [hf]; rfl
  have x22y : y.getReg .x22 = bv (cursorAt b (slowBits fs)+8*((fill fs+575)/64)) := by
    change z.getReg .x22 + signExtend12 (BitVec.ofNat 12 (8*((fill fs+575)/64))) = bv _
    rw [wz.x22,smallOff (by omega)]
    exact BitVec.ofNat_add_ofNat _ _
  have x22f : f.getReg .x22 = bv (cursorAt b (slowBits (fs ++ [2,3,4,5,6,7,8,9,10,11,12,13,14].map (sibling r.2 o i)))) := by
    rw [hf]
    have loc := wz.located
    have pos : fill fs + 192 + (46+46)+46+43+43+41+41+39+38 = fill fs+575 := by omega
    rw [pos] at loc
    exact x22y.trans (congrArg bv (by omega))
  have x23f : f.getReg .x23 =
      bv (fill (fs ++ [2,3,4,5,6,7,8,9,10,11,12,13,14].map (sibling r.2 o i))) := by
    rw [posz,hf]
    exact (endS_x23 y (fill fs)).trans (congrArg bv (by omega))
  have wf : StreamsL 392 f b (fs ++ [2,3,4,5,6,7,8,9,10,11,12,13,14].map (sibling r.2 o i)) := by
    refine ⟨wz.fast.move (fun x _ _ => ?_),wz.slow.move (fun x _ _ => ?_),
      by rw [x24f]; exact wz.carry,x15f.trans wz.x15,x22f,x23f⟩
    · unfold wordAt MachineState.getMem; rw [memf]
    · unfold wordAt MachineState.getMem; rw [memf]
  exact ⟨pe,Stable.taggedK stf gz,
    frv.trans (frz.trans ⟨stf.rest,fun x _ _ => by rw [memf]⟩),
    wf.fast,wf.slow,wf.carry,wf.cursor.fast,wf.cursor.slow,wf.cursor.used⟩

end C20B
