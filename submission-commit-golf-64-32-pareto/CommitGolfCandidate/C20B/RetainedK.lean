import CommitGolfCandidate.C20B.CachedPath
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
set_option maxHeartbeats 1200000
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

Inside a tail the position register `x23` is stale: the code knows the slow position as a
constant. The stream invariant below drops `x23`; a ghost state that sets it to the true
position transfers the generic writer lemma. -/

def withPos (u : Nat) (s : MachineState) : MachineState := s.setReg .x23 (bv u)

theorem ghost_reg (u : Nat) (s : MachineState) {r : Reg} (h : Reg.x23 ≠ r) :
    (withPos u s).getReg r = s.getReg r :=
  MachineState.getReg_setReg_ne s .x23 r _ h

theorem ghost_hi (u : Nat) (s : MachineState) : Hi (withPos u s) = Hi s := by
  unfold Hi
  rw [ghost_reg u s (r := .x4) (by decide),ghost_reg u s (r := .x29) (by decide),
    ghost_reg u s (r := .x31) (by decide),ghost_reg u s (r := .x8) (by decide),
    ghost_reg u s (r := .x30) (by decide),ghost_reg u s (r := .x7) (by decide)]

theorem ghost_x23 (u : Nat) (s : MachineState) : (withPos u s).getReg .x23 = bv u :=
  MachineState.getReg_setReg_eq (by decide)

theorem ghost_stable {s v : MachineState} (u u' : Nat) (h : Stable s v) :
    Stable (withPos u s) (withPos u' v) :=
  ⟨h.frame,
   ((ghost_reg u' v (by decide)).trans h.x5).trans (ghost_reg u s (by decide)).symm,
   ((ghost_reg u' v (by decide)).trans h.x9).trans (ghost_reg u s (by decide)).symm,
   ((ghost_reg u' v (by decide)).trans h.x11).trans (ghost_reg u s (by decide)).symm,
   ((ghost_reg u' v (by decide)).trans h.x12).trans (ghost_reg u s (by decide)).symm,
   ((ghost_reg u' v (by decide)).trans h.x13).trans (ghost_reg u s (by decide)).symm,
   ((ghost_reg u' v (by decide)).trans h.x14).trans (ghost_reg u s (by decide)).symm,
   ((ghost_reg u' v (by decide)).trans h.x16).trans (ghost_reg u s (by decide)).symm,
   ((ghost_reg u' v (by decide)).trans h.x17).trans (ghost_reg u s (by decide)).symm,
   ((ghost_reg u' v (by decide)).trans h.x18).trans (ghost_reg u s (by decide)).symm,
   ((ghost_reg u' v (by decide)).trans h.x19).trans (ghost_reg u s (by decide)).symm,
   ((ghost_reg u' v (by decide)).trans h.x20).trans (ghost_reg u s (by decide)).symm,
   ((ghost_reg u' v (by decide)).trans h.x21).trans (ghost_reg u s (by decide)).symm,
   ((ghost_reg u' v (by decide)).trans h.x25).trans (ghost_reg u s (by decide)).symm,
   ((ghost_reg u' v (by decide)).trans h.x26).trans (ghost_reg u s (by decide)).symm,
   ((ghost_reg u' v (by decide)).trans h.x28).trans (ghost_reg u s (by decide)).symm,
   ((ghost_hi u' v).trans h.hi).trans (ghost_hi u s).symm⟩

/-- The stream invariant of a specialised tail: the position register is not maintained. -/
structure StreamsS (lag : Nat) (s : MachineState) (base : Nat) (fs : Fields) : Prop where
  fast : Written s proofBase (fastBits fs)
  slow : Written s base (slowBits fs)
  carry : WordBits (s.getReg .x24) (remainder (slowBits fs))
  x15 : s.getReg .x15 = bv (cursorAt proofBase (fastBits fs) - lag)
  x22 : s.getReg .x22 = bv (cursorAt base (slowBits fs))

theorem StreamsS.ofL {lag b : Nat} {s : MachineState} {fs : Fields} (h : StreamsL lag s b fs) :
    StreamsS lag s b fs :=
  ⟨h.fast,h.slow,h.carry,h.cursor.fast,h.cursor.slow⟩

theorem StreamsS.toL {lag b : Nat} {s : MachineState} {fs : Fields} (h : StreamsS lag s b fs)
    (x23 : s.getReg .x23 = bv (fill fs)) : StreamsL lag s b fs :=
  ⟨h.fast,h.slow,h.carry,h.x15,h.x22,x23⟩

theorem StreamsS.move {lag b : Nat} {s t : MachineState} {fs : Fields} (h : StreamsS lag s b fs)
    (mem : t.mem = s.mem) (x24 : t.getReg .x24 = s.getReg .x24)
    (x15 : t.getReg .x15 = s.getReg .x15) (x22 : t.getReg .x22 = s.getReg .x22) :
    StreamsS lag t b fs := by
  have e : ∀ x, wordAt t x = wordAt s x := fun x => by
    unfold wordAt MachineState.getMem; rw [mem]
  exact ⟨h.fast.move (fun x _ _ => e x),h.slow.move (fun x _ _ => e x),by rw [x24]; exact h.carry,
    x15.trans h.x15,x22.trans h.x22⟩

theorem StreamsS.ghost {lag b : Nat} {s : MachineState} {fs : Fields} (h : StreamsS lag s b fs) :
    StreamsL lag (withPos (fill fs) s) b fs :=
  ⟨h.fast,h.slow,by rw [ghost_reg _ s (by decide)]; exact h.carry,
    (ghost_reg _ s (by decide)).trans h.x15,(ghost_reg _ s (by decide)).trans h.x22,ghost_x23 _ s⟩

theorem StreamsS.ofGhost {lag b u : Nat} {s : MachineState} {fs : Fields}
    (h : StreamsL lag (withPos u s) b fs) : StreamsS lag s b fs :=
  ⟨h.fast,h.slow,by rw [← ghost_reg u s (show Reg.x23 ≠ .x24 by decide)]; exact h.carry,
    (ghost_reg u s (by decide)).symm.trans h.cursor.fast,
    (ghost_reg u s (by decide)).symm.trans h.cursor.slow⟩

/-- A split-field write by static code: as `Emitted`, without the position register. -/
structure EmittedS (e : Nat) (s v : MachineState) (a b u y r : Nat) : Prop where
  x15 : v.getReg .x15 = bv e
  x22 : v.getReg .x22 = bv (b+8*((u+r)/64))
  stable : Stable s v
  small : u+r < 64 →
    v.mem = (storeFast s a y).mem ∧
    v.getReg .x24 = s.getReg .x24 ||| (maskRemainder (s.getMem (bv (y+16))) r <<< u)
  full : 64 ≤ u+r →
    v.mem = ((storeFast s a y).setMem (bv b)
      (s.getReg .x24 ||| (maskRemainder (s.getMem (bv (y+16))) r <<< u))).mem ∧
    v.getReg .x24 = maskRemainder (s.getMem (bv (y+16))) r >>> (64-u)

theorem EmittedS.ghost {s v : MachineState} {e₀ a b u y r : Nat} (h : EmittedS e₀ s v a b u y r) :
    Emitted e₀ (withPos u s) (withPos ((u+r)%64) v) a b u y r := by
  have g : ∀ z : Word, (withPos u s).getMem z = s.getMem z := fun _ => MachineState.getMem_setReg
  have fast : (storeFast (withPos u s) a y).mem = (storeFast s a y).mem := by
    simp only [storeFast,MachineState.setMem,g]; rfl
  refine ⟨⟨(ghost_reg _ v (by decide)).trans h.x15,(ghost_reg _ v (by decide)).trans h.x22,
    ghost_x23 _ v⟩,ghost_stable _ _ h.stable,fun lt => ?_,fun ge => ?_⟩
  · obtain ⟨m,c⟩ := h.small lt
    refine ⟨m.trans fast.symm,?_⟩
    rw [ghost_reg _ v (by decide),c,ghost_reg u s (by decide),g]
  · obtain ⟨m,c⟩ := h.full ge
    refine ⟨?_,?_⟩
    · show v.mem = _
      rw [m]
      simp only [storeFast,MachineState.setMem,g,ghost_reg u s (show Reg.x23 ≠ .x24 by decide)]
      rfl
    · rw [ghost_reg _ v (by decide),c,g]

theorem extend_fieldS {lag lag' e₀ : Nat} {s t : MachineState} {base y r : Nat} {fs : Fields}
    (h : StreamsS lag s base fs) (he : e₀+lag' = cursorAt proofBase (fastBits fs) + 24)
    (hr : 0 < r) (bound : r < 64) (apart : cursorAt proofBase (fastBits fs) + 24 ≤ base)
    (high : cursorAt base (slowBits fs) < 2^64) (al : y%8=0)
    (e : EmittedS e₀ s t (cursorAt proofBase (fastBits fs)) (cursorAt base (slowBits fs))
      ((slowBits fs).length%64) y r) :
    StreamsS lag' t base (fs ++ [(192+r,readBuffer s y 32)]) := by
  have g := extend_field h.ghost he hr bound apart high al e.ghost
  have rb : readBuffer (withPos (fill fs) s) y 32 = readBuffer s y 32 := rfl
  rw [rb] at g
  exact StreamsS.ofGhost g

theorem EmittedS.frame {s t : MachineState} {e₀ a b u y r : Nat}
    (h : EmittedS e₀ s t a b u y r) (aw : Window a) (bw : Window b) :
    ∀ z : Word, z.toNat < proofBase → t.mem z = s.mem z :=
  fun z hz => h.ghost.frame aw bw z hz

theorem fill_append (fs : Fields) {r n : Nat} (v : Digest) (bound : r < 64)
    (pos : fill fs = n%64) : fill (fs ++ [(192+r,v)]) = (n+r)%64 := by
  have wb : slowBits (fs ++ [(192+r,v)]) = slowBits fs ++ restPart (192+r) v := by simp [slowBits]
  have tail : (restPart (192+r) v).length = r := by
    rw [reference_remainder _ _ bound]; simp
  change (slowBits fs).length % 64 = n % 64 at pos
  change (slowBits (fs ++ [(192+r,v)])).length % 64 = (n+r)%64
  rw [wb,List.length_append,tail]; omega

/-- Values of the static deposit. `x1` holds the payload. -/
theorem put_cutS (o : Oracle) {s : MachineState} {p b u r : Nat} (pc : At p s)
    (cov : covers p (putS u ++ slotS u r) = true) (hu : u < 64) (hr : r < 64)
    (sl : s.getReg .x22 = bv b) (bw : Window b) :
    FixedCut o s (2+3*((u+r)/64)) (2+3*((u+r)/64)) 0 (fun v => At (p+(2+3*((u+r)/64))) v ∧
      Stable s v ∧ v.getReg .x15 = s.getReg .x15 ∧ v.getReg .x10 = s.getReg .x10 ∧
      v.getReg .x22 = bv (b+8*((u+r)/64)) ∧
      (u+r < 64 → v.mem = s.mem ∧ v.getReg .x24 = s.getReg .x24 ||| (s.getReg .x1 <<< u)) ∧
      (64 ≤ u+r → v.mem = (s.setMem (bv b) (s.getReg .x24 ||| (s.getReg .x1 <<< u))).mem ∧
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
    have cov' : covers p (putS u ++ spillS u) = true := by
      rw [slotS,if_neg lt] at cov; exact cov
    have okS := offset8 (i := 0) (x := 0) sl rfl (by have := bw.2.1; omega) bw.2.2 (by decide)
    have ok : linearOK s (putS u ++ spillS u) := by
      simp (disch := decide) only [putS,spillS,List.cons_append,List.nil_append,linearOK,
        ordinaryStep,memoryArgumentsValid,memAccess,
        execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
        MachineState.getReg_setReg_eq,getReg_setMem,okS,↓reduceIte]
      simp
    have sh2 : (BitVec.ofNat 6 (64-u)).toNat = 64-u := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (lt_of_lt_of_le (by omega : 64-u < 64) (by decide))
    rw [one]
    apply (fixedStraight (o := o) pc cov' ok).imp
    rintro _ ⟨pt,rfl⟩
    have st : Protect s (s.setMem (s.getReg .x22 + signExtend12 0)
        (s.getReg .x24 ||| (s.getReg .x1 <<< (BitVec.ofNat 6 u).toNat))) :=
      store8 (x := 0) sl rfl (by have := bw.2.1; omega) (by have := bw.1; omega) _
    have add : s.getReg .x22 + signExtend12 8 = bv (b+8) := by
      rw [sl]; exact BitVec.ofNat_add_ofNat b 8
    have at0 : s.getReg .x22 + signExtend12 0 = bv b := by
      rw [sl,show signExtend12 0 = 0#64 from rfl,BitVec.add_zero]
    refine ⟨pt,⟨st,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      rfl,rfl,add,fun lt' => absurd lt' lt,fun _ => ⟨?_,?_⟩⟩
    · show (s.setMem (s.getReg .x22 + signExtend12 0)
        (s.getReg .x24 ||| (s.getReg .x1 <<< (BitVec.ofNat 6 u).toNat))).mem = _
      rw [at0,sh]
    · show s.getReg .x1 >>> (BitVec.ofNat 6 (64-u)).toNat = _
      rw [sh2]

/-- A static field: the loader leaves the three full words in place and the payload in `x1`. -/
theorem field_cutS (o : Oracle) {s : MachineState} {p e a b u y r n : Nat} {load : List Instr}
    (pc : At p s) (cov : covers p (load ++ (putS u ++ slotS u r)) = true)
    (len : load.length = n) (cost : price load = n) (ok : linearOK s load)
    (st : Stable s (seq s load)) (k15 : (seq s load).getReg .x15 = bv e)
    (k22 : (seq s load).getReg .x22 = bv b)
    (k24 : (seq s load).getReg .x24 = s.getReg .x24)
    (mem : (seq s load).mem = (storeFast s a y).mem)
    (x1 : (seq s load).getReg .x1 = maskRemainder (s.getMem (bv (y+16))) r)
    (hu : u < 64) (hr : r < 64) (bw : Window b) :
    FixedCut o s (n+(2+3*((u+r)/64))) (n+(2+3*((u+r)/64))) 0
      (fun v => At (p+n+(2+3*((u+r)/64))) v ∧ EmittedS e s v a b u y r ∧
        v.getReg .x10 = (seq s load).getReg .x10) := by
  rw [covers_append,len] at cov
  have run := fixedStraight (o := o) pc cov.1 ok
  rw [cost,len] at run
  refine run.bind (m := 2+3*((u+r)/64)) (d := 2+3*((u+r)/64)) (r := 0) ?_
  rintro _ ⟨pt,rfl⟩
  apply (put_cutS o pt cov.2 hu hr k22 bw).imp
  rintro v ⟨pv,sv,v15,v10,v22,small,full⟩
  refine ⟨pv,⟨v15.trans k15,v22,st.trans sv,fun lt => ?_,fun ge => ?_⟩,v10⟩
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

theorem emitSM (o : Oracle) {s : MachineState} {lag b p y r : Nat} {fs : Fields} {val : Digest}
    (pc : At p s) (cov : covers p (loadM lag ++ (putS (fill fs) ++ slotS (fill fs) r)) = true)
    (dal : lag%8=0) (ds : lag+24 < 2048)
    (hr : 0 < r) (small : r < 64) (h : StreamsS lag s b fs)
    (room : Room b (fs++[(192+r,val)])) (hy : s.getReg .x27 = bv y)
    (al : y%8=0) (sep : y+32 ≤ proofBase) (read : readBuffer s y 32 = val)
    (fit : s.getMem (bv (y+16)) &&& s.getReg .x14 = maskRemainder (s.getMem (bv (y+16))) r) :
    Reaches o s (fun t => At (p+8+(2+3*((fill fs+r)/64))) t ∧ Stable s t ∧
      StreamsS (lag+24) t b (fs++[(192+r,val)]) ∧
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
    h.x15 h.x22 rfl vals.1 (vals.2.trans fit) (Nat.mod_lt _ (by decide)) small bw).reaches.imp
  rintro t ⟨pt,e,_⟩
  refine ⟨pt,e.stable,?_,e.frame aw bw⟩
  rw [← read]
  exact extend_fieldS h (by change fastEnd fs - lag + (lag+24) = fastEnd fs + 24; omega) hr small
    space (by have := bw.2.1; unfold slowEnd at *; omega) al e

theorem emitSA (o : Oracle) {s : MachineState} {lag b p y r : Nat} {fs : Fields} {val : Digest}
    (pc : At p s) (cov : covers p (loadA lag ++ (putS (fill fs) ++ slotS (fill fs) r)) = true)
    (dal : lag%8=0) (ds : lag+24 < 2048)
    (hr : 0 < r) (small : r < 64) (h : StreamsS lag s b fs)
    (room : Room b (fs++[(192+r,val)])) (hy : s.getReg .x27 = bv y)
    (al : y%8=0) (sep : y+64 ≤ proofBase) (read : readBuffer s (y+32) 32 = val)
    (top : (GradedParent.C2.T.swapW23 val).toNat < 2^(192+r)) :
    Reaches o s (fun t => At (p+7+(2+3*((fill fs+r)/64))) t ∧
      (Stable s t ∧ t.getReg .x10 = s.getReg .x10) ∧
      StreamsS (lag+24) t b (fs++[(192+r,val)]) ∧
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
    h.x15 h.x22 rfl vals.1 x1v (Nat.mod_lt _ (by decide)) small bw).reaches.imp
  rintro t ⟨pt,e,r10⟩
  refine ⟨pt,⟨e.stable,r10⟩,?_,e.frame aw bw⟩
  rw [← read]
  exact extend_fieldS h (by change fastEnd fs - lag + (lag+24) = fastEnd fs + 24; omega) hr small
    space (by have := bw.2.1; unfold slowEnd at *; omega) al32 e

section
open GradedParent.C2.T

private theorem streams_trimS {r lag b : Nat} {t : MachineState} {fs : Fields} {v : Digest}
    (width : 192+r = 238) (h : StreamsS lag t b (fs++[(192+r,v)])) :
    StreamsS lag t b (fs++[(192+r,Rows.narrowStore v)]) := by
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
  · rw [slow]; exact h.x22
end

theorem emitST (o : Oracle) {s : MachineState} {lag b p r : Nat} {fs : Fields} {val : Digest}
    (pc : At p s) (cov : covers p (loadT ++ (putS (fill fs) ++ slotS (fill fs) r)) = true)
    (ds : lag+24 < 2048) (hr : 0 < r) (small : r < 64) (mask : s.getReg .x14 = tagMask)
    (h : StreamsS lag s b fs)
    (room : Room b (fs++[(192+r,val)]))
    (dst : s.getReg .x12 = bv (fastEnd fs))
    (read : GradedParent.C2.T.Rows.narrowStore (readBuffer s (fastEnd fs) 32) = val)
    (width : 192+r = 238) :
    Reaches o s (fun t => At (p+4+(2+3*((fill fs+r)/64))) t ∧ Stable s t ∧
      StreamsS (lag+24) t b (fs++[(192+r,val)]) ∧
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
    h.x15 h.x22 rfl vals.1 (vals.2.trans (fit _)) (Nat.mod_lt _ (by decide)) small bw).reaches.imp
  rintro t ⟨pt,e,_⟩
  refine ⟨pt,e.stable,?_,e.frame aw bw⟩
  rw [← read]
  apply streams_trimS width
  exact extend_fieldS h (by change fastEnd fs - lag + (lag+24) = fastEnd fs + 24; omega) hr small
    space (by have := bw.2.1; unfold slowEnd at *; omega) aw.2.2 e

theorem Reload.streamS {s t : MachineState} {y : Nat} (k : Reload s t y) {lag b : Nat} {fs : Fields}
    (str : StreamsS lag s b fs) (room : Room b fs)
    (hfast : fastEnd fs ≤ y) (hslow : y+32 ≤ b) : StreamsS lag t b fs := by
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
    by rw [k.x24]; exact str.carry,k.x15.trans str.x15,k.x22.trans str.x22⟩

/-- A stage of a specialised tail. `n` counts the slow bits modulo 64; the code depends on it. -/
def StageS (k l l' : Nat) (o : Oracle) (td : TD) (P Q : MachineState → Prop) (p q n n' : Nat)
    (more : Fields) : Prop :=
  ∀ {s : MachineState} {b : Nat} {fs : Fields}, At p s → P s → Stored td s →
    StreamsS l s b fs → fill fs = n%64 → Room b (fs++more) → fastEnd (fs++more) + k ≤ b →
    Reaches o s (fun t => At q t ∧ Q t ∧ Frame s t ∧ StreamsS l' t b (fs++more) ∧
      fill (fs++more) = n'%64)

theorem StageS.join {k k' l₁ l₂ l₃ : Nat} {o : Oracle} {td : TD} {P Q R : MachineState → Prop}
    {p q z n₁ n₂ n₃ : Nat} {l r : Fields}
    (h : StageS k l₁ l₂ o td P Q p q n₁ n₂ l) (g : StageS k' l₂ l₃ o td Q R q z n₂ n₃ r)
    (wide : k ≤ 8*widths (· / 64) r + k') :
    StageS k' l₁ l₃ o td P R p z n₁ n₃ (l++r) := by
  intro s b fs pc pre stored stream pos room extra'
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
    (code : covers p (highX h ++ (loadM d ++ (putS (n%64) ++ slotS (n%64) w))) = true)
    (hq : q = p+13+3*((n%64+w)/64))
    (dal : d%8=0) (ds : d+24 < 2048) (ge : 8 ≤ h.toNat) (le : h.toNat ≤ 14)
    (width : levelWidth h.toNat = 192+w) (hr : 0 < w) (sm : w ≤ 46) :
    StageS 0 d (d+24) o r.2 (TaggedK i) (TaggedK i) p q n (n+w) [sibling r.2 o i h.toNat] := by
  intro s b fs pc pre stored stream pos room _
  subst hq
  rw [covers_append] at code
  obtain ⟨small,ptr⟩ := high_ptr (s := s) pre (h := h) (by omega)
  let t := seq s (highX h)
  have st : Stable s t := highX_stable s h
  have fr : Frame s t := ⟨st.rest,fun _ _ _ => rfl⟩
  have ts : StreamsS d t b fs := ⟨stream.fast,stream.slow,stream.carry,stream.x15,stream.x22⟩
  simp only [sibling,width,ite_eq_right (by omega : h.toNat ≠ 0)] at room ⊢
  refine (fixedStraight pc code.1 (highX_ok s h)).reaches.bind ?_
  rintro _ ⟨pt,rfl⟩
  replace pt : At (p+3) t := pt
  have read := (fr.stored stored).heap o.compression _ small
  have fit := sibling_mask ok i (s := t) ge le width hr sm (by omega) read
  have cov2 : covers (p+3) (loadM d ++ (putS (fill fs) ++ slotS (fill fs) w)) = true := by
    rw [pos]; exact code.2
  apply (emitSM o pt cov2 dal ds hr (by omega) ts room ptr (by omega)
    (by unfold proofBase;omega) read
    (by rw [show t.getReg .x14 = tagMask from st.x14.trans pre.2.2.2.1]; exact fit)).imp
  rintro v ⟨pv,sv,wv,keep⟩
  have sv' := st.trans sv
  refine ⟨?_,Stable.taggedK sv' pre,fr.trans ⟨sv.rest,fun z _ hi => keep z hi⟩,wv,
    fill_append fs _ (by omega) pos⟩
  rw [show p+13+3*((n%64+w)/64) = p+3+8+(2+3*((fill fs+w)/64)) by omega]
  exact pv

/-- Heights six and seven of a specialised tail. The height-6 sibling is located in the block
hole using the carried block base; height seven comes from the neighboring pair. -/
theorem pair_stageS {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) {d w1 w2 p p2 p3 q n : Nat} {h1 h2 : BitVec 6}
    (code1 : covers p (loadA d ++ (putS (n%64) ++ slotS (n%64) w1)) = true)
    (hp2 : p2 = p+9+3*((n%64+w1)/64)) (op : atWord p2 = some .ECALL) (hp3 : p3 = p2+1)
    (code2 : covers p3 (loadT ++ (putS ((n+w1)%64) ++ slotS ((n+w1)%64) w2)) = true)
    (hq : q = p3+6+3*(((n+w1)%64+w2)/64))
    (dal : d%8=0) (ds : d+48 < 2048) (e1 : h1.toNat = 6)
    (ge2 : 7 ≤ h2.toNat) (le2 : h2.toNat ≤ 7)
    (width1 : levelWidth h1.toNat = 192+w1) (width2 : levelWidth h2.toNat = 192+w2)
    (hr1 : 0 < w1) (sm1 : w1 < 64) (hr2 : 0 < w2) (sm2 : w2 < 64) (hd : d = 176) :
    StageS 8 d (d+48) o r.2 (TaggedS i) (TaggedK i) p q n (n+(w1+w2))
      [sibling r.2 o i h1.toNat, sibling r.2 o i h2.toNat] := by
  intro s b fs pc pre stored stream pos room extra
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
  have cov1 : covers p (loadA d ++ (putS (fill fs) ++ slotS (fill fs) w1)) = true := by
    rw [pos]; exact code1
  refine (emitSA o pc cov1 dal (by omega) hr1 sm1 stream room.left ptr1
    (by unfold nodeOff; omega) (by unfold proofBase nodeOff;omega)
    hread1' top1).bind ?_
  rintro v ⟨pv,⟨sv',x10⟩,wv,keep1⟩
  have pos1 : fill (fs++[xf]) = (n+w1)%64 := fill_append fs _ sm1 pos
  replace pv : At (p+9+3*((n%64+w1)/64)) v := by
    rw [show p+9+3*((n%64+w1)/64) = p+7+(2+3*((fill fs+w1)/64)) by omega]; exact pv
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
  have h12t : w.getReg .x12 = bv (fastEnd (fs++[xf])) := by
    rw [← he]; exact h12w
  have readt : GradedParent.C2.T.Rows.narrowStore (readBuffer w (fastEnd (fs++[xf])) 32) =
      nodes (sparse r.2) o.compression (((LENGTH+i.val)/2^h2.toNat) ^^^ 1) := by
    simpa only [he] using read
  have hstream : StreamsS (d+24) w b (fs++[xf]) :=
    kw.streamS wv room.left (le_of_eq he.symm) hslow
  have cov2 : covers (p+9+3*((n%64+w1)/64)+1)
      (loadT ++ (putS (fill (fs++[xf])) ++ slotS (fill (fs++[xf])) w2)) = true := by
    rw [pos1]; exact code2
  apply (emitST o pw cov2 (by omega) hr2 sm2 gw.2.2.2.1 hstream room h12t readt width7).imp
  rintro z ⟨pz,sz,wz,keep2⟩
  have kwf : Frame v w := kw.frame (by simpa only [proofBase] using aw200.1)
  refine ⟨?_,Stable.taggedK sz gw,(frv.trans kwf).trans ⟨sz.rest,fun y _ hi => keep2 y hi⟩,wz,?_⟩
  · rw [show p+9+3*((n%64+w1)/64)+1+6+3*(((n+w1)%64+w2)/64) =
      p+9+3*((n%64+w1)/64)+1+4+(2+3*((fill (fs++[xf])+w2)/64)) by omega]
    exact pz
  · rw [show n+(w1+w2) = n+w1+w2 by omega]
    exact fill_append _ _ sm2 pos1

theorem retainedS6 {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) (u : Nat) (hu : u < 64) :
    StageS 8 176 224 o r.2 (TaggedS i) (TaggedK i) (tailAt u 0 0) (tailAt u 16 92) u (u+(46+46))
      [sibling r.2 o i 6, sibling r.2 o i 7] :=
  pair_stageS ok i (h1 := 6) (h2 := 7) (w1 := 46) (w2 := 46) (p2 := tailAt u 9 46)
    (p3 := tailAt u 10 46) (tail6_code u hu) (by unfold tailAt; omega) (tail7_call u hu)
    (by unfold tailAt; omega) (tail7_code u hu) (by unfold tailAt; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl (by decide) (by decide) (by decide) (by decide) rfl
theorem retainedS8 {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) (u : Nat) (hu : u < 64) :
    StageS 0 224 248 o r.2 (TaggedK i) (TaggedK i) (tailAt u 16 92) (tailAt u 29 138) (u+(46+46)) (u+(46+46)+46)
      [sibling r.2 o i 8] :=
  high_stageS ok i (h := 8) (w := 46) (tail8_code u hu) (by unfold tailAt; omega)
    (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide)
theorem retainedS9 {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) (u : Nat) (hu : u < 64) :
    StageS 0 248 272 o r.2 (TaggedK i) (TaggedK i) (tailAt u 29 138) (tailAt u 42 181) (u+(46+46)+46) (u+(46+46)+46+43)
      [sibling r.2 o i 9] :=
  high_stageS ok i (h := 9) (w := 43) (tail9_code u hu) (by unfold tailAt; omega)
    (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide)
theorem retainedS10 {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) (u : Nat) (hu : u < 64) :
    StageS 0 272 296 o r.2 (TaggedK i) (TaggedK i) (tailAt u 42 181) (tailAt u 55 224) (u+(46+46)+46+43) (u+(46+46)+46+43+43)
      [sibling r.2 o i 10] :=
  high_stageS ok i (h := 10) (w := 43) (tail10_code u hu) (by unfold tailAt; omega)
    (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide)
theorem retainedS11 {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) (u : Nat) (hu : u < 64) :
    StageS 0 296 320 o r.2 (TaggedK i) (TaggedK i) (tailAt u 55 224) (tailAt u 68 265) (u+(46+46)+46+43+43) (u+(46+46)+46+43+43+41)
      [sibling r.2 o i 11] :=
  high_stageS ok i (h := 11) (w := 41) (tail11_code u hu) (by unfold tailAt; omega)
    (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide)
theorem retainedS12 {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) (u : Nat) (hu : u < 64) :
    StageS 0 320 344 o r.2 (TaggedK i) (TaggedK i) (tailAt u 68 265) (tailAt u 81 306) (u+(46+46)+46+43+43+41) (u+(46+46)+46+43+43+41+41)
      [sibling r.2 o i 12] :=
  high_stageS ok i (h := 12) (w := 41) (tail12_code u hu) (by unfold tailAt; omega)
    (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide)
theorem retainedS13 {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) (u : Nat) (hu : u < 64) :
    StageS 0 344 368 o r.2 (TaggedK i) (TaggedK i) (tailAt u 81 306) (tailAt u 94 345) (u+(46+46)+46+43+43+41+41) (u+(46+46)+46+43+43+41+41+39)
      [sibling r.2 o i 13] :=
  high_stageS ok i (h := 13) (w := 39) (tail13_code u hu) (by unfold tailAt; omega)
    (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide)
theorem retainedS14 {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) (u : Nat) (hu : u < 64) :
    StageS 0 368 392 o r.2 (TaggedK i) (TaggedK i) (tailAt u 94 345) (tailAt u 107 383) (u+(46+46)+46+43+43+41+41+39) (u+(46+46)+46+43+43+41+41+39+38)
      [sibling r.2 o i 14] :=
  high_stageS ok i (h := 14) (w := 38) (tail14_code u hu) (by unfold tailAt; omega)
    (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide)
/-- The nine retained heights of the tail for position `u`. -/
theorem tail_stageS {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) (u : Nat) (hu : u < 64) :
    StageS 0 176 392 o r.2 (TaggedS i) (TaggedK i) (tailAt u 0 0) (tailAt u 107 383) u
      (u+(46+46)+46+43+43+41+41+39+38) ([6,7,8,9,10,11,12,13,14].map (sibling r.2 o i)) :=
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

/-- The retained path: the heap index, the dispatch on the slow position, one specialised tail
and the closing position constant. -/
theorem retained_pathK {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) :
    Stage 176 392 o r.2 (fun s => ((Chosen i s ∧ s.getReg .x11 = 64 ∧ s.getReg .x13 = 0) ∧ Consts s) ∧ CachedCursors s) (TaggedK i) 3251 3422
      ([6,7,8,9,10,11,12,13,14].map (sibling r.2 o i)) := by
  intro s b fs pc pre stored stream room
  have hu : fill fs < 64 := Nat.mod_lt _ (by decide)
  refine (tag_stageK o r.2 i pc pre stored stream (by rw [List.append_nil]; exact room.left)).bind ?_
  rintro t ⟨pt,gt,frt,wt⟩
  rw [List.append_nil] at wt
  obtain ⟨w,step,pw,sw⟩ := selS_state t hu wt.cursor.used gt.2.2.2.1
  have disp : Reaches o t (fun v => At (22080+128*fill fs) v ∧ Sel t v) := by
    refine (fixedStraight (o := o) pt selS_code (selS_ok t)).reaches.bind ?_
    rintro _ ⟨pq,rfl⟩
    apply (fixedOrd (o := o) pq selS_jump (by simp) step).reaches.imp
    rintro _ rfl
    exact ⟨pw,sw⟩
  refine disp.bind ?_
  rintro v ⟨pv,sel⟩
  have sv := sel.stable
  have frv : Frame t v := ⟨sv.rest,fun x _ _ => by rw [sel.mem]⟩
  have gv : TaggedS i v := ⟨Stable.taggedK sv gt.1,
    ⟨gt.2.1.1.move sv sel.x10 sel.x15,by rw [sel.x27,sv.x19]; exact gt.2.1.2⟩,
    sv.x19.trans gt.2.2.1,
    (congrArg (fun w : Word × Word × Word × Word × Word × Word => w.1) sv.hi).trans gt.2.2.2.1,
    (congrArg (fun w : Word × Word × Word × Word × Word × Word => w.2.2.2.1) sv.hi).trans gt.2.2.2.2.1,
    sv.x5.trans gt.2.2.2.2.2.1,sv.x13.trans gt.2.2.2.2.2.2⟩
  have wv : StreamsS 176 v b fs := (StreamsS.ofL wt).move sel.mem sel.x24 sel.x15 sel.x22
  have pv' : At (tailAt (fill fs) 0 0) v := by
    rw [show tailAt (fill fs) 0 0 = 22080+128*fill fs by unfold tailAt; omega]; exact pv
  refine (tail_stageS ok i (fill fs) hu pv' gv ((frt.trans frv).stored stored) wv
    (Nat.mod_eq_of_lt hu).symm room (by have := room.fits; omega)).bind ?_
  rintro z ⟨pz,gz,frz,wz,posz⟩
  let y := execInstrBr z (endS (fill fs))
  refine (fixedOrd (o := o) pz (tailEnd_code (fill fs) hu) (by simp) (t := y) rfl).reaches.bind ?_
  rintro _ rfl
  have py : At (tailAt (fill fs) 108 383) y := by
    have nx : At (tailAt (fill fs) 107 383 + 1) y := pc_next pz (by unfold tailAt; omega)
    rw [show tailAt (fill fs) 108 383 = tailAt (fill fs) 107 383 + 1 by unfold tailAt; omega]
    exact nx
  apply (fixedJumpB o py (tailEnd_jump (fill fs) hu) (tailEnd_destB (fill fs) hu)).reaches.imp
  rintro f ⟨pe,hf⟩
  have sy : Stable z y := endS_stable z (fill fs)
  have sf : Stable y f := by
    rw [hf]; exact ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have memf : f.mem = z.mem := by rw [hf]; rfl
  have x24f : f.getReg .x24 = z.getReg .x24 := by rw [hf]; rfl
  have x15f : f.getReg .x15 = z.getReg .x15 := by rw [hf]; rfl
  have x22f : f.getReg .x22 = z.getReg .x22 := by rw [hf]; rfl
  have x23f : f.getReg .x23 =
      bv (fill (fs ++ [6,7,8,9,10,11,12,13,14].map (sibling r.2 o i))) := by
    rw [posz,hf]; exact (endS_x23 z (fill fs)).trans (congrArg bv (by omega))
  exact ⟨pe,Stable.taggedK (sy.trans sf) gz,
    (frt.trans frv).trans (frz.trans ⟨(sy.trans sf).rest,fun x _ _ => by rw [memf]⟩),
    (wz.move memf x24f x15f x22f).toL x23f⟩

end C20B
