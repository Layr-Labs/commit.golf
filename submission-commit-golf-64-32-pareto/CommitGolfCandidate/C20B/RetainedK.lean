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

/-! The relocated upper path: nine retained siblings. Heights six and seven use the
paired writer with a direct trim at height seven. Heights eight to fourteen are masked since
their stored nodes may still carry a commitment tag in the top sixteen bits. -/

def TaggedK (i : Index) (s : MachineState) : Prop :=
  Tagged i s ∧ s.getReg .x11 = 64 ∧ s.getReg .x17 = 4311744544 ∧ s.getReg .x14 = tagMask ∧
    s.getReg .x7 = 26#64

theorem Stable.taggedK {i : Index} {s t : MachineState} (st : Stable s t) (g : TaggedK i s) :
    TaggedK i t :=
  ⟨⟨st.x9.trans g.1.trap,st.x26.trans g.1.idx⟩,st.x11.trans g.2.1,st.x17.trans g.2.2.1,
    st.x14.trans g.2.2.2.1,(stable_x7 st).trans g.2.2.2.2⟩

/-- Entry of the height-6 locator: the index and the two block constants are still live. -/
def TaggedS (i : Index) (s : MachineState) : Prop :=
  TaggedK i s ∧ BlockCursor s ∧ s.getReg .x19 = bv i.val ∧ s.getReg .x4 = 92160#64 ∧ s.getReg .x8 = 4848661456#64 ∧
    s.getReg .x5 = 0 ∧ s.getReg .x13 = 0

theorem tag_stageK {lag : Nat} (o : Oracle) (td : TD) (i : Index) :
    Stage lag lag o td (fun s => ((Chosen i s ∧ s.getReg .x11 = 64 ∧ s.getReg .x13 = 0) ∧ Consts s) ∧ BlockCursor s) (TaggedS i) 3235 3236 [] := by
  intro s b fs pc pre _ stream _
  have ok : linearOK s tagPathC := by
    simp only [tagPathC,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have code : covers 3235 tagPathC = true := by decide +kernel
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

theorem emitBT (o : Oracle) {s : MachineState} {lag b p r : Nat} {fs : Fields} {val : Digest}
    (pc : At p s) (cov : covers p (fieldBT lag r) = true) (bd : p+13 ≤ 4937)
    (dal : lag%8=0) (ds : lag+24 < 2048)
    (hr : 0 < r) (small : r < 64) (k64 : s.getReg .x11 = 64) (mask : s.getReg .x14 = tagMask)
    (h : StreamsL lag (shadow s) b fs)
    (room : Room b (fs++[(192+r,val)]))
    (dst : s.getReg .x12 = bv (fastEnd fs))
    (read : GradedParent.C2.T.Rows.narrowStore (readBuffer s (fastEnd fs) 32) = val) (width : 192+r = 238) :
    Reaches o s (fun t => At (p+13) t ∧ Stable s t ∧ StreamsL (lag+24) t b (fs++[(192+r,val)]) ∧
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
  have c := h.cursor
  have cx : CursorX (cursorAt proofBase (fastBits fs) - lag) (cursorAt b (slowBits fs))
      ((slowBits fs).length % 64) s :=
    ⟨(shadow_reg s (by decide)).symm.trans c.fast,(shadow_reg s (by decide)).symm.trans c.slow,
      (shadow_x23 s).symm.trans c.used⟩
  have fit (x : Word) : x &&& s.getReg .x14 = maskRemainder x r := by
    rw [mask,show r = 46 by omega]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_and,mask_remainder_bits x 46 j (by decide) (by decide)]
    rw [Bool.and_comm]
    have bit : tagMask.getLsbD j = decide (j < 46) := by
      interval_cases j <;> decide
    rw [bit]
  apply (field_cutBT o pc cov bd (by omega) small k64 (fit _) cx back dst aw bw).reaches.imp
  rintro t ⟨pt,e⟩
  refine ⟨pt,e.stable,?_,e.frame aw bw⟩
  have rb : readBuffer (shadow s) (fastEnd fs) 32 = readBuffer s (fastEnd fs) 32 := rfl
  rw [← read,← rb]
  apply streams_trim width
  exact extend_field h (by change fastEnd fs - lag + (lag+24) = fastEnd fs + 24; omega) hr small space (by have := bw.2.1; unfold slowEnd at *; omega) aw.2.2 e.unshadow

/-- Heights six and seven, written by the paired writers. The height-6 sibling is located in
the block hole using the carried block base; height seven comes from the neighboring pair. -/
theorem pair_stageN {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) {d w1 w2 : Nat} {h1 h2 : BitVec 6}
    (code1 : covers (3236+3) (fieldA32 d w1) = true)
    (code2 : covers (3236+33) (fieldBT (d+24) w2) = true)
    (dal : d%8=0) (ds : d+48 < 2048) (e1 : h1.toNat = 6)
    (ge2 : 7 ≤ h2.toNat) (le2 : h2.toNat ≤ 7)
    (width1 : levelWidth h1.toNat = 192+w1) (width2 : levelWidth h2.toNat = 192+w2)
    (hr1 : 0 < w1) (sm1 : w1 < 64) (hr2 : 0 < w2) (sm2 : w2 < 64) (hd : d = 176) :
    StageX 8 d (d+48) o r.2 (TaggedS i) (TaggedK i) 3236 (3236+46)
      [sibling r.2 o i h1.toNat, sibling r.2 o i h2.toNat] := by
  intro s b fs pc pre stored stream room extra
  obtain ⟨pre,base,x19,x4,x8,tag,kind⟩ := pre
  have il : i.val < 16777216 := i.isLt
  have iz : (s.getReg .x19).toNat = i.val := by
    rw [x19,bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨small1,live,addr⟩ := six_sibling i e1
  have ok1 : linearOK s sixLoc := by
    simp only [sixLoc,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  let t := seq s sixLoc
  have ptr1 : t.getReg .x27 = bv (4311744512 + nodeOff (((LENGTH+i.val)/2^h1.toNat) ^^^ 1) - 32) := by
    change s.getReg .x6 -
      ((s.getReg .x19 >>> (1 : Nat)) &&& signExtend12 32) = _
    rw [base,x4,x8,six_addr (z := s.getReg .x19) (by omega),iz,addr]
  have st : Stable s t :=
    ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have x6t : t.getReg .x6 = s.getReg .x6 := rfl
  have fr : Frame s t := ⟨st.rest,fun _ _ _ => rfl⟩
  have c := stream.cursor
  have ts : StreamsL d t b fs := ⟨stream.fast,stream.slow,stream.carry,c.fast,c.slow,c.used⟩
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
  refine (fixedStraight (o:=o) pc sixLoc_code ok1).reaches.bind ?_
  rintro _ ⟨pt,rfl⟩
  change At (3236+3) t at pt
  have hread1 := (fr.stored stored).heapAt o.compression _ small1 (Or.inr live)
  have hread1' : readBuffer t (4311744512 + nodeOff (((LENGTH+i.val)/2^h1.toNat) ^^^ 1) - 32 + 32) 32 =
      nodes (sparse r.2) o.compression (((LENGTH+i.val)/2^h1.toNat) ^^^ 1) := by
    simpa only [Nat.sub_add_cancel (by omega : 32 ≤ 4311744512 + nodeOff (((LENGTH+i.val)/2^h1.toNat) ^^^ 1))] using hread1
  refine (emitA32_6 o pt code1 (by omega) dal (by omega) hr1 sm1 (st.x11.trans pre.2.1) ts room.left ptr1
    (by unfold nodeOff; omega) (by unfold proofBase nodeOff;omega)
    hread1' top1).bind ?_
  rintro v ⟨pv,sv,wv,keep1,x6v⟩
  rw [show 3236+3+16 = 3236+19 by omega] at pv
  have sv' := st.trans sv
  have prev : TaggedK i v := Stable.taggedK sv' pre
  have frv : Frame s v := fr.trans ⟨sv.rest,fun z _ hi => keep1 z hi⟩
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
    have hc := wv.cursor.fast
    have eeq : fastEnd (fs++[xf]) - (d+24) = e := by
      dsimp [e]; rw [hd24]
    rw [eeq] at hc
    exact hc
  have hslow : e+200+32 ≤ b := by
    rw [he]
    have h := extra
    rw [fastEnd_append] at h
    have hyq : yf.1 / 64 = 3 := by dsimp [yf]; omega
    simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at h
    rw [hyq] at h
    omega
  have aw200 : Window (e+200) := by rw [he]; exact room.left.fast
  refine (reload_seven ok i pv (base.move6 sv' (x6v.trans x6t)) (frv.stored stored) (sv'.x5.trans tag) prev.2.1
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
  have hstream := kw.stream wv room.left (le_of_eq he.symm) hslow
  apply (emitBT o pw code2 (by omega) (by omega) (by omega) hr2 sm2 gw.2.1 gw.2.2.2.1 hstream
    room h12t readt width7).imp
  rintro z ⟨pz,sz,wz,keep2⟩
  have kwf : Frame v w := kw.frame (by simpa only [proofBase] using aw200.1)
  exact ⟨pz,Stable.taggedK sz gw,(frv.trans kwf).trans ⟨sz.rest,fun y _ hi => keep2 y hi⟩,wz⟩

/-- Two retained heights whose stored nodes may carry the tag. -/
theorem pair_stageM {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) {d p w1 w2 : Nat} {h1 h2 : BitVec 6}
    (loc1 : covers p (highX h1) = true) (code1 : covers (p+3) (fieldAM d w1) = true)
    (loc2 : covers (p+20) (highX h2) = true) (code2 : covers (p+23) (fieldBM (d+24) w2) = true)
    (bd : p+40 ≤ 4937) (dal : d%8=0) (ds : d+48 < 2048) (ge1 : 8 ≤ h1.toNat) (le1 : h1.toNat ≤ 14)
    (ge2 : 8 ≤ h2.toNat) (le2 : h2.toNat ≤ 14)
    (width1 : levelWidth h1.toNat = 192+w1) (width2 : levelWidth h2.toNat = 192+w2)
    (hr1 : 0 < w1) (sm1 : w1 ≤ 46) (hr2 : 0 < w2) (sm2 : w2 ≤ 46) :
    Stage d (d+48) o r.2 (TaggedK i) (TaggedK i) p (p+40)
      [sibling r.2 o i h1.toNat, sibling r.2 o i h2.toNat] := by
  intro s b fs pc pre stored stream room
  obtain ⟨small1,ptr1⟩ := high_ptr (s := s) pre (h := h1) (by omega)
  let t := seq s (highX h1)
  have st : Stable s t := highX_stable s h1
  have fr : Frame s t := ⟨st.rest,fun _ _ _ => rfl⟩
  have c := stream.cursor
  have ts : StreamsL d t b fs := ⟨stream.fast,stream.slow,stream.carry,c.fast,c.slow,c.used⟩
  simp only [sibling,width1,width2,ite_eq_right (by omega : h1.toNat ≠ 0),
    ite_eq_right (by omega : h2.toNat ≠ 0)] at room ⊢
  rw [show ∀ (x y : Nat × Digest), fs ++ [x,y] = (fs ++ [x]) ++ [y] from fun _ _ => by simp] at room ⊢
  refine (fixedStraight pc loc1 (highX_ok s h1)).reaches.bind ?_
  rintro _ ⟨pt,rfl⟩
  replace pt : At (p+3) t := pt
  have read1 := (fr.stored stored).heap o.compression _ small1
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
  have read2 := (fr2.stored stored).heap o.compression _ small2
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
    (ok : Matches o m salts r) (i : Index) {d p w : Nat} {h : BitVec 6}
    (loc : covers p (highX h) = true) (code : covers (p+3) (fieldM d w) = true)
    (bd : p+21 ≤ 4937) (dal : d%8=0) (ds : d+24 < 2048) (ge : 8 ≤ h.toNat) (le : h.toNat ≤ 14) (width : levelWidth h.toNat = 192+w)
    (hr : 0 < w) (sm : w ≤ 46) :
    Stage d (d+24) o r.2 (TaggedK i) (TaggedK i) p (p+21) [sibling r.2 o i h.toNat] := by
  intro s b fs pc pre stored stream room
  obtain ⟨small,ptr⟩ := high_ptr (s := s) pre (h := h) (by omega)
  let t := seq s (highX h)
  have st : Stable s t := highX_stable s h
  have fr : Frame s t := ⟨st.rest,fun _ _ _ => rfl⟩
  have c := stream.cursor
  have ts : StreamsL d t b fs := ⟨stream.fast,stream.slow,stream.carry,c.fast,c.slow,c.used⟩
  simp only [sibling,width,ite_eq_right (by omega : h.toNat ≠ 0)] at room ⊢
  refine (fixedStraight pc loc (highX_ok s h)).reaches.bind ?_
  rintro _ ⟨pt,rfl⟩
  replace pt : At (p+3) t := pt
  have read := (fr.stored stored).heap o.compression _ small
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
    (ok : Matches o m salts r) (i : Index) {d p w : Nat} {h : BitVec 6}
    (loc : covers p (highX h) = true) (code : covers (p+3) (fieldMZ d w) = true)
    (bd : p+20 ≤ 4937) (dal : d%8=0) (ds : d+24 < 2048) (ge : 8 ≤ h.toNat) (le : h.toNat ≤ 14) (width : levelWidth h.toNat = 192+w)
    (hr : 0 < w) (sm : w ≤ 46) (k7 : (26#64 : Word) = bv (64-w)) :
    Stage d (d+24) o r.2 (TaggedK i) (TaggedK i) p (p+20) [sibling r.2 o i h.toNat] := by
  intro s b fs pc pre stored stream room
  obtain ⟨small,ptr⟩ := high_ptr (s := s) pre (h := h) (by omega)
  let t := seq s (highX h)
  have st : Stable s t := highX_stable s h
  have fr : Frame s t := ⟨st.rest,fun _ _ _ => rfl⟩
  have c := stream.cursor
  have ts : StreamsL d t b fs := ⟨stream.fast,stream.slow,stream.carry,c.fast,c.slow,c.used⟩
  simp only [sibling,width,ite_eq_right (by omega : h.toNat ≠ 0)] at room ⊢
  refine (fixedStraight pc loc (highX_ok s h)).reaches.bind ?_
  rintro _ ⟨pt,rfl⟩
  replace pt : At (p+3) t := pt
  have read := (fr.stored stored).heap o.compression _ small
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
    (ok : Matches o m salts r) (i : Index) :
    StageX 8 176 224 o r.2 (TaggedS i) (TaggedK i) 3236 3282 [sibling r.2 o i 6, sibling r.2 o i 7] :=
  pair_stageN ok i (h1 := 6) (h2 := 7) (w1 := 46) (w2 := 46) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl (by decide) (by decide) (by decide) (by decide) rfl
theorem retainedM8 {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) :
    Stage 224 272 o r.2 (TaggedK i) (TaggedK i) 3282 3322 [sibling r.2 o i 8, sibling r.2 o i 9] :=
  pair_stageM ok i (h1 := 8) (h2 := 9) (w1 := 46) (w2 := 43) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl (by decide) (by decide) (by decide) (by decide)
theorem retainedM10 {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) :
    Stage 272 320 o r.2 (TaggedK i) (TaggedK i) 3322 3362 [sibling r.2 o i 10, sibling r.2 o i 11] :=
  pair_stageM ok i (h1 := 10) (h2 := 11) (w1 := 43) (w2 := 41) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl (by decide) (by decide) (by decide) (by decide)
theorem retainedM12 {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) :
    Stage 320 368 o r.2 (TaggedK i) (TaggedK i) 3362 3402 [sibling r.2 o i 12, sibling r.2 o i 13] :=
  pair_stageM ok i (h1 := 12) (h2 := 13) (w1 := 41) (w2 := 39) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl (by decide) (by decide) (by decide) (by decide)
theorem retainedM14 {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) :
    Stage 368 392 o r.2 (TaggedK i) (TaggedK i) 3402 3422 [sibling r.2 o i 14] :=
  high_stageMZ ok i (h := 14) (w := 38) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) (by decide) rfl

theorem retained_pathK {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) :
    Stage 176 392 o r.2 (fun s => ((Chosen i s ∧ s.getReg .x11 = 64 ∧ s.getReg .x13 = 0) ∧ Consts s) ∧ BlockCursor s) (TaggedK i) 3235 3422
      ([6,7,8,9,10,11,12,13,14].map (sibling r.2 o i)) :=
  Stage.join (l := []) (tag_stageK o r.2 i)
    (StageX.join (retainedP6 ok i) (Stage.join (retainedM8 ok i)
      (Stage.join (retainedM10 ok i) (Stage.join (retainedM12 ok i) (retainedM14 ok i))))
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
        omega))

end C20B
