import CommitGolfCandidate.C20B.Root
import CommitGolfCandidate.C20B.HeapTop
import CommitGolfCandidate.C19B.OpenPath

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open GradedParent.ShortTree GradedTwoPermutation.Hybrid
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

/-! Value refinement for the two new opening paths. The height-five address
selects between a retained digest and an on-demand compression of the other
pair. Height seven is always computed from the other block's two roots. -/

theorem Stored.cache {td : TD} {s : MachineState} (stored : Stored td s) {g k : Nat}
    (hg : g < 262144) (hk : k < 18) :
    readBuffer s (4311744512+cacheOff g k) 32 = (sparse td).cell g k :=
  stored.read _ _ (by unfold cacheOff;omega) (by unfold cacheOff;omega)

theorem cachedFive {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) {s : MachineState} (stored : Stored r.2 s) :
    let g := i.val/64
    let j := 2*(262144+g)+(1-g%2)
    readBuffer s (fiveX i.val) 32 = nodes (sparse r.2) o.compression (2*j) ∧
    readBuffer s (fiveX i.val+32) 32 = nodes (sparse r.2) o.compression (2*j+1) ∧
    readBuffer s (4311744512+cacheOff g (16-15*(g%2))) 32 =
      nodes (sparse r.2) o.compression (2*(262144+g)+g%2) := by
  have il : i.val < 16777216 := i.isLt
  have hg : i.val/64 < 262144 := by omega
  dsimp only
  rw [show fiveX i.val = 4311744512+cacheOff (i.val/64) 8 by unfold fiveX cacheOff;omega,
    show 4311744512+cacheOff (i.val/64) 8+32 = 4311744512+cacheOff (i.val/64) 9 by unfold cacheOff;omega,
    stored.cache hg (by decide),stored.cache hg (by decide),stored.cache hg (by omega)]
  simp only [read_node ok.2 _ (by omega : 0 < 2*(2*(262144+i.val/64)+(1-i.val/64%2))) (by unfold TagClass;omega),
    read_node ok.2 _ (by omega : 0 < 2*(2*(262144+i.val/64)+(1-i.val/64%2))+1) (by unfold TagClass;omega),
    read_node ok.2 _ (by omega : 0 < 2*(262144+i.val/64)+i.val/64%2) (by unfold TagClass;omega)]
  exact ok.2.cache _ hg

theorem five_choice (i : Index) :
    let g := i.val/64
    let j := ((LENGTH+i.val)/2^5) ^^^ 1
    (fiveY i.val = 0 ∧ j = 2*(262144+g)+(1-g%2)) ∨
    (fiveY i.val = 4311744512+cacheOff g (16-15*(g%2)) ∧ j = 2*(262144+g)+g%2) := by
  dsimp only
  obtain ⟨a,b⟩ := xor_parts ((LENGTH+i.val)/2^5)
  have : LENGTH = 16777216 := rfl
  unfold fiveY cacheOff
  split
  · left;constructor <;> omega
  · right;constructor <;> omega

theorem seven_children {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) {s : MachineState} (stored : Stored r.2 s) :
    GradedParent.C2.T.Rows.narrowStore (combine o.compression (readBuffer s (sevenX i.val) 32)
      (readBuffer s (sevenX i.val+32) 32)) = nodes (sparse r.2) o.compression (((LENGTH+i.val)/2^7) ^^^ 1) := by
  have size : LENGTH = 16777216 := rfl
  have il : i.val < 16777216 := i.isLt
  obtain ⟨a,b⟩ := xor_parts ((LENGTH+i.val)/2^7)
  obtain ⟨c,d⟩ := xor_parts (i.val/128)
  set j := ((LENGTH+i.val)/2^7) ^^^ 1
  have lo : 131072 ≤ j := by omega
  have hi : j < 262144 := by omega
  rw [show sevenX i.val = 4311744512+nodeOff (2*j) by unfold sevenX nodeOff;omega,
    show 4311744512+nodeOff (2*j)+32 = 4311744512+nodeOff (2*j+1) by unfold nodeOff;omega,
    stored.heapAt o.compression _ (by omega) (by omega),stored.heapAt o.compression _ (by omega) (by omega),
    read_node ok.2 (2*j) (by omega) (by unfold TagClass;omega),
    read_node ok.2 (2*j+1) (by omega) (by unfold TagClass;omega),
    read_node ok.2 j (by omega) (by unfold TagClass;omega)]
  conv_rhs => rw [gradedHeap,dite_eq_left ⟨by omega,by omega⟩,ite_eq_right (by omega),
    ite_eq_left (by omega : j < LENGTH/2),ite_eq_left (by omega : j < 524288)]

section
open GradedParent.C2.T

def cut46 (w : Word) := (w <<< (18:Nat)) >>> (18:Nat)

theorem cut46_bit (w : Word) (j : Nat) (hj : j < 64) :
    (cut46 w).getLsbD j = (decide (j < 46) && w.getLsbD j) := by
  simp only [cut46,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft]
  simp [show (18+j < 64) ↔ (j < 46) by omega,
    show 18+j-18=j by omega,show ¬18+j < 18 by omega]

theorem cut_concat (w x y z : Word) :
    (((w ++ cut46 x) ++ y) ++ z) = Rows.narrowStore (((w ++ x) ++ y) ++ z) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [Rows.narrowStore, swapW23_getLsbD _ j hj]
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.zero_add]
  by_cases h1 : j < 128
  · simp only [h1, show j < 238 by omega, ↓reduceIte, decide_true, Bool.true_and]
    rw [swapW23_getLsbD _ j hj]
    simp only [h1, ↓reduceIte]
    rw [BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
    by_cases h0 : j < 64
    · simp only [h0, ↓reduceIte]
    · simp only [h0, show j - 64 < 64 by omega, ↓reduceIte]
  · by_cases h2 : j < 192
    · simp only [h1, h2, ↓reduceIte]
      have lt : j - 64 - 64 < 64 := by omega
      simp only [show ¬(j < 64) by omega, show ¬(j - 64 < 64) by omega, lt, ↓reduceIte]
      rw [cut46_bit x _ lt]
      by_cases h3 : j + 64 < 238
      · simp only [h3, ↓reduceIte, decide_true, Bool.true_and]
        rw [swapW23_getLsbD _ (j + 64) (by omega)]
        simp only [show ¬(j + 64 < 128) by omega, show ¬(j + 64 < 192) by omega,
          show j + 64 - 64 = j by omega, ↓reduceIte]
        rw [BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
        simp only [show ¬(j < 64) by omega, show ¬(j - 64 < 64) by omega, lt,
          show j - 64 - 64 < 46 by omega, ↓reduceIte, decide_true, Bool.true_and]
      · simp [h3, show ¬(j - 64 - 64 < 46) by omega]
    · simp only [h1, h2, show j - 64 < 238 by omega, ↓reduceIte, decide_true, Bool.true_and]
      rw [swapW23_getLsbD _ (j - 64) (by omega)]
      simp only [show ¬(j - 64 < 128) by omega, show j - 64 < 192 by omega,
        show j - 64 + 64 = j by omega, ↓reduceIte]
      rw [BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
      simp only [show ¬(j < 64) by omega, show ¬(j - 64 < 64) by omega,
        show ¬(j - 64 - 64 < 64) by omega, ↓reduceIte]

theorem cut_read (s : MachineState) (dst : s.getReg .x12 = bv 0) :
    readBuffer (seq s sevenMask) 0 32 = Rows.narrowStore (readBuffer s 0 32) := by
  have same : readBuffer (seq s sevenMask) 0 32 = readBuffer (s.setMem (bv 16) (cut46 (s.getMem (bv 16)))) 0 32 := by
    change readBuffer (s.setMem (s.getReg .x12 + signExtend12 16)
      (cut46 (s.getMem (s.getReg .x12 + signExtend12 16)))) 0 32 = _
    rw [dst];rfl
  rw [same,read_digest_words _ 0 (by decide),read_digest_words s 0 (by decide)]
  simp only [MachineState.getMem_setMem_eq,
    MachineState.getMem_setMem_ne (by decide : bv 0 ≠ bv 16),
    MachineState.getMem_setMem_ne (by decide : bv (0+8) ≠ bv 16),
    MachineState.getMem_setMem_ne (by decide : bv (0+24) ≠ bv 16)]
  exact cut_concat _ _ _ _
end

/-- Everything except the scratch digest and temporary registers stays put. -/
structure Reload (s t : MachineState) : Prop where
  keep : Keep s t
  mem : ∀ z : Word, 32 ≤ z.toNat → t.mem z = s.mem z
  x2 : t.getReg .x2 = s.getReg .x2
  x15 : t.getReg .x15 = s.getReg .x15
  x22 : t.getReg .x22 = s.getReg .x22
  x24 : t.getReg .x24 = s.getReg .x24

theorem Reload.frame {s t : MachineState} (k : Reload s t) : Frame s t :=
  ⟨k.keep.save.rest,fun z lo _ => k.mem z (by omega)⟩

theorem Reload.stream {s t : MachineState} (k : Reload s t) {lag b : Nat} {fs : Fields}
    (str : StreamsL lag (shadow s) b fs) (room : Room b fs) : StreamsL lag (shadow t) b fs := by
  have c := str.cursor
  refine str.move (t:=shadow t) room (fun z lo => k.mem z (by unfold proofBase at lo;omega)) ?_ k.x24
  refine ⟨k.x15.trans c.fast,k.x22.trans c.slow,?_⟩
  rw [shadow_x23,k.x2,← shadow_x23];exact c.used

theorem reload_five {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) {s : MachineState} (pc : At 3230 s) (stored : Stored r.2 s)
    (lo : Low s) (k : Consts s) (idx : s.getReg .x19 = bv i.val) :
    Reaches o s (fun t => At 3570 t ∧ Reload s t ∧ t.getReg .x27 = bv (fiveY i.val) ∧
      readBuffer t (fiveY i.val) 32 = nodes (sparse r.2) o.compression (((LENGTH+i.val)/2^5) ^^^ 1)) := by
  refine (fixedJumpB o (q:=3550) (off:=1280) pc (by decide +kernel) (by decide +kernel)).reaches.bind ?_
  rintro _ ⟨p,rfl⟩
  let j := s.setPC (s.pc+signExtend21 1280)
  refine (fixedStraight (o:=o) p five_code (five_ok _)).reaches.bind ?_
  rintro _ ⟨pt,rfl⟩
  let t := seq j fiveCode
  have rr := five_row (s:=j) ⟨lo.tag,lo.trap,lo.idx,lo.bytes,lo.kind,lo.base⟩ (k.pc _)
  have il : i.val < 16777216 := i.isLt
  have eq : (j.getReg .x19).toNat = i.val := by
    change (s.getReg .x19).toNat = _;rw [idx,bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have y := y_five (s:=j) k.x4 k.x8
  rw [eq] at rr y
  have kt : Keep s t := ⟨⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,rfl⟩
  have st : Stored r.2 t := fun z a h => stored z a h
  have row := (cachedFive ok i st)
  refine (compress_cut o pt (by decide +kernel) rr (by unfold fiveX;omega) (by decide)
    (by unfold fiveX;omega) (by decide)).reaches.bind ?_
  rintro v ⟨pv,hv⟩
  apply (trim_cut (e:=1) o pv (Or.inr ⟨rfl,by decide +kernel⟩) ((hv.2.1 _).trans rr.dst)
    (by decide) (by decide) hv).reaches.imp
  rintro w ⟨pw,hw⟩
  have sm : SameRegs t w := ⟨fun z a _ => hw.2.2 z (Or.inr (by omega)),hw.2.1⟩
  have hold : Reload s w := ⟨kt.trans sm.keepR,fun z h => hw.2.2 z (Or.inr h),sm.reg _,sm.reg _,sm.reg _,sm.reg _⟩
  refine ⟨pw,hold,(sm.reg _).trans y,?_⟩
  rcases five_choice i with ⟨hy,hj⟩|⟨hy,hj⟩
  · rw [hy,hj,hw.1,row.1,row.2.1]
    have len : LENGTH = 16777216 := rfl
    rw [rebuild_node o r.2 (2*(262144+i.val/64)+(1-i.val/64%2)) (by omega) (by omega),ite_eq_left (by omega)]
  · rw [hy,hj];exact (cachedFive ok i (hold.frame.stored stored)).2.2

private theorem mask_mem (v : MachineState) (dst : v.getReg .x12 = bv 0) (z : Word) (hz : 32 ≤ z.toNat) :
    (seq v sevenMask).mem z = v.mem z := by
  have ne : z ≠ v.getReg .x12+signExtend12 16 := by
    rw [dst];intro e;rw [e] at hz;exact (by decide : ¬32 ≤ (bv 0 + signExtend12 16).toNat) hz
  exact memFar v (cut46 (v.getMem (v.getReg .x12+signExtend12 16))) ne

private theorem post_read (v : MachineState) (p : Word) :
    readBuffer (v.setPC p) 0 32 = readBuffer v 0 32 := by
  rw [read_digest_words _ 0 (by decide),read_digest_words v 0 (by decide)];rfl

private theorem cut_state {s v : MachineState} {d : Digest}
    (hv : RowResult s v 0 d) (dst : v.getReg .x12 = bv 0) :
    Reload s (seq v sevenMask) ∧ (seq v sevenMask).getReg .x27 = s.getReg .x27 ∧
    readBuffer (seq v sevenMask) 0 32 = GradedParent.C2.T.Rows.narrowStore d := by
  have sm : SameRegs s v := ⟨fun z a _ => hv.2.2 z (Or.inr (by omega)),hv.2.1⟩
  have h := sm.stable.trans (sevenMaskStable dst)
  refine ⟨⟨h.keepR,fun z hz => (mask_mem v dst z hz).trans (hv.2.2 z (Or.inr hz)),
    sm.reg .x2,sm.reg .x15,sm.reg .x22,sm.reg .x24⟩,sm.reg .x27,?_⟩
  exact (cut_read v dst).trans (congrArg GradedParent.C2.T.Rows.narrowStore hv.1)

private theorem after_seven (o : Oracle) {s v : MachineState} {d : Digest}
    (pv : At 3598 v) (hv : RowResult s v 0 d) (dst : v.getReg .x12 = bv 0) :
    Reaches o v (fun w => At 3269 w ∧ Reload s w ∧ w.getReg .x27 = s.getReg .x27 ∧
      readBuffer w 0 32 = GradedParent.C2.T.Rows.narrowStore d) := by
  refine (fixedStraight (o:=o) pv seven_mask (seven_mask_ok dst)).reaches.bind ?_
  rintro u ⟨pw,eu⟩
  have h : Reload s u ∧ u.getReg .x27 = s.getReg .x27 ∧
      readBuffer u 0 32 = GradedParent.C2.T.Rows.narrowStore d := by
    rw [eu]; exact cut_state hv dst
  have jump : FixedCut o u 1 1 0 (fun z => At 3269 z ∧ z = u.setPC (u.pc+signExtend21 2095820)) :=
    fixedJumpB o (p:=3602) (q:=3269) (off:=2095820) pw (by decide +kernel) (by decide +kernel)
  refine jump.reaches.imp ?_
  rintro z ⟨pz,ez⟩
  refine ⟨pz,?_⟩
  rw [ez,post_read]
  have tail : SameRegs u (u.setPC (u.pc+signExtend21 2095820)) := afterJump _ _
  exact ⟨⟨h.1.keep.trans tail.keepR,h.1.mem,(tail.reg _).trans h.1.x2,(tail.reg _).trans h.1.x15,(tail.reg _).trans h.1.x22,(tail.reg _).trans h.1.x24⟩,(tail.reg .x27).trans h.2.1,h.2.2⟩

theorem reload_seven {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) {s : MachineState} (pc : At 3266 s) (stored : Stored r.2 s)
    (tag : s.getReg .x5 = 0) (len : s.getReg .x11 = 64) (kind : s.getReg .x13 = 0)
    (x4 : s.getReg .x4 = 92160#64) (x8 : s.getReg .x8 = 4848661488#64) (idx : s.getReg .x19 = bv i.val) :
    Reaches o s (fun t => At 3269 t ∧ Reload s t ∧ t.getReg .x27 = bv 0 ∧
      readBuffer t 0 32 = nodes (sparse r.2) o.compression (((LENGTH+i.val)/2^7) ^^^ 1)) := by
  refine (fixedJumpB o (q:=3590) (off:=1296) pc (by decide +kernel) (by decide +kernel)).reaches.bind ?_
  rintro _ ⟨p,rfl⟩
  let j := s.setPC (s.pc+signExtend21 1296)
  refine (fixedStraight (o:=o) p seven_code (seven_ok _)).reaches.bind ?_
  rintro _ ⟨pt,rfl⟩
  let t := seq j sevenCode
  have rr := seven_row (s:=j) tag len kind x4 x8
  have il : i.val < 16777216 := i.isLt
  have half := (xor_parts (i.val/128)).1
  have eq : (j.getReg .x19).toNat = i.val := by
    change (s.getReg .x19).toNat = _;rw [idx,bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [eq] at rr
  have kt : Keep s t := ⟨⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,rfl⟩
  have st : Stored r.2 t := fun z a h => stored z a h
  refine (compress_cut o pt (by decide +kernel) rr (by unfold sevenX;omega) (by decide)
    (by unfold sevenX;omega) (by decide)).reaches.bind ?_
  rintro v ⟨pv,hv⟩
  have dst := (hv.2.1 _).trans rr.dst
  refine (after_seven o pv hv dst).imp ?_
  rintro w ⟨pw,kw,ptr,rd⟩
  exact ⟨pw,⟨kt.trans kw.keep,kw.mem,kw.x2,kw.x15,kw.x22,kw.x24⟩,ptr,rd.trans (seven_children ok i st)⟩

end C20B
