import CommitGolfCandidate.C20B.FieldCutAB
import CommitGolfCandidate.C19B.OpenFieldM

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

/-! Values of the `AND`-masked writers. The 46-bit mask agrees with the field's own
remainder mask whenever bits `r..45` of the packed word are clear, which holds for a
stored node whose honest value fits its field, tagged or not. -/

def tagMask : Word := 70368744177663

theorem mask46_fit {s : MachineState} {y r : Nat} {val honest : Digest} (hr : 0 < r) (small : r ≤ 46)
    (al : y%8=0) (read : readBuffer s y 32 = val)
    (low : GradedParent.C2.T.drop240 val = GradedParent.C2.T.drop240 honest)
    (top : (GradedParent.C2.T.swapW23 honest).toNat < 2^(192+r)) :
    s.getMem (bv (y+16)) &&& tagMask = maskRemainder (s.getMem (bv (y+16))) r := by
  have w := read_digest_word s y 2 al (by decide)
  rw [read,show y+8*2 = y+16 by omega] at w
  change _ = s.getMem (bv (y+16)) at w
  rw [← w]
  apply BitVec.eq_of_toNat_eq
  have lhs : (val.extractLsb' (64*2) 64 &&& tagMask).toNat
      = (val.extractLsb' (64*2) 64).toNat % 2^46 := by
    rw [BitVec.toNat_and,show tagMask.toNat = 2^46-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
  have rhs : (maskRemainder (val.extractLsb' (64*2) 64) r).toNat
      = (val.extractLsb' (64*2) 64).toNat % 2^r := by
    have sh : (64 - r) % 64 = 64 - r := Nat.mod_eq_of_lt (by omega)
    unfold maskRemainder
    rw [sh,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
    have e : (2:Nat)^64 = 2^r * 2^(64-r) := by rw [← Nat.pow_add]; congr 1; omega
    rw [e,Nat.mul_mod_mul_right,Nat.mul_div_cancel _ (by positivity)]
  rw [lhs,rhs]
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_mod_two_pow]
  by_cases k1 : k < r
  · simp [k1,show k < 46 by omega]
  · by_cases k2 : k < 46
    · have bit : (val.extractLsb' (64*2) 64).toNat.testBit k = false := by
        rw [← BitVec.getLsbD, BitVec.getLsbD_extractLsb']
        simp only [show k < 64 by omega, decide_true, Bool.true_and]
        have sw : val.getLsbD (128 + k) = (GradedParent.C2.T.swapW23 val).getLsbD (192 + k) := by
          rw [GradedParent.C2.T.swapW23_getLsbD _ (192 + k) (by omega)]
          simp [show ¬(192 + k < 128) by omega, show ¬(192 + k < 192) by omega,
            show 192 + k - 64 = 128 + k by omega]
        rw [show 64 * 2 + k = 128 + k by omega, sw]
        have a := congrArg (fun z : BitVec 240 => z.getLsbD (192 + k)) low
        simp only [GradedParent.C2.T.drop240, BitVec.getLsbD_extractLsb', Nat.zero_add,
          decide_eq_true (show 192 + k < 240 by omega), Bool.true_and] at a
        rw [a, BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le top (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [bit]; simp [k1, k2]
    · simp [k1, k2]

theorem write_first_valuesM {s : MachineState} {e a b u y d r : Nat}
    (c : Cursor e b u s) (ha : e+d = a) (ds : d+24 < 2048) (src : s.getReg .x27 = bv y) (hi : a+24 < 2^64)
    (sep : y+32 ≤ a) (used : u < 64) :
    let t := seq s (writeFirstM d r)
    t.mem = (storeFast s a y).mem ∧
    t.getReg .x1 = s.getMem (bv (y+16)) &&& s.getReg .x14 ∧
    t.getReg .x24 = (s.getReg .x24 ||| ((s.getMem (bv (y+16)) &&& s.getReg .x14) <<< u)) := by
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
  have shift : u % 18446744073709551616 % 64 = u := by omega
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
  simp (disch := decide) only [seq, writeFirstM, List.foldl_cons, List.foldl_nil, execInstrBr,
    MachineState.getReg_setPC, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq,
    getReg_setMem, MachineState.getMem_setPC, MachineState.getMem_setReg, memPC, memReg,
    c.fast, c.used, src, add0, add8, add16, add24, s0, s8, s16, shift, BitVec.toNat_ofNat,
    MachineState.getMem_setMem_ne d8, MachineState.getMem_setMem_ne d16,
    MachineState.getMem_setMem_ne d16', MachineState.getMem_setMem_ne d16'',
    MachineState.getMem_setMem_ne d24, MachineState.getMem_setMem_ne d24',
    storeFast, Nat.reducePow, and_true]
  rfl

theorem write_first_valuesBM {s : MachineState} {e a b u y d r : Nat}
    (c : CursorX e b u s) (ha : e+d = a) (ds : d+24 < 2048) (src : s.getReg .x27 = bv y) (hi : a+24 < 2^64)
    (sep : y+32 ≤ a) (used : u < 64) :
    let t := seq s (writeFirstBM d r)
    t.mem = (storeFast s a y).mem ∧
    t.getReg .x1 = s.getMem (bv (y+16)) &&& s.getReg .x14 ∧
    t.getReg .x24 = (s.getReg .x24 ||| ((s.getMem (bv (y+16)) &&& s.getReg .x14) <<< u)) := by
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
  have shift : u % 18446744073709551616 % 64 = u := by omega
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
  simp (disch := decide) only [seq, writeFirstBM, List.foldl_cons, List.foldl_nil, execInstrBr,
    MachineState.getReg_setPC, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq,
    getReg_setMem, MachineState.getMem_setPC, MachineState.getMem_setReg, memPC, memReg,
    c.fast, c.used, src, add0, add8, add16, add24, s0, s8, s16, shift, BitVec.toNat_ofNat,
    MachineState.getMem_setMem_ne d8, MachineState.getMem_setMem_ne d16,
    MachineState.getMem_setMem_ne d16', MachineState.getMem_setMem_ne d16'',
    MachineState.getMem_setMem_ne d24, MachineState.getMem_setMem_ne d24',
    storeFast, Nat.reducePow, and_true]
  rfl

theorem field_cutM (o : Oracle) {p e d a b u y r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldM d r) = true) (bd : p+18 ≤ 4937)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (fit : s.getMem (bv (y+16)) &&& s.getReg .x14 = maskRemainder (s.getMem (bv (y+16))) r)
    (c : Cursor e b u s) (ha : e+d = a) (dal : d%8=0) (ds : d+24 < 2048)
    (hy : s.getReg .x27 = bv y) (aw : Window a) (bw : Window b)
    (yw : Readable y) (sep : y+32 ≤ a) :
    FixedCut o s (13+5*((u+r)/64)) (13+5*((u+r)/64)) 0
      (fun v => At (p+18) v ∧ Emitted e s v a b u y r) := by
  rw [fieldM,covers_append] at cov
  rw [show 13+5*((u+r)/64) = 11+(2+5*((u+r)/64)) by omega]
  have aw' : Window (e+d) := by rw [ha]; exact aw
  let t := seq s (writeFirstM d r)
  have stable : Stable s t := ⟨frameM r c.fast aw' ds,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have vals := write_first_valuesM (r := r) c ha ds hy (by have := aw.2.1; omega) sep hu
  have num : t.getReg .x2 = bv (u+r) := by
    change s.getReg .x23 + signExtend12 (BitVec.ofNat 12 r) = _
    rw [c.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have cur : Cursor e b u t := ⟨c.fast,c.slow,c.used⟩
  refine (fixedStraight pc cov.1 (firstM_ok r c.fast hy aw' dal ds yw)).bind
    (m := 2+5*((u+r)/64)) (d := 2+5*((u+r)/64)) (r := 0) ?_
  rintro _ ⟨pt,rfl⟩
  apply (tail_cutK o pt cov.2 (by simp only [writeFirstM,List.length_cons,List.length_nil]; omega)
    hu small bw stable cur num (stable.x11.trans k64) vals.1 (vals.2.1.trans fit)
    (by rw [vals.2.2,fit])).imp
  rintro v ⟨pv,ev⟩
  exact ⟨by simpa [writeFirstM] using pv,ev⟩

theorem field_cutAM (o : Oracle) {p e d a b u y r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldAM d r) = true) (bd : p+17 ≤ 4937)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (fit : s.getMem (bv (y+16)) &&& s.getReg .x14 = maskRemainder (s.getMem (bv (y+16))) r)
    (c : Cursor e b u s) (ha : e+d = a) (dal : d%8=0) (ds : d+24 < 2048)
    (hy : s.getReg .x27 = bv y) (aw : Window a) (bw : Window b)
    (yw : Readable y) (sep : y+32 ≤ a) :
    FixedCut o s (12+5*((u+r)/64)) (12+5*((u+r)/64)) 0
      (fun v => At (p+17) v ∧ Emitted e s (shadow v) a b u y r) := by
  rw [fieldAM,covers_append] at cov
  rw [show 12+5*((u+r)/64) = 11+(1+5*((u+r)/64)) by omega]
  have aw' : Window (e+d) := by rw [ha]; exact aw
  let t := seq s (writeFirstM d r)
  have stable : Stable s t := ⟨frameM r c.fast aw' ds,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have vals := write_first_valuesM (r := r) c ha ds hy (by have := aw.2.1; omega) sep hu
  have num : t.getReg .x2 = bv (u+r) := by
    change s.getReg .x23 + signExtend12 (BitVec.ofNat 12 r) = _
    rw [c.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have cur : Cursor e b u t := ⟨c.fast,c.slow,c.used⟩
  refine (fixedStraight pc cov.1 (firstM_ok r c.fast hy aw' dal ds yw)).bind
    (m := 1+5*((u+r)/64)) (d := 1+5*((u+r)/64)) (r := 0) ?_
  rintro _ ⟨pt,rfl⟩
  apply (tail_cutA o pt cov.2 (by simp only [writeFirstM,List.length_cons,List.length_nil]; omega)
    hu small bw stable cur num (stable.x11.trans k64) vals.1 (vals.2.1.trans fit)
    (by rw [vals.2.2,fit])).imp
  rintro v ⟨pv,ev⟩
  exact ⟨by simpa [writeFirstM] using pv,ev⟩

theorem field_cutBM (o : Oracle) {p e d a b u y r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldBM d r) = true) (bd : p+17 ≤ 4937)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (fit : s.getMem (bv (y+16)) &&& s.getReg .x14 = maskRemainder (s.getMem (bv (y+16))) r)
    (c : CursorX e b u s) (ha : e+d = a) (dal : d%8=0) (ds : d+24 < 2048)
    (hy : s.getReg .x27 = bv y) (aw : Window a) (bw : Window b)
    (yw : Readable y) (sep : y+32 ≤ a) :
    FixedCut o s (12+5*((u+r)/64)) (12+5*((u+r)/64)) 0
      (fun v => At (p+17) v ∧ Emitted e s v a b u y r) := by
  rw [fieldBM,covers_append] at cov
  rw [show 12+5*((u+r)/64) = 11+(1+5*((u+r)/64)) by omega]
  have aw' : Window (e+d) := by rw [ha]; exact aw
  let t := seq s (writeFirstBM d r)
  have stable : Stable s t := ⟨frameBM r c.fast aw' ds,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have vals := write_first_valuesBM (r := r) c ha ds hy (by have := aw.2.1; omega) sep hu
  have num : t.getReg .x23 = bv (u+r) := by
    change s.getReg .x2 + signExtend12 (BitVec.ofNat 12 r) = _
    rw [c.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have cur : CursorX e b u t := ⟨c.fast,c.slow,c.used⟩
  refine (fixedStraight pc cov.1 (firstBM_ok r c.fast hy aw' dal ds yw)).bind
    (m := 1+5*((u+r)/64)) (d := 1+5*((u+r)/64)) (r := 0) ?_
  rintro _ ⟨pt,rfl⟩
  apply (tail_cutB o pt cov.2 (by simp only [writeFirstBM,List.length_cons,List.length_nil]; omega)
    hu small bw stable cur num (stable.x11.trans k64) vals.1 (vals.2.1.trans fit)
    (by rw [vals.2.2,fit])).imp
  rintro v ⟨pv,ev⟩
  exact ⟨by simpa [writeFirstBM] using pv,ev⟩

theorem emitM (o : Oracle) {s : MachineState} {lag b p y r : Nat} {fs : Fields} {val : Digest}
    (pc : At p s) (cov : covers p (fieldM lag r) = true) (bd : p+18 ≤ 4937)
    (dal : lag%8=0) (ds : lag+24 < 2048)
    (hr : 0 < r) (small : r < 64) (k64 : s.getReg .x11 = 64) (h : StreamsL lag s b fs)
    (room : Room b (fs++[(192+r,val)])) (hy : s.getReg .x27 = bv y)
    (al : y%8=0) (sep : y+32 ≤ proofBase) (read : readBuffer s y 32 = val)
    (fit : s.getMem (bv (y+16)) &&& s.getReg .x14 = maskRemainder (s.getMem (bv (y+16))) r) :
    Reaches o s (fun t => At (p+18) t ∧ Stable s t ∧ StreamsL (lag+24) t b (fs++[(192+r,val)]) ∧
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
  apply (field_cutM o pc cov bd (by omega) small k64 fit h.cursor back dal ds hy aw bw
    ⟨by unfold proofBase at sep;omega,al⟩ (sep.trans aw.1)).reaches.imp
  rintro t ⟨pt,e⟩
  refine ⟨pt,e.stable,?_,e.frame aw bw⟩
  rw [← read]
  exact extend_field h (by change fastEnd fs - lag + (lag+24) = fastEnd fs + 24; omega) hr small space (by have := bw.2.1; unfold slowEnd at *; omega) al e

theorem stable_x7 {s t : MachineState} (h : Stable s t) : t.getReg .x7 = s.getReg .x7 :=
  congrArg (fun z : Word × Word × Word × Word × Word × Word => z.2.2.2.2.2) h.hi

theorem write_first_valuesMZ {s : MachineState} {e a b u y d : Nat}
    (c : Cursor e b u s) (ha : e+d = a) (ds : d+24 < 2048) (src : s.getReg .x27 = bv y) (hi : a+24 < 2^64)
    (sep : y+32 ≤ a) (used : u < 64) :
    let t := seq s (writeFirstMZ d)
    t.mem = (storeFast s a y).mem ∧
    t.getReg .x1 = s.getMem (bv (y+16)) &&& s.getReg .x14 ∧
    t.getReg .x24 = (s.getReg .x24 ||| ((s.getMem (bv (y+16)) &&& s.getReg .x14) <<< u)) := by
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
  have shift : u % 18446744073709551616 % 64 = u := by omega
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
  simp (disch := decide) only [seq, writeFirstMZ, List.foldl_cons, List.foldl_nil, execInstrBr,
    MachineState.getReg_setPC, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq,
    getReg_setMem, MachineState.getMem_setPC, MachineState.getMem_setReg, memPC, memReg,
    c.fast, c.used, src, add0, add8, add16, add24, s0, s8, s16, shift, BitVec.toNat_ofNat,
    MachineState.getMem_setMem_ne d8, MachineState.getMem_setMem_ne d16,
    MachineState.getMem_setMem_ne d16', MachineState.getMem_setMem_ne d16'',
    MachineState.getMem_setMem_ne d24, MachineState.getMem_setMem_ne d24',
    storeFast, Nat.reducePow, and_true]
  rfl

theorem spill_valuesZ {s : MachineState} {b u : Nat} (slow : s.getReg .x22 = bv b)
    (used : s.getReg .x23 = bv u) (hu : u < 64) (h : 0 < u) :
    let t := seq s spillZ
    t.mem = (s.setMem (bv b) (s.getReg .x24)).mem ∧
    t.getReg .x24 = (s.getReg .x1 >>> (64-u)) := by
  have sh : (s.getReg .x0 - s.getReg .x23).toNat % 64 = 64-u := by
    rw [used, show s.getReg .x0 = 0#64 from rfl, BitVec.toNat_sub, bv, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show u < 2^64 by omega), show (0#64).toNat = 0 from rfl, Nat.add_zero,
      Nat.mod_eq_of_lt (show 2^64-u < 2^64 by omega)]
    omega
  simp (disch := decide) only [seq, spillZ, List.foldl_cons, List.foldl_nil, execInstrBr,
    MachineState.getReg_setPC, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq,
    getReg_setMem, memPC, memReg, slow, show signExtend12 0 = 0#64 by rfl, BitVec.add_zero, sh, and_true]
  rfl

theorem spill_cutZ {s : MachineState} {p a b u : Nat} (o : Oracle)
    (pc : At p s) (code : covers p spillZ = true) (c : Cursor a b u s)
    (hu : u < 64) (ge : 0 < u) (bw : Window b) :
    FixedCut o s 5 5 0 (fun v => At (p+5) v ∧ Stable s v ∧ v.getReg .x15 = bv a ∧
      v.getReg .x22 = bv (b+8) ∧ v.getReg .x23 = bv u + signExtend12 4032 ∧
      v.mem = (s.setMem (bv b) (s.getReg .x24)).mem ∧
      v.getReg .x24 = s.getReg .x1 >>> (64-u)) := by
  obtain ⟨lo,hi,al⟩ := bw
  have ok := offset8 (i := 0) (x := 0) c.slow rfl (by omega) al (by decide)
  have valid : linearOK s spillZ := by
    simp (disch := decide) only [spillZ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,ok,↓reduceIte]
    simp
  apply (fixedStraight pc code valid).imp
  rintro _ ⟨hp,rfl⟩
  have st : Protect s (s.setMem (s.getReg .x22 + signExtend12 0) (s.getReg .x24)) :=
    store8 (x := 0) c.slow rfl (by omega) (by omega) _
  have sub : s.getReg .x23 + signExtend12 4032 = bv u + signExtend12 4032 := by rw [c.used]
  have add : s.getReg .x22 + signExtend12 8 = bv (b+8) := by
    rw [c.slow]; exact BitVec.ofNat_add_ofNat b 8
  have sv := spill_valuesZ c.slow c.used hu ge
  exact ⟨hp,⟨st,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,c.fast,add,sub,sv.1,sv.2⟩

theorem field_endZ {s : MachineState} {p r : Nat} (o : Oracle)
    (pc : At p s) (op : atWord p = some (.ADDI .x23 .x23 (BitVec.ofNat 12 r))) :
    FixedCut o s 1 1 0 (fun v => At (p+1) v ∧ Stable s v ∧ v.mem = s.mem ∧
      v.getReg .x24 = s.getReg .x24 ∧ v.getReg .x15 = s.getReg .x15 ∧
      v.getReg .x22 = s.getReg .x22 ∧
      v.getReg .x23 = s.getReg .x23 + signExtend12 (BitVec.ofNat 12 r)) := by
  have lt : p < 10819 := by by_contra h; simp [atWord,h] at op
  apply (fixedOrd (o := o) pc op (by simp)
    (t := execInstrBr s (.ADDI .x23 .x23 (BitVec.ofNat 12 r))) rfl).imp
  rintro _ rfl
  exact ⟨pc_next pc (by omega),⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    rfl,rfl,rfl,rfl,rfl⟩

/-- Shared tail of `fieldMZ`: the old count against `x7 = 64-r`, spill, then the count update. -/
theorem tail_cutZ (o : Oracle) {p e a b u y r : Nat} {s t : MachineState}
    (pt : At p t) (code : covers p (.BLTU .x23 .x7 24 :: (spillZ ++ [.ADDI .x23 .x23 (BitVec.ofNat 12 r)])) = true)
    (bd : p+7 ≤ 4937)
    (hu : u < 64) (hr : 0 < r) (small : r < 64) (bw : Window b)
    (stable : Stable s t) (cur : Cursor e b u t) (k7 : t.getReg .x7 = bv (64-r))
    (mem : t.mem = (storeFast s a y).mem)
    (x1 : t.getReg .x1 = maskRemainder (s.getMem (bv (y+16))) r)
    (x24 : t.getReg .x24 = s.getReg .x24 ||| (maskRemainder (s.getMem (bv (y+16))) r <<< u)) :
    FixedCut o t (2+5*((u+r)/64)) (2+5*((u+r)/64)) 0
      (fun v => At (p+7) v ∧ Emitted e s v a b u y r) := by
  obtain ⟨br,code⟩ := covers_at code
  rw [covers_append] at code
  have last : atWord (p+6) = some (.ADDI .x23 .x23 (BitVec.ofNat 12 r)) := (covers_at code.2).1
  have lt : (t.getReg .x23).ult (t.getReg .x7) = true ↔ u+r < 64 := by
    rw [BitVec.ult_iff_toNat_lt,cur.used,k7]
    change u%18446744073709551616 < (64-r)%18446744073709551616 ↔ _
    rw [Nat.mod_eq_of_lt (show u < 18446744073709551616 by omega),
      Nat.mod_eq_of_lt (show 64-r < 18446744073709551616 by omega)]
    omega
  have keep (z : Word) : Stable s (t.setPC z) :=
    stable.trans ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have addr (x : Nat) (hx : x + r < 2^64) : bv x + signExtend12 (BitVec.ofNat 12 r) = bv (x+r) := by
    rw [smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  by_cases h : u+r < 64
  · rw [Nat.div_eq_of_lt h]
    let n := t.setPC (t.pc+signExtend13 24)
    have step : FixedCut o t 1 1 0 (· = n) := fixedOrd pt br (by simp) (by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,lt,h,↓reduceIte,n])
    have hp : At (p+6) n := by
      change (t.pc+signExtend13 24).toNat = _
      rw [BitVec.toNat_add,pt,show (signExtend13 24).toNat=24 by decide,two_pow_64]; omega
    refine step.bind (m := 1) (d := 1) (r := 0) ?_
    rintro _ rfl
    apply (field_endZ o hp last).imp
    rintro v ⟨pv,hv,mv,carry,fa,sl,used⟩
    refine ⟨pv,⟨?_,(keep _).trans hv, fun _ => ⟨mv.trans mem,carry.trans x24⟩,
      fun ge => False.elim (by omega)⟩⟩
    rw [Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]
    refine ⟨fa.trans cur.fast,sl.trans cur.slow,?_⟩
    rw [used]; change t.getReg .x23 + _ = _
    rw [cur.used]; exact addr u (by omega)
  · rw [show (u+r)/64=1 by omega]
    let n := t.setPC (t.pc+4)
    have step : FixedCut o t 1 1 0 (· = n) := fixedOrd pt br (by simp) (by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,lt,h,↓reduceIte,n])
    have hp : At (p+1) n := pc_next pt (by omega)
    refine step.bind (m := 6) (d := 6) (r := 0) ?_
    rintro _ rfl
    refine (spill_cutZ o hp code.1 (a := e) (b := b) (u := u)
      ⟨cur.fast,cur.slow,cur.used⟩ hu (by omega) bw).bind (m := 1) (d := 1) (r := 0) ?_
    rintro v ⟨pv,hv,fv,sv,xv,mv,cv⟩
    apply (field_endZ o pv last).imp
    rintro z ⟨pz,hz,mz,cz,fz,sz,uz⟩
    refine ⟨pz,⟨?_,((keep _).trans hv).trans hz,fun lt' => False.elim (by omega),?_⟩⟩
    · rw [show (u+r)/64=1 by omega, show (u+r)%64=u+r-64 by omega]
      refine ⟨fz.trans fv,sz.trans sv,?_⟩
      rw [uz,xv,BitVec.add_assoc,show signExtend12 4032 = BitVec.ofNat 64 (2^64-64) by decide,
        smallOff (show r < 2048 by omega),BitVec.ofNat_add_ofNat,BitVec.ofNat_add_ofNat]
      unfold bv
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      omega
    · intro _
      constructor
      · rw [mz,mv]
        have mem' : n.mem = (storeFast s a y).mem := mem
        have carry : n.getReg .x24 = s.getReg .x24 ||| (maskRemainder (s.getMem (bv (y+16))) r <<< u) := x24
        simp only [MachineState.setMem,mem',carry]
      · rw [cz,cv]
        exact congrArg (fun x : Word => x >>> (64-u)) x1

theorem field_cutMZ (o : Oracle) {p e d a b u y r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldMZ d r) = true) (bd : p+17 ≤ 4937)
    (hu : u < 64) (hr : 0 < r) (small : r < 64) (k7 : s.getReg .x7 = bv (64-r))
    (fit : s.getMem (bv (y+16)) &&& s.getReg .x14 = maskRemainder (s.getMem (bv (y+16))) r)
    (c : Cursor e b u s) (ha : e+d = a) (dal : d%8=0) (ds : d+24 < 2048)
    (hy : s.getReg .x27 = bv y) (aw : Window a) (bw : Window b)
    (yw : Readable y) (sep : y+32 ≤ a) :
    FixedCut o s (12+5*((u+r)/64)) (12+5*((u+r)/64)) 0
      (fun v => At (p+17) v ∧ Emitted e s v a b u y r) := by
  rw [fieldMZ,covers_append] at cov
  rw [show 12+5*((u+r)/64) = 10+(2+5*((u+r)/64)) by omega]
  have aw' : Window (e+d) := by rw [ha]; exact aw
  let t := seq s (writeFirstMZ d)
  have stable : Stable s t := ⟨frameMZ c.fast aw' ds,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have vals := write_first_valuesMZ (b := b) c ha ds hy (by have := aw.2.1; omega) sep hu
  have cur : Cursor e b u t := ⟨c.fast,c.slow,c.used⟩
  refine (fixedStraight pc cov.1 (firstMZ_ok c.fast hy aw' dal ds yw)).bind
    (m := 2+5*((u+r)/64)) (d := 2+5*((u+r)/64)) (r := 0) ?_
  rintro _ ⟨pt,rfl⟩
  apply (tail_cutZ o pt cov.2 (by simp only [writeFirstMZ,List.length_cons,List.length_nil]; omega)
    hu hr small bw stable cur ((stable_x7 stable).trans k7) vals.1 (vals.2.1.trans fit)
    (by rw [vals.2.2,fit])).imp
  rintro v ⟨pv,ev⟩
  exact ⟨by simpa [writeFirstMZ] using pv,ev⟩

theorem emitMZ (o : Oracle) {s : MachineState} {lag b p y r : Nat} {fs : Fields} {val : Digest}
    (pc : At p s) (cov : covers p (fieldMZ lag r) = true) (bd : p+17 ≤ 4937)
    (dal : lag%8=0) (ds : lag+24 < 2048)
    (hr : 0 < r) (small : r < 64) (k7 : s.getReg .x7 = bv (64-r)) (h : StreamsL lag s b fs)
    (room : Room b (fs++[(192+r,val)])) (hy : s.getReg .x27 = bv y)
    (al : y%8=0) (sep : y+32 ≤ proofBase) (read : readBuffer s y 32 = val)
    (fit : s.getMem (bv (y+16)) &&& s.getReg .x14 = maskRemainder (s.getMem (bv (y+16))) r) :
    Reaches o s (fun t => At (p+17) t ∧ Stable s t ∧ StreamsL (lag+24) t b (fs++[(192+r,val)]) ∧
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
  apply (field_cutMZ o pc cov bd (by omega) hr small k7 fit h.cursor back dal ds hy aw bw
    ⟨by unfold proofBase at sep;omega,al⟩ (sep.trans aw.1)).reaches.imp
  rintro t ⟨pt,e⟩
  refine ⟨pt,e.stable,?_,e.frame aw bw⟩
  rw [← read]
  exact extend_field h (by change fastEnd fs - lag + (lag+24) = fastEnd fs + 24; omega) hr small space (by have := bw.2.1; unfold slowEnd at *; omega) al e

theorem emitAM (o : Oracle) {s : MachineState} {lag b p y r : Nat} {fs : Fields} {val : Digest}
    (pc : At p s) (cov : covers p (fieldAM lag r) = true) (bd : p+17 ≤ 4937)
    (dal : lag%8=0) (ds : lag+24 < 2048)
    (hr : 0 < r) (small : r < 64) (k64 : s.getReg .x11 = 64) (h : StreamsL lag s b fs)
    (room : Room b (fs++[(192+r,val)])) (hy : s.getReg .x27 = bv y)
    (al : y%8=0) (sep : y+32 ≤ proofBase) (read : readBuffer s y 32 = val)
    (fit : s.getMem (bv (y+16)) &&& s.getReg .x14 = maskRemainder (s.getMem (bv (y+16))) r) :
    Reaches o s (fun t => At (p+17) t ∧ Stable s t ∧ StreamsL (lag+24) (shadow t) b (fs++[(192+r,val)]) ∧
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
  apply (field_cutAM o pc cov bd (by omega) small k64 fit h.cursor back dal ds hy aw bw
    ⟨by unfold proofBase at sep;omega,al⟩ (sep.trans aw.1)).reaches.imp
  rintro t ⟨pt,e⟩
  refine ⟨pt,e.stable.of_shadow,?_,e.frame aw bw⟩
  rw [← read]
  exact extend_field h (by change fastEnd fs - lag + (lag+24) = fastEnd fs + 24; omega) hr small space (by have := bw.2.1; unfold slowEnd at *; omega) al e

theorem emitBM (o : Oracle) {s : MachineState} {lag b p y r : Nat} {fs : Fields} {val : Digest}
    (pc : At p s) (cov : covers p (fieldBM lag r) = true) (bd : p+17 ≤ 4937)
    (dal : lag%8=0) (ds : lag+24 < 2048)
    (hr : 0 < r) (small : r < 64) (k64 : s.getReg .x11 = 64) (h : StreamsL lag (shadow s) b fs)
    (room : Room b (fs++[(192+r,val)])) (hy : s.getReg .x27 = bv y)
    (al : y%8=0) (sep : y+32 ≤ proofBase) (read : readBuffer s y 32 = val)
    (fit : s.getMem (bv (y+16)) &&& s.getReg .x14 = maskRemainder (s.getMem (bv (y+16))) r) :
    Reaches o s (fun t => At (p+17) t ∧ Stable s t ∧ StreamsL (lag+24) t b (fs++[(192+r,val)]) ∧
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
  apply (field_cutBM o pc cov bd (by omega) small k64 fit cx back dal ds hy aw bw
    ⟨by unfold proofBase at sep;omega,al⟩ (sep.trans aw.1)).reaches.imp
  rintro t ⟨pt,e⟩
  refine ⟨pt,e.stable,?_,e.frame aw bw⟩
  have rb : readBuffer (shadow s) y 32 = readBuffer s y 32 := rfl
  rw [← read,← rb]
  exact extend_field h (by change fastEnd fs - lag + (lag+24) = fastEnd fs + 24; omega) hr small space (by have := bw.2.1; unfold slowEnd at *; omega) al e.unshadow

theorem storeFast_selfBT (s : MachineState) (a : Nat) :
    (storeFast s a a).mem = (s.setMem (bv (a+16)) (s.getMem (bv (a+24)))).mem := by
  funext z
  simp only [storeFast,MachineState.setMem,MachineState.getMem]
  by_cases h3 : z = bv (a+16)
  · subst h3; simp
  · by_cases h2 : z = bv (a+8)
    · subst h2; simp [h3]
    · by_cases h1 : z = bv a
      · subst h1; simp [h3,h2]
      · simp [h3,h2,h1]

private theorem stable_setPCBT (s : MachineState) (z : Word) : Stable s (s.setPC z) :=
  ⟨Protect.refl _, MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC,
   MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC,
   MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC,
   MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC,
   by simp only [Hi,MachineState.getReg_setPC]⟩

theorem coreBT_values {s : MachineState} {e a b u r : Nat}
    (c : CursorX e b u s) (dst : s.getReg .x12 = bv a) (aw : Window a)
    (small : r < 64) (used : u < 64) :
    let t := seq s (coreBT r)
    t.mem = (storeFast s a a).mem ∧
    t.getReg .x1 = (s.getMem (bv (a+16)) &&& s.getReg .x14) ∧
    t.getReg .x24 = (s.getReg .x24 ||| ((s.getMem (bv (a+16)) &&& s.getReg .x14) <<< u)) ∧
    t.getReg .x23 = bv (u+r) := by
  have addOff (base : Nat) (off : Nat) (h : off < 2048) :
      bv base + signExtend12 (BitVec.ofNat 12 off) = bv (base+off) := by
    rw [smallOff h]
    exact BitVec.ofNat_add_ofNat _ _
  have add16 : bv a + signExtend12 (BitVec.ofNat 12 16) = bv (a+16) := addOff a 16 (by decide)
  have add24 : bv a + signExtend12 (BitVec.ofNat 12 24) = bv (a+24) := addOff a 24 (by decide)
  have shift : u % 18446744073709551616 % 64 = u := by omega
  have memeq : (seq s (coreBT r)).mem =
      (s.setMem (bv (a+16)) (s.getMem (bv (a+24)))).mem := by
    simp (disch := decide) only [seq,coreBT,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      getReg_setMem,MachineState.getMem_setPC,MachineState.getMem_setReg,memPC,memReg,
      dst]
    rw [show bv a + signExtend12 16 = bv (a+16) from add16,
        show bv a + signExtend12 24 = bv (a+24) from add24]
    rfl
  have x1eq : (seq s (coreBT r)).getReg .x1 =
      (s.getMem (bv (a+16)) &&& s.getReg .x14) := by
    simp (disch := decide) only [seq,coreBT,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      getReg_setMem,MachineState.getMem_setPC,MachineState.getMem_setReg,memPC,memReg,
      dst]
    rw [show bv a + signExtend12 16 = bv (a+16) from add16]
  have x24eq : (seq s (coreBT r)).getReg .x24 =
      (s.getReg .x24 ||| (((s.getMem (bv (a+16)) &&& s.getReg .x14) <<< u))) := by
    simp (disch := decide) only [seq,coreBT,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      getReg_setMem,MachineState.getMem_setPC,MachineState.getMem_setReg,memPC,memReg,
      dst]
    rw [show bv a + signExtend12 16 = bv (a+16) from add16]
    simp only [c.used]
    have hbu : ((bv u).toNat % 64) = u := by
      simpa only [bv,BitVec.toNat_ofNat,two_pow_64] using shift
    rw [hbu]
  have x23eq : (seq s (coreBT r)).getReg .x23 = bv (u+r) := by
    simp (disch := decide) only [seq,coreBT,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      getReg_setMem,MachineState.getMem_setPC,MachineState.getMem_setReg,memPC,memReg,
      dst,add16,add24,BitVec.toNat_ofNat]
    change s.getReg .x2 + signExtend12 (BitVec.ofNat 12 r) = bv (u+r)
    rw [c.used,smallOff (by omega)]
    exact BitVec.ofNat_add_ofNat _ _
  exact ⟨memeq.trans (storeFast_selfBT s a).symm,x1eq,x24eq,x23eq⟩

theorem field_cutBT (o : Oracle) {p e d a b u r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldBT d r) = true) (bd : p+17 ≤ 4937)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (fit : s.getMem (bv (a+16)) &&& s.getReg .x14 = maskRemainder (s.getMem (bv (a+16))) r)
    (c : CursorX e b u s) (ha : e+d = a)
    (dst : s.getReg .x12 = bv a) (aw : Window a) (bw : Window b) :
    FixedCut o s (9+5*((u+r)/64)) (9+5*((u+r)/64)) 0
      (fun v => At (p+17) v ∧ Emitted e s v a b u a r) := by
  rw [fieldBT,writeFirstBT,List.append_assoc,covers_append] at cov
  rw [show (coreBT r).length = 7 from rfl] at cov
  obtain ⟨covCore,covSkipTail⟩ := cov
  rw [covers_append] at covSkipTail
  obtain ⟨covSkip,covTail⟩ := covSkipTail
  rw [show skipBT.length = 4 from rfl] at covTail
  obtain ⟨opJal,_⟩ := covers_at covSkip
  have hp7 : p+7 < 10819 := by by_contra h; simp [atWord,h] at opJal
  have dest : tgt (p+7) (signExtend21 16).toNat = some (p+11) := by
    unfold tgt
    have hmod : (4096 + 4 * (p+7) + 16) % 18446744073709551616 = 4096 + 4 * (p+11) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [show (signExtend21 16).toNat = 16 by decide,hmod]
    rw [ite_eq_left (by constructor <;> omega)]
    congr 1; omega
  let t0 := seq s (coreBT r)
  have stable0 : Stable s t0 :=
    ⟨frameCoreBT r dst aw,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have cur0 : CursorX e b u t0 := ⟨c.fast,c.slow,c.used⟩
  have vals := coreBT_values (r:=r) (e:=e) (a:=a) (b:=b) (u:=u) c dst aw small hu
  have mem0 : t0.mem = (storeFast s a a).mem := vals.1
  have x1_0 : t0.getReg .x1 = maskRemainder (s.getMem (bv (a+16))) r := vals.2.1.trans fit
  have x24_0 : t0.getReg .x24 = s.getReg .x24 ||| (maskRemainder (s.getMem (bv (a+16))) r <<< u) := by
    rw [vals.2.2.1,fit]
  have num0 : t0.getReg .x23 = bv (u+r) := vals.2.2.2
  have size0 : t0.getReg .x11 = 64 := stable0.x11.trans k64
  rw [show 9+5*((u+r)/64) = 7+(1+(1+5*((u+r)/64))) by omega]
  refine (fixedStraight pc covCore (coreBT_ok r dst aw)).bind
    (m := 1+(1+5*((u+r)/64))) (d := 1+(1+5*((u+r)/64))) (r := 0) ?_
  rintro _ ⟨pt0,rfl⟩
  have jalStep : FixedCut o (seq s (coreBT r)) 1 1 0
      (fun v => At (p+11) v ∧ v = (seq s (coreBT r)).setPC ((seq s (coreBT r)).pc + signExtend21 16)) := by
    apply (fixedOrd (o:=o) pt0 opJal (by simp)
      (t := execInstrBr (seq s (coreBT r)) (.JAL .x0 16)) rfl).imp
    rintro _ rfl
    exact ⟨pc_branch pt0 (signExtend21 16) rfl dest,rfl⟩
  refine jalStep.bind (m := 1+5*((u+r)/64)) (d := 1+5*((u+r)/64)) (r := 0) ?_
  rintro _ ⟨pt1,rfl⟩
  let z := (seq s (coreBT r)).pc + signExtend21 16
  let w := (seq s (coreBT r)).setPC z
  have st1 : Stable s w := stable0.trans (stable_setPCBT (seq s (coreBT r)) z)
  have cur1 : CursorX e b u w :=
    ⟨MachineState.getReg_setPC.trans cur0.fast,
     MachineState.getReg_setPC.trans cur0.slow,
     MachineState.getReg_setPC.trans cur0.used⟩
  have mem1 : w.mem = (storeFast s a a).mem := mem0
  have x1_1 : w.getReg .x1 = maskRemainder (s.getMem (bv (a+16))) r :=
    MachineState.getReg_setPC.trans x1_0
  have x24_1 : w.getReg .x24 = s.getReg .x24 ||| (maskRemainder (s.getMem (bv (a+16))) r <<< u) :=
    MachineState.getReg_setPC.trans x24_0
  have num1 : w.getReg .x23 = bv (u+r) := MachineState.getReg_setPC.trans num0
  have size1 : w.getReg .x11 = 64 := MachineState.getReg_setPC.trans size0
  apply (tail_cutB (o:=o) (s:=s) (a:=a) (y:=a) (e:=e) (b:=b) (u:=u) (r:=r)
    pt1 covTail (by omega) hu small bw st1 cur1 num1 size1 mem1 x1_1 x24_1).imp
  rintro v ⟨pv,ev⟩
  exact ⟨pv,ev⟩

end C20B
