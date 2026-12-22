import CommitGolfCandidate.C20B.FieldCutAB
import CommitGolfCandidate.C19B.OpenFieldM

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

/-! Values of the `AND`-masked writers. The 48-bit mask agrees with the field's own
remainder mask whenever bits `r..48` of the packed word are clear, which holds for a
stored node whose honest value fits its field, tagged or not. -/

def tagMask : Word := 281474976710655

theorem mask48_fit {s : MachineState} {y r : Nat} {val honest : Digest} (hr : 0 < r) (small : r ≤ 48)
    (al : y%8=0) (read : readBuffer s y 32 = val)
    (low : val.extractLsb' 0 240 = honest.extractLsb' 0 240) (top : honest.toNat < 2^(192+r)) :
    s.getMem (bv (y+24)) &&& tagMask = maskRemainder (s.getMem (bv (y+24))) r := by
  have w := read_digest_word s y 3 al (by decide)
  rw [read,show y+8*3 = y+24 by omega] at w
  change _ = s.getMem (bv (y+24)) at w
  rw [← w]
  apply BitVec.eq_of_toNat_eq
  have lhs : (val.extractLsb' (64*3) 64 &&& tagMask).toNat
      = (val.extractLsb' (64*3) 64).toNat % 2^48 := by
    rw [BitVec.toNat_and,show tagMask.toNat = 2^48-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
  have rhs : (maskRemainder (val.extractLsb' (64*3) 64) r).toNat
      = (val.extractLsb' (64*3) 64).toNat % 2^r := by
    have sh : (64 - r) % 64 = 64 - r := Nat.mod_eq_of_lt (by omega)
    unfold maskRemainder
    rw [sh,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
    have e : (2:Nat)^64 = 2^r * 2^(64-r) := by rw [← Nat.pow_add]; congr 1; omega
    rw [e,Nat.mul_mod_mul_right,Nat.mul_div_cancel _ (by positivity)]
  rw [lhs,rhs]
  have ex : (val.extractLsb' (64*3) 64).toNat = val.toNat / 2^192 % 2^64 := by
    simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
  rw [ex]
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  by_cases k1 : k < r
  · simp [k1,show k < 48 by omega]
  · by_cases k2 : k < 48
    · have bit : val.getLsbD (k+192) = false := by
        have a := congrArg (fun z : BitVec 240 => z.getLsbD (k+192)) low
        simp only [BitVec.getLsbD_extractLsb',Nat.zero_add,
          decide_eq_true (show k+192 < 240 by omega),Bool.true_and] at a
        rw [a,BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le top (Nat.pow_le_pow_right (by decide) (by omega)))
      have : val.toNat.testBit (k+192) = false := bit
      simp [k1,this]
    · simp [k1,k2]

theorem write_first_valuesM {s : MachineState} {a b u y r : Nat}
    (c : Cursor a b u s) (src : s.getReg .x27 = bv y) (hi : a+24 < 2^64)
    (sep : y+32 ≤ a) (used : u < 64) :
    let t := seq s (writeFirstM r)
    t.mem = (storeFast s a y).mem ∧
    t.getReg .x1 = s.getMem (bv (y+24)) &&& s.getReg .x14 ∧
    t.getReg .x24 = (s.getReg .x24 ||| ((s.getMem (bv (y+24)) &&& s.getReg .x14) <<< u)) := by
  have addOff (base : Nat) (off : Nat) (h : off < 2048) :
      bv base + signExtend12 (BitVec.ofNat 12 off) = bv (base+off) := by
    rw [smallOff h]
    exact BitVec.ofNat_add_ofNat _ _
  have d8 : bv (y+8) ≠ bv a := address_ne (by omega) (by omega) (by omega)
  have d16 : bv (y+16) ≠ bv a := address_ne (by omega) (by omega) (by omega)
  have d16' : bv (y+16) ≠ bv (a+8) := address_ne (by omega) (by omega) (by omega)
  have d24 : bv (y+24) ≠ bv a := address_ne (by omega) (by omega) (by omega)
  have d24' : bv (y+24) ≠ bv (a+8) := address_ne (by omega) (by omega) (by omega)
  have d24'' : bv (y+24) ≠ bv (a+16) := address_ne (by omega) (by omega) (by omega)
  have shift : u % 18446744073709551616 % 64 = u := by omega
  have add0 (base : Nat) : bv base + signExtend12 0 = bv base := by
    simpa using addOff base 0 (by decide)
  have add8 (base : Nat) : bv base + signExtend12 8 = bv (base+8) := addOff base 8 (by decide)
  have add16 (base : Nat) : bv base + signExtend12 16 = bv (base+16) := addOff base 16 (by decide)
  have add24 (base : Nat) : bv base + signExtend12 24 = bv (base+24) := addOff base 24 (by decide)
  simp (disch := decide) only [seq, writeFirstM, List.foldl_cons, List.foldl_nil, execInstrBr,
    MachineState.getReg_setPC, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq,
    getReg_setMem, MachineState.getMem_setPC, MachineState.getMem_setReg, memPC, memReg,
    c.fast, c.used, src, add0, add8, add16, add24, shift, BitVec.toNat_ofNat,
    MachineState.getMem_setMem_ne d8, MachineState.getMem_setMem_ne d16,
    MachineState.getMem_setMem_ne d16', MachineState.getMem_setMem_ne d24,
    MachineState.getMem_setMem_ne d24', MachineState.getMem_setMem_ne d24'',
    storeFast, Nat.reducePow, and_true]
  rfl

theorem write_first_valuesBM {s : MachineState} {a b u y r : Nat}
    (c : CursorX a b u s) (src : s.getReg .x27 = bv y) (hi : a+24 < 2^64)
    (sep : y+32 ≤ a) (used : u < 64) :
    let t := seq s (writeFirstBM r)
    t.mem = (storeFast s a y).mem ∧
    t.getReg .x1 = s.getMem (bv (y+24)) &&& s.getReg .x14 ∧
    t.getReg .x24 = (s.getReg .x24 ||| ((s.getMem (bv (y+24)) &&& s.getReg .x14) <<< u)) := by
  have addOff (base : Nat) (off : Nat) (h : off < 2048) :
      bv base + signExtend12 (BitVec.ofNat 12 off) = bv (base+off) := by
    rw [smallOff h]
    exact BitVec.ofNat_add_ofNat _ _
  have d8 : bv (y+8) ≠ bv a := address_ne (by omega) (by omega) (by omega)
  have d16 : bv (y+16) ≠ bv a := address_ne (by omega) (by omega) (by omega)
  have d16' : bv (y+16) ≠ bv (a+8) := address_ne (by omega) (by omega) (by omega)
  have d24 : bv (y+24) ≠ bv a := address_ne (by omega) (by omega) (by omega)
  have d24' : bv (y+24) ≠ bv (a+8) := address_ne (by omega) (by omega) (by omega)
  have d24'' : bv (y+24) ≠ bv (a+16) := address_ne (by omega) (by omega) (by omega)
  have shift : u % 18446744073709551616 % 64 = u := by omega
  have add0 (base : Nat) : bv base + signExtend12 0 = bv base := by
    simpa using addOff base 0 (by decide)
  have add8 (base : Nat) : bv base + signExtend12 8 = bv (base+8) := addOff base 8 (by decide)
  have add16 (base : Nat) : bv base + signExtend12 16 = bv (base+16) := addOff base 16 (by decide)
  have add24 (base : Nat) : bv base + signExtend12 24 = bv (base+24) := addOff base 24 (by decide)
  simp (disch := decide) only [seq, writeFirstBM, List.foldl_cons, List.foldl_nil, execInstrBr,
    MachineState.getReg_setPC, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq,
    getReg_setMem, MachineState.getMem_setPC, MachineState.getMem_setReg, memPC, memReg,
    c.fast, c.used, src, add0, add8, add16, add24, shift, BitVec.toNat_ofNat,
    MachineState.getMem_setMem_ne d8, MachineState.getMem_setMem_ne d16,
    MachineState.getMem_setMem_ne d16', MachineState.getMem_setMem_ne d24,
    MachineState.getMem_setMem_ne d24', MachineState.getMem_setMem_ne d24'',
    storeFast, Nat.reducePow, and_true]
  rfl

theorem field_cutM (o : Oracle) {p a b u y r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldM r) = true) (bd : p+19 ≤ 4937)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (fit : s.getMem (bv (y+24)) &&& s.getReg .x14 = maskRemainder (s.getMem (bv (y+24))) r)
    (c : Cursor a b u s) (hy : s.getReg .x27 = bv y) (aw : Window a) (bw : Window b)
    (yw : Readable y) (sep : y+32 ≤ a) :
    FixedCut o s (14+5*((u+r)/64)) (14+5*((u+r)/64)) 0
      (fun v => At (p+19) v ∧ Emitted s v a b u y r) := by
  rw [fieldM,covers_append] at cov
  rw [show 14+5*((u+r)/64) = 12+(2+5*((u+r)/64)) by omega]
  let t := seq s (writeFirstM r)
  have stable : Stable s t := ⟨frameM r c.fast aw,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have vals := write_first_valuesM (r := r) c hy (by have := aw.2.1; omega) sep hu
  have num : t.getReg .x2 = bv (u+r) := by
    change s.getReg .x23 + signExtend12 (BitVec.ofNat 12 r) = _
    rw [c.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have cur : Cursor (a+24) b u t := by
    refine ⟨?_,c.slow,c.used⟩
    change s.getReg .x15 + signExtend12 24 = _
    rw [c.fast]; exact BitVec.ofNat_add_ofNat a 24
  refine (fixedStraight pc cov.1 (firstM_ok r c.fast hy aw yw)).bind
    (m := 2+5*((u+r)/64)) (d := 2+5*((u+r)/64)) (r := 0) ?_
  rintro _ ⟨pt,rfl⟩
  apply (tail_cutK o pt cov.2 (by simp only [writeFirstM,List.length_cons,List.length_nil]; omega)
    hu small bw stable cur num (stable.x11.trans k64) vals.1 (vals.2.1.trans fit)
    (by rw [vals.2.2,fit])).imp
  rintro v ⟨pv,ev⟩
  exact ⟨by simpa [writeFirstM] using pv,ev⟩

theorem field_cutAM (o : Oracle) {p a b u y r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldAM r) = true) (bd : p+18 ≤ 4937)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (fit : s.getMem (bv (y+24)) &&& s.getReg .x14 = maskRemainder (s.getMem (bv (y+24))) r)
    (c : Cursor a b u s) (hy : s.getReg .x27 = bv y) (aw : Window a) (bw : Window b)
    (yw : Readable y) (sep : y+32 ≤ a) :
    FixedCut o s (13+5*((u+r)/64)) (13+5*((u+r)/64)) 0
      (fun v => At (p+18) v ∧ Emitted s (shadow v) a b u y r) := by
  rw [fieldAM,covers_append] at cov
  rw [show 13+5*((u+r)/64) = 12+(1+5*((u+r)/64)) by omega]
  let t := seq s (writeFirstM r)
  have stable : Stable s t := ⟨frameM r c.fast aw,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have vals := write_first_valuesM (r := r) c hy (by have := aw.2.1; omega) sep hu
  have num : t.getReg .x2 = bv (u+r) := by
    change s.getReg .x23 + signExtend12 (BitVec.ofNat 12 r) = _
    rw [c.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have cur : Cursor (a+24) b u t := by
    refine ⟨?_,c.slow,c.used⟩
    change s.getReg .x15 + signExtend12 24 = _
    rw [c.fast]; exact BitVec.ofNat_add_ofNat a 24
  refine (fixedStraight pc cov.1 (firstM_ok r c.fast hy aw yw)).bind
    (m := 1+5*((u+r)/64)) (d := 1+5*((u+r)/64)) (r := 0) ?_
  rintro _ ⟨pt,rfl⟩
  apply (tail_cutA o pt cov.2 (by simp only [writeFirstM,List.length_cons,List.length_nil]; omega)
    hu small bw stable cur num (stable.x11.trans k64) vals.1 (vals.2.1.trans fit)
    (by rw [vals.2.2,fit])).imp
  rintro v ⟨pv,ev⟩
  exact ⟨by simpa [writeFirstM] using pv,ev⟩

theorem field_cutBM (o : Oracle) {p a b u y r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldBM r) = true) (bd : p+18 ≤ 4937)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (fit : s.getMem (bv (y+24)) &&& s.getReg .x14 = maskRemainder (s.getMem (bv (y+24))) r)
    (c : CursorX a b u s) (hy : s.getReg .x27 = bv y) (aw : Window a) (bw : Window b)
    (yw : Readable y) (sep : y+32 ≤ a) :
    FixedCut o s (13+5*((u+r)/64)) (13+5*((u+r)/64)) 0
      (fun v => At (p+18) v ∧ Emitted s v a b u y r) := by
  rw [fieldBM,covers_append] at cov
  rw [show 13+5*((u+r)/64) = 12+(1+5*((u+r)/64)) by omega]
  let t := seq s (writeFirstBM r)
  have stable : Stable s t := ⟨frameBM r c.fast aw,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have vals := write_first_valuesBM (r := r) c hy (by have := aw.2.1; omega) sep hu
  have num : t.getReg .x23 = bv (u+r) := by
    change s.getReg .x2 + signExtend12 (BitVec.ofNat 12 r) = _
    rw [c.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have cur : CursorX (a+24) b u t := by
    refine ⟨?_,c.slow,c.used⟩
    change s.getReg .x15 + signExtend12 24 = _
    rw [c.fast]; exact BitVec.ofNat_add_ofNat a 24
  refine (fixedStraight pc cov.1 (firstBM_ok r c.fast hy aw yw)).bind
    (m := 1+5*((u+r)/64)) (d := 1+5*((u+r)/64)) (r := 0) ?_
  rintro _ ⟨pt,rfl⟩
  apply (tail_cutB o pt cov.2 (by simp only [writeFirstBM,List.length_cons,List.length_nil]; omega)
    hu small bw stable cur num (stable.x11.trans k64) vals.1 (vals.2.1.trans fit)
    (by rw [vals.2.2,fit])).imp
  rintro v ⟨pv,ev⟩
  exact ⟨by simpa [writeFirstBM] using pv,ev⟩

theorem emitM (o : Oracle) {s : MachineState} {b p y r : Nat} {fs : Fields} {val : Digest}
    (pc : At p s) (cov : covers p (fieldM r) = true) (bd : p+19 ≤ 4937)
    (hr : 0 < r) (small : r < 64) (k64 : s.getReg .x11 = 64) (h : Streams s b fs)
    (room : Room b (fs++[(192+r,val)])) (hy : s.getReg .x27 = bv y)
    (al : y%8=0) (sep : y+32 ≤ proofBase) (read : readBuffer s y 32 = val)
    (fit : s.getMem (bv (y+24)) &&& s.getReg .x14 = maskRemainder (s.getMem (bv (y+24))) r) :
    Reaches o s (fun t => At (p+19) t ∧ Stable s t ∧ Streams t b (fs++[(192+r,val)]) ∧
      ∀ z : Word, z.toNat < proofBase → t.mem z = s.mem z) := by
  have aw := room.left.fast
  have bw := room.left.slow
  have space : fastEnd fs + 24 ≤ b := by
    have step := room.fits
    rw [fastEnd_append] at step
    simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at step
    omega
  apply (field_cutM o pc cov bd (by omega) small k64 fit h.cursor hy aw bw
    ⟨by unfold proofBase at sep;omega,al⟩ (sep.trans aw.1)).reaches.imp
  rintro t ⟨pt,e⟩
  refine ⟨pt,e.stable,?_,e.frame aw bw⟩
  rw [← read]
  exact extend_field h hr small space (by have := bw.2.1; unfold slowEnd at *; omega) al e

theorem emitAM (o : Oracle) {s : MachineState} {b p y r : Nat} {fs : Fields} {val : Digest}
    (pc : At p s) (cov : covers p (fieldAM r) = true) (bd : p+18 ≤ 4937)
    (hr : 0 < r) (small : r < 64) (k64 : s.getReg .x11 = 64) (h : Streams s b fs)
    (room : Room b (fs++[(192+r,val)])) (hy : s.getReg .x27 = bv y)
    (al : y%8=0) (sep : y+32 ≤ proofBase) (read : readBuffer s y 32 = val)
    (fit : s.getMem (bv (y+24)) &&& s.getReg .x14 = maskRemainder (s.getMem (bv (y+24))) r) :
    Reaches o s (fun t => At (p+18) t ∧ Stable s t ∧ Streams (shadow t) b (fs++[(192+r,val)]) ∧
      ∀ z : Word, z.toNat < proofBase → t.mem z = s.mem z) := by
  have aw := room.left.fast
  have bw := room.left.slow
  have space : fastEnd fs + 24 ≤ b := by
    have step := room.fits
    rw [fastEnd_append] at step
    simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at step
    omega
  apply (field_cutAM o pc cov bd (by omega) small k64 fit h.cursor hy aw bw
    ⟨by unfold proofBase at sep;omega,al⟩ (sep.trans aw.1)).reaches.imp
  rintro t ⟨pt,e⟩
  refine ⟨pt,e.stable.of_shadow,?_,e.frame aw bw⟩
  rw [← read]
  exact extend_field h hr small space (by have := bw.2.1; unfold slowEnd at *; omega) al e

theorem emitBM (o : Oracle) {s : MachineState} {b p y r : Nat} {fs : Fields} {val : Digest}
    (pc : At p s) (cov : covers p (fieldBM r) = true) (bd : p+18 ≤ 4937)
    (hr : 0 < r) (small : r < 64) (k64 : s.getReg .x11 = 64) (h : Streams (shadow s) b fs)
    (room : Room b (fs++[(192+r,val)])) (hy : s.getReg .x27 = bv y)
    (al : y%8=0) (sep : y+32 ≤ proofBase) (read : readBuffer s y 32 = val)
    (fit : s.getMem (bv (y+24)) &&& s.getReg .x14 = maskRemainder (s.getMem (bv (y+24))) r) :
    Reaches o s (fun t => At (p+18) t ∧ Stable s t ∧ Streams t b (fs++[(192+r,val)]) ∧
      ∀ z : Word, z.toNat < proofBase → t.mem z = s.mem z) := by
  have aw := room.left.fast
  have bw := room.left.slow
  have space : fastEnd fs + 24 ≤ b := by
    have step := room.fits
    rw [fastEnd_append] at step
    simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at step
    omega
  have c := h.cursor
  have cx : CursorX (cursorAt proofBase (fastBits fs)) (cursorAt b (slowBits fs))
      ((slowBits fs).length % 64) s :=
    ⟨(shadow_reg s (by decide)).symm.trans c.fast,(shadow_reg s (by decide)).symm.trans c.slow,
      (shadow_x23 s).symm.trans c.used⟩
  apply (field_cutBM o pc cov bd (by omega) small k64 fit cx hy aw bw
    ⟨by unfold proofBase at sep;omega,al⟩ (sep.trans aw.1)).reaches.imp
  rintro t ⟨pt,e⟩
  refine ⟨pt,e.stable,?_,e.frame aw bw⟩
  have rb : readBuffer (shadow s) y 32 = readBuffer s y 32 := rfl
  rw [← read,← rb]
  exact extend_field h hr small space (by have := bw.2.1; unfold slowEnd at *; omega) al e.unshadow

end C20B
