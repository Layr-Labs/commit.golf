import CommitGolfCandidate.C20B.FieldCutAB
import CommitGolfCandidate.C19B.OpenFieldX

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

/-! Values of the paired writers addressed from `x26` (`fieldAX`/`fieldBX`): the node
is read at `y = z + c` where `x26 = z`. -/

theorem write_first_valuesNX {s : MachineState} {a b u y z c r : Nat}
    (cu : Cursor a b u s) (src : s.getReg .x26 = bv z) (hy : z+c = y) (hc : c+24 < 2048)
    (hi : a+24 < 2^64) (sep : y+32 ≤ a) (used : u < 64) :
    let t := seq s (writeFirstNX c r)
    t.mem = (storeFast s a y).mem ∧
    t.getReg .x1 = s.getMem (bv (y+24)) ∧
    t.getReg .x24 = (s.getReg .x24 ||| (s.getMem (bv (y+24)) <<< u)) := by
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
  have c0 : bv z + signExtend12 (BitVec.ofNat 12 c) = bv y := by
    rw [addOff z c (by omega),hy]
  have c8 : bv z + signExtend12 (BitVec.ofNat 12 (c+8)) = bv (y+8) := by
    rw [addOff z (c+8) (by omega),← hy,Nat.add_assoc]
  have c16 : bv z + signExtend12 (BitVec.ofNat 12 (c+16)) = bv (y+16) := by
    rw [addOff z (c+16) (by omega),← hy,Nat.add_assoc]
  have c24 : bv z + signExtend12 (BitVec.ofNat 12 (c+24)) = bv (y+24) := by
    rw [addOff z (c+24) (by omega),← hy,Nat.add_assoc]
  simp (disch := decide) only [seq, writeFirstNX, List.foldl_cons, List.foldl_nil, execInstrBr,
    MachineState.getReg_setPC, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq,
    getReg_setMem, MachineState.getMem_setPC, MachineState.getMem_setReg, memPC, memReg,
    cu.fast, cu.used, src, c0, c8, c16, c24, add0, add8, add16, shift, BitVec.toNat_ofNat,
    MachineState.getMem_setMem_ne d8, MachineState.getMem_setMem_ne d16,
    MachineState.getMem_setMem_ne d16', MachineState.getMem_setMem_ne d24,
    MachineState.getMem_setMem_ne d24', MachineState.getMem_setMem_ne d24'',
    storeFast, Nat.reducePow, and_true]
  rfl

theorem write_first_valuesBX {s : MachineState} {a b u y z c r : Nat}
    (cu : CursorX a b u s) (src : s.getReg .x26 = bv z) (hy : z+c = y) (hc : c+24 < 2048)
    (hi : a+24 < 2^64) (sep : y+32 ≤ a) (used : u < 64) :
    let t := seq s (writeFirstBX c r)
    t.mem = (storeFast s a y).mem ∧
    t.getReg .x1 = s.getMem (bv (y+24)) ∧
    t.getReg .x24 = (s.getReg .x24 ||| (s.getMem (bv (y+24)) <<< u)) := by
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
  have c0 : bv z + signExtend12 (BitVec.ofNat 12 c) = bv y := by
    rw [addOff z c (by omega),hy]
  have c8 : bv z + signExtend12 (BitVec.ofNat 12 (c+8)) = bv (y+8) := by
    rw [addOff z (c+8) (by omega),← hy,Nat.add_assoc]
  have c16 : bv z + signExtend12 (BitVec.ofNat 12 (c+16)) = bv (y+16) := by
    rw [addOff z (c+16) (by omega),← hy,Nat.add_assoc]
  have c24 : bv z + signExtend12 (BitVec.ofNat 12 (c+24)) = bv (y+24) := by
    rw [addOff z (c+24) (by omega),← hy,Nat.add_assoc]
  simp (disch := decide) only [seq, writeFirstBX, List.foldl_cons, List.foldl_nil, execInstrBr,
    MachineState.getReg_setPC, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq,
    getReg_setMem, MachineState.getMem_setPC, MachineState.getMem_setReg, memPC, memReg,
    cu.fast, cu.used, src, c0, c8, c16, c24, add0, add8, add16, shift, BitVec.toNat_ofNat,
    MachineState.getMem_setMem_ne d8, MachineState.getMem_setMem_ne d16,
    MachineState.getMem_setMem_ne d16', MachineState.getMem_setMem_ne d24,
    MachineState.getMem_setMem_ne d24', MachineState.getMem_setMem_ne d24'',
    storeFast, Nat.reducePow, and_true]
  rfl

theorem field_cutAX (o : Oracle) {p a b u y z c r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldAX c r) = true) (bd : p+17 ≤ 4919)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (fit : maskRemainder (s.getMem (bv (y+24))) r = s.getMem (bv (y+24)))
    (cu : Cursor a b u s) (hz : s.getReg .x26 = bv z) (hy : z+c = y) (hc : c+24 < 2048)
    (cal : c%8=0) (aw : Window a) (bw : Window b)
    (yw : Readable y) (sep : y+32 ≤ a) :
    FixedCut o s (12+5*((u+r)/64)) (12+5*((u+r)/64)) 0
      (fun v => At (p+17) v ∧ Emitted s (shadow v) a b u y r) := by
  rw [fieldAX,covers_append] at cov
  rw [show 12+5*((u+r)/64) = 11+(1+5*((u+r)/64)) by omega]
  let t := seq s (writeFirstNX c r)
  have stable : Stable s t := ⟨frameNX c r cu.fast aw,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have vals := write_first_valuesNX (r := r) cu hz hy hc (by have := aw.2.1; omega) sep hu
  have num : t.getReg .x2 = bv (u+r) := by
    change s.getReg .x23 + signExtend12 (BitVec.ofNat 12 r) = _
    rw [cu.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have cur : Cursor (a+24) b u t := by
    refine ⟨?_,cu.slow,cu.used⟩
    change s.getReg .x15 + signExtend12 24 = _
    rw [cu.fast]; exact BitVec.ofNat_add_ofNat a 24
  refine (fixedStraight pc cov.1 (firstNX_ok r cu.fast hz hc cal aw (hy ▸ yw))).bind
    (m := 1+5*((u+r)/64)) (d := 1+5*((u+r)/64)) (r := 0) ?_
  rintro _ ⟨pt,rfl⟩
  apply (tail_cutA o pt cov.2 (by simp only [writeFirstNX,List.length_cons,List.length_nil]; omega)
    hu small bw stable cur num (stable.x11.trans k64) vals.1 (vals.2.1.trans fit.symm)
    (by rw [vals.2.2,fit])).imp
  rintro v ⟨pv,ev⟩
  exact ⟨by simpa [writeFirstNX] using pv,ev⟩

theorem field_cutBX (o : Oracle) {p a b u y z c r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldBX c r) = true) (bd : p+17 ≤ 4919)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (fit : maskRemainder (s.getMem (bv (y+24))) r = s.getMem (bv (y+24)))
    (cu : CursorX a b u s) (hz : s.getReg .x26 = bv z) (hy : z+c = y) (hc : c+24 < 2048)
    (cal : c%8=0) (aw : Window a) (bw : Window b)
    (yw : Readable y) (sep : y+32 ≤ a) :
    FixedCut o s (12+5*((u+r)/64)) (12+5*((u+r)/64)) 0
      (fun v => At (p+17) v ∧ Emitted s v a b u y r) := by
  rw [fieldBX,covers_append] at cov
  rw [show 12+5*((u+r)/64) = 11+(1+5*((u+r)/64)) by omega]
  let t := seq s (writeFirstBX c r)
  have stable : Stable s t := ⟨frameBX c r cu.fast aw,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have vals := write_first_valuesBX (r := r) cu hz hy hc (by have := aw.2.1; omega) sep hu
  have num : t.getReg .x23 = bv (u+r) := by
    change s.getReg .x2 + signExtend12 (BitVec.ofNat 12 r) = _
    rw [cu.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have cur : CursorX (a+24) b u t := by
    refine ⟨?_,cu.slow,cu.used⟩
    change s.getReg .x15 + signExtend12 24 = _
    rw [cu.fast]; exact BitVec.ofNat_add_ofNat a 24
  refine (fixedStraight pc cov.1 (firstBX_ok r cu.fast hz hc cal aw (hy ▸ yw))).bind
    (m := 1+5*((u+r)/64)) (d := 1+5*((u+r)/64)) (r := 0) ?_
  rintro _ ⟨pt,rfl⟩
  apply (tail_cutB o pt cov.2 (by simp only [writeFirstBX,List.length_cons,List.length_nil]; omega)
    hu small bw stable cur num (stable.x11.trans k64) vals.1 (vals.2.1.trans fit.symm)
    (by rw [vals.2.2,fit])).imp
  rintro v ⟨pv,ev⟩
  exact ⟨by simpa [writeFirstBX] using pv,ev⟩

theorem emitAX (o : Oracle) {s : MachineState} {b p y z c r : Nat} {fs : Fields} {val : Digest}
    (pc : At p s) (cov : covers p (fieldAX c r) = true) (bd : p+17 ≤ 4919)
    (hr : 0 < r) (small : r < 64) (k64 : s.getReg .x11 = 64) (h : Streams s b fs)
    (room : Room b (fs++[(192+r,val)])) (hz : s.getReg .x26 = bv z) (hy : z+c = y)
    (hc : c+24 < 2048) (cal : c%8=0)
    (al : y%8=0) (sep : y+32 ≤ proofBase) (read : readBuffer s y 32 = val)
    (top : val.toNat < 2^(192+r)) :
    Reaches o s (fun t => At (p+17) t ∧ Stable s t ∧ Streams (shadow t) b (fs++[(192+r,val)]) ∧
      ∀ q : Word, q.toNat < proofBase → t.mem q = s.mem q) := by
  have aw := room.left.fast
  have bw := room.left.slow
  have space : fastEnd fs + 24 ≤ b := by
    have step := room.fits
    rw [fastEnd_append] at step
    simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at step
    omega
  apply (field_cutAX o pc cov bd (by omega) small k64 (top_fit hr small al read top) h.cursor hz hy hc cal
    aw bw ⟨by unfold proofBase at sep;omega,al⟩ (sep.trans aw.1)).reaches.imp
  rintro t ⟨pt,e⟩
  refine ⟨pt,e.stable.of_shadow,?_,e.frame aw bw⟩
  rw [← read]
  exact extend_field h hr small space (by have := bw.2.1; unfold slowEnd at *; omega) al e

theorem emitBX (o : Oracle) {s : MachineState} {b p y z c r : Nat} {fs : Fields} {val : Digest}
    (pc : At p s) (cov : covers p (fieldBX c r) = true) (bd : p+17 ≤ 4919)
    (hr : 0 < r) (small : r < 64) (k64 : s.getReg .x11 = 64) (h : Streams (shadow s) b fs)
    (room : Room b (fs++[(192+r,val)])) (hz : s.getReg .x26 = bv z) (hy : z+c = y)
    (hc : c+24 < 2048) (cal : c%8=0)
    (al : y%8=0) (sep : y+32 ≤ proofBase) (read : readBuffer s y 32 = val)
    (top : val.toNat < 2^(192+r)) :
    Reaches o s (fun t => At (p+17) t ∧ Stable s t ∧ Streams t b (fs++[(192+r,val)]) ∧
      ∀ q : Word, q.toNat < proofBase → t.mem q = s.mem q) := by
  have aw := room.left.fast
  have bw := room.left.slow
  have space : fastEnd fs + 24 ≤ b := by
    have step := room.fits
    rw [fastEnd_append] at step
    simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at step
    omega
  have cc := h.cursor
  have cx : CursorX (cursorAt proofBase (fastBits fs)) (cursorAt b (slowBits fs))
      ((slowBits fs).length % 64) s :=
    ⟨(shadow_reg s (by decide)).symm.trans cc.fast,(shadow_reg s (by decide)).symm.trans cc.slow,
      (shadow_x23 s).symm.trans cc.used⟩
  apply (field_cutBX o pc cov bd (by omega) small k64 (top_fit hr small al read top) cx hz hy hc cal
    aw bw ⟨by unfold proofBase at sep;omega,al⟩ (sep.trans aw.1)).reaches.imp
  rintro t ⟨pt,e⟩
  refine ⟨pt,e.stable,?_,e.frame aw bw⟩
  have rb : readBuffer (shadow s) y 32 = readBuffer s y 32 := rfl
  rw [← read,← rb]
  exact extend_field h hr small space (by have := bw.2.1; unfold slowEnd at *; omega) al e.unshadow


theorem write_first_valuesNXD {s : MachineState} {a0 d b u y z c r : Nat}
    (f0 : s.getReg .x15 = bv a0) (cu : Cursor (a0+d) b u (shiftF d s))
    (src : s.getReg .x26 = bv z) (hy : z+c = y) (hd : d+16 < 2048) (hc : c+24 < 2048)
    (hi : (a0+d)+24 < 2^64) (sep : y+32 ≤ a0+d) (used : u < 64) :
    let t := seq s (writeFirstNXD d c r)
    t.mem = (storeFast (shiftF d s) (a0+d) y).mem ∧
    t.getReg .x1 = s.getMem (bv (y+24)) ∧
    t.getReg .x24 = (s.getReg .x24 ||| (s.getMem (bv (y+24)) <<< u)) := by
  let a := a0 + d
  have addOff (base off : Nat) (h : off < 2048) :
      bv base + signExtend12 (BitVec.ofNat 12 off) = bv (base+off) := by
    rw [smallOff h]; exact BitVec.ofNat_add_ofNat _ _
  have d8 : bv (y+8) ≠ bv a := address_ne (by omega) (by omega) (by omega)
  have d16 : bv (y+16) ≠ bv a := address_ne (by omega) (by omega) (by omega)
  have d16' : bv (y+16) ≠ bv (a+8) := address_ne (by omega) (by omega) (by omega)
  have d24 : bv (y+24) ≠ bv a := address_ne (by omega) (by omega) (by omega)
  have d24' : bv (y+24) ≠ bv (a+8) := address_ne (by omega) (by omega) (by omega)
  have d24'' : bv (y+24) ≠ bv (a+16) := address_ne (by omega) (by omega) (by omega)
  have shift : u % 18446744073709551616 % 64 = u := by omega
  have su : s.getReg .x23 = bv u := (shiftF_reg d s (by decide)).symm.trans cu.used
  have c0 : bv z + signExtend12 (BitVec.ofNat 12 c) = bv y := by rw [addOff z c (by omega), hy]
  have c8 : bv z + signExtend12 (BitVec.ofNat 12 (c+8)) = bv (y+8) := by
    rw [addOff z (c+8) (by omega), ← hy, Nat.add_assoc]
  have c16 : bv z + signExtend12 (BitVec.ofNat 12 (c+16)) = bv (y+16) := by
    rw [addOff z (c+16) (by omega), ← hy, Nat.add_assoc]
  have c24 : bv z + signExtend12 (BitVec.ofNat 12 (c+24)) = bv (y+24) := by
    rw [addOff z (c+24) (by omega), ← hy, Nat.add_assoc]
  have w0 : bv a0 + signExtend12 (BitVec.ofNat 12 d) = bv a := addOff a0 d (by omega)
  have w8 : bv a0 + signExtend12 (BitVec.ofNat 12 (d+8)) = bv (a+8) := by
    rw [addOff a0 (d+8) (by omega), show a0+(d+8) = a+8 by omega]
  have w16 : bv a0 + signExtend12 (BitVec.ofNat 12 (d+16)) = bv (a+16) := by
    rw [addOff a0 (d+16) (by omega), show a0+(d+16) = a+16 by omega]
  simp (disch := decide) only [seq, writeFirstNXD, List.foldl_cons, List.foldl_nil, execInstrBr,
    MachineState.getReg_setPC, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq,
    getReg_setMem, MachineState.getMem_setPC, MachineState.getMem_setReg, memPC, memReg,
    f0, su, src, c0, c8, c16, c24, w0, w8, w16, shift, BitVec.toNat_ofNat,
    MachineState.getMem_setMem_ne d8, MachineState.getMem_setMem_ne d16,
    MachineState.getMem_setMem_ne d16', MachineState.getMem_setMem_ne d24,
    MachineState.getMem_setMem_ne d24', MachineState.getMem_setMem_ne d24'',
    storeFast, shiftF, Nat.reducePow, and_true]
  rfl

theorem write_first_valuesBXD {s : MachineState} {a0 d b u y z c r : Nat}
    (f0 : s.getReg .x15 = bv a0) (cu : CursorX (a0+d) b u (shiftF d s))
    (src : s.getReg .x26 = bv z) (hy : z+c = y) (hd : d+16 < 2048) (hc : c+24 < 2048)
    (hi : (a0+d)+24 < 2^64) (sep : y+32 ≤ a0+d) (used : u < 64) :
    let t := seq s (writeFirstBXD d c r)
    t.mem = (storeFast (shiftF d s) (a0+d) y).mem ∧
    t.getReg .x1 = s.getMem (bv (y+24)) ∧
    t.getReg .x24 = (s.getReg .x24 ||| (s.getMem (bv (y+24)) <<< u)) := by
  let a := a0 + d
  have addOff (base off : Nat) (h : off < 2048) :
      bv base + signExtend12 (BitVec.ofNat 12 off) = bv (base+off) := by
    rw [smallOff h]; exact BitVec.ofNat_add_ofNat _ _
  have d8 : bv (y+8) ≠ bv a := address_ne (by omega) (by omega) (by omega)
  have d16 : bv (y+16) ≠ bv a := address_ne (by omega) (by omega) (by omega)
  have d16' : bv (y+16) ≠ bv (a+8) := address_ne (by omega) (by omega) (by omega)
  have d24 : bv (y+24) ≠ bv a := address_ne (by omega) (by omega) (by omega)
  have d24' : bv (y+24) ≠ bv (a+8) := address_ne (by omega) (by omega) (by omega)
  have d24'' : bv (y+24) ≠ bv (a+16) := address_ne (by omega) (by omega) (by omega)
  have shift : u % 18446744073709551616 % 64 = u := by omega
  have su : s.getReg .x2 = bv u := (shiftF_reg d s (by decide)).symm.trans cu.used
  have c0 : bv z + signExtend12 (BitVec.ofNat 12 c) = bv y := by rw [addOff z c (by omega), hy]
  have c8 : bv z + signExtend12 (BitVec.ofNat 12 (c+8)) = bv (y+8) := by
    rw [addOff z (c+8) (by omega), ← hy, Nat.add_assoc]
  have c16 : bv z + signExtend12 (BitVec.ofNat 12 (c+16)) = bv (y+16) := by
    rw [addOff z (c+16) (by omega), ← hy, Nat.add_assoc]
  have c24 : bv z + signExtend12 (BitVec.ofNat 12 (c+24)) = bv (y+24) := by
    rw [addOff z (c+24) (by omega), ← hy, Nat.add_assoc]
  have w0 : bv a0 + signExtend12 (BitVec.ofNat 12 d) = bv a := addOff a0 d (by omega)
  have w8 : bv a0 + signExtend12 (BitVec.ofNat 12 (d+8)) = bv (a+8) := by
    rw [addOff a0 (d+8) (by omega), show a0+(d+8) = a+8 by omega]
  have w16 : bv a0 + signExtend12 (BitVec.ofNat 12 (d+16)) = bv (a+16) := by
    rw [addOff a0 (d+16) (by omega), show a0+(d+16) = a+16 by omega]
  simp (disch := decide) only [seq, writeFirstBXD, List.foldl_cons, List.foldl_nil, execInstrBr,
    MachineState.getReg_setPC, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq,
    getReg_setMem, MachineState.getMem_setPC, MachineState.getMem_setReg, memPC, memReg,
    f0, su, src, c0, c8, c16, c24, w0, w8, w16, shift, BitVec.toNat_ofNat,
    MachineState.getMem_setMem_ne d8, MachineState.getMem_setMem_ne d16,
    MachineState.getMem_setMem_ne d16', MachineState.getMem_setMem_ne d24,
    MachineState.getMem_setMem_ne d24', MachineState.getMem_setMem_ne d24'',
    storeFast, shiftF, Nat.reducePow, and_true]
  rfl

theorem emitAXD (o : Oracle) {s : MachineState} {a0 d b p y z c r : Nat} {fs : Fields} {val : Digest}
    (pc : At p s) (cov : covers p (fieldAXD d c r) = true) (bd : p+16 ≤ 4919)
    (hd : d+16 < 2048) (dal : d%8=0)
    (hr : 0 < r) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (f0 : s.getReg .x15 = bv a0) (hlo : proofBase ≤ a0) (ha : a0 + d = cursorAt proofBase (fastBits fs))
    (h : Streams (shiftF d s) b fs)
    (room : Room b (fs++[(192+r,val)])) (hz : s.getReg .x26 = bv z) (hy : z+c = y)
    (hc : c+24 < 2048) (cal : c%8=0)
    (al : y%8=0) (sep : y+32 ≤ proofBase) (read : readBuffer s y 32 = val)
    (top : val.toNat < 2^(192+r)) :
    Reaches o s (fun t => At (p+16) t ∧ Stable s t ∧ t.getReg .x15 = bv a0 ∧
      Streams (shadow (shiftF (d+24) t)) b (fs++[(192+r,val)]) ∧
      ∀ q : Word, q.toNat < proofBase → t.mem q = s.mem q) := by
  have aw := room.left.fast
  have bw := room.left.slow
  have space : fastEnd fs + 24 ≤ b := by
    have step := room.fits; rw [fastEnd_append] at step
    simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at step; omega
  have sp : Space a0 (d+24) := by
    have hbw := bw.2.1
    unfold Window fastEnd at aw
    unfold fastEnd at space
    unfold slowEnd cursorAt at hbw
    unfold proofBase at hlo
    rw [← ha] at aw space
    exact ⟨hlo, by omega, by omega⟩
  rw [fieldAXD, covers_append] at cov
  let t := seq s (writeFirstNXD d c r)
  have stable : Stable s t := ⟨frameNXD c r f0 hd sp,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have cu : Cursor (a0+d) (cursorAt b (slowBits fs)) ((slowBits fs).length % 64) (shiftF d s) :=
    ⟨ha.symm ▸ h.cursor.fast, h.cursor.slow, h.cursor.used⟩
  have hu : (slowBits fs).length % 64 < 64 := Nat.mod_lt _ (by decide)
  have fit := top_fit hr small al read top
  have vals := write_first_valuesNXD (r := r) f0 cu hz hy hd hc (by have := sp.2.1; omega)
    (by have h1 := aw.1; unfold fastEnd at h1; unfold proofBase at sep; rw [← ha] at h1; omega) hu
  have su : s.getReg .x23 = bv ((slowBits fs).length % 64) :=
    (shiftF_reg d s (by decide)).symm.trans cu.used
  have sl : s.getReg .x22 = bv (cursorAt b (slowBits fs)) :=
    (shiftF_reg d s (by decide)).symm.trans cu.slow
  have num : t.getReg .x2 = bv ((slowBits fs).length % 64 + r) := by
    change s.getReg .x23 + signExtend12 (BitVec.ofNat 12 r) = _
    rw [su, smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have yw : Readable y := ⟨by unfold proofBase at sep; omega, al⟩
  have cut : FixedCut o s (11+5*(((slowBits fs).length%64+r)/64))
      (11+5*(((slowBits fs).length%64+r)/64)) 0
      (fun v => At (p+16) v ∧ v.getReg .x15 = bv a0 ∧
        Emitted (shiftF d s) (shadow (shiftF (d+24) v)) (a0+d) (cursorAt b (slowBits fs))
          ((slowBits fs).length%64) y r) := by
    rw [show 11+5*(((slowBits fs).length%64+r)/64) = 10+(1+5*(((slowBits fs).length%64+r)/64)) by omega]
    refine (fixedStraight pc cov.1 (firstNXD_ok r f0 hz hd dal hc cal sp (hy ▸ yw))).bind
      (m := 1+5*(((slowBits fs).length%64+r)/64)) (d := 1+5*(((slowBits fs).length%64+r)/64)) (r := 0) ?_
    rintro _ ⟨pt,rfl⟩
    apply (tail_cutAD o pt (by simpa [writeFirstNXD] using cov.2) (by simp only [writeFirstNXD,List.length_cons,List.length_nil] at pt ⊢; omega)
      hu small bw stable f0 sl su num (stable.x11.trans k64) vals.1 (vals.2.1.trans fit.symm)
      (by rw [vals.2.2,fit])).imp
    rintro v ⟨pv,fv,ev⟩
    exact ⟨by simpa [writeFirstNXD] using pv, fv, ev⟩
  apply cut.reaches.imp
  rintro v ⟨pv,fv,ev⟩
  have aw' : Window (a0+d) := ha.symm ▸ aw
  refine ⟨pv, ((ev.stable.of_shadow).of_shiftF).unshiftF_left, fv, ?_, fun q hq => ev.frame aw' bw q hq⟩
  have rb : readBuffer (shiftF d s) y 32 = val := read
  rw [← rb]; rw [ha] at ev
  exact extend_field h hr small space (by have := bw.2.1; unfold slowEnd at *; omega) al ev

theorem emitBXD (o : Oracle) {s : MachineState} {a0 d b p y z c r : Nat} {fs : Fields} {val : Digest}
    (pc : At p s) (cov : covers p (fieldBXD d c r) = true) (bd : p+16 ≤ 4919)
    (hd : d+16 < 2048) (dal : d%8=0)
    (hr : 0 < r) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (f0 : s.getReg .x15 = bv a0) (hlo : proofBase ≤ a0) (ha : a0 + d = cursorAt proofBase (fastBits fs))
    (h : Streams (shadow (shiftF d s)) b fs)
    (room : Room b (fs++[(192+r,val)])) (hz : s.getReg .x26 = bv z) (hy : z+c = y)
    (hc : c+24 < 2048) (cal : c%8=0)
    (al : y%8=0) (sep : y+32 ≤ proofBase) (read : readBuffer s y 32 = val)
    (top : val.toNat < 2^(192+r)) :
    Reaches o s (fun t => At (p+16) t ∧ Stable s t ∧ t.getReg .x15 = bv a0 ∧
      Streams (shiftF (d+24) t) b (fs++[(192+r,val)]) ∧
      ∀ q : Word, q.toNat < proofBase → t.mem q = s.mem q) := by
  have aw := room.left.fast
  have bw := room.left.slow
  have space : fastEnd fs + 24 ≤ b := by
    have step := room.fits; rw [fastEnd_append] at step
    simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at step; omega
  have sp : Space a0 (d+24) := by
    have hbw := bw.2.1
    unfold Window fastEnd at aw
    unfold fastEnd at space
    unfold slowEnd cursorAt at hbw
    unfold proofBase at hlo
    rw [← ha] at aw space
    exact ⟨hlo, by omega, by omega⟩
  rw [fieldBXD, covers_append] at cov
  let t := seq s (writeFirstBXD d c r)
  have stable : Stable s t := ⟨frameBXD c r f0 hd sp,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have c0 := h.cursor
  have cx : CursorX (a0+d) (cursorAt b (slowBits fs)) ((slowBits fs).length % 64) (shiftF d s) :=
    ⟨ha.symm ▸ ((shadow_reg (shiftF d s) (by decide)).symm.trans c0.fast),
     (shadow_reg (shiftF d s) (by decide)).symm.trans c0.slow,
     (shadow_x23 (shiftF d s)).symm.trans c0.used⟩
  have hu : (slowBits fs).length % 64 < 64 := Nat.mod_lt _ (by decide)
  have fit := top_fit hr small al read top
  have vals := write_first_valuesBXD (r := r) f0 cx hz hy hd hc (by have := sp.2.1; omega)
    (by have h1 := aw.1; unfold fastEnd at h1; unfold proofBase at sep; rw [← ha] at h1; omega) hu
  have su : s.getReg .x2 = bv ((slowBits fs).length % 64) :=
    (shiftF_reg d s (by decide)).symm.trans cx.used
  have sl : s.getReg .x22 = bv (cursorAt b (slowBits fs)) :=
    (shiftF_reg d s (by decide)).symm.trans cx.slow
  have num : t.getReg .x23 = bv ((slowBits fs).length % 64 + r) := by
    change s.getReg .x2 + signExtend12 (BitVec.ofNat 12 r) = _
    rw [su, smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have yw : Readable y := ⟨by unfold proofBase at sep; omega, al⟩
  have cut : FixedCut o s (11+5*(((slowBits fs).length%64+r)/64))
      (11+5*(((slowBits fs).length%64+r)/64)) 0
      (fun v => At (p+16) v ∧ v.getReg .x15 = bv a0 ∧
        Emitted (shiftF d s) (shiftF (d+24) v) (a0+d) (cursorAt b (slowBits fs))
          ((slowBits fs).length%64) y r) := by
    rw [show 11+5*(((slowBits fs).length%64+r)/64) = 10+(1+5*(((slowBits fs).length%64+r)/64)) by omega]
    refine (fixedStraight pc cov.1 (firstBXD_ok r f0 hz hd dal hc cal sp (hy ▸ yw))).bind
      (m := 1+5*(((slowBits fs).length%64+r)/64)) (d := 1+5*(((slowBits fs).length%64+r)/64)) (r := 0) ?_
    rintro _ ⟨pt,rfl⟩
    apply (tail_cutBD o pt (by simpa [writeFirstBXD] using cov.2) (by simp only [writeFirstBXD,List.length_cons,List.length_nil] at pt ⊢; omega)
      hu small bw stable f0 sl su num (stable.x11.trans k64) vals.1 (vals.2.1.trans fit.symm)
      (by rw [vals.2.2,fit])).imp
    rintro v ⟨pv,fv,ev⟩
    exact ⟨by simpa [writeFirstBXD] using pv, fv, ev⟩
  apply cut.reaches.imp
  rintro v ⟨pv,fv,ev⟩
  have aw' : Window (a0+d) := ha.symm ▸ aw
  refine ⟨pv, (ev.stable.of_shiftF).unshiftF_left, fv, ?_, fun q hq => ev.frame aw' bw q hq⟩
  have rb : readBuffer (shadow (shiftF d s)) y 32 = val := read
  rw [← rb]
  have evu := ev.unshadow
  rw [ha] at evu
  exact extend_field h hr small space (by have := bw.2.1; unfold slowEnd at *; omega) al evu

end C20B
