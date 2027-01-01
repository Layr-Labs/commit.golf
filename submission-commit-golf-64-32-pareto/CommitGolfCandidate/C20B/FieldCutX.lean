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

theorem write_first_valuesNX {s : MachineState} {e a b u y z c d r : Nat}
    (cu : Cursor e b u s) (ha : e+d = a) (ds : d+24 < 2048) (src : s.getReg .x26 = bv z) (hy : z+c = y) (hc : c+24 < 2048)
    (hi : a+24 < 2^64) (sep : y+32 ≤ a) (used : u < 64) :
    let t := seq s (writeFirstNX c d r)
    t.mem = (storeFast s a y).mem ∧
    t.getReg .x1 = s.getMem (bv (y+16)) ∧
    t.getReg .x24 = (s.getReg .x24 ||| (s.getMem (bv (y+16)) <<< u)) := by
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
  have c0 : bv z + signExtend12 (BitVec.ofNat 12 c) = bv y := by
    rw [addOff z c (by omega),hy]
  have c8 : bv z + signExtend12 (BitVec.ofNat 12 (c+8)) = bv (y+8) := by
    rw [addOff z (c+8) (by omega),← hy,Nat.add_assoc]
  have c16 : bv z + signExtend12 (BitVec.ofNat 12 (c+16)) = bv (y+16) := by
    rw [addOff z (c+16) (by omega),← hy,Nat.add_assoc]
  have c24 : bv z + signExtend12 (BitVec.ofNat 12 (c+24)) = bv (y+24) := by
    rw [addOff z (c+24) (by omega),← hy,Nat.add_assoc]
  have s0 : bv e + signExtend12 (BitVec.ofNat 12 d) = bv a := by
    rw [addOff e d (by omega),ha]
  have s8 : bv e + signExtend12 (BitVec.ofNat 12 (d+8)) = bv (a+8) := by
    rw [addOff e (d+8) (by omega),← ha,Nat.add_assoc]
  have s16 : bv e + signExtend12 (BitVec.ofNat 12 (d+16)) = bv (a+16) := by
    rw [addOff e (d+16) (by omega),← ha,Nat.add_assoc]
  simp (disch := decide) only [seq, writeFirstNX, List.foldl_cons, List.foldl_nil, execInstrBr,
    MachineState.getReg_setPC, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq,
    getReg_setMem, MachineState.getMem_setPC, MachineState.getMem_setReg, memPC, memReg,
    cu.fast, cu.used, src, c0, c8, c16, c24, s0, s8, s16, shift, BitVec.toNat_ofNat,
    MachineState.getMem_setMem_ne d8, MachineState.getMem_setMem_ne d16,
    MachineState.getMem_setMem_ne d16', MachineState.getMem_setMem_ne d16'',
    MachineState.getMem_setMem_ne d24, MachineState.getMem_setMem_ne d24',
    storeFast, Nat.reducePow, and_true]
  rfl

theorem write_first_valuesBX {s : MachineState} {e a b u y z c d r : Nat}
    (cu : CursorX e b u s) (ha : e+d = a) (ds : d+24 < 2048) (src : s.getReg .x26 = bv z) (hy : z+c = y) (hc : c+24 < 2048)
    (hi : a+24 < 2^64) (sep : y+32 ≤ a) (used : u < 64) :
    let t := seq s (writeFirstBX c d r)
    t.mem = (storeFast s a y).mem ∧
    t.getReg .x1 = s.getMem (bv (y+16)) ∧
    t.getReg .x24 = (s.getReg .x24 ||| (s.getMem (bv (y+16)) <<< u)) := by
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
  have c0 : bv z + signExtend12 (BitVec.ofNat 12 c) = bv y := by
    rw [addOff z c (by omega),hy]
  have c8 : bv z + signExtend12 (BitVec.ofNat 12 (c+8)) = bv (y+8) := by
    rw [addOff z (c+8) (by omega),← hy,Nat.add_assoc]
  have c16 : bv z + signExtend12 (BitVec.ofNat 12 (c+16)) = bv (y+16) := by
    rw [addOff z (c+16) (by omega),← hy,Nat.add_assoc]
  have c24 : bv z + signExtend12 (BitVec.ofNat 12 (c+24)) = bv (y+24) := by
    rw [addOff z (c+24) (by omega),← hy,Nat.add_assoc]
  have s0 : bv e + signExtend12 (BitVec.ofNat 12 d) = bv a := by
    rw [addOff e d (by omega),ha]
  have s8 : bv e + signExtend12 (BitVec.ofNat 12 (d+8)) = bv (a+8) := by
    rw [addOff e (d+8) (by omega),← ha,Nat.add_assoc]
  have s16 : bv e + signExtend12 (BitVec.ofNat 12 (d+16)) = bv (a+16) := by
    rw [addOff e (d+16) (by omega),← ha,Nat.add_assoc]
  simp (disch := decide) only [seq, writeFirstBX, List.foldl_cons, List.foldl_nil, execInstrBr,
    MachineState.getReg_setPC, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq,
    getReg_setMem, MachineState.getMem_setPC, MachineState.getMem_setReg, memPC, memReg,
    cu.fast, cu.used, src, c0, c8, c16, c24, s0, s8, s16, shift, BitVec.toNat_ofNat,
    MachineState.getMem_setMem_ne d8, MachineState.getMem_setMem_ne d16,
    MachineState.getMem_setMem_ne d16', MachineState.getMem_setMem_ne d16'',
    MachineState.getMem_setMem_ne d24, MachineState.getMem_setMem_ne d24',
    storeFast, Nat.reducePow, and_true]
  rfl

theorem field_cutAX (o : Oracle) {p e d a b u y z c r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldAX c d r) = true) (bd : p+16 ≤ 4937)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (fit : maskRemainder (s.getMem (bv (y+16))) r = s.getMem (bv (y+16)))
    (cu : Cursor e b u s) (ha : e+d = a) (dal : d%8=0) (ds : d+24 < 2048)
    (hz : s.getReg .x26 = bv z) (hy : z+c = y) (hc : c+24 < 2048)
    (cal : c%8=0) (aw : Window a) (bw : Window b)
    (yw : Readable y) (sep : y+32 ≤ a) :
    FixedCut o s (11+5*((u+r)/64)) (11+5*((u+r)/64)) 0
      (fun v => At (p+16) v ∧ Emitted e s (shadow v) a b u y r) := by
  rw [fieldAX,covers_append] at cov
  rw [show 11+5*((u+r)/64) = 10+(1+5*((u+r)/64)) by omega]
  have aw' : Window (e+d) := by rw [ha]; exact aw
  let t := seq s (writeFirstNX c d r)
  have stable : Stable s t := ⟨frameNX c r cu.fast aw' ds,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have vals := write_first_valuesNX (r := r) cu ha ds hz hy hc (by have := aw.2.1; omega) sep hu
  have num : t.getReg .x2 = bv (u+r) := by
    change s.getReg .x23 + signExtend12 (BitVec.ofNat 12 r) = _
    rw [cu.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have cur : Cursor e b u t := ⟨cu.fast,cu.slow,cu.used⟩
  refine (fixedStraight pc cov.1 (firstNX_ok r cu.fast hz hc cal aw' dal ds (hy ▸ yw))).bind
    (m := 1+5*((u+r)/64)) (d := 1+5*((u+r)/64)) (r := 0) ?_
  rintro _ ⟨pt,rfl⟩
  apply (tail_cutA o pt cov.2 (by simp only [writeFirstNX,List.length_cons,List.length_nil]; omega)
    hu small bw stable cur num (stable.x11.trans k64) vals.1 (vals.2.1.trans fit.symm)
    (by rw [vals.2.2,fit])).imp
  rintro v ⟨pv,ev⟩
  exact ⟨by simpa [writeFirstNX] using pv,ev⟩

theorem field_cutBX (o : Oracle) {p e d a b u y z c r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldBX c d r) = true) (bd : p+16 ≤ 4937)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (fit : maskRemainder (s.getMem (bv (y+16))) r = s.getMem (bv (y+16)))
    (cu : CursorX e b u s) (ha : e+d = a) (dal : d%8=0) (ds : d+24 < 2048)
    (hz : s.getReg .x26 = bv z) (hy : z+c = y) (hc : c+24 < 2048)
    (cal : c%8=0) (aw : Window a) (bw : Window b)
    (yw : Readable y) (sep : y+32 ≤ a) :
    FixedCut o s (11+5*((u+r)/64)) (11+5*((u+r)/64)) 0
      (fun v => At (p+16) v ∧ Emitted e s v a b u y r) := by
  rw [fieldBX,covers_append] at cov
  rw [show 11+5*((u+r)/64) = 10+(1+5*((u+r)/64)) by omega]
  have aw' : Window (e+d) := by rw [ha]; exact aw
  let t := seq s (writeFirstBX c d r)
  have stable : Stable s t := ⟨frameBX c r cu.fast aw' ds,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have vals := write_first_valuesBX (r := r) cu ha ds hz hy hc (by have := aw.2.1; omega) sep hu
  have num : t.getReg .x23 = bv (u+r) := by
    change s.getReg .x2 + signExtend12 (BitVec.ofNat 12 r) = _
    rw [cu.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have cur : CursorX e b u t := ⟨cu.fast,cu.slow,cu.used⟩
  refine (fixedStraight pc cov.1 (firstBX_ok r cu.fast hz hc cal aw' dal ds (hy ▸ yw))).bind
    (m := 1+5*((u+r)/64)) (d := 1+5*((u+r)/64)) (r := 0) ?_
  rintro _ ⟨pt,rfl⟩
  apply (tail_cutB o pt cov.2 (by simp only [writeFirstBX,List.length_cons,List.length_nil]; omega)
    hu small bw stable cur num (stable.x11.trans k64) vals.1 (vals.2.1.trans fit.symm)
    (by rw [vals.2.2,fit])).imp
  rintro v ⟨pv,ev⟩
  exact ⟨by simpa [writeFirstBX] using pv,ev⟩

theorem emitAX (o : Oracle) {s : MachineState} {lag b p y z c r : Nat} {fs : Fields} {val : Digest}
    (pc : At p s) (cov : covers p (fieldAX c lag r) = true) (bd : p+16 ≤ 4937)
    (dal : lag%8=0) (ds : lag+24 < 2048)
    (hr : 0 < r) (small : r < 64) (k64 : s.getReg .x11 = 64) (h : StreamsL lag s b fs)
    (room : Room b (fs++[(192+r,val)])) (hz : s.getReg .x26 = bv z) (hy : z+c = y)
    (hc : c+24 < 2048) (cal : c%8=0)
    (al : y%8=0) (sep : y+32 ≤ proofBase) (read : readBuffer s y 32 = val)
    (top : (GradedParent.C2.T.swapW23 val).toNat < 2^(192+r)) :
    Reaches o s (fun t => At (p+16) t ∧ Stable s t ∧ StreamsL (lag+24) (shadow t) b (fs++[(192+r,val)]) ∧
      ∀ q : Word, q.toNat < proofBase → t.mem q = s.mem q) := by
  have aw := room.left.fast
  have bw := room.left.slow
  have low := aw.1
  have back : fastEnd fs - lag + lag = fastEnd fs := Nat.sub_add_cancel (by omega)
  have space : fastEnd fs + 24 ≤ b := by
    have step := room.fits
    rw [fastEnd_append] at step
    simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at step
    omega
  apply (field_cutAX o pc cov bd (by omega) small k64 (top_fit hr small al read top) h.cursor back dal ds hz hy hc cal
    aw bw ⟨by unfold proofBase at sep;omega,al⟩ (sep.trans aw.1)).reaches.imp
  rintro t ⟨pt,e⟩
  refine ⟨pt,e.stable.of_shadow,?_,e.frame aw bw⟩
  rw [← read]
  exact extend_field h (by change fastEnd fs - lag + (lag+24) = fastEnd fs + 24; omega) hr small space (by have := bw.2.1; unfold slowEnd at *; omega) al e

theorem emitBX (o : Oracle) {s : MachineState} {lag b p y z c r : Nat} {fs : Fields} {val : Digest}
    (pc : At p s) (cov : covers p (fieldBX c lag r) = true) (bd : p+16 ≤ 4937)
    (dal : lag%8=0) (ds : lag+24 < 2048)
    (hr : 0 < r) (small : r < 64) (k64 : s.getReg .x11 = 64) (h : StreamsL lag (shadow s) b fs)
    (room : Room b (fs++[(192+r,val)])) (hz : s.getReg .x26 = bv z) (hy : z+c = y)
    (hc : c+24 < 2048) (cal : c%8=0)
    (al : y%8=0) (sep : y+32 ≤ proofBase) (read : readBuffer s y 32 = val)
    (top : (GradedParent.C2.T.swapW23 val).toNat < 2^(192+r)) :
    Reaches o s (fun t => At (p+16) t ∧ Stable s t ∧ StreamsL (lag+24) t b (fs++[(192+r,val)]) ∧
      ∀ q : Word, q.toNat < proofBase → t.mem q = s.mem q) := by
  have aw := room.left.fast
  have bw := room.left.slow
  have low := aw.1
  have back : fastEnd fs - lag + lag = fastEnd fs := Nat.sub_add_cancel (by omega)
  have space : fastEnd fs + 24 ≤ b := by
    have step := room.fits
    rw [fastEnd_append] at step
    simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at step
    omega
  have cc := h.cursor
  have cx : CursorX (cursorAt proofBase (fastBits fs) - lag) (cursorAt b (slowBits fs))
      ((slowBits fs).length % 64) s :=
    ⟨(shadow_reg s (by decide)).symm.trans cc.fast,(shadow_reg s (by decide)).symm.trans cc.slow,
      (shadow_x23 s).symm.trans cc.used⟩
  apply (field_cutBX o pc cov bd (by omega) small k64 (top_fit hr small al read top) cx back dal ds hz hy hc cal
    aw bw ⟨by unfold proofBase at sep;omega,al⟩ (sep.trans aw.1)).reaches.imp
  rintro t ⟨pt,e⟩
  refine ⟨pt,e.stable,?_,e.frame aw bw⟩
  have rb : readBuffer (shadow s) y 32 = readBuffer s y 32 := rfl
  rw [← read,← rb]
  exact extend_field h (by change fastEnd fs - lag + (lag+24) = fastEnd fs + 24; omega) hr small space (by have := bw.2.1; unfold slowEnd at *; omega) al e.unshadow

end C20B
