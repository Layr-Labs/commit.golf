import CommitGolfCandidate.C20B.EmitK
import CommitGolfCandidate.C19B.OpenFieldAB

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

/-! Values of the paired writers. Between `fieldA` and `fieldB` the bit count
lives in `x2`; the *shadow* of a state copies it back to `x23`, so the usual
stream invariant `Streams` and field summary `Emitted` describe the shadow. -/

def shadow (s : MachineState) : MachineState := s.setReg .x23 (s.getReg .x2)

theorem shadow_mem (s : MachineState) : (shadow s).mem = s.mem := rfl

theorem shadow_reg (s : MachineState) {r : Reg} (h : Reg.x23 ≠ r) :
    (shadow s).getReg r = s.getReg r :=
  MachineState.getReg_setReg_ne s .x23 r _ h

theorem shadow_x23 (s : MachineState) : (shadow s).getReg .x23 = s.getReg .x2 :=
  MachineState.getReg_setReg_eq (by decide)

theorem _root_.C19B.Op.Stable.shadow_right {s v : MachineState} (h : Stable s v) : Stable s (shadow v) :=
  ⟨h.frame,(shadow_reg v (by decide)).trans h.x5,(shadow_reg v (by decide)).trans h.x9,
   (shadow_reg v (by decide)).trans h.x11,(shadow_reg v (by decide)).trans h.x12,
   (shadow_reg v (by decide)).trans h.x13,(shadow_reg v (by decide)).trans h.x16,
   (shadow_reg v (by decide)).trans h.x18,(shadow_reg v (by decide)).trans h.x19,
   (shadow_reg v (by decide)).trans h.x20,(shadow_reg v (by decide)).trans h.x21,
   (shadow_reg v (by decide)).trans h.x25,(shadow_reg v (by decide)).trans h.x26,
   (shadow_reg v (by decide)).trans h.x28⟩

theorem _root_.C19B.Op.Stable.of_shadow {s v : MachineState} (h : Stable s (shadow v)) : Stable s v :=
  ⟨h.frame,(shadow_reg v (by decide)).symm.trans h.x5,(shadow_reg v (by decide)).symm.trans h.x9,
   (shadow_reg v (by decide)).symm.trans h.x11,(shadow_reg v (by decide)).symm.trans h.x12,
   (shadow_reg v (by decide)).symm.trans h.x13,(shadow_reg v (by decide)).symm.trans h.x16,
   (shadow_reg v (by decide)).symm.trans h.x18,(shadow_reg v (by decide)).symm.trans h.x19,
   (shadow_reg v (by decide)).symm.trans h.x20,(shadow_reg v (by decide)).symm.trans h.x21,
   (shadow_reg v (by decide)).symm.trans h.x25,(shadow_reg v (by decide)).symm.trans h.x26,
   (shadow_reg v (by decide)).symm.trans h.x28⟩

theorem _root_.C19B.Op.Stable.shadow_left {s v : MachineState} (h : Stable s v) : Stable (shadow s) v :=
  ⟨h.frame,h.x5.trans (shadow_reg s (by decide)).symm,h.x9.trans (shadow_reg s (by decide)).symm,
   h.x11.trans (shadow_reg s (by decide)).symm,h.x12.trans (shadow_reg s (by decide)).symm,
   h.x13.trans (shadow_reg s (by decide)).symm,h.x16.trans (shadow_reg s (by decide)).symm,
   h.x18.trans (shadow_reg s (by decide)).symm,h.x19.trans (shadow_reg s (by decide)).symm,
   h.x20.trans (shadow_reg s (by decide)).symm,h.x21.trans (shadow_reg s (by decide)).symm,
   h.x25.trans (shadow_reg s (by decide)).symm,h.x26.trans (shadow_reg s (by decide)).symm,
   h.x28.trans (shadow_reg s (by decide)).symm⟩

theorem Emitted.unshadow {s v : MachineState} {a b u y r : Nat} (e : Emitted s v a b u y r) :
    Emitted (shadow s) v a b u y r := by
  have g : ∀ z : Word, (shadow s).getMem z = s.getMem z := fun _ => MachineState.getMem_setReg
  have fast : (storeFast (shadow s) a y).mem = (storeFast s a y).mem := by
    simp only [storeFast,MachineState.setMem,g]; rfl
  refine ⟨e.cursor,e.stable.shadow_left,fun h => ?_,fun h => ?_⟩
  · obtain ⟨m,c⟩ := e.small h
    refine ⟨m.trans fast.symm,?_⟩
    rw [c,shadow_reg s (by decide),g]
  · obtain ⟨m,c⟩ := e.full h
    refine ⟨?_,?_⟩
    · rw [m]
      simp only [storeFast,MachineState.setMem,g,shadow_reg s (show Reg.x23 ≠ .x24 by decide)]
      rfl
    · rw [c,g]

/-! Field A: `writeFirstN` followed by the comparison and optional spill. -/

theorem tail_cutA (o : Oracle) {p a b u y r : Nat} {s t : MachineState}
    (pt : At p t) (code : covers p tailA = true) (bd : p+6 ≤ 4919)
    (hu : u < 64) (small : r < 64) (bw : Window b)
    (stable : Stable s t) (cur : Cursor (a+24) b u t) (num : t.getReg .x2 = bv (u+r))
    (size : t.getReg .x11 = 64)
    (mem : t.mem = (storeFast s a y).mem)
    (x1 : t.getReg .x1 = maskRemainder (s.getMem (bv (y+24))) r)
    (x24 : t.getReg .x24 = s.getReg .x24 ||| (maskRemainder (s.getMem (bv (y+24))) r <<< u)) :
    FixedCut o t (1+5*((u+r)/64)) (1+5*((u+r)/64)) 0
      (fun v => At (p+6) v ∧ Emitted s (shadow v) a b u y r) := by
  obtain ⟨br,code⟩ := covers_at code
  have lt : (t.getReg .x2).ult (t.getReg .x11) = true ↔ u+r < 64 := by
    rw [BitVec.ult_iff_toNat_lt,num,size]
    change (u+r)%18446744073709551616 < 64 ↔ _
    omega
  have keep (z : Word) : Stable s (t.setPC z) :=
    stable.trans ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  by_cases h : u+r < 64
  · rw [Nat.div_eq_of_lt h,Nat.mul_zero,Nat.add_zero]
    let n := t.setPC (t.pc+signExtend13 24)
    have hp : At (p+6) n := by
      change (t.pc+signExtend13 24).toNat = _
      rw [BitVec.toNat_add,pt,show (signExtend13 24).toNat=24 by decide,two_pow_64]; omega
    apply (fixedOrd (o := o) pt br (by simp) (t := n) (by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,lt,h,↓reduceIte,n])).imp
    rintro _ rfl
    refine ⟨hp,⟨?_,(keep _).shadow_right,fun _ => ⟨mem,?_⟩,fun ge => False.elim (by omega)⟩⟩
    · rw [Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]
      exact ⟨(shadow_reg n (by decide)).trans cur.fast,
        (shadow_reg n (by decide)).trans (by rw [Nat.mul_zero,Nat.add_zero]; exact cur.slow),
        (shadow_x23 n).trans num⟩
    · exact (shadow_reg n (by decide)).trans x24
  · rw [show (u+r)/64=1 by omega]
    let n := t.setPC (t.pc+4)
    have step : FixedCut o t 1 1 0 (· = n) := fixedOrd pt br (by simp) (by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,lt,h,↓reduceIte,n])
    have hp : At (p+1) n := pc_next pt (by omega)
    refine step.bind (m := 5) (d := 5) (r := 0) ?_
    rintro _ rfl
    apply (spill_cutK o hp code (a := a+24) (b := b) (u := u)
      ⟨cur.fast,cur.slow,cur.used⟩ num size hu small (by omega) bw).imp
    rintro v ⟨pv,hv,fv,sv,xv,mv,cv⟩
    rw [show p+1+5 = p+6 by omega] at pv
    refine ⟨pv,⟨?_,((keep _).trans hv).shadow_right,fun lt' => False.elim (by omega),?_⟩⟩
    · rw [show (u+r)/64=1 by omega, show (u+r)%64=u+r-64 by omega]
      exact ⟨(shadow_reg v (by decide)).trans fv,(shadow_reg v (by decide)).trans sv,
        (shadow_x23 v).trans xv⟩
    · intro _
      constructor
      · rw [shadow_mem,mv]
        have mem' : n.mem = (storeFast s a y).mem := mem
        have carry : n.getReg .x24 = s.getReg .x24 ||| (maskRemainder (s.getMem (bv (y+24))) r <<< u) := x24
        simp only [MachineState.setMem,mem',carry]
      · rw [shadow_reg v (by decide),cv]
        exact congrArg (fun x : Word => x >>> (64-u)) x1

theorem field_cutA (o : Oracle) {p a b u y r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldA r) = true) (bd : p+17 ≤ 4919)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (fit : maskRemainder (s.getMem (bv (y+24))) r = s.getMem (bv (y+24)))
    (c : Cursor a b u s) (hy : s.getReg .x27 = bv y) (aw : Window a) (bw : Window b)
    (yw : Readable y) (sep : y+32 ≤ a) :
    FixedCut o s (12+5*((u+r)/64)) (12+5*((u+r)/64)) 0
      (fun v => At (p+17) v ∧ Emitted s (shadow v) a b u y r) := by
  rw [fieldA,covers_append] at cov
  rw [show 12+5*((u+r)/64) = 11+(1+5*((u+r)/64)) by omega]
  let t := seq s (writeFirstN r)
  have stable : Stable s t := ⟨frameN r c.fast aw,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have vals := write_first_valuesN (r := r) c hy (by have := aw.2.1; omega) sep hu
  have num : t.getReg .x2 = bv (u+r) := by
    change s.getReg .x23 + signExtend12 (BitVec.ofNat 12 r) = _
    rw [c.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have cur : Cursor (a+24) b u t := by
    refine ⟨?_,c.slow,c.used⟩
    change s.getReg .x15 + signExtend12 24 = _
    rw [c.fast]; exact BitVec.ofNat_add_ofNat a 24
  refine (fixedStraight pc cov.1 (firstN_ok r c.fast hy aw yw)).bind
    (m := 1+5*((u+r)/64)) (d := 1+5*((u+r)/64)) (r := 0) ?_
  rintro _ ⟨pt,rfl⟩
  apply (tail_cutA o pt cov.2 (by simp only [writeFirstN,List.length_cons,List.length_nil]; omega)
    hu small bw stable cur num (stable.x11.trans k64) vals.1 (vals.2.1.trans fit.symm)
    (by rw [vals.2.2,fit])).imp
  rintro v ⟨pv,ev⟩
  exact ⟨by simpa [writeFirstN] using pv,ev⟩

/-! Field B: the bit count is read from `x2` and the result returns to `x23`. -/

theorem write_first_valuesB {s : MachineState} {a b u y r : Nat}
    (c : CursorX a b u s) (src : s.getReg .x27 = bv y) (hi : a+24 < 2^64)
    (sep : y+32 ≤ a) (used : u < 64) :
    let t := seq s (writeFirstB r)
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
  have add24 (base : Nat) : bv base + signExtend12 24 = bv (base+24) := addOff base 24 (by decide)
  simp (disch := decide) only [seq, writeFirstB, List.foldl_cons, List.foldl_nil, execInstrBr,
    MachineState.getReg_setPC, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq,
    getReg_setMem, MachineState.getMem_setPC, MachineState.getMem_setReg, memPC, memReg,
    c.fast, c.used, src, add0, add8, add16, add24, shift, BitVec.toNat_ofNat,
    MachineState.getMem_setMem_ne d8, MachineState.getMem_setMem_ne d16,
    MachineState.getMem_setMem_ne d16', MachineState.getMem_setMem_ne d24,
    MachineState.getMem_setMem_ne d24', MachineState.getMem_setMem_ne d24'',
    storeFast, Nat.reducePow, and_true]
  rfl

theorem spill_valuesB {s : MachineState} {b u r : Nat} (slow : s.getReg .x22 = bv b)
    (used : s.getReg .x2 = bv u) (size : s.getReg .x11 = 64)
    (hu : u < 64) (hr : r < 64) (h : 64 ≤ u+r) :
    let t := seq s spillB
    t.mem = (s.setMem (bv b) (s.getReg .x24)).mem ∧
    t.getReg .x24 = (s.getReg .x1 >>> (64-u)) := by
  have sh : (s.getReg .x11 - s.getReg .x2).toNat % 64 = 64-u := by
    rw [used, size, show (64 : Word) = bv 64 from rfl, bv, BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  simp (disch := decide) only [seq, spillB, List.foldl_cons, List.foldl_nil, execInstrBr,
    MachineState.getReg_setPC, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq,
    getReg_setMem, memPC, memReg, slow, show signExtend12 0 = 0#64 by rfl, BitVec.add_zero, sh, and_true]
  rfl

theorem spill_cutB {s : MachineState} {p a b u r : Nat} (o : Oracle)
    (pc : At p s) (code : covers p spillB = true) (c : CursorX a b u s)
    (num : s.getReg .x23 = bv (u+r)) (size : s.getReg .x11 = 64)
    (hu : u < 64) (hr : r < 64) (ge : 64 ≤ u+r) (bw : Window b) :
    FixedCut o s 5 5 0 (fun v => At (p+5) v ∧ Stable s v ∧ v.getReg .x15 = bv a ∧
      v.getReg .x22 = bv (b+8) ∧ v.getReg .x23 = bv (u+r-64) ∧
      v.mem = (s.setMem (bv b) (s.getReg .x24)).mem ∧
      v.getReg .x24 = s.getReg .x1 >>> (64-u)) := by
  obtain ⟨lo,hi,al⟩ := bw
  have ok := offset8 (i := 0) (x := 0) c.slow rfl (by omega) al (by decide)
  have valid : linearOK s spillB := by
    simp (disch := decide) only [spillB,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,ok,↓reduceIte]
    simp
  apply (fixedStraight pc code valid).imp
  rintro _ ⟨hp,rfl⟩
  have st : Protect s (s.setMem (s.getReg .x22 + signExtend12 0) (s.getReg .x24)) :=
    store8 (x := 0) c.slow rfl (by omega) (by omega) _
  have sub : s.getReg .x23 + signExtend12 4032 = bv (u+r-64) := by
    rw [num]
    conv_lhs => rw [show u+r=u+r-64+64 by omega]
    unfold bv
    rw [← BitVec.ofNat_add_ofNat,BitVec.add_assoc,
      show BitVec.ofNat 64 64 + signExtend12 4032 = 0#64 by rfl,BitVec.add_zero]
  have add : s.getReg .x22 + signExtend12 8 = bv (b+8) := by
    rw [c.slow]; exact BitVec.ofNat_add_ofNat b 8
  exact ⟨hp,⟨st,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,c.fast,add,sub,
    spill_valuesB c.slow c.used size hu hr ge⟩

theorem tail_cutB (o : Oracle) {p a b u y r : Nat} {s t : MachineState}
    (pt : At p t) (code : covers p tailB = true) (bd : p+6 ≤ 4919)
    (hu : u < 64) (small : r < 64) (bw : Window b)
    (stable : Stable s t) (cur : CursorX (a+24) b u t) (num : t.getReg .x23 = bv (u+r))
    (size : t.getReg .x11 = 64)
    (mem : t.mem = (storeFast s a y).mem)
    (x1 : t.getReg .x1 = maskRemainder (s.getMem (bv (y+24))) r)
    (x24 : t.getReg .x24 = s.getReg .x24 ||| (maskRemainder (s.getMem (bv (y+24))) r <<< u)) :
    FixedCut o t (1+5*((u+r)/64)) (1+5*((u+r)/64)) 0
      (fun v => At (p+6) v ∧ Emitted s v a b u y r) := by
  obtain ⟨br,code⟩ := covers_at code
  have lt : (t.getReg .x23).ult (t.getReg .x11) = true ↔ u+r < 64 := by
    rw [BitVec.ult_iff_toNat_lt,num,size]
    change (u+r)%18446744073709551616 < 64 ↔ _
    omega
  have keep (z : Word) : Stable s (t.setPC z) :=
    stable.trans ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  by_cases h : u+r < 64
  · rw [Nat.div_eq_of_lt h,Nat.mul_zero,Nat.add_zero]
    let n := t.setPC (t.pc+signExtend13 24)
    have hp : At (p+6) n := by
      change (t.pc+signExtend13 24).toNat = _
      rw [BitVec.toNat_add,pt,show (signExtend13 24).toNat=24 by decide,two_pow_64]; omega
    apply (fixedOrd (o := o) pt br (by simp) (t := n) (by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,lt,h,↓reduceIte,n])).imp
    rintro _ rfl
    refine ⟨hp,⟨?_,keep _,fun _ => ⟨mem,x24⟩,fun ge => False.elim (by omega)⟩⟩
    rw [Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]
    exact ⟨cur.fast,by rw [Nat.mul_zero,Nat.add_zero]; exact cur.slow,num⟩
  · rw [show (u+r)/64=1 by omega]
    let n := t.setPC (t.pc+4)
    have step : FixedCut o t 1 1 0 (· = n) := fixedOrd pt br (by simp) (by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,lt,h,↓reduceIte,n])
    have hp : At (p+1) n := pc_next pt (by omega)
    refine step.bind (m := 5) (d := 5) (r := 0) ?_
    rintro _ rfl
    apply (spill_cutB o hp code (a := a+24) (b := b) (u := u)
      ⟨cur.fast,cur.slow,cur.used⟩ num size hu small (by omega) bw).imp
    rintro v ⟨pv,hv,fv,sv,xv,mv,cv⟩
    rw [show p+1+5 = p+6 by omega] at pv
    refine ⟨pv,⟨?_,(keep _).trans hv,fun lt' => False.elim (by omega),?_⟩⟩
    · rw [show (u+r)/64=1 by omega, show (u+r)%64=u+r-64 by omega]
      exact ⟨fv,sv,xv⟩
    · intro _
      constructor
      · rw [mv]
        have mem' : n.mem = (storeFast s a y).mem := mem
        have carry : n.getReg .x24 = s.getReg .x24 ||| (maskRemainder (s.getMem (bv (y+24))) r <<< u) := x24
        simp only [MachineState.setMem,mem',carry]
      · rw [cv]
        exact congrArg (fun x : Word => x >>> (64-u)) x1

theorem field_cutB (o : Oracle) {p a b u y r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldB r) = true) (bd : p+17 ≤ 4919)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (fit : maskRemainder (s.getMem (bv (y+24))) r = s.getMem (bv (y+24)))
    (c : CursorX a b u s) (hy : s.getReg .x27 = bv y) (aw : Window a) (bw : Window b)
    (yw : Readable y) (sep : y+32 ≤ a) :
    FixedCut o s (12+5*((u+r)/64)) (12+5*((u+r)/64)) 0
      (fun v => At (p+17) v ∧ Emitted s v a b u y r) := by
  rw [fieldB,covers_append] at cov
  rw [show 12+5*((u+r)/64) = 11+(1+5*((u+r)/64)) by omega]
  let t := seq s (writeFirstB r)
  have stable : Stable s t := ⟨frameB r c.fast aw,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have vals := write_first_valuesB (r := r) c hy (by have := aw.2.1; omega) sep hu
  have num : t.getReg .x23 = bv (u+r) := by
    change s.getReg .x2 + signExtend12 (BitVec.ofNat 12 r) = _
    rw [c.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have cur : CursorX (a+24) b u t := by
    refine ⟨?_,c.slow,c.used⟩
    change s.getReg .x15 + signExtend12 24 = _
    rw [c.fast]; exact BitVec.ofNat_add_ofNat a 24
  refine (fixedStraight pc cov.1 (firstB_ok r c.fast hy aw yw)).bind
    (m := 1+5*((u+r)/64)) (d := 1+5*((u+r)/64)) (r := 0) ?_
  rintro _ ⟨pt,rfl⟩
  apply (tail_cutB o pt cov.2 (by simp only [writeFirstB,List.length_cons,List.length_nil]; omega)
    hu small bw stable cur num (stable.x11.trans k64) vals.1 (vals.2.1.trans fit.symm)
    (by rw [vals.2.2,fit])).imp
  rintro v ⟨pv,ev⟩
  exact ⟨by simpa [writeFirstB] using pv,ev⟩

/-! Stream-level statements. -/

theorem emitA (o : Oracle) {s : MachineState} {b p y r : Nat} {fs : Fields} {val : Digest}
    (pc : At p s) (cov : covers p (fieldA r) = true) (bd : p+17 ≤ 4919)
    (hr : 0 < r) (small : r < 64) (k64 : s.getReg .x11 = 64) (h : Streams s b fs)
    (room : Room b (fs++[(192+r,val)])) (hy : s.getReg .x27 = bv y)
    (al : y%8=0) (sep : y+32 ≤ proofBase) (read : readBuffer s y 32 = val)
    (top : val.toNat < 2^(192+r)) :
    Reaches o s (fun t => At (p+17) t ∧ Stable s t ∧ Streams (shadow t) b (fs++[(192+r,val)]) ∧
      ∀ z : Word, z.toNat < proofBase → t.mem z = s.mem z) := by
  have aw := room.left.fast
  have bw := room.left.slow
  have space : fastEnd fs + 24 ≤ b := by
    have step := room.fits
    rw [fastEnd_append] at step
    simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at step
    omega
  apply (field_cutA o pc cov bd (by omega) small k64 (top_fit hr small al read top) h.cursor hy aw bw
    ⟨by unfold proofBase at sep;omega,al⟩ (sep.trans aw.1)).reaches.imp
  rintro t ⟨pt,e⟩
  refine ⟨pt,e.stable.of_shadow,?_,e.frame aw bw⟩
  rw [← read]
  exact extend_field h hr small space (by have := bw.2.1; unfold slowEnd at *; omega) al e

theorem emitB (o : Oracle) {s : MachineState} {b p y r : Nat} {fs : Fields} {val : Digest}
    (pc : At p s) (cov : covers p (fieldB r) = true) (bd : p+17 ≤ 4919)
    (hr : 0 < r) (small : r < 64) (k64 : s.getReg .x11 = 64) (h : Streams (shadow s) b fs)
    (room : Room b (fs++[(192+r,val)])) (hy : s.getReg .x27 = bv y)
    (al : y%8=0) (sep : y+32 ≤ proofBase) (read : readBuffer s y 32 = val)
    (top : val.toNat < 2^(192+r)) :
    Reaches o s (fun t => At (p+17) t ∧ Stable s t ∧ Streams t b (fs++[(192+r,val)]) ∧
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
  apply (field_cutB o pc cov bd (by omega) small k64 (top_fit hr small al read top) cx hy aw bw
    ⟨by unfold proofBase at sep;omega,al⟩ (sep.trans aw.1)).reaches.imp
  rintro t ⟨pt,e⟩
  refine ⟨pt,e.stable,?_,e.frame aw bw⟩
  have rb : readBuffer (shadow s) y 32 = readBuffer s y 32 := rfl
  rw [← read,← rb]
  exact extend_field h hr small space (by have := bw.2.1; unfold slowEnd at *; omega) al e.unshadow


theorem write_first_valuesND {s : MachineState} {a0 d b u y r : Nat}
    (f0 : s.getReg .x15 = bv a0) (c : Cursor (a0+d) b u (shiftF d s))
    (src : s.getReg .x27 = bv y) (hd : d+16 < 2048)
    (hi : (a0+d)+24 < 2^64) (sep : y+32 ≤ a0+d) (used : u < 64) :
    let t := seq s (writeFirstND d r)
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
  have su : s.getReg .x23 = bv u := (shiftF_reg d s (by decide)).symm.trans c.used
  have y0 : bv y + signExtend12 0 = bv y := by simpa using addOff y 0 (by decide)
  have y8 : bv y + signExtend12 8 = bv (y+8) := addOff y 8 (by decide)
  have y16 : bv y + signExtend12 16 = bv (y+16) := addOff y 16 (by decide)
  have y24 : bv y + signExtend12 24 = bv (y+24) := addOff y 24 (by decide)
  have w0 : bv a0 + signExtend12 (BitVec.ofNat 12 d) = bv a := addOff a0 d (by omega)
  have w8 : bv a0 + signExtend12 (BitVec.ofNat 12 (d+8)) = bv (a+8) := by
    rw [addOff a0 (d+8) (by omega), show a0+(d+8) = a+8 by omega]
  have w16 : bv a0 + signExtend12 (BitVec.ofNat 12 (d+16)) = bv (a+16) := by
    rw [addOff a0 (d+16) (by omega), show a0+(d+16) = a+16 by omega]
  simp (disch := decide) only [seq, writeFirstND, List.foldl_cons, List.foldl_nil, execInstrBr,
    MachineState.getReg_setPC, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq,
    getReg_setMem, MachineState.getMem_setPC, MachineState.getMem_setReg, memPC, memReg,
    f0, su, src, y0, y8, y16, y24, w0, w8, w16, shift, BitVec.toNat_ofNat,
    MachineState.getMem_setMem_ne d8, MachineState.getMem_setMem_ne d16,
    MachineState.getMem_setMem_ne d16', MachineState.getMem_setMem_ne d24,
    MachineState.getMem_setMem_ne d24', MachineState.getMem_setMem_ne d24'',
    storeFast, shiftF, Nat.reducePow, and_true]
  rfl

theorem write_first_valuesBD {s : MachineState} {a0 d b u y r : Nat}
    (f0 : s.getReg .x15 = bv a0) (c : CursorX (a0+d) b u (shiftF d s))
    (src : s.getReg .x27 = bv y) (hd : d+16 < 2048)
    (hi : (a0+d)+24 < 2^64) (sep : y+32 ≤ a0+d) (used : u < 64) :
    let t := seq s (writeFirstBD d r)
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
  have su : s.getReg .x2 = bv u := (shiftF_reg d s (by decide)).symm.trans c.used
  have y0 : bv y + signExtend12 0 = bv y := by simpa using addOff y 0 (by decide)
  have y8 : bv y + signExtend12 8 = bv (y+8) := addOff y 8 (by decide)
  have y16 : bv y + signExtend12 16 = bv (y+16) := addOff y 16 (by decide)
  have y24 : bv y + signExtend12 24 = bv (y+24) := addOff y 24 (by decide)
  have w0 : bv a0 + signExtend12 (BitVec.ofNat 12 d) = bv a := addOff a0 d (by omega)
  have w8 : bv a0 + signExtend12 (BitVec.ofNat 12 (d+8)) = bv (a+8) := by
    rw [addOff a0 (d+8) (by omega), show a0+(d+8) = a+8 by omega]
  have w16 : bv a0 + signExtend12 (BitVec.ofNat 12 (d+16)) = bv (a+16) := by
    rw [addOff a0 (d+16) (by omega), show a0+(d+16) = a+16 by omega]
  simp (disch := decide) only [seq, writeFirstBD, List.foldl_cons, List.foldl_nil, execInstrBr,
    MachineState.getReg_setPC, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq,
    getReg_setMem, MachineState.getMem_setPC, MachineState.getMem_setReg, memPC, memReg,
    f0, su, src, y0, y8, y16, y24, w0, w8, w16, shift, BitVec.toNat_ofNat,
    MachineState.getMem_setMem_ne d8, MachineState.getMem_setMem_ne d16,
    MachineState.getMem_setMem_ne d16', MachineState.getMem_setMem_ne d24,
    MachineState.getMem_setMem_ne d24', MachineState.getMem_setMem_ne d24'',
    storeFast, shiftF, Nat.reducePow, and_true]
  rfl

theorem tail_cutAD (o : Oracle) {p a0 d b u y r : Nat} {s t : MachineState}
    (pt : At p t) (code : covers p tailA = true) (bd : p+6 ≤ 4919)
    (hu : u < 64) (small : r < 64) (bw : Window b)
    (stable : Stable s t) (ft : t.getReg .x15 = bv a0)
    (sl : t.getReg .x22 = bv b) (su : t.getReg .x23 = bv u)
    (num : t.getReg .x2 = bv (u+r)) (size : t.getReg .x11 = 64)
    (mem : t.mem = (storeFast (shiftF d s) (a0+d) y).mem)
    (x1 : t.getReg .x1 = maskRemainder (s.getMem (bv (y+24))) r)
    (x24 : t.getReg .x24 = s.getReg .x24 ||| (maskRemainder (s.getMem (bv (y+24))) r <<< u)) :
    FixedCut o t (1+5*((u+r)/64)) (1+5*((u+r)/64)) 0
      (fun v => At (p+6) v ∧ v.getReg .x15 = bv a0 ∧
        Emitted (shiftF d s) (shadow (shiftF (d+24) v)) (a0+d) b u y r) := by
  obtain ⟨br,code⟩ := covers_at code
  have lt : (t.getReg .x2).ult (t.getReg .x11) = true ↔ u+r < 64 := by
    rw [BitVec.ult_iff_toNat_lt,num,size]
    change (u+r)%18446744073709551616 < 64 ↔ _; omega
  have keep (z : Word) : Stable s (t.setPC z) :=
    stable.trans ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  by_cases h : u+r < 64
  · rw [Nat.div_eq_of_lt h,Nat.mul_zero,Nat.add_zero]
    let n := t.setPC (t.pc+signExtend13 24)
    have hp : At (p+6) n := by
      change (t.pc+signExtend13 24).toNat = _
      rw [BitVec.toNat_add,pt,show (signExtend13 24).toNat=24 by decide,two_pow_64]; omega
    apply (fixedOrd (o := o) pt br (by simp) (t := n) (by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,lt,h,↓reduceIte,n])).imp
    rintro _ rfl
    refine ⟨hp, ft, ⟨?_, (((keep _).shiftF_left d).shiftF_right (d+24)).shadow_right,
      fun _ => ⟨mem, ?_⟩, fun ge => False.elim (by omega)⟩⟩
    · rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
      refine ⟨(shadow_reg _ (by decide)).trans ?_,
              (shadow_reg _ (by decide)).trans ((shiftF_reg (d+24) n (by decide)).trans (by rw [Nat.mul_zero, Nat.add_zero]; exact sl)),
              (shadow_x23 _).trans ((shiftF_reg (d+24) n (by decide)).trans num)⟩
      rw [shiftF_x15]; change t.getReg .x15 + bv (d+24) = _
      rw [ft, show (a0+d)+24 = a0+(d+24) by omega]; exact BitVec.ofNat_add_ofNat a0 (d+24)
    · rw [shadow_reg _ (by decide), shiftF_reg (d+24) n (by decide), shiftF_reg d s (by decide)]
      exact x24
  · rw [show (u+r)/64=1 by omega]
    let n := t.setPC (t.pc+4)
    have step : FixedCut o t 1 1 0 (· = n) := fixedOrd pt br (by simp) (by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,lt,h,↓reduceIte,n])
    have hp : At (p+1) n := pc_next pt (by omega)
    refine step.bind (m := 5) (d := 5) (r := 0) ?_
    rintro _ rfl
    apply (spill_cutK o hp code (a := a0) (b := b) (u := u)
      ⟨ft,sl,su⟩ num size hu small (by omega) bw).imp
    rintro v ⟨pv,hv,fv,sv,xv,mv,cv⟩
    rw [show p+1+5 = p+6 by omega] at pv
    refine ⟨pv, fv, ⟨?_, ((((keep _).trans hv).shiftF_left d).shiftF_right (d+24)).shadow_right,
      fun lt' => False.elim (by omega), ?_⟩⟩
    · rw [show (u+r)/64=1 by omega, show (u+r)%64=u+r-64 by omega]
      refine ⟨(shadow_reg _ (by decide)).trans ?_,
              (shadow_reg _ (by decide)).trans ((shiftF_reg (d+24) v (by decide)).trans sv),
              (shadow_x23 _).trans ((shiftF_reg (d+24) v (by decide)).trans xv)⟩
      rw [shiftF_x15, fv, show (a0+d)+24 = a0+(d+24) by omega]; exact BitVec.ofNat_add_ofNat a0 (d+24)
    · intro _
      constructor
      · rw [shadow_mem, shiftF_mem, mv]
        have mem' : n.mem = (storeFast (shiftF d s) (a0+d) y).mem := mem
        have carry : n.getReg .x24 = (shiftF d s).getReg .x24 |||
            (maskRemainder ((shiftF d s).getMem (bv (y+24))) r <<< u) := by
          rw [shiftF_reg d s (by decide)]; exact x24
        simp only [MachineState.setMem, mem', carry]
      · rw [shadow_reg _ (by decide), shiftF_reg (d+24) v (by decide), cv]
        exact congrArg (fun x : Word => x >>> (64-u)) x1

theorem tail_cutBD (o : Oracle) {p a0 d b u y r : Nat} {s t : MachineState}
    (pt : At p t) (code : covers p tailB = true) (bd : p+6 ≤ 4919)
    (hu : u < 64) (small : r < 64) (bw : Window b)
    (stable : Stable s t) (ft : t.getReg .x15 = bv a0)
    (sl : t.getReg .x22 = bv b) (su : t.getReg .x2 = bv u)
    (num : t.getReg .x23 = bv (u+r)) (size : t.getReg .x11 = 64)
    (mem : t.mem = (storeFast (shiftF d s) (a0+d) y).mem)
    (x1 : t.getReg .x1 = maskRemainder (s.getMem (bv (y+24))) r)
    (x24 : t.getReg .x24 = s.getReg .x24 ||| (maskRemainder (s.getMem (bv (y+24))) r <<< u)) :
    FixedCut o t (1+5*((u+r)/64)) (1+5*((u+r)/64)) 0
      (fun v => At (p+6) v ∧ v.getReg .x15 = bv a0 ∧
        Emitted (shiftF d s) (shiftF (d+24) v) (a0+d) b u y r) := by
  obtain ⟨br,code⟩ := covers_at code
  have lt : (t.getReg .x23).ult (t.getReg .x11) = true ↔ u+r < 64 := by
    rw [BitVec.ult_iff_toNat_lt,num,size]
    change (u+r)%18446744073709551616 < 64 ↔ _; omega
  have keep (z : Word) : Stable s (t.setPC z) :=
    stable.trans ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  by_cases h : u+r < 64
  · rw [Nat.div_eq_of_lt h,Nat.mul_zero,Nat.add_zero]
    let n := t.setPC (t.pc+signExtend13 24)
    have hp : At (p+6) n := by
      change (t.pc+signExtend13 24).toNat = _
      rw [BitVec.toNat_add,pt,show (signExtend13 24).toNat=24 by decide,two_pow_64]; omega
    apply (fixedOrd (o := o) pt br (by simp) (t := n) (by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,lt,h,↓reduceIte,n])).imp
    rintro _ rfl
    refine ⟨hp, ft, ⟨?_, ((keep _).shiftF_left d).shiftF_right (d+24),
      fun _ => ⟨mem, ?_⟩, fun ge => False.elim (by omega)⟩⟩
    · rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
      refine ⟨?_, (shiftF_reg (d+24) n (by decide)).trans (by rw [Nat.mul_zero, Nat.add_zero]; exact sl),
              (shiftF_reg (d+24) n (by decide)).trans num⟩
      rw [shiftF_x15]; change t.getReg .x15 + bv (d+24) = _
      rw [ft, show (a0+d)+24 = a0+(d+24) by omega]; exact BitVec.ofNat_add_ofNat a0 (d+24)
    · rw [shiftF_reg (d+24) n (by decide), shiftF_reg d s (by decide)]
      exact x24
  · rw [show (u+r)/64=1 by omega]
    let n := t.setPC (t.pc+4)
    have step : FixedCut o t 1 1 0 (· = n) := fixedOrd pt br (by simp) (by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,lt,h,↓reduceIte,n])
    have hp : At (p+1) n := pc_next pt (by omega)
    refine step.bind (m := 5) (d := 5) (r := 0) ?_
    rintro _ rfl
    apply (spill_cutB o hp code (a := a0) (b := b) (u := u)
      ⟨ft,sl,su⟩ num size hu small (by omega) bw).imp
    rintro v ⟨pv,hv,fv,sv,xv,mv,cv⟩
    rw [show p+1+5 = p+6 by omega] at pv
    refine ⟨pv, fv, ⟨?_, (((keep _).trans hv).shiftF_left d).shiftF_right (d+24),
      fun lt' => False.elim (by omega), ?_⟩⟩
    · rw [show (u+r)/64=1 by omega, show (u+r)%64=u+r-64 by omega]
      refine ⟨?_, (shiftF_reg (d+24) v (by decide)).trans sv,
              (shiftF_reg (d+24) v (by decide)).trans xv⟩
      rw [shiftF_x15, fv, show (a0+d)+24 = a0+(d+24) by omega]; exact BitVec.ofNat_add_ofNat a0 (d+24)
    · intro _
      constructor
      · rw [shiftF_mem, mv]
        have mem' : n.mem = (storeFast (shiftF d s) (a0+d) y).mem := mem
        have carry : n.getReg .x24 = (shiftF d s).getReg .x24 |||
            (maskRemainder ((shiftF d s).getMem (bv (y+24))) r <<< u) := by
          rw [shiftF_reg d s (by decide)]; exact x24
        simp only [MachineState.setMem, mem', carry]
      · rw [shiftF_reg (d+24) v (by decide), cv]
        exact congrArg (fun x : Word => x >>> (64-u)) x1

theorem emitAD (o : Oracle) {s : MachineState} {a0 d b p y r : Nat} {fs : Fields} {val : Digest}
    (pc : At p s) (cov : covers p (fieldAD d r) = true) (bd : p+16 ≤ 4919)
    (hd : d+16 < 2048) (dal : d%8=0)
    (hr : 0 < r) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (f0 : s.getReg .x15 = bv a0) (hlo : proofBase ≤ a0) (ha : a0 + d = cursorAt proofBase (fastBits fs))
    (h : Streams (shiftF d s) b fs)
    (room : Room b (fs++[(192+r,val)])) (hy : s.getReg .x27 = bv y)
    (al : y%8=0) (sep : y+32 ≤ proofBase) (read : readBuffer s y 32 = val)
    (top : val.toNat < 2^(192+r)) :
    Reaches o s (fun t => At (p+16) t ∧ Stable s t ∧ t.getReg .x15 = bv a0 ∧
      Streams (shadow (shiftF (d+24) t)) b (fs++[(192+r,val)]) ∧
      ∀ z : Word, z.toNat < proofBase → t.mem z = s.mem z) := by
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
  rw [fieldAD, covers_append] at cov
  let t := seq s (writeFirstND d r)
  have stable : Stable s t := ⟨frameND r f0 hd sp,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have c : Cursor (a0+d) (cursorAt b (slowBits fs)) ((slowBits fs).length % 64) (shiftF d s) :=
    ⟨ha.symm ▸ h.cursor.fast, h.cursor.slow, h.cursor.used⟩
  have hu : (slowBits fs).length % 64 < 64 := Nat.mod_lt _ (by decide)
  have fit := top_fit hr small al read top
  have vals := write_first_valuesND (r := r) f0 c hy hd (by have := sp.2.1; omega)
    (by have h1 := aw.1; unfold fastEnd at h1; unfold proofBase at sep; rw [← ha] at h1; omega) hu
  have su : s.getReg .x23 = bv ((slowBits fs).length % 64) :=
    (shiftF_reg d s (by decide)).symm.trans c.used
  have sl : s.getReg .x22 = bv (cursorAt b (slowBits fs)) :=
    (shiftF_reg d s (by decide)).symm.trans c.slow
  have num : t.getReg .x2 = bv ((slowBits fs).length % 64 + r) := by
    change s.getReg .x23 + signExtend12 (BitVec.ofNat 12 r) = _
    rw [su, smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have cut : FixedCut o s (11+5*(((slowBits fs).length%64+r)/64))
      (11+5*(((slowBits fs).length%64+r)/64)) 0
      (fun v => At (p+16) v ∧ v.getReg .x15 = bv a0 ∧
        Emitted (shiftF d s) (shadow (shiftF (d+24) v)) (a0+d) (cursorAt b (slowBits fs))
          ((slowBits fs).length%64) y r) := by
    rw [show 11+5*(((slowBits fs).length%64+r)/64) = 10+(1+5*(((slowBits fs).length%64+r)/64)) by omega]
    refine (fixedStraight pc cov.1 (firstND_ok r f0 hy hd dal sp ⟨by unfold proofBase at sep;omega,al⟩)).bind
      (m := 1+5*(((slowBits fs).length%64+r)/64)) (d := 1+5*(((slowBits fs).length%64+r)/64)) (r := 0) ?_
    rintro _ ⟨pt,rfl⟩
    apply (tail_cutAD o pt (by simpa [writeFirstND] using cov.2) (by simp only [writeFirstND,List.length_cons,List.length_nil] at pt ⊢; omega)
      hu small bw stable f0 sl su num (stable.x11.trans k64) vals.1 (vals.2.1.trans fit.symm)
      (by rw [vals.2.2,fit])).imp
    rintro v ⟨pv,fv,ev⟩
    exact ⟨by simpa [writeFirstND] using pv, fv, ev⟩
  apply cut.reaches.imp
  rintro v ⟨pv,fv,ev⟩
  have aw' : Window (a0+d) := ha.symm ▸ aw
  refine ⟨pv, ((ev.stable.of_shadow).of_shiftF).unshiftF_left, fv, ?_, fun z hz => ev.frame aw' bw z hz⟩
  have rb : readBuffer (shiftF d s) y 32 = val := read
  rw [← rb]; rw [ha] at ev
  exact extend_field h hr small space (by have := bw.2.1; unfold slowEnd at *; omega) al ev

theorem emitBD (o : Oracle) {s : MachineState} {a0 d b p y r : Nat} {fs : Fields} {val : Digest}
    (pc : At p s) (cov : covers p (fieldBD d r) = true) (bd : p+16 ≤ 4919)
    (hd : d+16 < 2048) (dal : d%8=0)
    (hr : 0 < r) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (f0 : s.getReg .x15 = bv a0) (hlo : proofBase ≤ a0) (ha : a0 + d = cursorAt proofBase (fastBits fs))
    (h : Streams (shadow (shiftF d s)) b fs)
    (room : Room b (fs++[(192+r,val)])) (hy : s.getReg .x27 = bv y)
    (al : y%8=0) (sep : y+32 ≤ proofBase) (read : readBuffer s y 32 = val)
    (top : val.toNat < 2^(192+r)) :
    Reaches o s (fun t => At (p+16) t ∧ Stable s t ∧ t.getReg .x15 = bv a0 ∧
      Streams (shiftF (d+24) t) b (fs++[(192+r,val)]) ∧
      ∀ z : Word, z.toNat < proofBase → t.mem z = s.mem z) := by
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
  rw [fieldBD, covers_append] at cov
  let t := seq s (writeFirstBD d r)
  have stable : Stable s t := ⟨frameBD r f0 hd sp,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have c0 := h.cursor
  have cx : CursorX (a0+d) (cursorAt b (slowBits fs)) ((slowBits fs).length % 64) (shiftF d s) :=
    ⟨ha.symm ▸ ((shadow_reg (shiftF d s) (by decide)).symm.trans c0.fast),
     (shadow_reg (shiftF d s) (by decide)).symm.trans c0.slow,
     (shadow_x23 (shiftF d s)).symm.trans c0.used⟩
  have hu : (slowBits fs).length % 64 < 64 := Nat.mod_lt _ (by decide)
  have fit := top_fit hr small al read top
  have vals := write_first_valuesBD (r := r) f0 cx hy hd (by have := sp.2.1; omega)
    (by have h1 := aw.1; unfold fastEnd at h1; unfold proofBase at sep; rw [← ha] at h1; omega) hu
  have su : s.getReg .x2 = bv ((slowBits fs).length % 64) :=
    (shiftF_reg d s (by decide)).symm.trans cx.used
  have sl : s.getReg .x22 = bv (cursorAt b (slowBits fs)) :=
    (shiftF_reg d s (by decide)).symm.trans cx.slow
  have num : t.getReg .x23 = bv ((slowBits fs).length % 64 + r) := by
    change s.getReg .x2 + signExtend12 (BitVec.ofNat 12 r) = _
    rw [su, smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have cut : FixedCut o s (11+5*(((slowBits fs).length%64+r)/64))
      (11+5*(((slowBits fs).length%64+r)/64)) 0
      (fun v => At (p+16) v ∧ v.getReg .x15 = bv a0 ∧
        Emitted (shiftF d s) (shiftF (d+24) v) (a0+d) (cursorAt b (slowBits fs))
          ((slowBits fs).length%64) y r) := by
    rw [show 11+5*(((slowBits fs).length%64+r)/64) = 10+(1+5*(((slowBits fs).length%64+r)/64)) by omega]
    refine (fixedStraight pc cov.1 (firstBD_ok r f0 hy hd dal sp ⟨by unfold proofBase at sep;omega,al⟩)).bind
      (m := 1+5*(((slowBits fs).length%64+r)/64)) (d := 1+5*(((slowBits fs).length%64+r)/64)) (r := 0) ?_
    rintro _ ⟨pt,rfl⟩
    apply (tail_cutBD o pt (by simpa [writeFirstBD] using cov.2) (by simp only [writeFirstBD,List.length_cons,List.length_nil] at pt ⊢; omega)
      hu small bw stable f0 sl su num (stable.x11.trans k64) vals.1 (vals.2.1.trans fit.symm)
      (by rw [vals.2.2,fit])).imp
    rintro v ⟨pv,fv,ev⟩
    exact ⟨by simpa [writeFirstBD] using pv, fv, ev⟩
  apply cut.reaches.imp
  rintro v ⟨pv,fv,ev⟩
  have aw' : Window (a0+d) := ha.symm ▸ aw
  refine ⟨pv, (ev.stable.of_shiftF).unshiftF_left, fv, ?_, fun z hz => ev.frame aw' bw z hz⟩
  have rb : readBuffer (shadow (shiftF d s)) y 32 = val := read
  rw [← rb]
  have evu := ev.unshadow
  rw [ha] at evu
  exact extend_field h hr small space (by have := bw.2.1; unfold slowEnd at *; omega) al evu

end C20B
