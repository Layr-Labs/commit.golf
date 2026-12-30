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

theorem shadow_hi (s : MachineState) : Hi (shadow s) = Hi s := by
  unfold Hi
  rw [shadow_reg s (r := .x4) (by decide),shadow_reg s (r := .x29) (by decide),
    shadow_reg s (r := .x31) (by decide),shadow_reg s (r := .x8) (by decide),
    shadow_reg s (r := .x30) (by decide),shadow_reg s (r := .x7) (by decide)]

theorem shadow_x23 (s : MachineState) : (shadow s).getReg .x23 = s.getReg .x2 :=
  MachineState.getReg_setReg_eq (by decide)

theorem _root_.C19B.Op.Stable.shadow_right {s v : MachineState} (h : Stable s v) : Stable s (shadow v) :=
  ⟨h.frame,(shadow_reg v (by decide)).trans h.x5,(shadow_reg v (by decide)).trans h.x9,
   (shadow_reg v (by decide)).trans h.x11,(shadow_reg v (by decide)).trans h.x12,
   (shadow_reg v (by decide)).trans h.x13,(shadow_reg v (by decide)).trans h.x14,(shadow_reg v (by decide)).trans h.x16,
   (shadow_reg v (by decide)).trans h.x17,
   (shadow_reg v (by decide)).trans h.x18,(shadow_reg v (by decide)).trans h.x19,
   (shadow_reg v (by decide)).trans h.x20,(shadow_reg v (by decide)).trans h.x21,
   (shadow_reg v (by decide)).trans h.x25,(shadow_reg v (by decide)).trans h.x26,
   (shadow_reg v (by decide)).trans h.x28,(shadow_hi v).trans h.hi⟩

theorem _root_.C19B.Op.Stable.of_shadow {s v : MachineState} (h : Stable s (shadow v)) : Stable s v :=
  ⟨h.frame,(shadow_reg v (by decide)).symm.trans h.x5,(shadow_reg v (by decide)).symm.trans h.x9,
   (shadow_reg v (by decide)).symm.trans h.x11,(shadow_reg v (by decide)).symm.trans h.x12,
   (shadow_reg v (by decide)).symm.trans h.x13,(shadow_reg v (by decide)).symm.trans h.x14,(shadow_reg v (by decide)).symm.trans h.x16,
   (shadow_reg v (by decide)).symm.trans h.x17,
   (shadow_reg v (by decide)).symm.trans h.x18,(shadow_reg v (by decide)).symm.trans h.x19,
   (shadow_reg v (by decide)).symm.trans h.x20,(shadow_reg v (by decide)).symm.trans h.x21,
   (shadow_reg v (by decide)).symm.trans h.x25,(shadow_reg v (by decide)).symm.trans h.x26,
   (shadow_reg v (by decide)).symm.trans h.x28,(shadow_hi v).symm.trans h.hi⟩

theorem _root_.C19B.Op.Stable.shadow_left {s v : MachineState} (h : Stable s v) : Stable (shadow s) v :=
  ⟨h.frame,h.x5.trans (shadow_reg s (by decide)).symm,h.x9.trans (shadow_reg s (by decide)).symm,
   h.x11.trans (shadow_reg s (by decide)).symm,h.x12.trans (shadow_reg s (by decide)).symm,
   h.x13.trans (shadow_reg s (by decide)).symm,h.x14.trans (shadow_reg s (by decide)).symm,
   h.x16.trans (shadow_reg s (by decide)).symm,h.x17.trans (shadow_reg s (by decide)).symm,
   h.x18.trans (shadow_reg s (by decide)).symm,h.x19.trans (shadow_reg s (by decide)).symm,
   h.x20.trans (shadow_reg s (by decide)).symm,h.x21.trans (shadow_reg s (by decide)).symm,
   h.x25.trans (shadow_reg s (by decide)).symm,h.x26.trans (shadow_reg s (by decide)).symm,
   h.x28.trans (shadow_reg s (by decide)).symm,h.hi.trans (shadow_hi s).symm⟩

theorem Emitted.unshadow {s v : MachineState} {e₀ a b u y r : Nat} (e : Emitted e₀ s v a b u y r) :
    Emitted e₀ (shadow s) v a b u y r := by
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

/-! Field A: `writeFirstA` followed by the comparison and optional spill. -/

theorem spill_cutK6 {s : MachineState} {p a b u r : Nat} (o : Oracle)
    (pc : At p s) (code : covers p spillK = true) (c : Cursor a b u s)
    (num : s.getReg .x2 = bv (u+r)) (size : s.getReg .x11 = 64)
    (hu : u < 64) (hr : r < 64) (ge : 64 ≤ u+r) (bw : Window b) :
    FixedCut o s 5 5 0 (fun v => At (p+5) v ∧ Stable s v ∧ v.getReg .x15 = bv a ∧
      v.getReg .x22 = bv (b+8) ∧ v.getReg .x2 = bv (u+r-64) ∧
      v.mem = (s.setMem (bv b) (s.getReg .x24)).mem ∧
      v.getReg .x24 = s.getReg .x1 >>> (64-u) ∧ v.getReg .x6 = s.getReg .x6) := by
  obtain ⟨lo,hi,al⟩ := bw
  have ok := offset8 (i := 0) (x := 0) c.slow rfl (by omega) al (by decide)
  have valid : linearOK s spillK := by
    simp (disch := decide) only [spillK,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,ok,↓reduceIte]
    simp
  apply (fixedStraight pc code valid).imp
  rintro _ ⟨hp,rfl⟩
  have st : Protect s (s.setMem (s.getReg .x22 + signExtend12 0) (s.getReg .x24)) :=
    store8 (x := 0) c.slow rfl (by omega) (by omega) _
  have sub : s.getReg .x2 + signExtend12 4032 = bv (u+r-64) := by
    rw [num]
    conv_lhs => rw [show u+r=u+r-64+64 by omega]
    unfold bv
    rw [← BitVec.ofNat_add_ofNat,BitVec.add_assoc,
      show BitVec.ofNat 64 64 + signExtend12 4032 = 0#64 by rfl,BitVec.add_zero]
  have add : s.getReg .x22 + signExtend12 8 = bv (b+8) := by
    rw [c.slow]; exact BitVec.ofNat_add_ofNat b 8
  obtain ⟨m1,m2⟩ := spill_valuesK c.slow c.used size hu hr ge
  exact ⟨hp,⟨st,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,c.fast,add,sub,m1,m2,spillK_x6⟩

theorem tail_cutA6 (o : Oracle) {p e a b u y r : Nat} {s t : MachineState}
    (pt : At p t) (code : covers p tailA = true) (bd : p+6 ≤ 4937)
    (hu : u < 64) (small : r < 64) (bw : Window b)
    (stable : Stable s t) (cur : Cursor e b u t) (num : t.getReg .x2 = bv (u+r))
    (size : t.getReg .x11 = 64)
    (mem : t.mem = (storeFast s a y).mem)
    (x1 : t.getReg .x1 = maskRemainder (s.getMem (bv (y+16))) r)
    (x24 : t.getReg .x24 = s.getReg .x24 ||| (maskRemainder (s.getMem (bv (y+16))) r <<< u)) :
    FixedCut o t (1+5*((u+r)/64)) (1+5*((u+r)/64)) 0
      (fun v => At (p+6) v ∧ Emitted e s (shadow v) a b u y r ∧ v.getReg .x6 = t.getReg .x6) := by
  obtain ⟨br,code⟩ := covers_at code
  have lt : (t.getReg .x2).ult (t.getReg .x11) = true ↔ u+r < 64 := by
    rw [BitVec.ult_iff_toNat_lt,num,size]
    change (u+r)%18446744073709551616 < 64 ↔ _
    omega
  have keep (z : Word) : Stable s (t.setPC z) :=
    stable.trans ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  by_cases h : u+r < 64
  · rw [Nat.div_eq_of_lt h,Nat.mul_zero,Nat.add_zero]
    let n := t.setPC (t.pc+signExtend13 24)
    have hp : At (p+6) n := by
      change (t.pc+signExtend13 24).toNat = _
      rw [BitVec.toNat_add,pt,show (signExtend13 24).toNat=24 by decide,two_pow_64]; omega
    apply (fixedOrd (o := o) pt br (by simp) (t := n) (by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,lt,h,↓reduceIte,n])).imp
    rintro _ rfl
    refine ⟨hp,⟨?_,(keep _).shadow_right,fun _ => ⟨mem,?_⟩,fun ge => False.elim (by omega)⟩,rfl⟩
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
    apply (spill_cutK6 o hp code (a := e) (b := b) (u := u)
      ⟨cur.fast,cur.slow,cur.used⟩ num size hu small (by omega) bw).imp
    rintro v ⟨pv,hv,fv,sv,xv,mv,cv,x6v⟩
    rw [show p+1+5 = p+6 by omega] at pv
    refine ⟨pv,⟨?_,((keep _).trans hv).shadow_right,fun lt' => False.elim (by omega),?_⟩,x6v⟩
    · rw [show (u+r)/64=1 by omega, show (u+r)%64=u+r-64 by omega]
      exact ⟨(shadow_reg v (by decide)).trans fv,(shadow_reg v (by decide)).trans sv,
        (shadow_x23 v).trans xv⟩
    · intro _
      constructor
      · rw [shadow_mem,mv]
        have mem' : n.mem = (storeFast s a y).mem := mem
        have carry : n.getReg .x24 = s.getReg .x24 ||| (maskRemainder (s.getMem (bv (y+16))) r <<< u) := x24
        simp only [MachineState.setMem,mem',carry]
      · rw [shadow_reg v (by decide),cv]
        exact congrArg (fun x : Word => x >>> (64-u)) x1

theorem tail_cutA (o : Oracle) {p e a b u y r : Nat} {s t : MachineState}
    (pt : At p t) (code : covers p tailA = true) (bd : p+6 ≤ 4937)
    (hu : u < 64) (small : r < 64) (bw : Window b)
    (stable : Stable s t) (cur : Cursor e b u t) (num : t.getReg .x2 = bv (u+r))
    (size : t.getReg .x11 = 64)
    (mem : t.mem = (storeFast s a y).mem)
    (x1 : t.getReg .x1 = maskRemainder (s.getMem (bv (y+16))) r)
    (x24 : t.getReg .x24 = s.getReg .x24 ||| (maskRemainder (s.getMem (bv (y+16))) r <<< u)) :
    FixedCut o t (1+5*((u+r)/64)) (1+5*((u+r)/64)) 0
      (fun v => At (p+6) v ∧ Emitted e s (shadow v) a b u y r) :=
  (tail_cutA6 o pt code bd hu small bw stable cur num size mem x1 x24).imp fun _ ⟨pv,ev,_⟩ => ⟨pv,ev⟩

theorem write_first_valuesA {s : MachineState} {e a b u y d r : Nat}
    (c : Cursor e b u s) (ha : e+d = a) (ds : d+24 < 2048) (src : s.getReg .x27 = bv y) (hi : a+24 < 2^64)
    (sep : y+32 ≤ a) (used : u < 64) :
    let t := seq s (writeFirstA d r)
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
  simp (disch := decide) only [seq, writeFirstA, List.foldl_cons, List.foldl_nil, execInstrBr,
    MachineState.getReg_setPC, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq,
    getReg_setMem, MachineState.getMem_setPC, MachineState.getMem_setReg, memPC, memReg,
    c.fast, c.used, src, add0, add8, add16, add24, s0, s8, s16, shift, BitVec.toNat_ofNat,
    MachineState.getMem_setMem_ne d8, MachineState.getMem_setMem_ne d16,
    MachineState.getMem_setMem_ne d16', MachineState.getMem_setMem_ne d16'',
    MachineState.getMem_setMem_ne d24, MachineState.getMem_setMem_ne d24',
    storeFast, Nat.reducePow, and_true]
  rfl

theorem field_cutA6 (o : Oracle) {p e d a b u y r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldA d r) = true) (bd : p+16 ≤ 4937)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (fit : maskRemainder (s.getMem (bv (y+16))) r = s.getMem (bv (y+16)))
    (c : Cursor e b u s) (ha : e+d = a) (dal : d%8=0) (ds : d+24 < 2048)
    (hy : s.getReg .x27 = bv y) (aw : Window a) (bw : Window b)
    (yw : Readable y) (sep : y+32 ≤ a) :
    FixedCut o s (11+5*((u+r)/64)) (11+5*((u+r)/64)) 0
      (fun v => At (p+16) v ∧ Emitted e s (shadow v) a b u y r ∧ v.getReg .x6 = s.getReg .x6) := by
  rw [fieldA,covers_append] at cov
  rw [show 11+5*((u+r)/64) = 10+(1+5*((u+r)/64)) by omega]
  have aw' : Window (e+d) := by rw [ha]; exact aw
  let t := seq s (writeFirstA d r)
  have stable : Stable s t := ⟨frameA r c.fast aw' ds,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have vals := write_first_valuesA (r := r) c ha ds hy (by have := aw.2.1; omega) sep hu
  have num : t.getReg .x2 = bv (u+r) := by
    change s.getReg .x23 + signExtend12 (BitVec.ofNat 12 r) = _
    rw [c.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have cur : Cursor e b u t := ⟨c.fast,c.slow,c.used⟩
  refine (fixedStraight pc cov.1 (firstA_ok r c.fast hy aw' dal ds yw)).bind
    (m := 1+5*((u+r)/64)) (d := 1+5*((u+r)/64)) (r := 0) ?_
  rintro _ ⟨pt,rfl⟩
  apply (tail_cutA6 o pt cov.2 (by simp only [writeFirstA,List.length_cons,List.length_nil]; omega)
    hu small bw stable cur num (stable.x11.trans k64) vals.1 (vals.2.1.trans fit.symm)
    (by rw [vals.2.2,fit])).imp
  rintro v ⟨pv,ev,x6v⟩
  exact ⟨by simpa [writeFirstA] using pv,ev,x6v.trans (firstA_x6 d r)⟩

theorem field_cutA (o : Oracle) {p e d a b u y r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldA d r) = true) (bd : p+16 ≤ 4937)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (fit : maskRemainder (s.getMem (bv (y+16))) r = s.getMem (bv (y+16)))
    (c : Cursor e b u s) (ha : e+d = a) (dal : d%8=0) (ds : d+24 < 2048)
    (hy : s.getReg .x27 = bv y) (aw : Window a) (bw : Window b)
    (yw : Readable y) (sep : y+32 ≤ a) :
    FixedCut o s (11+5*((u+r)/64)) (11+5*((u+r)/64)) 0
      (fun v => At (p+16) v ∧ Emitted e s (shadow v) a b u y r) :=
  (field_cutA6 o pc cov bd hu small k64 fit c ha dal ds hy aw bw yw sep).imp fun _ ⟨pv,ev,_⟩ => ⟨pv,ev⟩

/-! Field B: the bit count is read from `x2` and the result returns to `x23`. -/

theorem write_first_valuesB {s : MachineState} {e a b u y d r : Nat}
    (c : CursorX e b u s) (ha : e+d = a) (ds : d+24 < 2048) (src : s.getReg .x27 = bv y) (hi : a+24 < 2^64)
    (sep : y+32 ≤ a) (used : u < 64) :
    let t := seq s (writeFirstB d r)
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
  simp (disch := decide) only [seq, writeFirstB, List.foldl_cons, List.foldl_nil, execInstrBr,
    MachineState.getReg_setPC, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq,
    getReg_setMem, MachineState.getMem_setPC, MachineState.getMem_setReg, memPC, memReg,
    c.fast, c.used, src, add0, add8, add16, add24, s0, s8, s16, shift, BitVec.toNat_ofNat,
    MachineState.getMem_setMem_ne d8, MachineState.getMem_setMem_ne d16,
    MachineState.getMem_setMem_ne d16', MachineState.getMem_setMem_ne d16'',
    MachineState.getMem_setMem_ne d24, MachineState.getMem_setMem_ne d24',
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

theorem spill_cutB6 {s : MachineState} {p a b u r : Nat} (o : Oracle)
    (pc : At p s) (code : covers p spillB = true) (c : CursorX a b u s)
    (num : s.getReg .x23 = bv (u+r)) (size : s.getReg .x11 = 64)
    (hu : u < 64) (hr : r < 64) (ge : 64 ≤ u+r) (bw : Window b) :
    FixedCut o s 5 5 0 (fun v => At (p+5) v ∧ Stable s v ∧ v.getReg .x15 = bv a ∧
      v.getReg .x22 = bv (b+8) ∧ v.getReg .x23 = bv (u+r-64) ∧
      v.mem = (s.setMem (bv b) (s.getReg .x24)).mem ∧
      v.getReg .x24 = s.getReg .x1 >>> (64-u) ∧ v.getReg .x6 = s.getReg .x6) := by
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
  obtain ⟨m1,m2⟩ := spill_valuesB c.slow c.used size hu hr ge
  exact ⟨hp,⟨st,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,c.fast,add,sub,m1,m2,spillB_x6⟩

theorem spill_cutB {s : MachineState} {p a b u r : Nat} (o : Oracle)
    (pc : At p s) (code : covers p spillB = true) (c : CursorX a b u s)
    (num : s.getReg .x23 = bv (u+r)) (size : s.getReg .x11 = 64)
    (hu : u < 64) (hr : r < 64) (ge : 64 ≤ u+r) (bw : Window b) :
    FixedCut o s 5 5 0 (fun v => At (p+5) v ∧ Stable s v ∧ v.getReg .x15 = bv a ∧
      v.getReg .x22 = bv (b+8) ∧ v.getReg .x23 = bv (u+r-64) ∧
      v.mem = (s.setMem (bv b) (s.getReg .x24)).mem ∧
      v.getReg .x24 = s.getReg .x1 >>> (64-u)) :=
  (spill_cutB6 o pc code c num size hu hr ge bw).imp fun _ ⟨hp,st,f,a2,s2,m1,m2,_⟩ => ⟨hp,st,f,a2,s2,m1,m2⟩

theorem tail_cutB6 (o : Oracle) {p e a b u y r : Nat} {s t : MachineState}
    (pt : At p t) (code : covers p tailB = true) (bd : p+6 ≤ 4937)
    (hu : u < 64) (small : r < 64) (bw : Window b)
    (stable : Stable s t) (cur : CursorX e b u t) (num : t.getReg .x23 = bv (u+r))
    (size : t.getReg .x11 = 64)
    (mem : t.mem = (storeFast s a y).mem)
    (x1 : t.getReg .x1 = maskRemainder (s.getMem (bv (y+16))) r)
    (x24 : t.getReg .x24 = s.getReg .x24 ||| (maskRemainder (s.getMem (bv (y+16))) r <<< u)) :
    FixedCut o t (1+5*((u+r)/64)) (1+5*((u+r)/64)) 0
      (fun v => At (p+6) v ∧ Emitted e s v a b u y r ∧ v.getReg .x6 = t.getReg .x6) := by
  obtain ⟨br,code⟩ := covers_at code
  have lt : (t.getReg .x23).ult (t.getReg .x11) = true ↔ u+r < 64 := by
    rw [BitVec.ult_iff_toNat_lt,num,size]
    change (u+r)%18446744073709551616 < 64 ↔ _
    omega
  have keep (z : Word) : Stable s (t.setPC z) :=
    stable.trans ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  by_cases h : u+r < 64
  · rw [Nat.div_eq_of_lt h,Nat.mul_zero,Nat.add_zero]
    let n := t.setPC (t.pc+signExtend13 24)
    have hp : At (p+6) n := by
      change (t.pc+signExtend13 24).toNat = _
      rw [BitVec.toNat_add,pt,show (signExtend13 24).toNat=24 by decide,two_pow_64]; omega
    apply (fixedOrd (o := o) pt br (by simp) (t := n) (by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,lt,h,↓reduceIte,n])).imp
    rintro _ rfl
    refine ⟨hp,⟨?_,keep _,fun _ => ⟨mem,x24⟩,fun ge => False.elim (by omega)⟩,rfl⟩
    rw [Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]
    exact ⟨cur.fast,by rw [Nat.mul_zero,Nat.add_zero]; exact cur.slow,num⟩
  · rw [show (u+r)/64=1 by omega]
    let n := t.setPC (t.pc+4)
    have step : FixedCut o t 1 1 0 (· = n) := fixedOrd pt br (by simp) (by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,lt,h,↓reduceIte,n])
    have hp : At (p+1) n := pc_next pt (by omega)
    refine step.bind (m := 5) (d := 5) (r := 0) ?_
    rintro _ rfl
    apply (spill_cutB6 o hp code (a := e) (b := b) (u := u)
      ⟨cur.fast,cur.slow,cur.used⟩ num size hu small (by omega) bw).imp
    rintro v ⟨pv,hv,fv,sv,xv,mv,cv,x6v⟩
    rw [show p+1+5 = p+6 by omega] at pv
    refine ⟨pv,⟨?_,(keep _).trans hv,fun lt' => False.elim (by omega),?_⟩,x6v⟩
    · rw [show (u+r)/64=1 by omega, show (u+r)%64=u+r-64 by omega]
      exact ⟨fv,sv,xv⟩
    · intro _
      constructor
      · rw [mv]
        have mem' : n.mem = (storeFast s a y).mem := mem
        have carry : n.getReg .x24 = s.getReg .x24 ||| (maskRemainder (s.getMem (bv (y+16))) r <<< u) := x24
        simp only [MachineState.setMem,mem',carry]
      · rw [cv]
        exact congrArg (fun x : Word => x >>> (64-u)) x1

theorem tail_cutB (o : Oracle) {p e a b u y r : Nat} {s t : MachineState}
    (pt : At p t) (code : covers p tailB = true) (bd : p+6 ≤ 4937)
    (hu : u < 64) (small : r < 64) (bw : Window b)
    (stable : Stable s t) (cur : CursorX e b u t) (num : t.getReg .x23 = bv (u+r))
    (size : t.getReg .x11 = 64)
    (mem : t.mem = (storeFast s a y).mem)
    (x1 : t.getReg .x1 = maskRemainder (s.getMem (bv (y+16))) r)
    (x24 : t.getReg .x24 = s.getReg .x24 ||| (maskRemainder (s.getMem (bv (y+16))) r <<< u)) :
    FixedCut o t (1+5*((u+r)/64)) (1+5*((u+r)/64)) 0
      (fun v => At (p+6) v ∧ Emitted e s v a b u y r) :=
  (tail_cutB6 o pt code bd hu small bw stable cur num size mem x1 x24).imp fun _ ⟨pv,ev,_⟩ => ⟨pv,ev⟩

theorem field_cutB6 (o : Oracle) {p e d a b u y r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldB d r) = true) (bd : p+16 ≤ 4937)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (fit : maskRemainder (s.getMem (bv (y+16))) r = s.getMem (bv (y+16)))
    (c : CursorX e b u s) (ha : e+d = a) (dal : d%8=0) (ds : d+24 < 2048)
    (hy : s.getReg .x27 = bv y) (aw : Window a) (bw : Window b)
    (yw : Readable y) (sep : y+32 ≤ a) :
    FixedCut o s (11+5*((u+r)/64)) (11+5*((u+r)/64)) 0
      (fun v => At (p+16) v ∧ Emitted e s v a b u y r ∧ v.getReg .x6 = s.getReg .x6) := by
  rw [fieldB,covers_append] at cov
  rw [show 11+5*((u+r)/64) = 10+(1+5*((u+r)/64)) by omega]
  have aw' : Window (e+d) := by rw [ha]; exact aw
  let t := seq s (writeFirstB d r)
  have stable : Stable s t := ⟨frameB r c.fast aw' ds,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have vals := write_first_valuesB (r := r) c ha ds hy (by have := aw.2.1; omega) sep hu
  have num : t.getReg .x23 = bv (u+r) := by
    change s.getReg .x2 + signExtend12 (BitVec.ofNat 12 r) = _
    rw [c.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have cur : CursorX e b u t := ⟨c.fast,c.slow,c.used⟩
  refine (fixedStraight pc cov.1 (firstB_ok r c.fast hy aw' dal ds yw)).bind
    (m := 1+5*((u+r)/64)) (d := 1+5*((u+r)/64)) (r := 0) ?_
  rintro _ ⟨pt,rfl⟩
  apply (tail_cutB6 o pt cov.2 (by simp only [writeFirstB,List.length_cons,List.length_nil]; omega)
    hu small bw stable cur num (stable.x11.trans k64) vals.1 (vals.2.1.trans fit.symm)
    (by rw [vals.2.2,fit])).imp
  rintro v ⟨pv,ev,x6v⟩
  exact ⟨by simpa [writeFirstB] using pv,ev,x6v.trans (firstB_x6 d r)⟩

theorem field_cutB (o : Oracle) {p e d a b u y r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldB d r) = true) (bd : p+16 ≤ 4937)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (fit : maskRemainder (s.getMem (bv (y+16))) r = s.getMem (bv (y+16)))
    (c : CursorX e b u s) (ha : e+d = a) (dal : d%8=0) (ds : d+24 < 2048)
    (hy : s.getReg .x27 = bv y) (aw : Window a) (bw : Window b)
    (yw : Readable y) (sep : y+32 ≤ a) :
    FixedCut o s (11+5*((u+r)/64)) (11+5*((u+r)/64)) 0
      (fun v => At (p+16) v ∧ Emitted e s v a b u y r) :=
  (field_cutB6 o pc cov bd hu small k64 fit c ha dal ds hy aw bw yw sep).imp fun _ ⟨pv,ev,_⟩ => ⟨pv,ev⟩

/-! Stream-level statements. -/

theorem emitA (o : Oracle) {s : MachineState} {lag b p y r : Nat} {fs : Fields} {val : Digest}
    (pc : At p s) (cov : covers p (fieldA lag r) = true) (bd : p+16 ≤ 4937)
    (dal : lag%8=0) (ds : lag+24 < 2048)
    (hr : 0 < r) (small : r < 64) (k64 : s.getReg .x11 = 64) (h : StreamsL lag s b fs)
    (room : Room b (fs++[(192+r,val)])) (hy : s.getReg .x27 = bv y)
    (al : y%8=0) (sep : y+32 ≤ proofBase) (read : readBuffer s y 32 = val)
    (top : (GradedParent.C2.T.swapW23 val).toNat < 2^(192+r)) :
    Reaches o s (fun t => At (p+16) t ∧ Stable s t ∧ StreamsL (lag+24) (shadow t) b (fs++[(192+r,val)]) ∧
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
  apply (field_cutA o pc cov bd (by omega) small k64 (top_fit hr small al read top) h.cursor back dal ds hy aw bw
    ⟨by unfold proofBase at sep;omega,al⟩ (sep.trans aw.1)).reaches.imp
  rintro t ⟨pt,e⟩
  refine ⟨pt,e.stable.of_shadow,?_,e.frame aw bw⟩
  rw [← read]
  exact extend_field h (by change fastEnd fs - lag + (lag+24) = fastEnd fs + 24; omega) hr small space (by have := bw.2.1; unfold slowEnd at *; omega) al e

theorem emitA6 (o : Oracle) {s : MachineState} {lag b p y r : Nat} {fs : Fields} {val : Digest}
    (pc : At p s) (cov : covers p (fieldA lag r) = true) (bd : p+16 ≤ 4937)
    (dal : lag%8=0) (ds : lag+24 < 2048)
    (hr : 0 < r) (small : r < 64) (k64 : s.getReg .x11 = 64) (h : StreamsL lag s b fs)
    (room : Room b (fs++[(192+r,val)])) (hy : s.getReg .x27 = bv y)
    (al : y%8=0) (sep : y+32 ≤ proofBase) (read : readBuffer s y 32 = val)
    (top : (GradedParent.C2.T.swapW23 val).toNat < 2^(192+r)) :
    Reaches o s (fun t => At (p+16) t ∧ Stable s t ∧ StreamsL (lag+24) (shadow t) b (fs++[(192+r,val)]) ∧
      (∀ z : Word, z.toNat < proofBase → t.mem z = s.mem z) ∧ t.getReg .x6 = s.getReg .x6) := by
  have aw := room.left.fast
  have bw := room.left.slow
  have low := aw.1
  have back : fastEnd fs - lag + lag = fastEnd fs := Nat.sub_add_cancel (by omega)
  have space : fastEnd fs + 24 ≤ b := by
    have step := room.fits
    rw [fastEnd_append] at step
    simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at step
    omega
  apply (field_cutA6 o pc cov bd (by omega) small k64 (top_fit hr small al read top) h.cursor back dal ds hy aw bw
    ⟨by unfold proofBase at sep;omega,al⟩ (sep.trans aw.1)).reaches.imp
  rintro t ⟨pt,e,x6t⟩
  refine ⟨pt,e.stable.of_shadow,?_,e.frame aw bw,x6t⟩
  rw [← read]
  exact extend_field h (by change fastEnd fs - lag + (lag+24) = fastEnd fs + 24; omega) hr small space (by have := bw.2.1; unfold slowEnd at *; omega) al e

theorem write_first_valuesA32 {s : MachineState} {e a b u y d r : Nat}
    (c : Cursor e b u s) (ha : e+d = a) (ds : d+24 < 2048) (src : s.getReg .x27 = bv y) (hi : a+24 < 2^64)
    (sep : y+64 ≤ a) (used : u < 64) :
    let t := seq s (writeFirstA32 d r)
    t.mem = (storeFast s a (y+32)).mem ∧
    t.getReg .x1 = s.getMem (bv (y+48)) ∧
    t.getReg .x24 = (s.getReg .x24 ||| (s.getMem (bv (y+48)) <<< u)) := by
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
  have shift : u % 18446744073709551616 % 64 = u := by omega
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
  simp (disch := decide) only [seq, writeFirstA32, List.foldl_cons, List.foldl_nil, execInstrBr,
    MachineState.getReg_setPC, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq,
    getReg_setMem, MachineState.getMem_setPC, MachineState.getMem_setReg, memPC, memReg,
    c.fast, c.used, src, add32, add40, add48, add56, s0, s8, s16, shift, BitVec.toNat_ofNat,
    MachineState.getMem_setMem_ne d40a, MachineState.getMem_setMem_ne d56a,
    MachineState.getMem_setMem_ne d568, MachineState.getMem_setMem_ne d48a,
    MachineState.getMem_setMem_ne d488, MachineState.getMem_setMem_ne d4816,
    storeFast, Nat.reducePow, and_true]
  rfl

theorem field_cutA32_6 (o : Oracle) {p e d a b u y r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldA32 d r) = true) (bd : p+16 ≤ 4937)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (fit : maskRemainder (s.getMem (bv (y+48))) r = s.getMem (bv (y+48)))
    (c : Cursor e b u s) (ha : e+d = a) (dal : d%8=0) (ds : d+24 < 2048)
    (hy : s.getReg .x27 = bv y) (aw : Window a) (bw : Window b)
    (yw : Readable (y+32)) (sep : y+64 ≤ a) :
    FixedCut o s (11+5*((u+r)/64)) (11+5*((u+r)/64)) 0
      (fun v => At (p+16) v ∧ Emitted e s (shadow v) a b u (y+32) r ∧ v.getReg .x6 = s.getReg .x6) := by
  rw [fieldA32,covers_append] at cov
  rw [show 11+5*((u+r)/64) = 10+(1+5*((u+r)/64)) by omega]
  have aw' : Window (e+d) := by rw [ha]; exact aw
  let t := seq s (writeFirstA32 d r)
  have stable : Stable s t := ⟨frameA32 r c.fast aw' ds,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have vals := write_first_valuesA32 (r := r) c ha ds hy (by have := aw.2.1; omega) sep hu
  have h48 : (y+32)+16 = y+48 := by omega
  have num : t.getReg .x2 = bv (u+r) := by
    change s.getReg .x23 + signExtend12 (BitVec.ofNat 12 r) = _
    rw [c.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have cur : Cursor e b u t := ⟨c.fast,c.slow,c.used⟩
  refine (fixedStraight pc cov.1 (firstA32_ok r c.fast hy aw' dal ds yw)).bind
    (m := 1+5*((u+r)/64)) (d := 1+5*((u+r)/64)) (r := 0) ?_
  rintro _ ⟨pt,rfl⟩
  have x1v : t.getReg .x1 = maskRemainder (s.getMem (bv ((y+32)+16))) r := by
    rw [h48]; exact vals.2.1.trans fit.symm
  have x24v : t.getReg .x24 = (s.getReg .x24 ||| (maskRemainder (s.getMem (bv ((y+32)+16))) r <<< u)) := by
    rw [h48]; rw [vals.2.2,fit]
  apply (tail_cutA6 o pt cov.2 (by simp only [writeFirstA32,List.length_cons,List.length_nil]; omega)
    hu small bw stable cur num (stable.x11.trans k64) vals.1 x1v x24v).imp
  rintro v ⟨pv,ev,x6v⟩
  exact ⟨by simpa [writeFirstA32] using pv,ev,x6v.trans (firstA32_x6 d r)⟩

theorem emitA32_6 (o : Oracle) {s : MachineState} {lag b p y r : Nat} {fs : Fields} {val : Digest}
    (pc : At p s) (cov : covers p (fieldA32 lag r) = true) (bd : p+16 ≤ 4937)
    (dal : lag%8=0) (ds : lag+24 < 2048)
    (hr : 0 < r) (small : r < 64) (k64 : s.getReg .x11 = 64) (h : StreamsL lag s b fs)
    (room : Room b (fs++[(192+r,val)])) (hy : s.getReg .x27 = bv y)
    (al : y%8=0) (sep : y+64 ≤ proofBase) (read : readBuffer s (y+32) 32 = val)
    (top : (GradedParent.C2.T.swapW23 val).toNat < 2^(192+r)) :
    Reaches o s (fun t => At (p+16) t ∧ Stable s t ∧ StreamsL (lag+24) (shadow t) b (fs++[(192+r,val)]) ∧
      (∀ z : Word, z.toNat < proofBase → t.mem z = s.mem z) ∧ t.getReg .x6 = s.getReg .x6) := by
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
  have fit : maskRemainder (s.getMem (bv (y+48))) r = s.getMem (bv (y+48)) := by
    rw [show y+48 = (y+32)+16 by omega]; exact fit0
  have hreadable : Readable (y+32) := ⟨by unfold proofBase at sep; omega, al32⟩
  apply (field_cutA32_6 o pc cov bd (by omega) small k64 fit h.cursor back dal ds hy aw bw
    hreadable (by have := aw.1; unfold proofBase at sep; omega)).reaches.imp
  rintro t ⟨pt,e,x6t⟩
  refine ⟨pt,e.stable.of_shadow,?_,e.frame aw bw,x6t⟩
  rw [← read]
  exact extend_field h (by change fastEnd fs - lag + (lag+24) = fastEnd fs + 24; omega) hr small space (by have := bw.2.1; unfold slowEnd at *; omega) al32 e

theorem emitB (o : Oracle) {s : MachineState} {lag b p y r : Nat} {fs : Fields} {val : Digest}
    (pc : At p s) (cov : covers p (fieldB lag r) = true) (bd : p+16 ≤ 4937)
    (dal : lag%8=0) (ds : lag+24 < 2048)
    (hr : 0 < r) (small : r < 64) (k64 : s.getReg .x11 = 64) (h : StreamsL lag (shadow s) b fs)
    (room : Room b (fs++[(192+r,val)])) (hy : s.getReg .x27 = bv y)
    (al : y%8=0) (sep : y+32 ≤ proofBase) (read : readBuffer s y 32 = val)
    (top : (GradedParent.C2.T.swapW23 val).toNat < 2^(192+r)) :
    Reaches o s (fun t => At (p+16) t ∧ Stable s t ∧ StreamsL (lag+24) t b (fs++[(192+r,val)]) ∧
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
  apply (field_cutB o pc cov bd (by omega) small k64 (top_fit hr small al read top) cx back dal ds hy aw bw
    ⟨by unfold proofBase at sep;omega,al⟩ (sep.trans aw.1)).reaches.imp
  rintro t ⟨pt,e⟩
  refine ⟨pt,e.stable,?_,e.frame aw bw⟩
  have rb : readBuffer (shadow s) y 32 = readBuffer s y 32 := rfl
  rw [← read,← rb]
  exact extend_field h (by change fastEnd fs - lag + (lag+24) = fastEnd fs + 24; omega) hr small space (by have := bw.2.1; unfold slowEnd at *; omega) al e.unshadow

theorem emitB6 (o : Oracle) {s : MachineState} {lag b p y r : Nat} {fs : Fields} {val : Digest}
    (pc : At p s) (cov : covers p (fieldB lag r) = true) (bd : p+16 ≤ 4937)
    (dal : lag%8=0) (ds : lag+24 < 2048)
    (hr : 0 < r) (small : r < 64) (k64 : s.getReg .x11 = 64) (h : StreamsL lag (shadow s) b fs)
    (room : Room b (fs++[(192+r,val)])) (hy : s.getReg .x27 = bv y)
    (al : y%8=0) (sep : y+32 ≤ proofBase) (read : readBuffer s y 32 = val)
    (top : (GradedParent.C2.T.swapW23 val).toNat < 2^(192+r)) :
    Reaches o s (fun t => At (p+16) t ∧ Stable s t ∧ StreamsL (lag+24) t b (fs++[(192+r,val)]) ∧
      (∀ z : Word, z.toNat < proofBase → t.mem z = s.mem z) ∧ t.getReg .x6 = s.getReg .x6) := by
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
  apply (field_cutB6 o pc cov bd (by omega) small k64 (top_fit hr small al read top) cx back dal ds hy aw bw
    ⟨by unfold proofBase at sep;omega,al⟩ (sep.trans aw.1)).reaches.imp
  rintro t ⟨pt,e,x6t⟩
  refine ⟨pt,e.stable,?_,e.frame aw bw,x6t⟩
  have rb : readBuffer (shadow s) y 32 = readBuffer s y 32 := rfl
  rw [← read,← rb]
  exact extend_field h (by change fastEnd fs - lag + (lag+24) = fastEnd fs + 24; omega) hr small space (by have := bw.2.1; unfold slowEnd at *; omega) al e.unshadow

end C20B
