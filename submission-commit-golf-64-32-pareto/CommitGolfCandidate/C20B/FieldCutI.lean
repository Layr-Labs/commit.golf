import CommitGolfCandidate.C20B.EmitK
import CommitGolfCandidate.C20B.FieldCutM
import CommitGolfCandidate.C19B.OpenFieldI

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

/-! Values written by the in-place field writers: the same `Emitted` relation as the
copying writers, with the spill shift taken from the constant register. -/

theorem write_first_valuesMI {s : MachineState} {e a b u y d r : Nat}
    (c : Cursor e b u s) (ha : e+d = a) (ds : d+24 < 2048) (src : s.getReg .x27 = bv y) (hi : a+24 < 2^64)
    (sep : y+32 ≤ a) (used : u < 64) :
    let t := seq s (writeFirstMI d r)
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
  simp (disch := decide) only [seq, writeFirstMI, List.foldl_cons, List.foldl_nil, execInstrBr,
    MachineState.getReg_setPC, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq,
    getReg_setMem, MachineState.getMem_setPC, MachineState.getMem_setReg, memPC, memReg,
    c.fast, c.used, src, add0, add8, add16, add24, s0, s8, s16, shift, BitVec.toNat_ofNat,
    MachineState.getMem_setMem_ne d8, MachineState.getMem_setMem_ne d16,
    MachineState.getMem_setMem_ne d16', MachineState.getMem_setMem_ne d16'',
    MachineState.getMem_setMem_ne d24, MachineState.getMem_setMem_ne d24',
    storeFast, Nat.reducePow, and_true]
  rfl

theorem write_first_valuesNI {s : MachineState} {a b u y r : Nat}
    (c : Cursor a b u s) (src : s.getReg .x27 = bv y) (hi : a+24 < 2^64)
    (sep : y+32 ≤ a) (used : u < 64) :
    let t := seq s (writeFirstNI r)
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
  simp (disch := decide) only [seq, writeFirstNI, List.foldl_cons, List.foldl_nil, execInstrBr,
    MachineState.getReg_setPC, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq,
    getReg_setMem, MachineState.getMem_setPC, MachineState.getMem_setReg, memPC, memReg,
    c.fast, c.used, src, add0, add8, add16, add24, shift, BitVec.toNat_ofNat,
    MachineState.getMem_setMem_ne d8, MachineState.getMem_setMem_ne d16,
    MachineState.getMem_setMem_ne d16', MachineState.getMem_setMem_ne d16'',
    MachineState.getMem_setMem_ne d24, MachineState.getMem_setMem_ne d24',
    storeFast, Nat.reducePow, and_true]
  rfl

theorem spill_valuesI {s : MachineState} {b u r : Nat} (c : Reg) (slow : s.getReg .x22 = bv b)
    (used : s.getReg .x23 = bv (u+r)) (kc : s.getReg c = bv (64+r))
    (hu : u < 64) (hr : r < 64) (h : 64 ≤ u+r) :
    let t := seq s (spillI c)
    t.mem = (s.setMem (bv b) (s.getReg .x24)).mem ∧
    t.getReg .x24 = (s.getReg .x1 >>> (64-u)) := by
  have sh : (s.getReg c - s.getReg .x23).toNat % 64 = 64-u := by
    rw [used, kc, bv, BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega),
      BitVec.toNat_ofNat, show 64+r-(u+r) = 64-u by omega,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  simp (disch := decide) only [seq, spillI, List.foldl_cons, List.foldl_nil, execInstrBr,
    MachineState.getReg_setPC, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq,
    getReg_setMem, memPC, memReg, slow, show signExtend12 0 = 0#64 by rfl, BitVec.add_zero, sh, and_true]
  rfl

theorem spill_cutI {s : MachineState} {p a b u r : Nat} (o : Oracle) (c : Reg)
    (pc : At p s) (code : covers p (spillI c) = true) (cu : Cursor a b (u+r) s)
    (kc : s.getReg c = bv (64+r))
    (hu : u < 64) (hr : r < 64) (ge : 64 ≤ u+r) (bw : Window b) :
    FixedCut o s 5 5 0 (fun v => At (p+5) v ∧ Stable s v ∧ v.getReg .x15 = bv a ∧
      v.getReg .x22 = bv (b+8) ∧ v.getReg .x23 = bv (u+r-64) ∧
      v.mem = (s.setMem (bv b) (s.getReg .x24)).mem ∧
      v.getReg .x24 = s.getReg .x1 >>> (64-u)) := by
  obtain ⟨lo,hi,al⟩ := bw
  have ok := offset8 (i := 0) (x := 0) cu.slow rfl (by omega) al (by decide)
  have valid : linearOK s (spillI c) := by
    simp (disch := decide) only [spillI,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,ok,↓reduceIte]
    simp
  apply (fixedStraight pc code valid).imp
  rintro _ ⟨hp,rfl⟩
  have st : Protect s (s.setMem (s.getReg .x22 + signExtend12 0) (s.getReg .x24)) :=
    store8 (x := 0) cu.slow rfl (by omega) (by omega) _
  have sub : s.getReg .x23 + signExtend12 4032 = bv (u+r-64) := by
    rw [cu.used]
    conv_lhs => rw [show u+r=u+r-64+64 by omega]
    unfold bv
    rw [← BitVec.ofNat_add_ofNat,BitVec.add_assoc,
      show BitVec.ofNat 64 64 + signExtend12 4032 = 0#64 by rfl,BitVec.add_zero]
  have add : s.getReg .x22 + signExtend12 8 = bv (b+8) := by
    rw [cu.slow]; exact BitVec.ofNat_add_ofNat b 8
  exact ⟨hp,⟨st,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,cu.fast,add,sub,
    spill_valuesI c cu.slow cu.used kc hu hr ge⟩

/-- Shared in-place tail: both successors of the BLTU against `x11`. -/
theorem tail_cutI (o : Oracle) {p e a b u y r : Nat} {s t : MachineState} (c : Reg)
    (pt : At p t) (code : covers p (tailI c) = true) (bd : p+6 ≤ 4937)
    (hu : u < 64) (small : r < 64) (bw : Window b)
    (stable : Stable s t) (cur : Cursor e b (u+r) t)
    (size : t.getReg .x11 = 64) (kc : t.getReg c = bv (64+r))
    (mem : t.mem = (storeFast s a y).mem)
    (x1 : t.getReg .x1 = maskRemainder (s.getMem (bv (y+16))) r)
    (x24 : t.getReg .x24 = s.getReg .x24 ||| (maskRemainder (s.getMem (bv (y+16))) r <<< u)) :
    FixedCut o t (1+5*((u+r)/64)) (1+5*((u+r)/64)) 0
      (fun v => At (p+6) v ∧ Emitted e s v a b u y r) := by
  obtain ⟨br,code⟩ := covers_at code
  have lt : (t.getReg .x23).ult (t.getReg .x11) = true ↔ u+r < 64 := by
    rw [BitVec.ult_iff_toNat_lt,cur.used,size]
    change (u+r)%18446744073709551616 < 64 ↔ _
    omega
  have keep (z : Word) : Stable s (t.setPC z) :=
    stable.trans ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  by_cases h : u+r < 64
  · rw [Nat.div_eq_of_lt h]
    let n := t.setPC (t.pc+signExtend13 24)
    have step : FixedCut o t 1 1 0 (· = n) := fixedOrd pt br (by simp) (by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,lt,h,↓reduceIte,n])
    have hp : At (p+6) n := by
      change (t.pc+signExtend13 24).toNat = _
      rw [BitVec.toNat_add,pt,show (signExtend13 24).toNat=24 by decide,two_pow_64]; omega
    apply step.imp
    rintro _ rfl
    refine ⟨hp,⟨?_,keep _,fun _ => ⟨mem,x24⟩,fun ge => False.elim (by omega)⟩⟩
    rw [Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]
    exact ⟨cur.fast,cur.slow,cur.used⟩
  · rw [show (u+r)/64=1 by omega]
    let n := t.setPC (t.pc+4)
    have step : FixedCut o t 1 1 0 (· = n) := fixedOrd pt br (by simp) (by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,lt,h,↓reduceIte,n])
    have hp : At (p+1) n := pc_next pt (by omega)
    refine step.bind (m := 5) (d := 5) (r := 0) ?_
    rintro _ rfl
    have kn : n.getReg c = bv (64+r) := by
      rw [MachineState.getReg_setPC]; exact kc
    apply (spill_cutI o c hp code (a := e) (b := b) (u := u) (r := r)
      ⟨cur.fast,cur.slow,cur.used⟩ kn hu small (by omega) bw).imp
    rintro v ⟨pv,hv,fv,sv,xv,mv,cv⟩
    refine ⟨pv,⟨?_,(keep _).trans hv,fun lt' => False.elim (by omega),?_⟩⟩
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

theorem field_cutMI (o : Oracle) {p e d a b u y r : Nat} {s : MachineState} (c : Reg)
    (pc : At p s) (cov : covers p (fieldMI d r c) = true) (bd : p+17 ≤ 4937)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (kc : s.getReg c = bv (64+r)) (hc : ∀ t, Stable s t → t.getReg c = s.getReg c)
    (fit : s.getMem (bv (y+16)) &&& s.getReg .x14 = maskRemainder (s.getMem (bv (y+16))) r)
    (cu : Cursor e b u s) (ha : e+d = a) (dal : d%8=0) (ds : d+24 < 2048)
    (hy : s.getReg .x27 = bv y) (aw : Window a) (bw : Window b)
    (yw : Readable y) (sep : y+32 ≤ a) :
    FixedCut o s (12+5*((u+r)/64)) (12+5*((u+r)/64)) 0
      (fun v => At (p+17) v ∧ Emitted e s v a b u y r) := by
  rw [fieldMI,covers_append] at cov
  rw [show 12+5*((u+r)/64) = 11+(1+5*((u+r)/64)) by omega]
  have aw' : Window (e+d) := by rw [ha]; exact aw
  let t := seq s (writeFirstMI d r)
  have stable : Stable s t := ⟨frameMI r cu.fast aw' ds,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have vals := write_first_valuesMI (r := r) cu ha ds hy (by have := aw.2.1; omega) sep hu
  have num : t.getReg .x23 = bv (u+r) := by
    change s.getReg .x23 + signExtend12 (BitVec.ofNat 12 r) = _
    rw [cu.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have cur : Cursor e b (u+r) t := ⟨cu.fast,cu.slow,num⟩
  refine (fixedStraight pc cov.1 (firstMI_ok r cu.fast hy aw' dal ds yw)).bind
    (m := 1+5*((u+r)/64)) (d := 1+5*((u+r)/64)) (r := 0) ?_
  rintro _ ⟨pt,rfl⟩
  apply (tail_cutI o c pt cov.2 (by simp only [writeFirstMI,List.length_cons,List.length_nil]; omega)
    hu small bw stable cur (stable.x11.trans k64) ((hc _ stable).trans kc) vals.1 (vals.2.1.trans fit)
    (by rw [vals.2.2,fit])).imp
  rintro v ⟨pv,ev⟩
  exact ⟨by simpa [writeFirstMI] using pv,ev⟩

theorem field_cutNI (o : Oracle) {p a b u y r : Nat} {s : MachineState} (c : Reg)
    (pc : At p s) (cov : covers p (fieldNI r c) = true) (bd : p+17 ≤ 4937)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (kc : s.getReg c = bv (64+r)) (hc : ∀ t, Stable s t → t.getReg c = s.getReg c)
    (fit : maskRemainder (s.getMem (bv (y+16))) r = s.getMem (bv (y+16)))
    (cu : Cursor a b u s) (hy : s.getReg .x27 = bv y) (aw : Window a) (bw : Window b)
    (yw : Readable y) (sep : y+32 ≤ a) :
    FixedCut o s (12+5*((u+r)/64)) (12+5*((u+r)/64)) 0
      (fun v => At (p+17) v ∧ Emitted (a+24) s v a b u y r) := by
  rw [fieldNI,covers_append] at cov
  rw [show 12+5*((u+r)/64) = 11+(1+5*((u+r)/64)) by omega]
  let t := seq s (writeFirstNI r)
  have stable : Stable s t := ⟨frameNI r cu.fast aw,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have vals := write_first_valuesNI (r := r) cu hy (by have := aw.2.1; omega) sep hu
  have num : t.getReg .x23 = bv (u+r) := by
    change s.getReg .x23 + signExtend12 (BitVec.ofNat 12 r) = _
    rw [cu.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have cur : Cursor (a+24) b (u+r) t := by
    refine ⟨?_,cu.slow,num⟩
    change s.getReg .x15 + signExtend12 24 = _
    rw [cu.fast]; exact BitVec.ofNat_add_ofNat a 24
  refine (fixedStraight pc cov.1 (firstNI_ok r cu.fast hy aw yw)).bind
    (m := 1+5*((u+r)/64)) (d := 1+5*((u+r)/64)) (r := 0) ?_
  rintro _ ⟨pt,rfl⟩
  apply (tail_cutI o c pt cov.2 (by simp only [writeFirstNI,List.length_cons,List.length_nil]; omega)
    hu small bw stable cur (stable.x11.trans k64) ((hc _ stable).trans kc) vals.1 (vals.2.1.trans fit.symm)
    (by rw [vals.2.2,fit])).imp
  rintro v ⟨pv,ev⟩
  exact ⟨by simpa [writeFirstNI] using pv,ev⟩

theorem emitMI (o : Oracle) {s : MachineState} {lag b p y r : Nat} {fs : Fields} {val : Digest} (c : Reg)
    (pc : At p s) (cov : covers p (fieldMI lag r c) = true) (bd : p+17 ≤ 4937)
    (dal : lag%8=0) (ds : lag+24 < 2048)
    (hr : 0 < r) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (kc : s.getReg c = bv (64+r)) (hc : ∀ t, Stable s t → t.getReg c = s.getReg c)
    (h : StreamsL lag s b fs)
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
  apply (field_cutMI o c pc cov bd (by omega) small k64 kc hc fit h.cursor back dal ds hy aw bw
    ⟨by unfold proofBase at sep;omega,al⟩ (sep.trans aw.1)).reaches.imp
  rintro t ⟨pt,e⟩
  refine ⟨pt,e.stable,?_,e.frame aw bw⟩
  rw [← read]
  exact extend_field h (by change fastEnd fs - lag + (lag+24) = fastEnd fs + 24; omega) hr small space (by have := bw.2.1; unfold slowEnd at *; omega) al e

theorem emitNI (o : Oracle) {s : MachineState} {b p y r : Nat} {fs : Fields} {val : Digest} (c : Reg)
    (pc : At p s) (cov : covers p (fieldNI r c) = true) (bd : p+17 ≤ 4937)
    (hr : 0 < r) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (kc : s.getReg c = bv (64+r)) (hc : ∀ t, Stable s t → t.getReg c = s.getReg c)
    (h : Streams s b fs)
    (room : Room b (fs++[(192+r,val)])) (hy : s.getReg .x27 = bv y)
    (al : y%8=0) (sep : y+32 ≤ proofBase) (read : readBuffer s y 32 = val)
    (top : (GradedParent.C2.T.swapW23 val).toNat < 2^(192+r)) :
    Reaches o s (fun t => At (p+17) t ∧ Stable s t ∧ Streams t b (fs++[(192+r,val)]) ∧
      ∀ z : Word, z.toNat < proofBase → t.mem z = s.mem z) := by
  have aw := room.left.fast
  have bw := room.left.slow
  have space : fastEnd fs + 24 ≤ b := by
    have step := room.fits
    rw [fastEnd_append] at step
    simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at step
    omega
  apply (field_cutNI o c pc cov bd (by omega) small k64 kc hc (top_fit hr small al read top) h.cursor hy aw bw
    ⟨by unfold proofBase at sep;omega,al⟩ (sep.trans aw.1)).reaches.imp
  rintro t ⟨pt,e⟩
  refine ⟨pt,e.stable,?_,e.frame aw bw⟩
  rw [← read]
  exact extend_field h rfl hr small space (by have := bw.2.1; unfold slowEnd at *; omega) al e

end C20B
