import CommitGolfCandidate.C20B.FieldCut
import CommitGolfCandidate.C19B.OpenFieldK

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

/-! Values of the `x11`-compared split-field writers. The unmasked writer is
only used when the packed word already fits in the field remainder, so both
give the same `Emitted` summary as the original writer. -/

theorem mask_of_lt (w : BitVec 64) {r : Nat} (hr : 0 < r) (small : r < 64)
    (lt : w.toNat < 2^r) : maskRemainder w r = w := by
  apply BitVec.eq_of_toNat_eq
  have sh : (64 - r) % 64 = 64 - r := Nat.mod_eq_of_lt (by omega)
  unfold maskRemainder
  rw [sh,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  have e : 2^r * 2^(64-r) = 2^64 := by rw [← Nat.pow_add]; congr 1; omega
  have b : w.toNat * 2^(64-r) < 2^64 := by
    rw [← e]; exact Nat.mul_lt_mul_of_pos_right lt (by positivity)
  rw [Nat.mod_eq_of_lt b,Nat.mul_div_cancel _ (by positivity)]

theorem write_first_valuesK {s : MachineState} {a b u y r : Nat}
    (c : Cursor a b u s) (src : s.getReg .x27 = bv y) (hi : a+24 < 2^64)
    (sep : y+32 ≤ a) (used : u < 64) :
    let t := seq s (writeFirstK r)
    t.mem = (storeFast s a y).mem ∧
    t.getReg .x1 = maskRemainder (s.getMem (bv (y+24))) r ∧
    t.getReg .x24 = (s.getReg .x24 ||| (maskRemainder (s.getMem (bv (y+24))) r <<< u)) := by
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
  simp (disch := decide) only [seq, writeFirstK, List.foldl_cons, List.foldl_nil, execInstrBr,
    MachineState.getReg_setPC, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq,
    getReg_setMem, MachineState.getMem_setPC, MachineState.getMem_setReg, memPC, memReg,
    c.fast, c.used, src, add0, add8, add16, add24, shift, BitVec.toNat_ofNat,
    MachineState.getMem_setMem_ne d8, MachineState.getMem_setMem_ne d16,
    MachineState.getMem_setMem_ne d16', MachineState.getMem_setMem_ne d24,
    MachineState.getMem_setMem_ne d24', MachineState.getMem_setMem_ne d24'',
    storeFast, maskRemainder, Nat.reducePow, and_true]
  rfl

theorem write_first_valuesN {s : MachineState} {a b u y r : Nat}
    (c : Cursor a b u s) (src : s.getReg .x27 = bv y) (hi : a+24 < 2^64)
    (sep : y+32 ≤ a) (used : u < 64) :
    let t := seq s (writeFirstN r)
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
  simp (disch := decide) only [seq, writeFirstN, List.foldl_cons, List.foldl_nil, execInstrBr,
    MachineState.getReg_setPC, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq,
    getReg_setMem, MachineState.getMem_setPC, MachineState.getMem_setReg, memPC, memReg,
    c.fast, c.used, src, add0, add8, add16, add24, shift, BitVec.toNat_ofNat,
    MachineState.getMem_setMem_ne d8, MachineState.getMem_setMem_ne d16,
    MachineState.getMem_setMem_ne d16', MachineState.getMem_setMem_ne d24,
    MachineState.getMem_setMem_ne d24', MachineState.getMem_setMem_ne d24'',
    storeFast, Nat.reducePow, and_true]
  rfl

theorem spill_valuesK {s : MachineState} {b u r : Nat} (slow : s.getReg .x22 = bv b)
    (used : s.getReg .x23 = bv u) (size : s.getReg .x11 = 64)
    (hu : u < 64) (hr : r < 64) (h : 64 ≤ u+r) :
    let t := seq s spillK
    t.mem = (s.setMem (bv b) (s.getReg .x24)).mem ∧
    t.getReg .x24 = (s.getReg .x1 >>> (64-u)) := by
  have sh : (s.getReg .x11 - s.getReg .x23).toNat % 64 = 64-u := by
    rw [used, size, show (64 : Word) = bv 64 from rfl, bv, BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  simp (disch := decide) only [seq, spillK, List.foldl_cons, List.foldl_nil, execInstrBr,
    MachineState.getReg_setPC, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq,
    getReg_setMem, memPC, memReg, slow, show signExtend12 0 = 0#64 by rfl, BitVec.add_zero, sh, and_true]
  rfl

theorem spill_cutK {s : MachineState} {p a b u r : Nat} (o : Oracle)
    (pc : At p s) (code : covers p spillK = true) (c : Cursor a b u s)
    (num : s.getReg .x2 = bv (u+r)) (size : s.getReg .x11 = 64)
    (hu : u < 64) (hr : r < 64) (ge : 64 ≤ u+r) (bw : Window b) :
    FixedCut o s 5 5 0 (fun v => At (p+5) v ∧ Stable s v ∧ v.getReg .x27 = s.getReg .x27 ∧ v.getReg .x15 = bv a ∧
      v.getReg .x22 = bv (b+8) ∧ v.getReg .x2 = bv (u+r-64) ∧
      v.mem = (s.setMem (bv b) (s.getReg .x24)).mem ∧
      v.getReg .x24 = s.getReg .x1 >>> (64-u)) := by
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
  exact ⟨hp,⟨st,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,c.fast,add,sub,
    spill_valuesK c.slow c.used size hu hr ge⟩

/-- Shared tail: both successors of the BLTU against `x11`. -/
theorem tail_cutK (o : Oracle) {p e a b u y r : Nat} {s t : MachineState}
    (pt : At p t) (code : covers p tailK = true) (bd : p+7 ≤ 4937)
    (hu : u < 64) (small : r < 64) (bw : Window b)
    (stable : Stable s t) (cur : Cursor e b u t) (num : t.getReg .x2 = bv (u+r))
    (size : t.getReg .x11 = 64)
    (mem : t.mem = (storeFast s a y).mem)
    (x1 : t.getReg .x1 = maskRemainder (s.getMem (bv (y+24))) r)
    (x24 : t.getReg .x24 = s.getReg .x24 ||| (maskRemainder (s.getMem (bv (y+24))) r <<< u)) :
    FixedCut o t (2+5*((u+r)/64)) (2+5*((u+r)/64)) 0
      (fun v => At (p+7) v ∧ v.getReg .x27 = t.getReg .x27 ∧ Emitted e s v a b u y r) := by
  obtain ⟨br,code⟩ := covers_at code
  rw [covers_append] at code
  have last : atWord (p+6) = some (.ADDI .x23 .x2 0) := (covers_at code.2).1
  have lt : (t.getReg .x2).ult (t.getReg .x11) = true ↔ u+r < 64 := by
    rw [BitVec.ult_iff_toNat_lt,num,size]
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
    refine step.bind (m := 1) (d := 1) (r := 0) ?_
    rintro _ rfl
    apply (field_end o hp last).imp
    rintro v ⟨pv,hv,key,mv,carry,fa,sl,used⟩
    refine ⟨pv,key,⟨?_,(keep _).trans hv, fun _ => ⟨mv.trans mem,carry.trans x24⟩,
      fun ge => False.elim (by omega)⟩⟩
    rw [Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]
    exact ⟨fa.trans cur.fast,sl.trans cur.slow,used.trans num⟩
  · rw [show (u+r)/64=1 by omega]
    let n := t.setPC (t.pc+4)
    have step : FixedCut o t 1 1 0 (· = n) := fixedOrd pt br (by simp) (by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,lt,h,↓reduceIte,n])
    have hp : At (p+1) n := pc_next pt (by omega)
    refine step.bind (m := 6) (d := 6) (r := 0) ?_
    rintro _ rfl
    refine (spill_cutK o hp code.1 (a := e) (b := b) (u := u)
      ⟨cur.fast,cur.slow,cur.used⟩ num size hu small (by omega) bw).bind (m := 1) (d := 1) (r := 0) ?_
    rintro v ⟨pv,hv,key,fv,sv,xv,mv,cv⟩
    apply (field_end o pv last).imp
    rintro z ⟨pz,hz,key2,mz,cz,fz,sz,uz⟩
    refine ⟨pz,key2.trans key,⟨?_,((keep _).trans hv).trans hz,fun lt' => False.elim (by omega),?_⟩⟩
    · rw [show (u+r)/64=1 by omega, show (u+r)%64=u+r-64 by omega]
      exact ⟨fz.trans fv,sz.trans sv,uz.trans xv⟩
    · intro _
      constructor
      · rw [mz,mv]
        have mem' : n.mem = (storeFast s a y).mem := mem
        have carry : n.getReg .x24 = s.getReg .x24 ||| (maskRemainder (s.getMem (bv (y+24))) r <<< u) := x24
        simp only [MachineState.setMem,mem',carry]
      · rw [cz,cv]
        exact congrArg (fun x : Word => x >>> (64-u)) x1

theorem field_cutK (o : Oracle) {p a b u y r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldK r) = true) (bd : p+20 ≤ 4937)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (c : Cursor a b u s) (hy : s.getReg .x27 = bv y) (aw : Window a) (bw : Window b)
    (yw : Readable y) (sep : y+32 ≤ a) :
    FixedCut o s (15+5*((u+r)/64)) (15+5*((u+r)/64)) 0
      (fun v => At (p+20) v ∧ Emitted (a+24) s v a b u y r) := by
  rw [fieldK,covers_append] at cov
  rw [show 15+5*((u+r)/64) = 13+(2+5*((u+r)/64)) by omega]
  let t := seq s (writeFirstK r)
  have stable : Stable s t := ⟨frameK r c.fast aw,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have vals := write_first_valuesK (r := r) c hy (by have := aw.2.1; omega) sep hu
  have num : t.getReg .x2 = bv (u+r) := by
    change s.getReg .x23 + signExtend12 (BitVec.ofNat 12 r) = _
    rw [c.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have cur : Cursor (a+24) b u t := by
    refine ⟨?_,c.slow,c.used⟩
    change s.getReg .x15 + signExtend12 24 = _
    rw [c.fast]; exact BitVec.ofNat_add_ofNat a 24
  refine (fixedStraight pc cov.1 (firstK_ok r c.fast hy aw yw)).bind
    (m := 2+5*((u+r)/64)) (d := 2+5*((u+r)/64)) (r := 0) ?_
  rintro _ ⟨pt,rfl⟩
  apply (tail_cutK o pt cov.2 (by simp only [writeFirstK,List.length_cons,List.length_nil]; omega)
    hu small bw stable cur num (stable.x11.trans k64) vals.1 vals.2.1 vals.2.2).imp
  rintro v ⟨pv,-,ev⟩
  exact ⟨by simpa [writeFirstK] using pv,ev⟩

theorem field_cutN (o : Oracle) {p a b u y r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldN r) = true) (bd : p+18 ≤ 4937)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (fit : maskRemainder (s.getMem (bv (y+24))) r = s.getMem (bv (y+24)))
    (c : Cursor a b u s) (hy : s.getReg .x27 = bv y) (aw : Window a) (bw : Window b)
    (yw : Readable y) (sep : y+32 ≤ a) :
    FixedCut o s (13+5*((u+r)/64)) (13+5*((u+r)/64)) 0
      (fun v => At (p+18) v ∧ Emitted (a+24) s v a b u y r) := by
  rw [fieldN,covers_append] at cov
  rw [show 13+5*((u+r)/64) = 11+(2+5*((u+r)/64)) by omega]
  let t := seq s (writeFirstN r)
  have stable : Stable s t := ⟨frameN r c.fast aw,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have vals := write_first_valuesN (r := r) c hy (by have := aw.2.1; omega) sep hu
  have num : t.getReg .x2 = bv (u+r) := by
    change s.getReg .x23 + signExtend12 (BitVec.ofNat 12 r) = _
    rw [c.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have cur : Cursor (a+24) b u t := by
    refine ⟨?_,c.slow,c.used⟩
    change s.getReg .x15 + signExtend12 24 = _
    rw [c.fast]; exact BitVec.ofNat_add_ofNat a 24
  refine (fixedStraight pc cov.1 (firstN_ok r c.fast hy aw yw)).bind
    (m := 2+5*((u+r)/64)) (d := 2+5*((u+r)/64)) (r := 0) ?_
  rintro _ ⟨pt,rfl⟩
  apply (tail_cutK o pt cov.2 (by simp only [writeFirstN,List.length_cons,List.length_nil]; omega)
    hu small bw stable cur num (stable.x11.trans k64) vals.1 (vals.2.1.trans fit.symm)
    (by rw [vals.2.2,fit])).imp
  rintro v ⟨pv,-,ev⟩
  exact ⟨by simpa [writeFirstN] using pv,ev⟩

end C20B
