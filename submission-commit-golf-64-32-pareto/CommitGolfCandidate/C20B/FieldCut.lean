import CommitGolfCandidate.C20B.Fixed
import CommitGolfCandidate.C20B.FieldValues

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


/-- A split-field write: full words at `a`, remainder bits at `b`. `e` is the value left
in the fast cursor `x15`. -/
structure Emitted (e : Nat) (s v : MachineState) (a b u y r : Nat) : Prop where
  cursor : Cursor e (b+8*((u+r)/64)) ((u+r)%64) v
  stable : Stable s v
  small : u+r < 64 →
    v.mem = (storeFast s a y).mem ∧
    v.getReg .x24 = s.getReg .x24 ||| (maskRemainder (s.getMem (bv (y+24))) r <<< u)
  full : 64 ≤ u+r →
    v.mem = ((storeFast s a y).setMem (bv b)
      (s.getReg .x24 ||| (maskRemainder (s.getMem (bv (y+24))) r <<< u))).mem ∧
    v.getReg .x24 = maskRemainder (s.getMem (bv (y+24))) r >>> (64-u)

theorem field_end {s : MachineState} {p : Nat} (o : Oracle)
    (pc : At p s) (op : atWord p = some (.ADDI .x23 .x2 0)) :
    FixedCut o s 1 1 0 (fun v => At (p+1) v ∧ Stable s v ∧ v.getReg .x27 = s.getReg .x27 ∧ v.mem = s.mem ∧
      v.getReg .x24 = s.getReg .x24 ∧ v.getReg .x15 = s.getReg .x15 ∧
      v.getReg .x22 = s.getReg .x22 ∧ v.getReg .x23 = s.getReg .x2) := by
  have lt : p < 10819 := by by_contra h; simp [atWord,h] at op
  apply (fixedOrd (o := o) pc op (by simp)
    (t := execInstrBr s (.ADDI .x23 .x2 0)) rfl).imp
  rintro _ rfl
  refine ⟨pc_next pc (by omega),⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    rfl,rfl,rfl,rfl,rfl,?_⟩
  change s.getReg .x2 + 0#64 = _
  rw [BitVec.add_zero]

theorem spill_cut {s : MachineState} {p a b u r : Nat} (o : Oracle)
    (pc : At p s) (code : covers p spill = true) (c : Cursor a b u s)
    (num : s.getReg .x2 = bv (u+r)) (size : s.getReg .x3 = bv 64)
    (hu : u < 64) (hr : r < 64) (ge : 64 ≤ u+r) (bw : Window b) :
    FixedCut o s 5 5 0 (fun v => At (p+5) v ∧ Stable s v ∧ v.getReg .x15 = bv a ∧
      v.getReg .x22 = bv (b+8) ∧ v.getReg .x2 = bv (u+r-64) ∧
      v.mem = (s.setMem (bv b) (s.getReg .x24)).mem ∧
      v.getReg .x24 = s.getReg .x1 >>> (64-u)) := by
  obtain ⟨lo,hi,al⟩ := bw
  have ok := offset8 (i := 0) (x := 0) c.slow rfl (by omega) al (by decide)
  have valid : linearOK s spill := by
    simp (disch := decide) only [spill,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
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
  exact ⟨hp,⟨st,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,c.fast,add,sub,
    spill_values c.slow c.used size hu hr ge⟩

private theorem fixed_first (o : Oracle) {p a b u y r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (writeFirst r) = true)
    (hu : u < 64) (small : r < 64) (c : Cursor a b u s) (hy : s.getReg .x27 = bv y)
    (aw : Window a) (yw : Readable y) (sep : y+32 ≤ a) :
    FixedCut o s 14 14 0 (fun t => At (p+14) t ∧ Stable s t ∧ Cursor (a+24) b u t ∧
      t.getReg .x2 = bv (u+r) ∧ t.getReg .x3 = bv 64 ∧
      t.mem = (storeFast s a y).mem ∧
      t.getReg .x1 = maskRemainder (s.getMem (bv (y+24))) r ∧
      t.getReg .x24 = s.getReg .x24 ||| (maskRemainder (s.getMem (bv (y+24))) r <<< u)) := by
  let t := seq s (writeFirst r)
  have stable : Stable s t := ⟨first_frame r c.fast aw,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have vals := write_first_values (r := r) c hy (by have := aw.2.1; omega) sep hu
  have num : t.getReg .x2 = bv (u+r) := by
    change s.getReg .x23 + signExtend12 (BitVec.ofNat 12 r) = _
    rw [c.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have cur : Cursor (a+24) b u t := by
    refine ⟨?_,c.slow,c.used⟩
    change s.getReg .x15 + signExtend12 24 = _
    rw [c.fast]; exact BitVec.ofNat_add_ofNat a 24
  apply (fixedStraight pc cov (first_ok r c.fast hy aw yw)).imp
  rintro _ ⟨pt,rfl⟩
  exact ⟨pt,stable,cur,num,rfl,vals⟩

/-- Both successors of the real BLTU, including the 64-bit equality case. -/
theorem field_cut (o : Oracle) {p a b u y r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (field r) = true) (bd : p+21 ≤ 4937)
    (hu : u < 64) (small : r < 64)
    (c : Cursor a b u s) (hy : s.getReg .x27 = bv y) (aw : Window a) (bw : Window b)
    (yw : Readable y) (sep : y+32 ≤ a) :
    FixedCut o s (16+5*((u+r)/64)) (16+5*((u+r)/64)) 0
      (fun v => At (p+21) v ∧ Emitted (a+24) s v a b u y r) := by
  rw [field,covers_append] at cov
  obtain ⟨op,code⟩ := covers_at cov.2
  rw [covers_append] at code
  have br : atWord (p+14) = some (.BLTU .x2 .x3 24) := op
  have last : atWord (p+20) = some (.ADDI .x23 .x2 0) := (covers_at code.2).1
  rw [show 16+5*((u+r)/64) = 14+(2+5*((u+r)/64)) by omega]
  refine (fixed_first o pc cov.1 hu small c hy aw yw sep).bind
    (m := 2+5*((u+r)/64)) (d := 2+5*((u+r)/64)) (r := 0) ?_
  rintro t ⟨pt,stable,cur,num,size,vals⟩
  have lt : (t.getReg .x2).ult (t.getReg .x3) = true ↔ u+r < 64 := by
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
    have hp : At (p+20) n := by
      change (t.pc+signExtend13 24).toNat = _
      rw [BitVec.toNat_add,pt,show (signExtend13 24).toNat=24 by decide,two_pow_64]; omega
    refine step.bind (m := 1) (d := 1) (r := 0) ?_
    rintro _ rfl
    apply (field_end o hp last).imp
    rintro v ⟨pv,hv,-,mem,carry,fa,sl,used⟩
    refine ⟨pv,⟨?_,(keep _).trans hv, fun _ => ⟨mem.trans vals.1,carry.trans vals.2.2⟩,
      fun ge => False.elim (by omega)⟩⟩
    rw [Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]
    exact ⟨fa.trans cur.fast,sl.trans cur.slow,used.trans num⟩
  · rw [show (u+r)/64=1 by omega]
    let n := t.setPC (t.pc+4)
    have step : FixedCut o t 1 1 0 (· = n) := fixedOrd pt br (by simp) (by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,lt,h,↓reduceIte,n])
    have hp : At (p+15) n := pc_next pt (by omega)
    refine step.bind (m := 6) (d := 6) (r := 0) ?_
    rintro _ rfl
    refine (spill_cut o hp code.1 (a := a+24) (b := b) (u := u)
      ⟨cur.fast,cur.slow,cur.used⟩ num size hu small (by omega) bw).bind (m := 1) (d := 1) (r := 0) ?_
    rintro v ⟨pv,hv,fv,sv,xv,mv,cv⟩
    apply (field_end o pv last).imp
    rintro z ⟨pz,hz,-,mz,cz,fz,sz,uz⟩
    refine ⟨pz,⟨?_,((keep _).trans hv).trans hz,fun lt' => False.elim (by omega),?_⟩⟩
    · rw [show (u+r)/64=1 by omega, show (u+r)%64=u+r-64 by omega]
      exact ⟨fz.trans fv,sz.trans sv,uz.trans xv⟩
    · intro _
      constructor
      · rw [mz,mv]
        have mem : n.mem = (storeFast s a y).mem := vals.1
        have carry : n.getReg .x24 = s.getReg .x24 ||| (maskRemainder (s.getMem (bv (y+24))) r <<< u) := vals.2.2
        simp only [MachineState.setMem,mem,carry]
      · rw [cz,cv]
        exact congrArg (fun x : Word => x >>> (64-u)) vals.2.1

end C20B
