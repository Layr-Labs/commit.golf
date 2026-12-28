import CommitGolfCandidate.C19B.OpenField

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! Split-field writers that compare against the constant 64 already held in
`x11` (the compression input length) instead of materialising it in `x3`.
`fieldK` keeps the remainder mask; `fieldN` omits it and is used only where the
packed word is already known to fit. Both successors of the BLTU are proved,
and a spill still costs exactly five extra instructions. -/

def writeFirstK (r : Nat) : List Instr :=
  [.LD .x1 .x27 0, .SD .x15 .x1 0, .LD .x1 .x27 8, .SD .x15 .x1 8,
   .LD .x1 .x27 16, .SD .x15 .x1 16, .ADDI .x15 .x15 24,
   .LD .x1 .x27 24, .SLLI .x1 .x1 (BitVec.ofNat 6 (64-r)), .SRLI .x1 .x1 (BitVec.ofNat 6 (64-r)),
   .SLL .x2 .x1 .x23, .OR .x24 .x24 .x2, .ADDI .x2 .x23 (BitVec.ofNat 12 r)]

def writeFirstN (r : Nat) : List Instr :=
  [.LD .x1 .x27 0, .SD .x15 .x1 0, .LD .x1 .x27 8, .SD .x15 .x1 8,
   .LD .x1 .x27 16, .SD .x15 .x1 16, .ADDI .x15 .x15 24,
   .LD .x1 .x27 24,
   .SLL .x2 .x1 .x23, .OR .x24 .x24 .x2, .ADDI .x2 .x23 (BitVec.ofNat 12 r)]

def spillK : List Instr :=
  [.SUB .x3 .x11 .x23, .SD .x22 .x24 0, .SRL .x24 .x1 .x3, .ADDI .x2 .x2 4032, .ADDI .x22 .x22 8]

def tailK : List Instr := .BLTU .x2 .x11 24 :: (spillK ++ [.ADDI .x23 .x2 0])

def fieldK (r : Nat) : List Instr := writeFirstK r ++ tailK
def fieldN (r : Nat) : List Instr := writeFirstN r ++ tailK

theorem fieldK_length (r : Nat) : (fieldK r).length = 20 := rfl
theorem fieldN_length (r : Nat) : (fieldN r).length = 18 := rfl

theorem firstK_ok {s : MachineState} {a y : Nat} (r : Nat) (h : s.getReg .x15 = bv a)
    (hy : s.getReg .x27 = bv y) (aw : Window a) (yw : Readable y) :
    linearOK s (writeFirstK r) := by
  obtain ⟨_,ha,al⟩ := aw
  obtain ⟨hl,yl⟩ := yw
  have r0 := offset8 (i := 0) (x := 0) hy rfl (by omega) yl (by decide)
  have r8 := offset8 (i := 8) (x := 8) hy rfl (by omega) yl (by decide)
  have r16 := offset8 (i := 16) (x := 16) hy rfl (by omega) yl (by decide)
  have r24 := offset8 (i := 24) (x := 24) hy rfl (by omega) yl (by decide)
  have w0 := offset8 (i := 0) (x := 0) h rfl (by omega) al (by decide)
  have w8 := offset8 (i := 8) (x := 8) h rfl (by omega) al (by decide)
  have w16 := offset8 (i := 16) (x := 16) h rfl (by omega) al (by decide)
  simp (disch := decide) only [writeFirstK,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,getReg_setMem,r0,r8,r16,r24,w0,w8,w16,↓reduceIte]
  simp

theorem firstN_ok {s : MachineState} {a y : Nat} (r : Nat) (h : s.getReg .x15 = bv a)
    (hy : s.getReg .x27 = bv y) (aw : Window a) (yw : Readable y) :
    linearOK s (writeFirstN r) := by
  obtain ⟨_,ha,al⟩ := aw
  obtain ⟨hl,yl⟩ := yw
  have r0 := offset8 (i := 0) (x := 0) hy rfl (by omega) yl (by decide)
  have r8 := offset8 (i := 8) (x := 8) hy rfl (by omega) yl (by decide)
  have r16 := offset8 (i := 16) (x := 16) hy rfl (by omega) yl (by decide)
  have r24 := offset8 (i := 24) (x := 24) hy rfl (by omega) yl (by decide)
  have w0 := offset8 (i := 0) (x := 0) h rfl (by omega) al (by decide)
  have w8 := offset8 (i := 8) (x := 8) h rfl (by omega) al (by decide)
  have w16 := offset8 (i := 16) (x := 16) h rfl (by omega) al (by decide)
  simp (disch := decide) only [writeFirstN,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,getReg_setMem,r0,r8,r16,r24,w0,w8,w16,↓reduceIte]
  simp

theorem frameK {s : MachineState} {a : Nat} (r : Nat) (h : s.getReg .x15 = bv a)
    (aw : Window a) : Protect s (seq s (writeFirstK r)) := by
  obtain ⟨lo,ha,al⟩ := aw
  intro p l u
  have ne0 : p ≠ s.getReg .x15 + signExtend12 0 := by
    rw [h,show signExtend12 0 = bv 0 by rfl]
    intro eq; unfold bv at eq; rw [BitVec.ofNat_add_ofNat] at eq
    rw [eq,BitVec.toNat_ofNat,two_pow_64] at u; omega
  have ne8 : p ≠ s.getReg .x15 + signExtend12 8 := by
    rw [h,show signExtend12 8 = bv 8 by rfl]
    intro eq; unfold bv at eq; rw [BitVec.ofNat_add_ofNat] at eq
    rw [eq,BitVec.toNat_ofNat,two_pow_64] at u; omega
  have ne16 : p ≠ s.getReg .x15 + signExtend12 16 := by
    rw [h,show signExtend12 16 = bv 16 by rfl]
    intro eq; unfold bv at eq; rw [BitVec.ofNat_add_ofNat] at eq
    rw [eq,BitVec.toNat_ofNat,two_pow_64] at u; omega
  simp (disch := decide) only [seq,writeFirstK,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
    MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
  simp only [memPC,memReg,memFar _ _ ne16,memFar _ _ ne8,memFar _ _ ne0]

theorem frameN {s : MachineState} {a : Nat} (r : Nat) (h : s.getReg .x15 = bv a)
    (aw : Window a) : Protect s (seq s (writeFirstN r)) := by
  obtain ⟨lo,ha,al⟩ := aw
  intro p l u
  have ne0 : p ≠ s.getReg .x15 + signExtend12 0 := by
    rw [h,show signExtend12 0 = bv 0 by rfl]
    intro eq; unfold bv at eq; rw [BitVec.ofNat_add_ofNat] at eq
    rw [eq,BitVec.toNat_ofNat,two_pow_64] at u; omega
  have ne8 : p ≠ s.getReg .x15 + signExtend12 8 := by
    rw [h,show signExtend12 8 = bv 8 by rfl]
    intro eq; unfold bv at eq; rw [BitVec.ofNat_add_ofNat] at eq
    rw [eq,BitVec.toNat_ofNat,two_pow_64] at u; omega
  have ne16 : p ≠ s.getReg .x15 + signExtend12 16 := by
    rw [h,show signExtend12 16 = bv 16 by rfl]
    intro eq; unfold bv at eq; rw [BitVec.ofNat_add_ofNat] at eq
    rw [eq,BitVec.toNat_ofNat,two_pow_64] at u; omega
  simp (disch := decide) only [seq,writeFirstN,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
    MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
  simp only [memPC,memReg,memFar _ _ ne16,memFar _ _ ne8,memFar _ _ ne0]

theorem firstK {s : MachineState} {a b u y r p : Nat}
    (pc : At p s) (cov : covers p (writeFirstK r) = true) (small : r < 64)
    (c : Cursor a b u s) (hy : s.getReg .x27 = bv y) (aw : Window a) (yw : Readable y) :
    Seg s 13 0 (fun v => At (p+13) v ∧ Stable s v ∧ Cursor (a+24) b u v ∧
      v.getReg .x2 = bv (u+r)) := by
  apply (straight pc cov (firstK_ok r c.fast hy aw yw)).imp
  rintro _ ⟨pt,rfl⟩
  have unused : s.getReg .x23 + signExtend12 (BitVec.ofNat 12 r) = bv (u+r) := by
    rw [c.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have fx : s.getReg .x15 + signExtend12 24 = bv (a+24) := by
    rw [c.fast]; exact BitVec.ofNat_add_ofNat a 24
  exact ⟨pt,⟨frameK r c.fast aw,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨fx,c.slow,c.used⟩,unused⟩

theorem firstN {s : MachineState} {a b u y r p : Nat}
    (pc : At p s) (cov : covers p (writeFirstN r) = true) (small : r < 64)
    (c : Cursor a b u s) (hy : s.getReg .x27 = bv y) (aw : Window a) (yw : Readable y) :
    Seg s 11 0 (fun v => At (p+11) v ∧ Stable s v ∧ Cursor (a+24) b u v ∧
      v.getReg .x2 = bv (u+r)) := by
  apply (straight pc cov (firstN_ok r c.fast hy aw yw)).imp
  rintro _ ⟨pt,rfl⟩
  have unused : s.getReg .x23 + signExtend12 (BitVec.ofNat 12 r) = bv (u+r) := by
    rw [c.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have fx : s.getReg .x15 + signExtend12 24 = bv (a+24) := by
    rw [c.fast]; exact BitVec.ofNat_add_ofNat a 24
  exact ⟨pt,⟨frameN r c.fast aw,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨fx,c.slow,c.used⟩,unused⟩

theorem store_nextK {s : MachineState} {p a b x : Nat} (pc : At p s)
    (code : covers p spillK = true)
    (fa : s.getReg .x15 = bv a) (sl : s.getReg .x22 = bv b)
    (num : s.getReg .x2 = bv x) (ge : 64 ≤ x) (bw : Window b) :
    Seg s 5 0 (fun v => At (p+5) v ∧ Stable s v ∧ v.getReg .x15 = bv a ∧
      v.getReg .x22 = bv (b+8) ∧ v.getReg .x2 = bv (x-64) ∧ v.getReg .x27 = s.getReg .x27) := by
  obtain ⟨lo,hi,al⟩ := bw
  have ok := offset8 (i := 0) (x := 0) sl rfl (by omega) al (by decide)
  have valid : linearOK s spillK := by
    simp (disch := decide) only [spillK,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,ok,↓reduceIte]
    simp
  apply (straight pc code valid).imp
  rintro _ ⟨hp,rfl⟩
  have st : Protect s (s.setMem (s.getReg .x22 + signExtend12 0) (s.getReg .x24)) :=
    store8 (x := 0) sl rfl (by omega) (by omega) _
  have sub : s.getReg .x2 + signExtend12 4032 = bv (x-64) := by
    rw [num]
    conv_lhs => rw [show x=x-64+64 by omega]
    unfold bv
    rw [← BitVec.ofNat_add_ofNat,BitVec.add_assoc,
      show BitVec.ofNat 64 64 + signExtend12 4032 = 0#64 by rfl,BitVec.add_zero]
  have add : s.getReg .x22 + signExtend12 8 = bv (b+8) := by
    rw [sl]; exact BitVec.ofNat_add_ofNat b 8
  exact ⟨hp,⟨st,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,fa,add,sub,rfl⟩

/-- The comparison, optional spill and cursor update. -/
theorem tail_stepK {p a b u r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p tailK = true) (bd : p+7 ≤ 4937)
    (hu : u < 64) (small : r < 64) (c : Cursor a b u s)
    (x2 : s.getReg .x2 = bv (u+r)) (k64 : s.getReg .x11 = 64) (bw : Window b) :
    Seg s (2+5*((u+r)/64)) 0 (fun v => At (p+7) v ∧ Stable s v ∧
      Cursor a (b+8*((u+r)/64)) ((u+r)%64) v ∧ v.getReg .x27 = s.getReg .x27) := by
  obtain ⟨br,code⟩ := covers_at cov
  rw [covers_append] at code
  have last : atWord (p+6) = some (.ADDI .x23 .x2 0) := (covers_at code.2).1
  have iff' : (s.getReg .x2).ult (s.getReg .x11) = true ↔ u+r < 64 := by
    rw [BitVec.ult_iff_toNat_lt,x2,k64]
    change (u+r)%18446744073709551616 < 64 ↔ _
    omega
  by_cases lt : u+r < 64
  · rw [Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt]
    let n := s.setPC (s.pc+signExtend13 24)
    have step : Seg s 1 0 (fun v => v=n) :=
      ord pc br (by simp) (t := n) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,
        execInstrBr,iff',lt,↓reduceIte,n]) rfl (by decide) rfl
    have hp : At (p+6) n := by
      change (s.pc+signExtend13 24).toNat = _
      rw [BitVec.toNat_add,pc,show (signExtend13 24).toNat=24 by decide,two_pow_64]; omega
    refine step.bind (a := 1) (b := 0) ?_
    rintro _ rfl
    apply (finish hp last (a := a) (b := b) (x := u+r) c.fast c.slow x2).imp
    rintro v ⟨pv,hv,cv,key⟩
    have mid : Stable s n := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨pv,mid.trans hv,by simpa using cv,key⟩
  · rw [show (u+r)/64=1 by omega,show (u+r)%64=u+r-64 by omega]
    let n := s.setPC (s.pc+4)
    have step : Seg s 1 0 (fun v => v=n) :=
      ord pc br (by simp) (t := n) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,
        execInstrBr,iff',lt,↓reduceIte,n]) rfl (by decide) rfl
    have hp : At (p+1) n := pc_next pc (by omega)
    refine step.bind (a := 6) (b := 0) ?_
    rintro _ rfl
    refine (store_nextK hp code.1 (a := a) (b := b) (x := u+r) c.fast c.slow x2
      (by omega) bw).bind (a := 1) (b := 0) ?_
    rintro v ⟨pv,hv,fv,sv,xv,key⟩
    apply (finish pv last fv sv xv).imp
    rintro m ⟨pm,hm,cm,key2⟩
    have mid : Stable s n := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨pm,(mid.trans hv).trans hm,cm,key2.trans key⟩

theorem field_stepK {p a b u y r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldK r) = true) (bd : p+20 ≤ 4937)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (c : Cursor a b u s) (hy : s.getReg .x27 = bv y) (aw : Window a) (bw : Window b)
    (yw : Readable y) :
    Seg s (15+5*((u+r)/64)) 0 (fun v => At (p+20) v ∧ Stable s v ∧
      Cursor (a+24) (b+8*((u+r)/64)) ((u+r)%64) v) := by
  rw [fieldK,covers_append] at cov
  rw [show 15+5*((u+r)/64) = 13+(2+5*((u+r)/64)) by omega]
  refine (firstK pc cov.1 small c hy aw yw).bind (a := 2+5*((u+r)/64)) (b := 0) ?_
  rintro t ⟨ht,keep,cur,x⟩
  apply (tail_stepK ht cov.2 (by omega) hu small cur x (keep.x11.trans k64) bw).imp
  rintro v ⟨pv,sv,cv,-⟩
  exact ⟨pv,keep.trans sv,cv⟩

theorem field_stepN {p a b u y r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldN r) = true) (bd : p+18 ≤ 4937)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (c : Cursor a b u s) (hy : s.getReg .x27 = bv y) (aw : Window a) (bw : Window b)
    (yw : Readable y) :
    Seg s (13+5*((u+r)/64)) 0 (fun v => At (p+18) v ∧ Stable s v ∧
      Cursor (a+24) (b+8*((u+r)/64)) ((u+r)%64) v) := by
  rw [fieldN,covers_append] at cov
  rw [show 13+5*((u+r)/64) = 11+(2+5*((u+r)/64)) by omega]
  refine (firstN pc cov.1 small c hy aw yw).bind (a := 2+5*((u+r)/64)) (b := 0) ?_
  rintro t ⟨ht,keep,cur,x⟩
  apply (tail_stepK ht cov.2 (by omega) hu small cur x (keep.x11.trans k64) bw).imp
  rintro v ⟨pv,sv,cv,-⟩
  exact ⟨pv,keep.trans sv,cv⟩

end C19B.Op
