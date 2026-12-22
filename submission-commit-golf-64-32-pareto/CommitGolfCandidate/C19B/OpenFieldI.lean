import CommitGolfCandidate.C19B.OpenFieldM

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! Frontier field writers that advance the bit count in `x23` in place. The spill
shift amount `64-u` is recovered as `(64+r) - (u+r)` from a constant register `c`
holding `64+r`, so no closing copy into `x23` is needed. -/

def writeFirstMI (d r : Nat) : List Instr :=
  [.LD .x1 .x27 0, .SD .x15 .x1 (BitVec.ofNat 12 d), .LD .x1 .x27 8, .SD .x15 .x1 (BitVec.ofNat 12 (d+8)),
   .LD .x1 .x27 16, .SD .x15 .x1 (BitVec.ofNat 12 (d+16)),
   .LD .x1 .x27 24, .AND .x1 .x1 .x14,
   .SLL .x2 .x1 .x23, .OR .x24 .x24 .x2, .ADDI .x23 .x23 (BitVec.ofNat 12 r)]

def writeFirstNI (r : Nat) : List Instr :=
  [.LD .x1 .x27 0, .SD .x15 .x1 0, .LD .x1 .x27 8, .SD .x15 .x1 8,
   .LD .x1 .x27 16, .SD .x15 .x1 16, .ADDI .x15 .x15 24,
   .LD .x1 .x27 24,
   .SLL .x2 .x1 .x23, .OR .x24 .x24 .x2, .ADDI .x23 .x23 (BitVec.ofNat 12 r)]

def spillI (c : Reg) : List Instr :=
  [.SUB .x3 c .x23, .SD .x22 .x24 0, .SRL .x24 .x1 .x3, .ADDI .x23 .x23 4032, .ADDI .x22 .x22 8]

def tailI (c : Reg) : List Instr := .BLTU .x23 .x11 24 :: spillI c

def fieldMI (d r : Nat) (c : Reg) : List Instr := writeFirstMI d r ++ tailI c
def fieldNI (r : Nat) (c : Reg) : List Instr := writeFirstNI r ++ tailI c

theorem fieldMI_length (d r : Nat) (c : Reg) : (fieldMI d r c).length = 17 := rfl
theorem fieldNI_length (r : Nat) (c : Reg) : (fieldNI r c).length = 17 := rfl

theorem firstMI_ok {s : MachineState} {a d y : Nat} (r : Nat) (h : s.getReg .x15 = bv a)
    (hy : s.getReg .x27 = bv y) (aw : Window (a+d)) (dal : d%8=0) (ds : d+24 < 2048) (yw : Readable y) :
    linearOK s (writeFirstMI d r) := by
  obtain ⟨hl,yl⟩ := yw
  have r0 := offset8 (i := 0) (x := 0) hy rfl (by omega) yl (by decide)
  have r8 := offset8 (i := 8) (x := 8) hy rfl (by omega) yl (by decide)
  have r16 := offset8 (i := 16) (x := 16) hy rfl (by omega) yl (by decide)
  have r24 := offset8 (i := 24) (x := 24) hy rfl (by omega) yl (by decide)
  have w0 : accessValid (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 d)) 8 = true :=
    fastOk (k := 0) h aw dal ds (by decide) (by decide)
  have w8 := fastOk (k := 8) h aw dal ds (by decide) (by decide)
  have w16 := fastOk (k := 16) h aw dal ds (by decide) (by decide)
  simp (disch := decide) only [writeFirstMI,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,getReg_setMem,r0,r8,r16,r24,w0,w8,w16,↓reduceIte]
  simp

theorem frameMI {s : MachineState} {a d : Nat} (r : Nat) (h : s.getReg .x15 = bv a)
    (aw : Window (a+d)) (ds : d+24 < 2048) : Protect s (seq s (writeFirstMI d r)) := by
  intro p _ u
  have ne0 : p ≠ s.getReg .x15 + signExtend12 (BitVec.ofNat 12 d) :=
    fastNe (k := 0) h aw ds (by decide) u
  have ne8 := fastNe (k := 8) h aw ds (by decide) u
  have ne16 := fastNe (k := 16) h aw ds (by decide) u
  simp (disch := decide) only [seq,writeFirstMI,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
    MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
  simp only [memPC,memReg,memFar _ _ ne16,memFar _ _ ne8,memFar _ _ ne0]

theorem firstNI_ok {s : MachineState} {a y : Nat} (r : Nat) (h : s.getReg .x15 = bv a)
    (hy : s.getReg .x27 = bv y) (aw : Window a) (yw : Readable y) :
    linearOK s (writeFirstNI r) := by
  obtain ⟨_,ha,al⟩ := aw
  obtain ⟨hl,yl⟩ := yw
  have r0 := offset8 (i := 0) (x := 0) hy rfl (by omega) yl (by decide)
  have r8 := offset8 (i := 8) (x := 8) hy rfl (by omega) yl (by decide)
  have r16 := offset8 (i := 16) (x := 16) hy rfl (by omega) yl (by decide)
  have r24 := offset8 (i := 24) (x := 24) hy rfl (by omega) yl (by decide)
  have w0 := offset8 (i := 0) (x := 0) h rfl (by omega) al (by decide)
  have w8 := offset8 (i := 8) (x := 8) h rfl (by omega) al (by decide)
  have w16 := offset8 (i := 16) (x := 16) h rfl (by omega) al (by decide)
  simp (disch := decide) only [writeFirstNI,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,getReg_setMem,r0,r8,r16,r24,w0,w8,w16,↓reduceIte]
  simp

theorem frameNI {s : MachineState} {a : Nat} (r : Nat) (h : s.getReg .x15 = bv a)
    (aw : Window a) : Protect s (seq s (writeFirstNI r)) := by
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
  simp (disch := decide) only [seq,writeFirstNI,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
    MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
  simp only [memPC,memReg,memFar _ _ ne16,memFar _ _ ne8,memFar _ _ ne0]

theorem firstMI {s : MachineState} {a d b u y r p : Nat}
    (pc : At p s) (cov : covers p (writeFirstMI d r) = true) (small : r < 64)
    (c : Cursor a b u s) (hy : s.getReg .x27 = bv y) (aw : Window (a+d)) (dal : d%8=0) (ds : d+24 < 2048) (yw : Readable y) :
    Seg s 11 0 (fun v => At (p+11) v ∧ Stable s v ∧ Cursor a b (u+r) v) := by
  apply (straight pc cov (firstMI_ok r c.fast hy aw dal ds yw)).imp
  rintro _ ⟨pt,rfl⟩
  have used : s.getReg .x23 + signExtend12 (BitVec.ofNat 12 r) = bv (u+r) := by
    rw [c.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  exact ⟨pt,⟨frameMI r c.fast aw ds,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨c.fast,c.slow,used⟩⟩

theorem firstNI {s : MachineState} {a b u y r p : Nat}
    (pc : At p s) (cov : covers p (writeFirstNI r) = true) (small : r < 64)
    (c : Cursor a b u s) (hy : s.getReg .x27 = bv y) (aw : Window a) (yw : Readable y) :
    Seg s 11 0 (fun v => At (p+11) v ∧ Stable s v ∧ Cursor (a+24) b (u+r) v) := by
  apply (straight pc cov (firstNI_ok r c.fast hy aw yw)).imp
  rintro _ ⟨pt,rfl⟩
  have used : s.getReg .x23 + signExtend12 (BitVec.ofNat 12 r) = bv (u+r) := by
    rw [c.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have fx : s.getReg .x15 + signExtend12 24 = bv (a+24) := by
    rw [c.fast]; exact BitVec.ofNat_add_ofNat a 24
  exact ⟨pt,⟨frameNI r c.fast aw,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨fx,c.slow,used⟩⟩

theorem store_nextI {s : MachineState} {p a b x : Nat} (c : Reg) (pc : At p s)
    (code : covers p (spillI c) = true)
    (fa : s.getReg .x15 = bv a) (sl : s.getReg .x22 = bv b)
    (num : s.getReg .x23 = bv x) (ge : 64 ≤ x) (bw : Window b) :
    Seg s 5 0 (fun v => At (p+5) v ∧ Stable s v ∧ Cursor a (b+8) (x-64) v) := by
  obtain ⟨lo,hi,al⟩ := bw
  have ok := offset8 (i := 0) (x := 0) sl rfl (by omega) al (by decide)
  have valid : linearOK s (spillI c) := by
    simp (disch := decide) only [spillI,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,ok,↓reduceIte]
    simp
  apply (straight pc code valid).imp
  rintro _ ⟨hp,rfl⟩
  have st : Protect s (s.setMem (s.getReg .x22 + signExtend12 0) (s.getReg .x24)) :=
    store8 (x := 0) sl rfl (by omega) (by omega) _
  have sub : s.getReg .x23 + signExtend12 4032 = bv (x-64) := by
    rw [num]
    conv_lhs => rw [show x=x-64+64 by omega]
    unfold bv
    rw [← BitVec.ofNat_add_ofNat,BitVec.add_assoc,
      show BitVec.ofNat 64 64 + signExtend12 4032 = 0#64 by rfl,BitVec.add_zero]
  have add : s.getReg .x22 + signExtend12 8 = bv (b+8) := by
    rw [sl]; exact BitVec.ofNat_add_ofNat b 8
  exact ⟨hp,⟨st,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨fa,add,sub⟩⟩

/-- The comparison and the optional spill, on the already advanced bit count `x`. -/
theorem tail_stepI {p a b x : Nat} {s : MachineState} (c : Reg)
    (pc : At p s) (cov : covers p (tailI c) = true) (bd : p+6 ≤ 4937)
    (hx : x < 128) (cur : Cursor a b x s) (k64 : s.getReg .x11 = 64) (bw : Window b) :
    Seg s (1+5*(x/64)) 0 (fun v => At (p+6) v ∧ Stable s v ∧
      Cursor a (b+8*(x/64)) (x%64) v) := by
  obtain ⟨br,code⟩ := covers_at cov
  have iff' : (s.getReg .x23).ult (s.getReg .x11) = true ↔ x < 64 := by
    rw [BitVec.ult_iff_toNat_lt,cur.used,k64]
    change x%18446744073709551616 < 64 ↔ _
    omega
  have mid (w : Word) : Stable s (s.setPC w) := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  by_cases lt : x < 64
  · rw [Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt]
    let n := s.setPC (s.pc+signExtend13 24)
    have hp : At (p+6) n := by
      change (s.pc+signExtend13 24).toNat = _
      rw [BitVec.toNat_add,pc,show (signExtend13 24).toNat=24 by decide,two_pow_64]; omega
    apply ord pc br (by simp) (t := n) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,
        execInstrBr,iff',lt,↓reduceIte,n]) rfl (by decide)
    exact ⟨hp,mid _,⟨cur.fast,cur.slow,cur.used⟩⟩
  · rw [show x/64=1 by omega,show x%64=x-64 by omega]
    let n := s.setPC (s.pc+4)
    have step : Seg s 1 0 (fun v => v=n) :=
      ord pc br (by simp) (t := n) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,
        execInstrBr,iff',lt,↓reduceIte,n]) rfl (by decide) rfl
    have hp : At (p+1) n := pc_next pc (by omega)
    refine step.bind (a := 5) (b := 0) ?_
    rintro _ rfl
    apply (store_nextI c hp code (a := a) (b := b) (x := x) cur.fast cur.slow cur.used
      (by omega) bw).imp
    rintro v ⟨pv,hv,cv⟩
    exact ⟨pv,(mid _).trans hv,cv⟩

theorem field_stepMI {p a d b u y r : Nat} {s : MachineState} (c : Reg)
    (pc : At p s) (cov : covers p (fieldMI d r c) = true) (bd : p+17 ≤ 4937)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (cu : Cursor a b u s) (hy : s.getReg .x27 = bv y) (aw : Window (a+d)) (dal : d%8=0) (ds : d+24 < 2048) (bw : Window b)
    (yw : Readable y) :
    Seg s (12+5*((u+r)/64)) 0 (fun v => At (p+17) v ∧ Stable s v ∧
      Cursor a (b+8*((u+r)/64)) ((u+r)%64) v) := by
  rw [fieldMI,covers_append] at cov
  rw [show 12+5*((u+r)/64) = 11+(1+5*((u+r)/64)) by omega]
  refine (firstMI pc cov.1 small cu hy aw dal ds yw).bind (a := 1+5*((u+r)/64)) (b := 0) ?_
  rintro t ⟨ht,keep,cur⟩
  apply (tail_stepI c ht cov.2 (by omega) (by omega) cur (keep.x11.trans k64) bw).imp
  rintro v ⟨pv,sv,cv⟩
  exact ⟨pv,keep.trans sv,cv⟩

theorem field_stepNI {p a b u y r : Nat} {s : MachineState} (c : Reg)
    (pc : At p s) (cov : covers p (fieldNI r c) = true) (bd : p+17 ≤ 4937)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (cu : Cursor a b u s) (hy : s.getReg .x27 = bv y) (aw : Window a) (bw : Window b)
    (yw : Readable y) :
    Seg s (12+5*((u+r)/64)) 0 (fun v => At (p+17) v ∧ Stable s v ∧
      Cursor (a+24) (b+8*((u+r)/64)) ((u+r)%64) v) := by
  rw [fieldNI,covers_append] at cov
  rw [show 12+5*((u+r)/64) = 11+(1+5*((u+r)/64)) by omega]
  refine (firstNI pc cov.1 small cu hy aw yw).bind (a := 1+5*((u+r)/64)) (b := 0) ?_
  rintro t ⟨ht,keep,cur⟩
  apply (tail_stepI c ht cov.2 (by omega) (by omega) cur (keep.x11.trans k64) bw).imp
  rintro v ⟨pv,sv,cv⟩
  exact ⟨pv,keep.trans sv,cv⟩

end C19B.Op
