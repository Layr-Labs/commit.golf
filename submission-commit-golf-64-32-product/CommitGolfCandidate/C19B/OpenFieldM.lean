import CommitGolfCandidate.C19B.OpenFieldAB

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! Split-field writers that clear the commitment tag with one `AND` against the
46-bit mask held in `x14`, instead of a shift pair. `fieldM` is the single writer;
`fieldAM`/`fieldBM` are the paired forms (bit count left in `x2`, then back to `x23`). -/

def writeFirstM (d r : Nat) : List Instr :=
  [.LD .x1 .x27 0, .SD .x15 .x1 (BitVec.ofNat 12 d), .LD .x1 .x27 8, .SD .x15 .x1 (BitVec.ofNat 12 (d+8)),
   .LD .x1 .x27 24, .SD .x15 .x1 (BitVec.ofNat 12 (d+16)),
   .LD .x1 .x27 16, .AND .x1 .x1 .x14,
   .SLL .x2 .x1 .x23, .OR .x24 .x24 .x2, .ADDI .x2 .x23 (BitVec.ofNat 12 r)]

def writeFirstBM (d r : Nat) : List Instr :=
  [.LD .x1 .x27 0, .SD .x15 .x1 (BitVec.ofNat 12 d), .LD .x1 .x27 8, .SD .x15 .x1 (BitVec.ofNat 12 (d+8)),
   .LD .x1 .x27 24, .SD .x15 .x1 (BitVec.ofNat 12 (d+16)),
   .LD .x1 .x27 16, .AND .x1 .x1 .x14,
   .SLL .x3 .x1 .x2, .OR .x24 .x24 .x3, .ADDI .x23 .x2 (BitVec.ofNat 12 r)]

def fieldM (d r : Nat) : List Instr := writeFirstM d r ++ tailK
def fieldAM (d r : Nat) : List Instr := writeFirstM d r ++ tailA
def fieldBM (d r : Nat) : List Instr := writeFirstBM d r ++ tailB

theorem fieldM_length (d r : Nat) : (fieldM d r).length = 18 := rfl
theorem fieldAM_length (d r : Nat) : (fieldAM d r).length = 17 := rfl
theorem fieldBM_length (d r : Nat) : (fieldBM d r).length = 17 := rfl

theorem firstM_ok {s : MachineState} {a d y : Nat} (r : Nat) (h : s.getReg .x15 = bv a)
    (hy : s.getReg .x27 = bv y) (aw : Window (a+d)) (dal : d%8=0) (ds : d+24 < 2048) (yw : Readable y) :
    linearOK s (writeFirstM d r) := by
  obtain ⟨hl,yl⟩ := yw
  have r0 := offset8 (i := 0) (x := 0) hy rfl (by omega) yl (by decide)
  have r8 := offset8 (i := 8) (x := 8) hy rfl (by omega) yl (by decide)
  have r16 := offset8 (i := 16) (x := 16) hy rfl (by omega) yl (by decide)
  have r24 := offset8 (i := 24) (x := 24) hy rfl (by omega) yl (by decide)
  have w0 : accessValid (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 d)) 8 = true :=
    fastOk (k := 0) h aw dal ds (by decide) (by decide)
  have w8 := fastOk (k := 8) h aw dal ds (by decide) (by decide)
  have w16 := fastOk (k := 16) h aw dal ds (by decide) (by decide)
  simp (disch := decide) only [writeFirstM,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,getReg_setMem,r0,r8,r16,r24,w0,w8,w16,↓reduceIte]
  simp

theorem firstBM_ok {s : MachineState} {a d y : Nat} (r : Nat) (h : s.getReg .x15 = bv a)
    (hy : s.getReg .x27 = bv y) (aw : Window (a+d)) (dal : d%8=0) (ds : d+24 < 2048) (yw : Readable y) :
    linearOK s (writeFirstBM d r) := by
  obtain ⟨hl,yl⟩ := yw
  have r0 := offset8 (i := 0) (x := 0) hy rfl (by omega) yl (by decide)
  have r8 := offset8 (i := 8) (x := 8) hy rfl (by omega) yl (by decide)
  have r16 := offset8 (i := 16) (x := 16) hy rfl (by omega) yl (by decide)
  have r24 := offset8 (i := 24) (x := 24) hy rfl (by omega) yl (by decide)
  have w0 : accessValid (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 d)) 8 = true :=
    fastOk (k := 0) h aw dal ds (by decide) (by decide)
  have w8 := fastOk (k := 8) h aw dal ds (by decide) (by decide)
  have w16 := fastOk (k := 16) h aw dal ds (by decide) (by decide)
  simp (disch := decide) only [writeFirstBM,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,getReg_setMem,r0,r8,r16,r24,w0,w8,w16,↓reduceIte]
  simp

theorem frameM {s : MachineState} {a d : Nat} (r : Nat) (h : s.getReg .x15 = bv a)
    (aw : Window (a+d)) (ds : d+24 < 2048) : Protect s (seq s (writeFirstM d r)) := by
  intro p _ u
  have ne0 : p ≠ s.getReg .x15 + signExtend12 (BitVec.ofNat 12 d) :=
    fastNe (k := 0) h aw ds (by decide) u
  have ne8 := fastNe (k := 8) h aw ds (by decide) u
  have ne16 := fastNe (k := 16) h aw ds (by decide) u
  simp (disch := decide) only [seq,writeFirstM,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
    MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
  simp only [memPC,memReg,memFar _ _ ne16,memFar _ _ ne8,memFar _ _ ne0]

theorem frameBM {s : MachineState} {a d : Nat} (r : Nat) (h : s.getReg .x15 = bv a)
    (aw : Window (a+d)) (ds : d+24 < 2048) : Protect s (seq s (writeFirstBM d r)) := by
  intro p _ u
  have ne0 : p ≠ s.getReg .x15 + signExtend12 (BitVec.ofNat 12 d) :=
    fastNe (k := 0) h aw ds (by decide) u
  have ne8 := fastNe (k := 8) h aw ds (by decide) u
  have ne16 := fastNe (k := 16) h aw ds (by decide) u
  simp (disch := decide) only [seq,writeFirstBM,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
    MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
  simp only [memPC,memReg,memFar _ _ ne16,memFar _ _ ne8,memFar _ _ ne0]

theorem firstM {s : MachineState} {a d b u y r p : Nat}
    (pc : At p s) (cov : covers p (writeFirstM d r) = true) (small : r < 64)
    (c : Cursor a b u s) (hy : s.getReg .x27 = bv y) (aw : Window (a+d)) (dal : d%8=0) (ds : d+24 < 2048) (yw : Readable y) :
    Seg s 11 0 (fun v => At (p+11) v ∧ Stable s v ∧ Cursor a b u v ∧
      v.getReg .x2 = bv (u+r)) := by
  apply (straight pc cov (firstM_ok r c.fast hy aw dal ds yw)).imp
  rintro _ ⟨pt,rfl⟩
  have unused : s.getReg .x23 + signExtend12 (BitVec.ofNat 12 r) = bv (u+r) := by
    rw [c.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  exact ⟨pt,⟨frameM r c.fast aw ds,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨c.fast,c.slow,c.used⟩,unused⟩

theorem firstBM {s : MachineState} {a d b u y r p : Nat}
    (pc : At p s) (cov : covers p (writeFirstBM d r) = true) (small : r < 64)
    (c : CursorX a b u s) (hy : s.getReg .x27 = bv y) (aw : Window (a+d)) (dal : d%8=0) (ds : d+24 < 2048) (yw : Readable y) :
    Seg s 11 0 (fun v => At (p+11) v ∧ Stable s v ∧ CursorX a b u v ∧
      v.getReg .x23 = bv (u+r)) := by
  apply (straight pc cov (firstBM_ok r c.fast hy aw dal ds yw)).imp
  rintro _ ⟨pt,rfl⟩
  have unused : s.getReg .x2 + signExtend12 (BitVec.ofNat 12 r) = bv (u+r) := by
    rw [c.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  exact ⟨pt,⟨frameBM r c.fast aw ds,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨c.fast,c.slow,c.used⟩,unused⟩

theorem field_stepM {p a d b u y r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldM d r) = true) (bd : p+18 ≤ 4937)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (c : Cursor a b u s) (hy : s.getReg .x27 = bv y) (aw : Window (a+d)) (dal : d%8=0) (ds : d+24 < 2048) (bw : Window b)
    (yw : Readable y) :
    Seg s (13+5*((u+r)/64)) 0 (fun v => At (p+18) v ∧ Stable s v ∧
      Cursor a (b+8*((u+r)/64)) ((u+r)%64) v) := by
  rw [fieldM,covers_append] at cov
  rw [show 13+5*((u+r)/64) = 11+(2+5*((u+r)/64)) by omega]
  refine (firstM pc cov.1 small c hy aw dal ds yw).bind (a := 2+5*((u+r)/64)) (b := 0) ?_
  rintro t ⟨ht,keep,cur,x⟩
  apply (tail_stepK ht cov.2 (by omega) hu small cur x (keep.x11.trans k64) bw).imp
  rintro v ⟨pv,sv,cv⟩
  exact ⟨pv,keep.trans sv,cv⟩

theorem field_stepAM {p a d b u y r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldAM d r) = true) (bd : p+17 ≤ 4937)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (c : Cursor a b u s) (hy : s.getReg .x27 = bv y) (aw : Window (a+d)) (dal : d%8=0) (ds : d+24 < 2048) (bw : Window b)
    (yw : Readable y) :
    Seg s (12+5*((u+r)/64)) 0 (fun v => At (p+17) v ∧ Stable s v ∧
      CursorX a (b+8*((u+r)/64)) ((u+r)%64) v) := by
  rw [fieldAM,covers_append] at cov
  rw [show 12+5*((u+r)/64) = 11+(1+5*((u+r)/64)) by omega]
  refine (firstM pc cov.1 small c hy aw dal ds yw).bind (a := 1+5*((u+r)/64)) (b := 0) ?_
  rintro t ⟨ht,keep,cur,x⟩
  apply (tail_stepA ht cov.2 (by omega) hu small cur x (keep.x11.trans k64) bw).imp
  rintro v ⟨pv,sv,cv⟩
  exact ⟨pv,keep.trans sv,cv⟩

theorem field_stepBM {p a d b u y r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldBM d r) = true) (bd : p+17 ≤ 4937)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (c : CursorX a b u s) (hy : s.getReg .x27 = bv y) (aw : Window (a+d)) (dal : d%8=0) (ds : d+24 < 2048) (bw : Window b)
    (yw : Readable y) :
    Seg s (12+5*((u+r)/64)) 0 (fun v => At (p+17) v ∧ Stable s v ∧
      Cursor a (b+8*((u+r)/64)) ((u+r)%64) v) := by
  rw [fieldBM,covers_append] at cov
  rw [show 12+5*((u+r)/64) = 11+(1+5*((u+r)/64)) by omega]
  refine (firstBM pc cov.1 small c hy aw dal ds yw).bind (a := 1+5*((u+r)/64)) (b := 0) ?_
  rintro t ⟨ht,keep,cur,x⟩
  apply (tail_stepB ht cov.2 (by omega) hu small cur x (keep.x11.trans k64) bw).imp
  rintro v ⟨pv,sv,cv⟩
  exact ⟨pv,keep.trans sv,cv⟩

/-! `fieldMZ` is the last single writer without the closing `mv x23,x2`: it compares the old
count against `x7 = 64 - r`, spills with a shift of `-u` (mod 64) and lowering the count by 64,
and both paths end in `addi x23,x23,r`. -/
def writeFirstMZ (d : Nat) : List Instr :=
  [.LD .x1 .x27 0, .SD .x15 .x1 (BitVec.ofNat 12 d), .LD .x1 .x27 8, .SD .x15 .x1 (BitVec.ofNat 12 (d+8)),
   .LD .x1 .x27 24, .SD .x15 .x1 (BitVec.ofNat 12 (d+16)),
   .LD .x1 .x27 16, .AND .x1 .x1 .x14,
   .SLL .x2 .x1 .x23, .OR .x24 .x24 .x2]
def spillZ : List Instr :=
  [.SUB .x3 .x0 .x23, .SD .x22 .x24 0, .SRL .x24 .x1 .x3, .ADDI .x23 .x23 4032, .ADDI .x22 .x22 8]
def fieldMZ (d r : Nat) : List Instr :=
  writeFirstMZ d ++ (.BLTU .x23 .x7 24 :: (spillZ ++ [.ADDI .x23 .x23 (BitVec.ofNat 12 r)]))

theorem fieldMZ_length (d r : Nat) : (fieldMZ d r).length = 17 := rfl

theorem firstMZ_ok {s : MachineState} {a d y : Nat} (h : s.getReg .x15 = bv a)
    (hy : s.getReg .x27 = bv y) (aw : Window (a+d)) (dal : d%8=0) (ds : d+24 < 2048) (yw : Readable y) :
    linearOK s (writeFirstMZ d) := by
  obtain ⟨hl,yl⟩ := yw
  have r0 := offset8 (i := 0) (x := 0) hy rfl (by omega) yl (by decide)
  have r8 := offset8 (i := 8) (x := 8) hy rfl (by omega) yl (by decide)
  have r16 := offset8 (i := 16) (x := 16) hy rfl (by omega) yl (by decide)
  have r24 := offset8 (i := 24) (x := 24) hy rfl (by omega) yl (by decide)
  have w0 : accessValid (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 d)) 8 = true :=
    fastOk (k := 0) h aw dal ds (by decide) (by decide)
  have w8 := fastOk (k := 8) h aw dal ds (by decide) (by decide)
  have w16 := fastOk (k := 16) h aw dal ds (by decide) (by decide)
  simp (disch := decide) only [writeFirstMZ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,getReg_setMem,r0,r8,r16,r24,w0,w8,w16,↓reduceIte]
  simp

theorem frameMZ {s : MachineState} {a d : Nat} (h : s.getReg .x15 = bv a)
    (aw : Window (a+d)) (ds : d+24 < 2048) : Protect s (seq s (writeFirstMZ d)) := by
  intro p _ u
  have ne0 : p ≠ s.getReg .x15 + signExtend12 (BitVec.ofNat 12 d) :=
    fastNe (k := 0) h aw ds (by decide) u
  have ne8 := fastNe (k := 8) h aw ds (by decide) u
  have ne16 := fastNe (k := 16) h aw ds (by decide) u
  simp (disch := decide) only [seq,writeFirstMZ,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
    MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
  simp only [memPC,memReg,memFar _ _ ne16,memFar _ _ ne8,memFar _ _ ne0]

theorem firstMZ {s : MachineState} {a d b u y p : Nat}
    (pc : At p s) (cov : covers p (writeFirstMZ d) = true)
    (c : Cursor a b u s) (hy : s.getReg .x27 = bv y) (aw : Window (a+d)) (dal : d%8=0) (ds : d+24 < 2048) (yw : Readable y) :
    Seg s 10 0 (fun v => At (p+10) v ∧ Stable s v ∧ Cursor a b u v ∧ v.getReg .x7 = s.getReg .x7) := by
  apply (straight pc cov (firstMZ_ok c.fast hy aw dal ds yw)).imp
  rintro _ ⟨pt,rfl⟩
  exact ⟨pt,⟨frameMZ c.fast aw ds,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨c.fast,c.slow,c.used⟩,rfl⟩

theorem endZ {s : MachineState} {p x r : Nat} (pc : At p s)
    (op : atWord p = some (.ADDI .x23 .x23 (BitVec.ofNat 12 r))) (hx : s.getReg .x23 = bv x) (small : r < 64) :
    Seg s 1 0 (fun v => At (p+1) v ∧ Stable s v ∧ v.getReg .x15 = s.getReg .x15 ∧
      v.getReg .x22 = s.getReg .x22 ∧ v.getReg .x23 = bv x + bv r) := by
  have lt : p < 10819 := by by_contra h; simp [atWord,h] at op
  apply (ord (c := 1) pc op (by simp) (t := execInstrBr s (.ADDI .x23 .x23 (BitVec.ofNat 12 r))) rfl rfl le_rfl rfl).imp
  rintro _ rfl
  refine ⟨pc_next pc (by omega),⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    rfl,rfl,?_⟩
  change s.getReg .x23 + signExtend12 (BitVec.ofNat 12 r) = _
  rw [hx,smallOff (by omega)]

theorem spillZ_run {s : MachineState} {p a b u : Nat} (pc : At p s) (code : covers p spillZ = true)
    (c : Cursor a b u s) (bw : Window b) :
    Seg s 5 0 (fun w => At (p+5) w ∧ Stable s w ∧ w.getReg .x15 = bv a ∧
      w.getReg .x22 = bv (b+8) ∧ w.getReg .x23 = bv u + signExtend12 4032) := by
  obtain ⟨lo,hi,al'⟩ := bw
  have ok2 := offset8 (i := 0) (x := 0) c.slow rfl (by omega) al' (by decide)
  have valid : linearOK s spillZ := by
    simp (disch := decide) only [spillZ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,ok2,↓reduceIte]
    simp
  apply (straight pc code valid).imp
  rintro _ ⟨pw,rfl⟩
  have st : Protect s (s.setMem (s.getReg .x22 + signExtend12 0) (s.getReg .x24)) :=
    store8 (x := 0) c.slow rfl (by omega) (by omega) _
  have sub : s.getReg .x23 + signExtend12 4032 = bv u + signExtend12 4032 := by rw [c.used]
  have add : s.getReg .x22 + signExtend12 8 = bv (b+8) := by
    rw [c.slow]; exact BitVec.ofNat_add_ofNat b 8
  exact ⟨pw,⟨st,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,c.fast,add,sub⟩

theorem tail_stepZ {p a b u r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (.BLTU .x23 .x7 24 :: (spillZ ++ [.ADDI .x23 .x23 (BitVec.ofNat 12 r)])) = true)
    (bd : p+7 ≤ 4937) (hu : u < 64) (small : r < 64) (c : Cursor a b u s)
    (k7 : s.getReg .x7 = bv (64-r)) (bw : Window b) :
    Seg s (2+5*((u+r)/64)) 0 (fun v => At (p+7) v ∧ Stable s v ∧
      Cursor a (b+8*((u+r)/64)) ((u+r)%64) v) := by
  obtain ⟨br,code⟩ := covers_at cov
  rw [covers_append] at code
  have last : atWord (p+1+5) = some (.ADDI .x23 .x23 (BitVec.ofNat 12 r)) := (covers_at code.2).1
  have iff' : (s.getReg .x23).ult (s.getReg .x7) = true ↔ u+r < 64 := by
    rw [BitVec.ult_iff_toNat_lt,c.used,k7]
    change u%18446744073709551616 < (64-r)%18446744073709551616 ↔ _
    rw [Nat.mod_eq_of_lt (show u < 18446744073709551616 by omega),
      Nat.mod_eq_of_lt (show 64-r < 18446744073709551616 by omega)]
    omega
  by_cases lt : u+r < 64
  · rw [Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt]
    let n := s.setPC (s.pc+signExtend13 24)
    have step : Seg s 1 0 (fun v => v=n) :=
      ord pc br (by simp) (t := n) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,
        execInstrBr,iff',lt,↓reduceIte,n]) rfl (by decide) rfl
    have hp : At (p+1+5) n := by
      change (s.pc+signExtend13 24).toNat = _
      rw [BitVec.toNat_add,pc,show (signExtend13 24).toNat=24 by decide,two_pow_64]; omega
    refine step.bind (a := 1) (b := 0) ?_
    rintro _ rfl
    apply (endZ hp last (x := u) c.used small).imp
    rintro v ⟨pv,hv,fv,sv,uv⟩
    have mid : Stable s n := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    refine ⟨by simpa [Nat.add_assoc] using pv,mid.trans hv,⟨fv.trans c.fast,by simpa using sv.trans c.slow,?_⟩⟩
    rw [uv]; exact BitVec.ofNat_add_ofNat _ _
  · rw [show (u+r)/64=1 by omega,show (u+r)%64=u+r-64 by omega]
    let n := s.setPC (s.pc+4)
    have step : Seg s 1 0 (fun v => v=n) :=
      ord pc br (by simp) (t := n) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,
        execInstrBr,iff',lt,↓reduceIte,n]) rfl (by decide) rfl
    have hp : At (p+1) n := pc_next pc (by omega)
    refine step.bind (a := 6) (b := 0) ?_
    rintro _ rfl
    have cn : Cursor a b u n := ⟨c.fast,c.slow,c.used⟩
    refine (spillZ_run hp code.1 cn bw).bind (a := 1) (b := 0) ?_
    rintro w ⟨pw,hw,fw,sw,xw⟩
    have xw' : w.getReg .x23 = bv (u+(2^64-64)) := by
      rw [xw,show signExtend12 4032 = bv (2^64-64) by decide]; exact BitVec.ofNat_add_ofNat _ _
    apply (endZ (by simpa using pw) last xw' small).imp
    rintro m ⟨pm,hm,fm,sm,um⟩
    have mid : Stable s n := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    refine ⟨by simpa [Nat.add_assoc] using pm,(mid.trans hw).trans hm,⟨fm.trans fw,by simpa using sm.trans sw,?_⟩⟩
    rw [um]
    unfold bv
    rw [BitVec.ofNat_add_ofNat,show u+(2^64-64)+r = (u+r-64)+2^64 by omega]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    exact Nat.add_mod_right _ _

theorem field_stepMZ {p a d b u y r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldMZ d r) = true) (bd : p+17 ≤ 4937)
    (hu : u < 64) (small : r < 64) (k7 : s.getReg .x7 = bv (64-r))
    (c : Cursor a b u s) (hy : s.getReg .x27 = bv y) (aw : Window (a+d)) (dal : d%8=0) (ds : d+24 < 2048) (bw : Window b)
    (yw : Readable y) :
    Seg s (12+5*((u+r)/64)) 0 (fun v => At (p+17) v ∧ Stable s v ∧
      Cursor a (b+8*((u+r)/64)) ((u+r)%64) v) := by
  rw [fieldMZ,covers_append] at cov
  rw [show 12+5*((u+r)/64) = 10+(2+5*((u+r)/64)) by omega]
  refine (firstMZ pc cov.1 c hy aw dal ds yw).bind (a := 2+5*((u+r)/64)) (b := 0) ?_
  rintro t ⟨ht,keep,cur,x7⟩
  apply (tail_stepZ ht cov.2 (by omega) hu small cur (x7.trans k7) bw).imp
  rintro v ⟨pv,sv,cv⟩
  exact ⟨by simpa [Nat.add_assoc] using pv,keep.trans sv,cv⟩

/-- The direct-to-proof writer: the compression answer is written at the field
address itself, so its three stored words already sit in place except for the
swap of the second and fourth words. A jump skips three dead padding words so
all later addresses remain unchanged. -/
def coreBT (r : Nat) : List Instr :=
  [.LD .x1 .x12 16, .LD .x3 .x12 24, .SD .x12 .x3 16, .AND .x1 .x1 .x14,
   .SLL .x3 .x1 .x2, .OR .x24 .x24 .x3, .ADDI .x23 .x2 (BitVec.ofNat 12 r)]

def skipBT : List Instr :=
  [.JAL .x0 16, .ADDI .x0 .x0 0, .ADDI .x0 .x0 0, .ADDI .x0 .x0 0]

def writeFirstBT (d r : Nat) : List Instr := coreBT r ++ skipBT

def fieldBT (d r : Nat) : List Instr := writeFirstBT d r ++ tailB

theorem fieldBT_length (d r : Nat) : (fieldBT d r).length = 17 := rfl

theorem coreBT_ok {s : MachineState} {A : Nat} (r : Nat)
    (dst : s.getReg .x12 = bv A) (aw : Window A) :
    linearOK s (coreBT r) := by
  obtain ⟨_, hi, al⟩ := aw
  have r16 := offset8 (i := 16) (x := 16) dst rfl (by omega) al (by decide)
  have r24 := offset8 (i := 24) (x := 24) dst rfl (by omega) al (by decide)
  simp (disch := decide) only [coreBT,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,getReg_setMem,r16,r24,↓reduceIte]
  simp

theorem frameCoreBT {s : MachineState} {A : Nat} (r : Nat)
    (dst : s.getReg .x12 = bv A) (aw : Window A) :
    Protect s (seq s (coreBT r)) := by
  intro p lo hi
  have hlo : 34359738368 ≤ A := aw.1
  have hhi : A + 40 ≤ 68719476736 := aw.2.1
  have add16 : bv A + signExtend12 (BitVec.ofNat 12 16) = bv (A+16) := by
    rw [smallOff (by decide)]; exact BitVec.ofNat_add_ofNat _ _
  have ne : p ≠ s.getReg .x12 + signExtend12 (BitVec.ofNat 12 16) := by
    intro e
    rw [dst,add16] at e
    have h := congrArg BitVec.toNat e
    simp only [bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : A+16 < 2^64)] at h
    omega
  simp (disch := decide) only [seq,coreBT,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
    MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
  exact memFar _ _ ne

theorem firstBT {s : MachineState} {a d b u r p : Nat}
    (pc : At p s) (cov : covers p (writeFirstBT d r) = true) (small : r < 64)
    (c : CursorX a b u s) (dst : s.getReg .x12 = bv (a+d)) (aw : Window (a+d)) :
    Seg s 8 0 (fun v => At (p+11) v ∧ Stable s v ∧ CursorX a b u v ∧
      v.getReg .x23 = bv (u+r)) := by
  rw [writeFirstBT,covers_append] at cov
  obtain ⟨opJal,_⟩ := covers_at cov.2
  rw [show (coreBT r).length = 7 from rfl] at opJal
  have hp7 : p+7 < 10819 := by by_contra h; simp [atWord,h] at opJal
  have dest : tgt (p+7) (signExtend21 16).toNat = some (p+11) := by
    unfold tgt
    have hmod : (4096 + 4 * (p+7) + 16) % 18446744073709551616 = 4096 + 4 * (p+11) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [show (signExtend21 16).toNat = 16 by decide,hmod]
    rw [ite_eq_left (by constructor <;> omega)]
    congr 1; omega
  have unused : s.getReg .x2 + signExtend12 (BitVec.ofNat 12 r) = bv (u+r) := by
    rw [c.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have stU : Stable s (seq s (coreBT r)) :=
    ⟨frameCoreBT r dst aw,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have curU : CursorX a b u (seq s (coreBT r)) := ⟨c.fast,c.slow,c.used⟩
  have x23U : (seq s (coreBT r)).getReg .x23 = bv (u+r) := unused
  have coreSeg := straight pc cov.1 (coreBT_ok r dst aw)
  rw [show (coreBT r).length = 7 by rfl] at coreSeg
  refine coreSeg.bind (a := 1) (b := 0) ?_
  rintro _ ⟨pu0,rfl⟩
  let u0 := seq s (coreBT r)
  let z := u0.pc + signExtend21 16
  let w := u0.setPC z
  have pu0' : At (p+7) u0 := pu0
  have jseg : Seg u0 1 0 (fun v => At (p+11) v ∧ v = w) := by
    apply ord (s := u0) (i := .JAL .x0 16) pu0' opJal (by simp)
      (t := execInstrBr u0 (.JAL .x0 16)) rfl rfl (by exact Nat.le_refl 1)
    exact ⟨pc_branch pu0' (signExtend21 16) rfl dest,rfl⟩
  refine jseg.bind (a := 0) (b := 0) ?_
  rintro v ⟨pv,hv⟩
  subst v
  apply Seg.refl
  have stV : Stable s w :=
    ⟨fun a lo hi => stU.frame a lo hi,
     MachineState.getReg_setPC.trans stU.x5,
     MachineState.getReg_setPC.trans stU.x9,
     MachineState.getReg_setPC.trans stU.x11,
     MachineState.getReg_setPC.trans stU.x12,
     MachineState.getReg_setPC.trans stU.x13,
     MachineState.getReg_setPC.trans stU.x14,
     MachineState.getReg_setPC.trans stU.x16,
     MachineState.getReg_setPC.trans stU.x17,
     MachineState.getReg_setPC.trans stU.x18,
     MachineState.getReg_setPC.trans stU.x19,
     MachineState.getReg_setPC.trans stU.x20,
     MachineState.getReg_setPC.trans stU.x21,
     MachineState.getReg_setPC.trans stU.x25,
     MachineState.getReg_setPC.trans stU.x26,
     MachineState.getReg_setPC.trans stU.x28,
     by dsimp only [Hi,w,u0]; simp only [MachineState.getReg_setPC]; exact stU.hi⟩
  have curV : CursorX a b u w :=
    ⟨MachineState.getReg_setPC.trans curU.fast,
     MachineState.getReg_setPC.trans curU.slow,
     MachineState.getReg_setPC.trans curU.used⟩
  have x23V : w.getReg .x23 = bv (u+r) := MachineState.getReg_setPC.trans x23U
  exact ⟨pv,stV,curV,x23V⟩

theorem field_stepBT {p a d b u r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldBT d r) = true) (bd : p+17 ≤ 4937)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (c : CursorX a b u s) (dst : s.getReg .x12 = bv (a+d)) (aw : Window (a+d)) (bw : Window b) :
    Seg s (9+5*((u+r)/64)) 0 (fun v => At (p+17) v ∧ Stable s v ∧
      Cursor a (b+8*((u+r)/64)) ((u+r)%64) v) := by
  rw [fieldBT,covers_append] at cov
  have covTail : covers (p+11) tailB = true := by
    simpa only [writeFirstBT,coreBT,skipBT,List.append_assoc,List.length_append,List.length_cons,
      List.length_nil] using cov.2
  rw [show 9+5*((u+r)/64) = 8+(1+5*((u+r)/64)) by omega]
  refine (firstBT pc cov.1 small c dst aw).bind (a := 1+5*((u+r)/64)) (b := 0) ?_
  rintro t ⟨ht,keep,cur,x⟩
  apply (tail_stepB ht covTail (by omega) hu small cur x (keep.x11.trans k64) bw).imp
  rintro v ⟨pv,sv,cv⟩
  exact ⟨pv,keep.trans sv,cv⟩

end C19B.Op
