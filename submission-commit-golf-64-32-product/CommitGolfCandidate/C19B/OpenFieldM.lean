import CommitGolfCandidate.C19B.OpenFieldAB

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! Split-field writers that clear the commitment tag with one `AND` against the
48-bit mask held in `x14`, instead of a shift pair. `fieldM` is the single writer;
`fieldAM`/`fieldBM` are the paired forms (bit count left in `x2`, then back to `x23`). -/

def writeFirstM (r : Nat) : List Instr :=
  [.LD .x1 .x27 0, .SD .x15 .x1 0, .LD .x1 .x27 8, .SD .x15 .x1 8,
   .LD .x1 .x27 16, .SD .x15 .x1 16, .ADDI .x15 .x15 24,
   .LD .x1 .x27 24, .AND .x1 .x1 .x14,
   .SLL .x2 .x1 .x23, .OR .x24 .x24 .x2, .ADDI .x2 .x23 (BitVec.ofNat 12 r)]

def writeFirstBM (r : Nat) : List Instr :=
  [.LD .x1 .x27 0, .SD .x15 .x1 0, .LD .x1 .x27 8, .SD .x15 .x1 8,
   .LD .x1 .x27 16, .SD .x15 .x1 16, .ADDI .x15 .x15 24,
   .LD .x1 .x27 24, .AND .x1 .x1 .x14,
   .SLL .x3 .x1 .x2, .OR .x24 .x24 .x3, .ADDI .x23 .x2 (BitVec.ofNat 12 r)]

def fieldM (r : Nat) : List Instr := writeFirstM r ++ tailK
def fieldAM (r : Nat) : List Instr := writeFirstM r ++ tailA
def fieldBM (r : Nat) : List Instr := writeFirstBM r ++ tailB

theorem fieldM_length (r : Nat) : (fieldM r).length = 19 := rfl
theorem fieldAM_length (r : Nat) : (fieldAM r).length = 18 := rfl
theorem fieldBM_length (r : Nat) : (fieldBM r).length = 18 := rfl

theorem firstM_ok {s : MachineState} {a y : Nat} (r : Nat) (h : s.getReg .x15 = bv a)
    (hy : s.getReg .x27 = bv y) (aw : Window a) (yw : Readable y) :
    linearOK s (writeFirstM r) := by
  obtain ⟨_,ha,al⟩ := aw
  obtain ⟨hl,yl⟩ := yw
  have r0 := offset8 (i := 0) (x := 0) hy rfl (by omega) yl (by decide)
  have r8 := offset8 (i := 8) (x := 8) hy rfl (by omega) yl (by decide)
  have r16 := offset8 (i := 16) (x := 16) hy rfl (by omega) yl (by decide)
  have r24 := offset8 (i := 24) (x := 24) hy rfl (by omega) yl (by decide)
  have w0 := offset8 (i := 0) (x := 0) h rfl (by omega) al (by decide)
  have w8 := offset8 (i := 8) (x := 8) h rfl (by omega) al (by decide)
  have w16 := offset8 (i := 16) (x := 16) h rfl (by omega) al (by decide)
  simp (disch := decide) only [writeFirstM,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,getReg_setMem,r0,r8,r16,r24,w0,w8,w16,↓reduceIte]
  simp

theorem firstBM_ok {s : MachineState} {a y : Nat} (r : Nat) (h : s.getReg .x15 = bv a)
    (hy : s.getReg .x27 = bv y) (aw : Window a) (yw : Readable y) :
    linearOK s (writeFirstBM r) := by
  obtain ⟨_,ha,al⟩ := aw
  obtain ⟨hl,yl⟩ := yw
  have r0 := offset8 (i := 0) (x := 0) hy rfl (by omega) yl (by decide)
  have r8 := offset8 (i := 8) (x := 8) hy rfl (by omega) yl (by decide)
  have r16 := offset8 (i := 16) (x := 16) hy rfl (by omega) yl (by decide)
  have r24 := offset8 (i := 24) (x := 24) hy rfl (by omega) yl (by decide)
  have w0 := offset8 (i := 0) (x := 0) h rfl (by omega) al (by decide)
  have w8 := offset8 (i := 8) (x := 8) h rfl (by omega) al (by decide)
  have w16 := offset8 (i := 16) (x := 16) h rfl (by omega) al (by decide)
  simp (disch := decide) only [writeFirstBM,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,getReg_setMem,r0,r8,r16,r24,w0,w8,w16,↓reduceIte]
  simp

theorem frameM {s : MachineState} {a : Nat} (r : Nat) (h : s.getReg .x15 = bv a)
    (aw : Window a) : Protect s (seq s (writeFirstM r)) := by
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
  simp (disch := decide) only [seq,writeFirstM,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
    MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
  simp only [memPC,memReg,memFar _ _ ne16,memFar _ _ ne8,memFar _ _ ne0]

theorem frameBM {s : MachineState} {a : Nat} (r : Nat) (h : s.getReg .x15 = bv a)
    (aw : Window a) : Protect s (seq s (writeFirstBM r)) := by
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
  simp (disch := decide) only [seq,writeFirstBM,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
    MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
  simp only [memPC,memReg,memFar _ _ ne16,memFar _ _ ne8,memFar _ _ ne0]

theorem firstM {s : MachineState} {a b u y r p : Nat}
    (pc : At p s) (cov : covers p (writeFirstM r) = true) (small : r < 64)
    (c : Cursor a b u s) (hy : s.getReg .x27 = bv y) (aw : Window a) (yw : Readable y) :
    Seg s 12 0 (fun v => At (p+12) v ∧ Stable s v ∧ Cursor (a+24) b u v ∧
      v.getReg .x2 = bv (u+r)) := by
  apply (straight pc cov (firstM_ok r c.fast hy aw yw)).imp
  rintro _ ⟨pt,rfl⟩
  have unused : s.getReg .x23 + signExtend12 (BitVec.ofNat 12 r) = bv (u+r) := by
    rw [c.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have fx : s.getReg .x15 + signExtend12 24 = bv (a+24) := by
    rw [c.fast]; exact BitVec.ofNat_add_ofNat a 24
  exact ⟨pt,⟨frameM r c.fast aw,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨fx,c.slow,c.used⟩,unused⟩

theorem firstBM {s : MachineState} {a b u y r p : Nat}
    (pc : At p s) (cov : covers p (writeFirstBM r) = true) (small : r < 64)
    (c : CursorX a b u s) (hy : s.getReg .x27 = bv y) (aw : Window a) (yw : Readable y) :
    Seg s 12 0 (fun v => At (p+12) v ∧ Stable s v ∧ CursorX (a+24) b u v ∧
      v.getReg .x23 = bv (u+r)) := by
  apply (straight pc cov (firstBM_ok r c.fast hy aw yw)).imp
  rintro _ ⟨pt,rfl⟩
  have unused : s.getReg .x2 + signExtend12 (BitVec.ofNat 12 r) = bv (u+r) := by
    rw [c.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have fx : s.getReg .x15 + signExtend12 24 = bv (a+24) := by
    rw [c.fast]; exact BitVec.ofNat_add_ofNat a 24
  exact ⟨pt,⟨frameBM r c.fast aw,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨fx,c.slow,c.used⟩,unused⟩

theorem field_stepM {p a b u y r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldM r) = true) (bd : p+19 ≤ 4937)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (c : Cursor a b u s) (hy : s.getReg .x27 = bv y) (aw : Window a) (bw : Window b)
    (yw : Readable y) :
    Seg s (14+5*((u+r)/64)) 0 (fun v => At (p+19) v ∧ Stable s v ∧
      Cursor (a+24) (b+8*((u+r)/64)) ((u+r)%64) v) := by
  rw [fieldM,covers_append] at cov
  rw [show 14+5*((u+r)/64) = 12+(2+5*((u+r)/64)) by omega]
  refine (firstM pc cov.1 small c hy aw yw).bind (a := 2+5*((u+r)/64)) (b := 0) ?_
  rintro t ⟨ht,keep,cur,x⟩
  apply (tail_stepK ht cov.2 (by omega) hu small cur x (keep.x11.trans k64) bw).imp
  rintro v ⟨pv,sv,cv⟩
  exact ⟨pv,keep.trans sv,cv⟩

theorem field_stepAM {p a b u y r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldAM r) = true) (bd : p+18 ≤ 4937)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (c : Cursor a b u s) (hy : s.getReg .x27 = bv y) (aw : Window a) (bw : Window b)
    (yw : Readable y) :
    Seg s (13+5*((u+r)/64)) 0 (fun v => At (p+18) v ∧ Stable s v ∧
      CursorX (a+24) (b+8*((u+r)/64)) ((u+r)%64) v) := by
  rw [fieldAM,covers_append] at cov
  rw [show 13+5*((u+r)/64) = 12+(1+5*((u+r)/64)) by omega]
  refine (firstM pc cov.1 small c hy aw yw).bind (a := 1+5*((u+r)/64)) (b := 0) ?_
  rintro t ⟨ht,keep,cur,x⟩
  apply (tail_stepA ht cov.2 (by omega) hu small cur x (keep.x11.trans k64) bw).imp
  rintro v ⟨pv,sv,cv⟩
  exact ⟨pv,keep.trans sv,cv⟩

theorem field_stepBM {p a b u y r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldBM r) = true) (bd : p+18 ≤ 4937)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (c : CursorX a b u s) (hy : s.getReg .x27 = bv y) (aw : Window a) (bw : Window b)
    (yw : Readable y) :
    Seg s (13+5*((u+r)/64)) 0 (fun v => At (p+18) v ∧ Stable s v ∧
      Cursor (a+24) (b+8*((u+r)/64)) ((u+r)%64) v) := by
  rw [fieldBM,covers_append] at cov
  rw [show 13+5*((u+r)/64) = 12+(1+5*((u+r)/64)) by omega]
  refine (firstBM pc cov.1 small c hy aw yw).bind (a := 1+5*((u+r)/64)) (b := 0) ?_
  rintro t ⟨ht,keep,cur,x⟩
  apply (tail_stepB ht cov.2 (by omega) hu small cur x (keep.x11.trans k64) bw).imp
  rintro v ⟨pv,sv,cv⟩
  exact ⟨pv,keep.trans sv,cv⟩

end C19B.Op
