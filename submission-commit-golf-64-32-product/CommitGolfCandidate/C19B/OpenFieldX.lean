import CommitGolfCandidate.C19B.OpenFieldAB

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! Paired split-field writers that read the node at a fixed offset `c` from the
level-one base `x26` instead of through a locator in `x27`. The sibling roots below
height six end at fixed scratch offsets (1024, 1120, 1344, 1824 from 2048), so the
writers need no pointer setter. -/

def writeFirstNX (c r : Nat) : List Instr :=
  [.LD .x1 .x26 (BitVec.ofNat 12 c), .SD .x15 .x1 0, .LD .x1 .x26 (BitVec.ofNat 12 (c+8)), .SD .x15 .x1 8,
   .LD .x1 .x26 (BitVec.ofNat 12 (c+16)), .SD .x15 .x1 16, .ADDI .x15 .x15 24,
   .LD .x1 .x26 (BitVec.ofNat 12 (c+24)),
   .SLL .x2 .x1 .x23, .OR .x24 .x24 .x2, .ADDI .x2 .x23 (BitVec.ofNat 12 r)]

def writeFirstBX (c r : Nat) : List Instr :=
  [.LD .x1 .x26 (BitVec.ofNat 12 c), .SD .x15 .x1 0, .LD .x1 .x26 (BitVec.ofNat 12 (c+8)), .SD .x15 .x1 8,
   .LD .x1 .x26 (BitVec.ofNat 12 (c+16)), .SD .x15 .x1 16, .ADDI .x15 .x15 24,
   .LD .x1 .x26 (BitVec.ofNat 12 (c+24)),
   .SLL .x3 .x1 .x2, .OR .x24 .x24 .x3, .ADDI .x23 .x2 (BitVec.ofNat 12 r)]

def fieldAX (c r : Nat) : List Instr := writeFirstNX c r ++ tailA
def fieldBX (c r : Nat) : List Instr := writeFirstBX c r ++ tailB

theorem fieldAX_length (c r : Nat) : (fieldAX c r).length = 17 := rfl
theorem fieldBX_length (c r : Nat) : (fieldBX c r).length = 17 := rfl

/-- Accesses at `x26 + c + k`. -/
theorem offX {s : MachineState} {z c k : Nat} (hz : s.getReg .x26 = bv z) (hc : c+24 < 2048)
    (hk : k ≤ 24) (room : z+c+32 ≤ 68719476736) (zal : z%8=0) (cal : c%8=0) (kal : k%8=0) :
    accessValid (s.getReg .x26 + signExtend12 (BitVec.ofNat 12 (c+k))) 8 = true :=
  offset8 (x := c+k) hz (smallOff (by omega)) (by omega) zal (by omega)

theorem firstNX_ok {s : MachineState} {a z c : Nat} (r : Nat) (h : s.getReg .x15 = bv a)
    (hz : s.getReg .x26 = bv z) (hc : c+24 < 2048) (cal : c%8=0)
    (aw : Window a) (yw : Readable (z+c)) :
    linearOK s (writeFirstNX c r) := by
  obtain ⟨_,ha,al⟩ := aw
  obtain ⟨hl,yl⟩ := yw
  have zal : z%8=0 := by omega
  have r0 : accessValid (s.getReg .x26 + signExtend12 (BitVec.ofNat 12 c)) 8 = true :=
    offX (k := 0) hz hc (by decide) (by omega) zal cal (by decide)
  have r8 := offX (k := 8) hz hc (by decide) (by omega) zal cal (by decide)
  have r16 := offX (k := 16) hz hc (by decide) (by omega) zal cal (by decide)
  have r24 := offX (k := 24) hz hc (by decide) (by omega) zal cal (by decide)
  have w0 := offset8 (i := 0) (x := 0) h rfl (by omega) al (by decide)
  have w8 := offset8 (i := 8) (x := 8) h rfl (by omega) al (by decide)
  have w16 := offset8 (i := 16) (x := 16) h rfl (by omega) al (by decide)
  simp (disch := decide) only [writeFirstNX,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,getReg_setMem,r0,r8,r16,r24,w0,w8,w16,↓reduceIte]
  simp

theorem firstBX_ok {s : MachineState} {a z c : Nat} (r : Nat) (h : s.getReg .x15 = bv a)
    (hz : s.getReg .x26 = bv z) (hc : c+24 < 2048) (cal : c%8=0)
    (aw : Window a) (yw : Readable (z+c)) :
    linearOK s (writeFirstBX c r) := by
  obtain ⟨_,ha,al⟩ := aw
  obtain ⟨hl,yl⟩ := yw
  have zal : z%8=0 := by omega
  have r0 : accessValid (s.getReg .x26 + signExtend12 (BitVec.ofNat 12 c)) 8 = true :=
    offX (k := 0) hz hc (by decide) (by omega) zal cal (by decide)
  have r8 := offX (k := 8) hz hc (by decide) (by omega) zal cal (by decide)
  have r16 := offX (k := 16) hz hc (by decide) (by omega) zal cal (by decide)
  have r24 := offX (k := 24) hz hc (by decide) (by omega) zal cal (by decide)
  have w0 := offset8 (i := 0) (x := 0) h rfl (by omega) al (by decide)
  have w8 := offset8 (i := 8) (x := 8) h rfl (by omega) al (by decide)
  have w16 := offset8 (i := 16) (x := 16) h rfl (by omega) al (by decide)
  simp (disch := decide) only [writeFirstBX,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,getReg_setMem,r0,r8,r16,r24,w0,w8,w16,↓reduceIte]
  simp

theorem frameNX {s : MachineState} {a : Nat} (c r : Nat) (h : s.getReg .x15 = bv a)
    (aw : Window a) : Protect s (seq s (writeFirstNX c r)) := by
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
  simp (disch := decide) only [seq,writeFirstNX,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
    MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
  simp only [memPC,memReg,memFar _ _ ne16,memFar _ _ ne8,memFar _ _ ne0]

theorem frameBX {s : MachineState} {a : Nat} (c r : Nat) (h : s.getReg .x15 = bv a)
    (aw : Window a) : Protect s (seq s (writeFirstBX c r)) := by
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
  simp (disch := decide) only [seq,writeFirstBX,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
    MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
  simp only [memPC,memReg,memFar _ _ ne16,memFar _ _ ne8,memFar _ _ ne0]

theorem firstNX {s : MachineState} {a b u z c r p : Nat}
    (pc : At p s) (cov : covers p (writeFirstNX c r) = true) (small : r < 64)
    (cu : Cursor a b u s) (hz : s.getReg .x26 = bv z) (hc : c+24 < 2048) (cal : c%8=0)
    (aw : Window a) (yw : Readable (z+c)) :
    Seg s 11 0 (fun v => At (p+11) v ∧ Stable s v ∧ Cursor (a+24) b u v ∧
      v.getReg .x2 = bv (u+r)) := by
  apply (straight pc cov (firstNX_ok r cu.fast hz hc cal aw yw)).imp
  rintro _ ⟨pt,rfl⟩
  have unused : s.getReg .x23 + signExtend12 (BitVec.ofNat 12 r) = bv (u+r) := by
    rw [cu.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have fx : s.getReg .x15 + signExtend12 24 = bv (a+24) := by
    rw [cu.fast]; exact BitVec.ofNat_add_ofNat a 24
  exact ⟨pt,⟨frameNX c r cu.fast aw,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨fx,cu.slow,cu.used⟩,unused⟩

theorem firstBX {s : MachineState} {a b u z c r p : Nat}
    (pc : At p s) (cov : covers p (writeFirstBX c r) = true) (small : r < 64)
    (cu : CursorX a b u s) (hz : s.getReg .x26 = bv z) (hc : c+24 < 2048) (cal : c%8=0)
    (aw : Window a) (yw : Readable (z+c)) :
    Seg s 11 0 (fun v => At (p+11) v ∧ Stable s v ∧ CursorX (a+24) b u v ∧
      v.getReg .x23 = bv (u+r)) := by
  apply (straight pc cov (firstBX_ok r cu.fast hz hc cal aw yw)).imp
  rintro _ ⟨pt,rfl⟩
  have unused : s.getReg .x2 + signExtend12 (BitVec.ofNat 12 r) = bv (u+r) := by
    rw [cu.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have fx : s.getReg .x15 + signExtend12 24 = bv (a+24) := by
    rw [cu.fast]; exact BitVec.ofNat_add_ofNat a 24
  exact ⟨pt,⟨frameBX c r cu.fast aw,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨fx,cu.slow,cu.used⟩,unused⟩

theorem field_stepAX {p a b u z c r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldAX c r) = true) (bd : p+17 ≤ 4919)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (cu : Cursor a b u s) (hz : s.getReg .x26 = bv z) (hc : c+24 < 2048) (cal : c%8=0)
    (aw : Window a) (bw : Window b) (yw : Readable (z+c)) :
    Seg s (12+5*((u+r)/64)) 0 (fun v => At (p+17) v ∧ Stable s v ∧
      CursorX (a+24) (b+8*((u+r)/64)) ((u+r)%64) v) := by
  rw [fieldAX,covers_append] at cov
  rw [show 12+5*((u+r)/64) = 11+(1+5*((u+r)/64)) by omega]
  refine (firstNX pc cov.1 small cu hz hc cal aw yw).bind (a := 1+5*((u+r)/64)) (b := 0) ?_
  rintro t ⟨ht,keep,cur,x⟩
  apply (tail_stepA ht cov.2 (by omega) hu small cur x (keep.x11.trans k64) bw).imp
  rintro v ⟨pv,sv,cv⟩
  exact ⟨pv,keep.trans sv,cv⟩

theorem field_stepBX {p a b u z c r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldBX c r) = true) (bd : p+17 ≤ 4919)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (cu : CursorX a b u s) (hz : s.getReg .x26 = bv z) (hc : c+24 < 2048) (cal : c%8=0)
    (aw : Window a) (bw : Window b) (yw : Readable (z+c)) :
    Seg s (12+5*((u+r)/64)) 0 (fun v => At (p+17) v ∧ Stable s v ∧
      Cursor (a+24) (b+8*((u+r)/64)) ((u+r)%64) v) := by
  rw [fieldBX,covers_append] at cov
  rw [show 12+5*((u+r)/64) = 11+(1+5*((u+r)/64)) by omega]
  refine (firstBX pc cov.1 small cu hz hc cal aw yw).bind (a := 1+5*((u+r)/64)) (b := 0) ?_
  rintro t ⟨ht,keep,cur,x⟩
  apply (tail_stepB ht cov.2 (by omega) hu small cur x (keep.x11.trans k64) bw).imp
  rintro v ⟨pv,sv,cv⟩
  exact ⟨pv,keep.trans sv,cv⟩


def writeFirstNXD (d c r : Nat) : List Instr :=
  [.LD .x1 .x26 (BitVec.ofNat 12 c), .SD .x15 .x1 (BitVec.ofNat 12 d),
   .LD .x1 .x26 (BitVec.ofNat 12 (c+8)), .SD .x15 .x1 (BitVec.ofNat 12 (d+8)),
   .LD .x1 .x26 (BitVec.ofNat 12 (c+16)), .SD .x15 .x1 (BitVec.ofNat 12 (d+16)),
   .LD .x1 .x26 (BitVec.ofNat 12 (c+24)),
   .SLL .x2 .x1 .x23, .OR .x24 .x24 .x2, .ADDI .x2 .x23 (BitVec.ofNat 12 r)]

def writeFirstBXD (d c r : Nat) : List Instr :=
  [.LD .x1 .x26 (BitVec.ofNat 12 c), .SD .x15 .x1 (BitVec.ofNat 12 d),
   .LD .x1 .x26 (BitVec.ofNat 12 (c+8)), .SD .x15 .x1 (BitVec.ofNat 12 (d+8)),
   .LD .x1 .x26 (BitVec.ofNat 12 (c+16)), .SD .x15 .x1 (BitVec.ofNat 12 (d+16)),
   .LD .x1 .x26 (BitVec.ofNat 12 (c+24)),
   .SLL .x3 .x1 .x2, .OR .x24 .x24 .x3, .ADDI .x23 .x2 (BitVec.ofNat 12 r)]

def fieldAXD (d c r : Nat) : List Instr := writeFirstNXD d c r ++ tailA
def fieldBXD (d c r : Nat) : List Instr := writeFirstBXD d c r ++ tailB

theorem firstNXD_ok {s : MachineState} {a0 d z c : Nat} (r : Nat) (h0 : s.getReg .x15 = bv a0)
    (hz : s.getReg .x26 = bv z) (hd : d+16 < 2048) (dal : d%8=0) (hc : c+24 < 2048) (cal : c%8=0)
    (aw : Space a0 (d+24)) (yw : Readable (z+c)) :
    linearOK s (writeFirstNXD d c r) := by
  obtain ⟨_,ha,al⟩ := aw
  obtain ⟨hl,yl⟩ := yw
  have zal : z%8=0 := by omega
  have r0 : accessValid (s.getReg .x26 + signExtend12 (BitVec.ofNat 12 c)) 8 = true :=
    offX (k := 0) hz hc (by decide) (by omega) zal cal (by decide)
  have r8 := offX (k := 8) hz hc (by decide) (by omega) zal cal (by decide)
  have r16 := offX (k := 16) hz hc (by decide) (by omega) zal cal (by decide)
  have r24 := offX (k := 24) hz hc (by decide) (by omega) zal cal (by decide)
  have w0 : accessValid (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 d)) 8 = true :=
    offD (k := 0) h0 hd (by decide) (by omega) al dal (by decide)
  have w8 := offD (k := 8) h0 hd (by decide) (by omega) al dal (by decide)
  have w16 := offD (k := 16) h0 hd (by decide) (by omega) al dal (by decide)
  simp (disch := decide) only [writeFirstNXD,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,getReg_setMem,r0,r8,r16,r24,w0,w8,w16,↓reduceIte]
  simp

theorem firstBXD_ok {s : MachineState} {a0 d z c : Nat} (r : Nat) (h0 : s.getReg .x15 = bv a0)
    (hz : s.getReg .x26 = bv z) (hd : d+16 < 2048) (dal : d%8=0) (hc : c+24 < 2048) (cal : c%8=0)
    (aw : Space a0 (d+24)) (yw : Readable (z+c)) :
    linearOK s (writeFirstBXD d c r) := by
  obtain ⟨_,ha,al⟩ := aw
  obtain ⟨hl,yl⟩ := yw
  have zal : z%8=0 := by omega
  have r0 : accessValid (s.getReg .x26 + signExtend12 (BitVec.ofNat 12 c)) 8 = true :=
    offX (k := 0) hz hc (by decide) (by omega) zal cal (by decide)
  have r8 := offX (k := 8) hz hc (by decide) (by omega) zal cal (by decide)
  have r16 := offX (k := 16) hz hc (by decide) (by omega) zal cal (by decide)
  have r24 := offX (k := 24) hz hc (by decide) (by omega) zal cal (by decide)
  have w0 : accessValid (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 d)) 8 = true :=
    offD (k := 0) h0 hd (by decide) (by omega) al dal (by decide)
  have w8 := offD (k := 8) h0 hd (by decide) (by omega) al dal (by decide)
  have w16 := offD (k := 16) h0 hd (by decide) (by omega) al dal (by decide)
  simp (disch := decide) only [writeFirstBXD,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,getReg_setMem,r0,r8,r16,r24,w0,w8,w16,↓reduceIte]
  simp

theorem frameNXD {s : MachineState} {a0 d : Nat} (c r : Nat) (h0 : s.getReg .x15 = bv a0)
    (hd : d+16 < 2048) (aw : Space a0 (d+24)) : Protect s (seq s (writeFirstNXD d c r)) := by
  obtain ⟨lo,ha,_⟩ := aw
  intro p _ u
  have ne0 := apartD h0 (off := d) (by omega) lo (by omega) u
  have ne8 := apartD h0 (off := d+8) (by omega) lo (by omega) u
  have ne16 := apartD h0 (off := d+16) (by omega) lo (by omega) u
  simp (disch := decide) only [seq,writeFirstNXD,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
    MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
  simp only [memPC,memReg,memFar _ _ ne16,memFar _ _ ne8,memFar _ _ ne0]

theorem frameBXD {s : MachineState} {a0 d : Nat} (c r : Nat) (h0 : s.getReg .x15 = bv a0)
    (hd : d+16 < 2048) (aw : Space a0 (d+24)) : Protect s (seq s (writeFirstBXD d c r)) := by
  obtain ⟨lo,ha,_⟩ := aw
  intro p _ u
  have ne0 := apartD h0 (off := d) (by omega) lo (by omega) u
  have ne8 := apartD h0 (off := d+8) (by omega) lo (by omega) u
  have ne16 := apartD h0 (off := d+16) (by omega) lo (by omega) u
  simp (disch := decide) only [seq,writeFirstBXD,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
    MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
  simp only [memPC,memReg,memFar _ _ ne16,memFar _ _ ne8,memFar _ _ ne0]

theorem field_stepAXD {p a0 d b u z c r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldAXD d c r) = true) (bd : p+16 ≤ 4919)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (h0 : s.getReg .x15 = bv a0) (cu : Cursor (a0+d) b u (shiftF d s))
    (hz : s.getReg .x26 = bv z) (hd : d+16 < 2048) (dal : d%8=0) (hc : c+24 < 2048) (cal : c%8=0)
    (aw : Space a0 (d+24)) (bw : Window b) (yw : Readable (z+c)) :
    Seg s (11+5*((u+r)/64)) 0 (fun v => At (p+16) v ∧ Stable s v ∧
      v.getReg .x15 = bv a0 ∧
      CursorX (a0+(d+24)) (b+8*((u+r)/64)) ((u+r)%64) (shiftF (d+24) v)) := by
  rw [fieldAXD,covers_append] at cov
  rw [show 11+5*((u+r)/64) = 10+(1+5*((u+r)/64)) by omega]
  refine (straight pc cov.1 (firstNXD_ok r h0 hz hd dal hc cal aw yw)).bind (a := 1+5*((u+r)/64)) (b := 0) ?_
  rintro _ ⟨ht,rfl⟩
  let t := seq s (writeFirstNXD d c r)
  have keep : Stable s t := ⟨frameNXD c r h0 hd aw,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have su : s.getReg .x23 = bv u := (shiftF_reg d s (by decide)).symm.trans cu.used
  have sl : s.getReg .x22 = bv b := (shiftF_reg d s (by decide)).symm.trans cu.slow
  have x2 : t.getReg .x2 = bv (u+r) := by
    change s.getReg .x23 + signExtend12 (BitVec.ofNat 12 r) = _
    rw [su, smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have ct : Cursor a0 b u t := ⟨h0, sl, su⟩
  apply (tail_stepA (p := p+10) ht (by simpa [writeFirstNXD] using cov.2) (by omega) hu small ct x2
    (keep.x11.trans k64) bw).imp
  rintro v ⟨pv,sv,cv⟩
  rw [show p+10+6 = p+16 by omega] at pv
  have fv : (shiftF (d+24) v).getReg .x15 = bv (a0+(d+24)) := by
    rw [shiftF_x15, cv.fast]; exact BitVec.ofNat_add_ofNat a0 (d+24)
  exact ⟨pv, keep.trans sv, cv.fast, ⟨fv, (shiftF_reg (d+24) v (by decide)).trans cv.slow,
    (shiftF_reg (d+24) v (by decide)).trans cv.used⟩⟩

theorem field_stepBXD {p a0 d b u z c r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldBXD d c r) = true) (bd : p+16 ≤ 4919)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (h0 : s.getReg .x15 = bv a0) (cu : CursorX (a0+d) b u (shiftF d s))
    (hz : s.getReg .x26 = bv z) (hd : d+16 < 2048) (dal : d%8=0) (hc : c+24 < 2048) (cal : c%8=0)
    (aw : Space a0 (d+24)) (bw : Window b) (yw : Readable (z+c)) :
    Seg s (11+5*((u+r)/64)) 0 (fun v => At (p+16) v ∧ Stable s v ∧
      v.getReg .x15 = bv a0 ∧
      Cursor (a0+(d+24)) (b+8*((u+r)/64)) ((u+r)%64) (shiftF (d+24) v)) := by
  rw [fieldBXD,covers_append] at cov
  rw [show 11+5*((u+r)/64) = 10+(1+5*((u+r)/64)) by omega]
  refine (straight pc cov.1 (firstBXD_ok r h0 hz hd dal hc cal aw yw)).bind (a := 1+5*((u+r)/64)) (b := 0) ?_
  rintro _ ⟨ht,rfl⟩
  let t := seq s (writeFirstBXD d c r)
  have keep : Stable s t := ⟨frameBXD c r h0 hd aw,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have su : s.getReg .x2 = bv u := (shiftF_reg d s (by decide)).symm.trans cu.used
  have sl : s.getReg .x22 = bv b := (shiftF_reg d s (by decide)).symm.trans cu.slow
  have x23 : t.getReg .x23 = bv (u+r) := by
    change s.getReg .x2 + signExtend12 (BitVec.ofNat 12 r) = _
    rw [su, smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have ct : CursorX a0 b u t := ⟨h0, sl, su⟩
  apply (tail_stepB (p := p+10) ht (by simpa [writeFirstBXD] using cov.2) (by omega) hu small ct x23
    (keep.x11.trans k64) bw).imp
  rintro v ⟨pv,sv,cv⟩
  rw [show p+10+6 = p+16 by omega] at pv
  have fv : (shiftF (d+24) v).getReg .x15 = bv (a0+(d+24)) := by
    rw [shiftF_x15, cv.fast]; exact BitVec.ofNat_add_ofNat a0 (d+24)
  exact ⟨pv, keep.trans sv, cv.fast, ⟨fv, (shiftF_reg (d+24) v (by decide)).trans cv.slow,
    (shiftF_reg (d+24) v (by decide)).trans cv.used⟩⟩

end C19B.Op
