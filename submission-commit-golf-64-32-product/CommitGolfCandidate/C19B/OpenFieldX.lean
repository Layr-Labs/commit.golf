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

def writeFirstNX (c d r : Nat) : List Instr :=
  [.LD .x1 .x26 (BitVec.ofNat 12 c), .SD .x15 .x1 (BitVec.ofNat 12 d), .LD .x1 .x26 (BitVec.ofNat 12 (c+8)), .SD .x15 .x1 (BitVec.ofNat 12 (d+8)),
   .LD .x1 .x26 (BitVec.ofNat 12 (c+24)), .SD .x15 .x1 (BitVec.ofNat 12 (d+16)),
   .LD .x1 .x26 (BitVec.ofNat 12 (c+16)),
   .SLL .x2 .x1 .x23, .OR .x24 .x24 .x2, .ADDI .x2 .x23 (BitVec.ofNat 12 r)]

def writeFirstBX (c d r : Nat) : List Instr :=
  [.LD .x1 .x26 (BitVec.ofNat 12 c), .SD .x15 .x1 (BitVec.ofNat 12 d), .LD .x1 .x26 (BitVec.ofNat 12 (c+8)), .SD .x15 .x1 (BitVec.ofNat 12 (d+8)),
   .LD .x1 .x26 (BitVec.ofNat 12 (c+24)), .SD .x15 .x1 (BitVec.ofNat 12 (d+16)),
   .LD .x1 .x26 (BitVec.ofNat 12 (c+16)),
   .SLL .x3 .x1 .x2, .OR .x24 .x24 .x3, .ADDI .x23 .x2 (BitVec.ofNat 12 r)]

def fieldAX (c d r : Nat) : List Instr := writeFirstNX c d r ++ tailA
def fieldBX (c d r : Nat) : List Instr := writeFirstBX c d r ++ tailB

theorem fieldAX_length (c d r : Nat) : (fieldAX c d r).length = 16 := rfl
theorem fieldBX_length (c d r : Nat) : (fieldBX c d r).length = 16 := rfl

/-- Accesses at `x26 + c + k`. -/
theorem offX {s : MachineState} {z c k : Nat} (hz : s.getReg .x26 = bv z) (hc : c+24 < 2048)
    (hk : k ≤ 24) (room : z+c+32 ≤ 68719476736) (zal : z%8=0) (cal : c%8=0) (kal : k%8=0) :
    accessValid (s.getReg .x26 + signExtend12 (BitVec.ofNat 12 (c+k))) 8 = true :=
  offset8 (x := c+k) hz (smallOff (by omega)) (by omega) zal (by omega)

theorem firstNX_ok {s : MachineState} {a d z c : Nat} (r : Nat) (h : s.getReg .x15 = bv a)
    (hz : s.getReg .x26 = bv z) (hc : c+24 < 2048) (cal : c%8=0)
    (aw : Window (a+d)) (dal : d%8=0) (ds : d+24 < 2048) (yw : Readable (z+c)) :
    linearOK s (writeFirstNX c d r) := by
  obtain ⟨hl,yl⟩ := yw
  have zal : z%8=0 := by omega
  have r0 : accessValid (s.getReg .x26 + signExtend12 (BitVec.ofNat 12 c)) 8 = true :=
    offX (k := 0) hz hc (by decide) (by omega) zal cal (by decide)
  have r8 := offX (k := 8) hz hc (by decide) (by omega) zal cal (by decide)
  have r16 := offX (k := 16) hz hc (by decide) (by omega) zal cal (by decide)
  have r24 := offX (k := 24) hz hc (by decide) (by omega) zal cal (by decide)
  have w0 : accessValid (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 d)) 8 = true :=
    fastOk (k := 0) h aw dal ds (by decide) (by decide)
  have w8 := fastOk (k := 8) h aw dal ds (by decide) (by decide)
  have w16 := fastOk (k := 16) h aw dal ds (by decide) (by decide)
  simp (disch := decide) only [writeFirstNX,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,getReg_setMem,r0,r8,r16,r24,w0,w8,w16,↓reduceIte]
  simp

theorem firstBX_ok {s : MachineState} {a d z c : Nat} (r : Nat) (h : s.getReg .x15 = bv a)
    (hz : s.getReg .x26 = bv z) (hc : c+24 < 2048) (cal : c%8=0)
    (aw : Window (a+d)) (dal : d%8=0) (ds : d+24 < 2048) (yw : Readable (z+c)) :
    linearOK s (writeFirstBX c d r) := by
  obtain ⟨hl,yl⟩ := yw
  have zal : z%8=0 := by omega
  have r0 : accessValid (s.getReg .x26 + signExtend12 (BitVec.ofNat 12 c)) 8 = true :=
    offX (k := 0) hz hc (by decide) (by omega) zal cal (by decide)
  have r8 := offX (k := 8) hz hc (by decide) (by omega) zal cal (by decide)
  have r16 := offX (k := 16) hz hc (by decide) (by omega) zal cal (by decide)
  have r24 := offX (k := 24) hz hc (by decide) (by omega) zal cal (by decide)
  have w0 : accessValid (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 d)) 8 = true :=
    fastOk (k := 0) h aw dal ds (by decide) (by decide)
  have w8 := fastOk (k := 8) h aw dal ds (by decide) (by decide)
  have w16 := fastOk (k := 16) h aw dal ds (by decide) (by decide)
  simp (disch := decide) only [writeFirstBX,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,getReg_setMem,r0,r8,r16,r24,w0,w8,w16,↓reduceIte]
  simp

theorem frameNX {s : MachineState} {a d : Nat} (c r : Nat) (h : s.getReg .x15 = bv a)
    (aw : Window (a+d)) (ds : d+24 < 2048) : Protect s (seq s (writeFirstNX c d r)) := by
  intro p _ u
  have ne0 : p ≠ s.getReg .x15 + signExtend12 (BitVec.ofNat 12 d) :=
    fastNe (k := 0) h aw ds (by decide) u
  have ne8 := fastNe (k := 8) h aw ds (by decide) u
  have ne16 := fastNe (k := 16) h aw ds (by decide) u
  simp (disch := decide) only [seq,writeFirstNX,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
    MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
  simp only [memPC,memReg,memFar _ _ ne16,memFar _ _ ne8,memFar _ _ ne0]

theorem frameBX {s : MachineState} {a d : Nat} (c r : Nat) (h : s.getReg .x15 = bv a)
    (aw : Window (a+d)) (ds : d+24 < 2048) : Protect s (seq s (writeFirstBX c d r)) := by
  intro p _ u
  have ne0 : p ≠ s.getReg .x15 + signExtend12 (BitVec.ofNat 12 d) :=
    fastNe (k := 0) h aw ds (by decide) u
  have ne8 := fastNe (k := 8) h aw ds (by decide) u
  have ne16 := fastNe (k := 16) h aw ds (by decide) u
  simp (disch := decide) only [seq,writeFirstBX,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
    MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
  simp only [memPC,memReg,memFar _ _ ne16,memFar _ _ ne8,memFar _ _ ne0]

theorem firstNX {s : MachineState} {a d b u z c r p : Nat}
    (pc : At p s) (cov : covers p (writeFirstNX c d r) = true) (small : r < 64)
    (cu : Cursor a b u s) (hz : s.getReg .x26 = bv z) (hc : c+24 < 2048) (cal : c%8=0)
    (aw : Window (a+d)) (dal : d%8=0) (ds : d+24 < 2048) (yw : Readable (z+c)) :
    Seg s 10 0 (fun v => At (p+10) v ∧ Stable s v ∧ Cursor a b u v ∧
      v.getReg .x2 = bv (u+r)) := by
  apply (straight pc cov (firstNX_ok r cu.fast hz hc cal aw dal ds yw)).imp
  rintro _ ⟨pt,rfl⟩
  have unused : s.getReg .x23 + signExtend12 (BitVec.ofNat 12 r) = bv (u+r) := by
    rw [cu.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  exact ⟨pt,⟨frameNX c r cu.fast aw ds,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨cu.fast,cu.slow,cu.used⟩,unused⟩

theorem firstBX {s : MachineState} {a d b u z c r p : Nat}
    (pc : At p s) (cov : covers p (writeFirstBX c d r) = true) (small : r < 64)
    (cu : CursorX a b u s) (hz : s.getReg .x26 = bv z) (hc : c+24 < 2048) (cal : c%8=0)
    (aw : Window (a+d)) (dal : d%8=0) (ds : d+24 < 2048) (yw : Readable (z+c)) :
    Seg s 10 0 (fun v => At (p+10) v ∧ Stable s v ∧ CursorX a b u v ∧
      v.getReg .x23 = bv (u+r)) := by
  apply (straight pc cov (firstBX_ok r cu.fast hz hc cal aw dal ds yw)).imp
  rintro _ ⟨pt,rfl⟩
  have unused : s.getReg .x2 + signExtend12 (BitVec.ofNat 12 r) = bv (u+r) := by
    rw [cu.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  exact ⟨pt,⟨frameBX c r cu.fast aw ds,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨cu.fast,cu.slow,cu.used⟩,unused⟩

theorem field_stepAX {p a d b u z c r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldAX c d r) = true) (bd : p+16 ≤ 4937)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (cu : Cursor a b u s) (hz : s.getReg .x26 = bv z) (hc : c+24 < 2048) (cal : c%8=0)
    (aw : Window (a+d)) (dal : d%8=0) (ds : d+24 < 2048) (bw : Window b) (yw : Readable (z+c)) :
    Seg s (11+5*((u+r)/64)) 0 (fun v => At (p+16) v ∧ Stable s v ∧
      CursorX a (b+8*((u+r)/64)) ((u+r)%64) v) := by
  rw [fieldAX,covers_append] at cov
  rw [show 11+5*((u+r)/64) = 10+(1+5*((u+r)/64)) by omega]
  refine (firstNX pc cov.1 small cu hz hc cal aw dal ds yw).bind (a := 1+5*((u+r)/64)) (b := 0) ?_
  rintro t ⟨ht,keep,cur,x⟩
  apply (tail_stepA ht cov.2 (by omega) hu small cur x (keep.x11.trans k64) bw).imp
  rintro v ⟨pv,sv,cv⟩
  exact ⟨pv,keep.trans sv,cv⟩

theorem field_stepBX {p a d b u z c r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldBX c d r) = true) (bd : p+16 ≤ 4937)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (cu : CursorX a b u s) (hz : s.getReg .x26 = bv z) (hc : c+24 < 2048) (cal : c%8=0)
    (aw : Window (a+d)) (dal : d%8=0) (ds : d+24 < 2048) (bw : Window b) (yw : Readable (z+c)) :
    Seg s (11+5*((u+r)/64)) 0 (fun v => At (p+16) v ∧ Stable s v ∧
      Cursor a (b+8*((u+r)/64)) ((u+r)%64) v) := by
  rw [fieldBX,covers_append] at cov
  rw [show 11+5*((u+r)/64) = 10+(1+5*((u+r)/64)) by omega]
  refine (firstBX pc cov.1 small cu hz hc cal aw dal ds yw).bind (a := 1+5*((u+r)/64)) (b := 0) ?_
  rintro t ⟨ht,keep,cur,x⟩
  apply (tail_stepB ht cov.2 (by omega) hu small cur x (keep.x11.trans k64) bw).imp
  rintro v ⟨pv,sv,cv⟩
  exact ⟨pv,keep.trans sv,cv⟩

end C19B.Op
