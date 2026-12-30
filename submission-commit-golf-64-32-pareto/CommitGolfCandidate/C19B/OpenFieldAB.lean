import CommitGolfCandidate.C19B.OpenFieldK

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! Paired unmasked split-field writers. `fieldA` is `fieldN` without the final
`addi x23,x2,0`: it leaves the updated bit count in `x2`. `fieldB` reads the bit
count from `x2` (using `x3` as its shift temporary) and writes the updated count
back to `x23`. Between the two only `x1` and `x27` change (the locator), so a
pair costs two cycles less than two `fieldN` writers. -/

def tailA : List Instr := .BLTU .x2 .x11 24 :: spillK
def writeFirstA (d r : Nat) : List Instr :=
  [.LD .x1 .x27 0, .SD .x15 .x1 (BitVec.ofNat 12 d), .LD .x1 .x27 8, .SD .x15 .x1 (BitVec.ofNat 12 (d+8)),
   .LD .x1 .x27 24, .SD .x15 .x1 (BitVec.ofNat 12 (d+16)),
   .LD .x1 .x27 16,
   .SLL .x2 .x1 .x23, .OR .x24 .x24 .x2, .ADDI .x2 .x23 (BitVec.ofNat 12 r)]

def fieldA (d r : Nat) : List Instr := writeFirstA d r ++ tailA

def writeFirstA32 (d r : Nat) : List Instr :=
  [.LD .x1 .x27 32, .SD .x15 .x1 (BitVec.ofNat 12 d), .LD .x1 .x27 40, .SD .x15 .x1 (BitVec.ofNat 12 (d+8)),
   .LD .x1 .x27 56, .SD .x15 .x1 (BitVec.ofNat 12 (d+16)),
   .LD .x1 .x27 48,
   .SLL .x2 .x1 .x23, .OR .x24 .x24 .x2, .ADDI .x2 .x23 (BitVec.ofNat 12 r)]

def fieldA32 (d r : Nat) : List Instr := writeFirstA32 d r ++ tailA

def writeFirstB (d r : Nat) : List Instr :=
  [.LD .x1 .x27 0, .SD .x15 .x1 (BitVec.ofNat 12 d), .LD .x1 .x27 8, .SD .x15 .x1 (BitVec.ofNat 12 (d+8)),
   .LD .x1 .x27 24, .SD .x15 .x1 (BitVec.ofNat 12 (d+16)),
   .LD .x1 .x27 16,
   .SLL .x3 .x1 .x2, .OR .x24 .x24 .x3, .ADDI .x23 .x2 (BitVec.ofNat 12 r)]

def spillB : List Instr :=
  [.SUB .x3 .x11 .x2, .SD .x22 .x24 0, .SRL .x24 .x1 .x3, .ADDI .x23 .x23 4032, .ADDI .x22 .x22 8]

def tailB : List Instr := .BLTU .x23 .x11 24 :: spillB
def fieldB (d r : Nat) : List Instr := writeFirstB d r ++ tailB

theorem fieldA_length (d r : Nat) : (fieldA d r).length = 16 := rfl
theorem fieldA32_length (d r : Nat) : (fieldA32 d r).length = 16 := rfl
theorem fieldB_length (d r : Nat) : (fieldB d r).length = 16 := rfl

/-- The stream cursor with the bit count held in `x2`. -/
structure CursorX (a b u : Nat) (s : MachineState) : Prop where
  fast : s.getReg .x15 = bv a
  slow : s.getReg .x22 = bv b
  used : s.getReg .x2 = bv u

theorem firstA_ok {s : MachineState} {a d y : Nat} (r : Nat) (h : s.getReg .x15 = bv a)
    (hy : s.getReg .x27 = bv y) (aw : Window (a+d)) (dal : d%8=0) (ds : d+24 < 2048) (yw : Readable y) :
    linearOK s (writeFirstA d r) := by
  obtain ⟨hl,yl⟩ := yw
  have r0 := offset8 (i := 0) (x := 0) hy rfl (by omega) yl (by decide)
  have r8 := offset8 (i := 8) (x := 8) hy rfl (by omega) yl (by decide)
  have r16 := offset8 (i := 16) (x := 16) hy rfl (by omega) yl (by decide)
  have r24 := offset8 (i := 24) (x := 24) hy rfl (by omega) yl (by decide)
  have w0 : accessValid (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 d)) 8 = true :=
    fastOk (k := 0) h aw dal ds (by decide) (by decide)
  have w8 := fastOk (k := 8) h aw dal ds (by decide) (by decide)
  have w16 := fastOk (k := 16) h aw dal ds (by decide) (by decide)
  simp (disch := decide) only [writeFirstA,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,getReg_setMem,r0,r8,r16,r24,w0,w8,w16,↓reduceIte]
  simp

theorem frameA {s : MachineState} {a d : Nat} (r : Nat) (h : s.getReg .x15 = bv a)
    (aw : Window (a+d)) (ds : d+24 < 2048) : Protect s (seq s (writeFirstA d r)) := by
  intro p _ u
  have ne0 : p ≠ s.getReg .x15 + signExtend12 (BitVec.ofNat 12 d) :=
    fastNe (k := 0) h aw ds (by decide) u
  have ne8 := fastNe (k := 8) h aw ds (by decide) u
  have ne16 := fastNe (k := 16) h aw ds (by decide) u
  simp (disch := decide) only [seq,writeFirstA,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
    MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
  simp only [memPC,memReg,memFar _ _ ne16,memFar _ _ ne8,memFar _ _ ne0]

theorem firstA_x6 {s : MachineState} (d r : Nat) :
    (seq s (writeFirstA d r)).getReg .x6 = s.getReg .x6 := by
  simp (disch := decide) only [seq,writeFirstA,List.foldl_cons,List.foldl_nil,execInstrBr,
    MachineState.getReg_setPC,MachineState.getReg_setReg_ne,getReg_setMem]

theorem firstB_x6 {s : MachineState} (d r : Nat) :
    (seq s (writeFirstB d r)).getReg .x6 = s.getReg .x6 := by
  simp (disch := decide) only [seq,writeFirstB,List.foldl_cons,List.foldl_nil,execInstrBr,
    MachineState.getReg_setPC,MachineState.getReg_setReg_ne,getReg_setMem]

theorem spillB_x6 {s : MachineState} :
    (seq s spillB).getReg .x6 = s.getReg .x6 := by
  simp (disch := decide) only [seq,spillB,List.foldl_cons,List.foldl_nil,execInstrBr,
    MachineState.getReg_setPC,MachineState.getReg_setReg_ne,getReg_setMem]

theorem spillK_x6 {s : MachineState} :
    (seq s spillK).getReg .x6 = s.getReg .x6 := by
  simp (disch := decide) only [seq,spillK,List.foldl_cons,List.foldl_nil,execInstrBr,
    MachineState.getReg_setPC,MachineState.getReg_setReg_ne,getReg_setMem]

theorem firstA6 {s : MachineState} {a d b u y r p : Nat}
    (pc : At p s) (cov : covers p (writeFirstA d r) = true) (small : r < 64)
    (c : Cursor a b u s) (hy : s.getReg .x27 = bv y) (aw : Window (a+d)) (dal : d%8=0) (ds : d+24 < 2048) (yw : Readable y) :
    Seg s 10 0 (fun v => At (p+10) v ∧ Stable s v ∧ Cursor a b u v ∧
      v.getReg .x2 = bv (u+r) ∧ v.getReg .x6 = s.getReg .x6) := by
  apply (straight pc cov (firstA_ok r c.fast hy aw dal ds yw)).imp
  rintro _ ⟨pt,rfl⟩
  have unused : s.getReg .x23 + signExtend12 (BitVec.ofNat 12 r) = bv (u+r) := by
    rw [c.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  exact ⟨pt,⟨frameA r c.fast aw ds,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨c.fast,c.slow,c.used⟩,unused,firstA_x6 d r⟩

theorem firstA {s : MachineState} {a d b u y r p : Nat}
    (pc : At p s) (cov : covers p (writeFirstA d r) = true) (small : r < 64)
    (c : Cursor a b u s) (hy : s.getReg .x27 = bv y) (aw : Window (a+d)) (dal : d%8=0) (ds : d+24 < 2048) (yw : Readable y) :
    Seg s 10 0 (fun v => At (p+10) v ∧ Stable s v ∧ Cursor a b u v ∧
      v.getReg .x2 = bv (u+r)) :=
  (firstA6 pc cov small c hy aw dal ds yw).imp fun _ ⟨pt,st,cur,x2,_⟩ => ⟨pt,st,cur,x2⟩

theorem firstB_ok {s : MachineState} {a d y : Nat} (r : Nat) (h : s.getReg .x15 = bv a)
    (hy : s.getReg .x27 = bv y) (aw : Window (a+d)) (dal : d%8=0) (ds : d+24 < 2048) (yw : Readable y) :
    linearOK s (writeFirstB d r) := by
  obtain ⟨hl,yl⟩ := yw
  have r0 := offset8 (i := 0) (x := 0) hy rfl (by omega) yl (by decide)
  have r8 := offset8 (i := 8) (x := 8) hy rfl (by omega) yl (by decide)
  have r16 := offset8 (i := 16) (x := 16) hy rfl (by omega) yl (by decide)
  have r24 := offset8 (i := 24) (x := 24) hy rfl (by omega) yl (by decide)
  have w0 : accessValid (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 d)) 8 = true :=
    fastOk (k := 0) h aw dal ds (by decide) (by decide)
  have w8 := fastOk (k := 8) h aw dal ds (by decide) (by decide)
  have w16 := fastOk (k := 16) h aw dal ds (by decide) (by decide)
  simp (disch := decide) only [writeFirstB,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,getReg_setMem,r0,r8,r16,r24,w0,w8,w16,↓reduceIte]
  simp

theorem frameB {s : MachineState} {a d : Nat} (r : Nat) (h : s.getReg .x15 = bv a)
    (aw : Window (a+d)) (ds : d+24 < 2048) : Protect s (seq s (writeFirstB d r)) := by
  intro p _ u
  have ne0 : p ≠ s.getReg .x15 + signExtend12 (BitVec.ofNat 12 d) :=
    fastNe (k := 0) h aw ds (by decide) u
  have ne8 := fastNe (k := 8) h aw ds (by decide) u
  have ne16 := fastNe (k := 16) h aw ds (by decide) u
  simp (disch := decide) only [seq,writeFirstB,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
    MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
  simp only [memPC,memReg,memFar _ _ ne16,memFar _ _ ne8,memFar _ _ ne0]

theorem firstB6 {s : MachineState} {a d b u y r p : Nat}
    (pc : At p s) (cov : covers p (writeFirstB d r) = true) (small : r < 64)
    (c : CursorX a b u s) (hy : s.getReg .x27 = bv y) (aw : Window (a+d)) (dal : d%8=0) (ds : d+24 < 2048) (yw : Readable y) :
    Seg s 10 0 (fun v => At (p+10) v ∧ Stable s v ∧ CursorX a b u v ∧
      v.getReg .x23 = bv (u+r) ∧ v.getReg .x6 = s.getReg .x6) := by
  apply (straight pc cov (firstB_ok r c.fast hy aw dal ds yw)).imp
  rintro _ ⟨pt,rfl⟩
  have unused : s.getReg .x2 + signExtend12 (BitVec.ofNat 12 r) = bv (u+r) := by
    rw [c.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  exact ⟨pt,⟨frameB r c.fast aw ds,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨c.fast,c.slow,c.used⟩,unused,firstB_x6 d r⟩

theorem firstB {s : MachineState} {a d b u y r p : Nat}
    (pc : At p s) (cov : covers p (writeFirstB d r) = true) (small : r < 64)
    (c : CursorX a b u s) (hy : s.getReg .x27 = bv y) (aw : Window (a+d)) (dal : d%8=0) (ds : d+24 < 2048) (yw : Readable y) :
    Seg s 10 0 (fun v => At (p+10) v ∧ Stable s v ∧ CursorX a b u v ∧
      v.getReg .x23 = bv (u+r)) :=
  (firstB6 pc cov small c hy aw dal ds yw).imp fun _ ⟨pt,st,cur,x23,_⟩ => ⟨pt,st,cur,x23⟩

theorem store_nextB6 {s : MachineState} {p a b x : Nat} (pc : At p s)
    (code : covers p spillB = true)
    (fa : s.getReg .x15 = bv a) (sl : s.getReg .x22 = bv b)
    (num : s.getReg .x23 = bv x) (ge : 64 ≤ x) (bw : Window b) :
    Seg s 5 0 (fun v => At (p+5) v ∧ Stable s v ∧ v.getReg .x15 = bv a ∧
      v.getReg .x22 = bv (b+8) ∧ v.getReg .x23 = bv (x-64) ∧ v.getReg .x6 = s.getReg .x6) := by
  obtain ⟨lo,hi,al⟩ := bw
  have ok := offset8 (i := 0) (x := 0) sl rfl (by omega) al (by decide)
  have valid : linearOK s spillB := by
    simp (disch := decide) only [spillB,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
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
  exact ⟨hp,⟨st,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,fa,add,sub,spillB_x6⟩

theorem store_nextB {s : MachineState} {p a b x : Nat} (pc : At p s)
    (code : covers p spillB = true)
    (fa : s.getReg .x15 = bv a) (sl : s.getReg .x22 = bv b)
    (num : s.getReg .x23 = bv x) (ge : 64 ≤ x) (bw : Window b) :
    Seg s 5 0 (fun v => At (p+5) v ∧ Stable s v ∧ v.getReg .x15 = bv a ∧
      v.getReg .x22 = bv (b+8) ∧ v.getReg .x23 = bv (x-64)) :=
  (store_nextB6 pc code fa sl num ge bw).imp fun _ ⟨hp,st,f,a2,s2,_⟩ => ⟨hp,st,f,a2,s2⟩

theorem store_nextK6 {s : MachineState} {p a b x : Nat} (pc : At p s)
    (code : covers p spillK = true)
    (fa : s.getReg .x15 = bv a) (sl : s.getReg .x22 = bv b)
    (num : s.getReg .x2 = bv x) (ge : 64 ≤ x) (bw : Window b) :
    Seg s 5 0 (fun v => At (p+5) v ∧ Stable s v ∧ v.getReg .x15 = bv a ∧
      v.getReg .x22 = bv (b+8) ∧ v.getReg .x2 = bv (x-64) ∧ v.getReg .x6 = s.getReg .x6) := by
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
  exact ⟨hp,⟨st,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,fa,add,sub,spillK_x6⟩

/-- Field A's comparison and optional spill; the new count stays in `x2`. -/
theorem tail_stepA6 {p a b u r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p tailA = true) (bd : p+6 ≤ 4937)
    (hu : u < 64) (small : r < 64) (c : Cursor a b u s)
    (x2 : s.getReg .x2 = bv (u+r)) (k64 : s.getReg .x11 = 64) (bw : Window b) :
    Seg s (1+5*((u+r)/64)) 0 (fun v => At (p+6) v ∧ Stable s v ∧
      CursorX a (b+8*((u+r)/64)) ((u+r)%64) v ∧ v.getReg .x6 = s.getReg .x6) := by
  obtain ⟨br,code⟩ := covers_at cov
  have iff' : (s.getReg .x2).ult (s.getReg .x11) = true ↔ u+r < 64 := by
    rw [BitVec.ult_iff_toNat_lt,x2,k64]
    change (u+r)%18446744073709551616 < 64 ↔ _
    omega
  by_cases lt : u+r < 64
  · rw [Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt]
    let n := s.setPC (s.pc+signExtend13 24)
    apply ord pc br (by simp) (t := n) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,
        execInstrBr,iff',lt,↓reduceIte,n]) rfl (by decide)
    have hp : At (p+6) n := by
      change (s.pc+signExtend13 24).toNat = _
      rw [BitVec.toNat_add,pc,show (signExtend13 24).toNat=24 by decide,two_pow_64]; omega
    exact ⟨hp,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      ⟨c.fast,by rw [Nat.mul_zero,Nat.add_zero]; exact c.slow,x2⟩,rfl⟩
  · rw [show (u+r)/64=1 by omega,show (u+r)%64=u+r-64 by omega]
    let n := s.setPC (s.pc+4)
    have step : Seg s 1 0 (fun v => v=n) :=
      ord pc br (by simp) (t := n) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,
        execInstrBr,iff',lt,↓reduceIte,n]) rfl (by decide) rfl
    have hp : At (p+1) n := pc_next pc (by omega)
    refine step.bind (a := 5) (b := 0) ?_
    rintro _ rfl
    apply (store_nextK6 hp code (a := a) (b := b) (x := u+r) c.fast c.slow x2
      (by omega) bw).imp
    rintro v ⟨pv,hv,fv,sv,xv,x6v⟩
    have st : Stable s n := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨pv,st.trans hv,⟨fv,by simpa using sv,xv⟩,x6v⟩

theorem tail_stepA {p a b u r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p tailA = true) (bd : p+6 ≤ 4937)
    (hu : u < 64) (small : r < 64) (c : Cursor a b u s)
    (x2 : s.getReg .x2 = bv (u+r)) (k64 : s.getReg .x11 = 64) (bw : Window b) :
    Seg s (1+5*((u+r)/64)) 0 (fun v => At (p+6) v ∧ Stable s v ∧
      CursorX a (b+8*((u+r)/64)) ((u+r)%64) v) :=
  (tail_stepA6 pc cov bd hu small c x2 k64 bw).imp fun _ ⟨pv,sv,cv,_⟩ => ⟨pv,sv,cv⟩

/-- Field B's comparison and optional spill; the new count ends in `x23`. -/
theorem tail_stepB6 {p a b u r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p tailB = true) (bd : p+6 ≤ 4937)
    (hu : u < 64) (small : r < 64) (c : CursorX a b u s)
    (x23 : s.getReg .x23 = bv (u+r)) (k64 : s.getReg .x11 = 64) (bw : Window b) :
    Seg s (1+5*((u+r)/64)) 0 (fun v => At (p+6) v ∧ Stable s v ∧
      Cursor a (b+8*((u+r)/64)) ((u+r)%64) v ∧ v.getReg .x6 = s.getReg .x6) := by
  obtain ⟨br,code⟩ := covers_at cov
  have iff' : (s.getReg .x23).ult (s.getReg .x11) = true ↔ u+r < 64 := by
    rw [BitVec.ult_iff_toNat_lt,x23,k64]
    change (u+r)%18446744073709551616 < 64 ↔ _
    omega
  by_cases lt : u+r < 64
  · rw [Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt]
    let n := s.setPC (s.pc+signExtend13 24)
    apply ord pc br (by simp) (t := n) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,
        execInstrBr,iff',lt,↓reduceIte,n]) rfl (by decide)
    have hp : At (p+6) n := by
      change (s.pc+signExtend13 24).toNat = _
      rw [BitVec.toNat_add,pc,show (signExtend13 24).toNat=24 by decide,two_pow_64]; omega
    exact ⟨hp,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      ⟨c.fast,by rw [Nat.mul_zero,Nat.add_zero]; exact c.slow,x23⟩,rfl⟩
  · rw [show (u+r)/64=1 by omega,show (u+r)%64=u+r-64 by omega]
    let n := s.setPC (s.pc+4)
    have step : Seg s 1 0 (fun v => v=n) :=
      ord pc br (by simp) (t := n) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,
        execInstrBr,iff',lt,↓reduceIte,n]) rfl (by decide) rfl
    have hp : At (p+1) n := pc_next pc (by omega)
    refine step.bind (a := 5) (b := 0) ?_
    rintro _ rfl
    apply (store_nextB6 hp code (a := a) (b := b) (x := u+r) c.fast c.slow x23
      (by omega) bw).imp
    rintro v ⟨pv,hv,fv,sv,xv,x6v⟩
    have st : Stable s n := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨pv,st.trans hv,⟨fv,by simpa using sv,xv⟩,x6v⟩

theorem tail_stepB {p a b u r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p tailB = true) (bd : p+6 ≤ 4937)
    (hu : u < 64) (small : r < 64) (c : CursorX a b u s)
    (x23 : s.getReg .x23 = bv (u+r)) (k64 : s.getReg .x11 = 64) (bw : Window b) :
    Seg s (1+5*((u+r)/64)) 0 (fun v => At (p+6) v ∧ Stable s v ∧
      Cursor a (b+8*((u+r)/64)) ((u+r)%64) v) :=
  (tail_stepB6 pc cov bd hu small c x23 k64 bw).imp fun _ ⟨pv,sv,cv,_⟩ => ⟨pv,sv,cv⟩

theorem field_stepA6 {p a d b u y r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldA d r) = true) (bd : p+16 ≤ 4937)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (c : Cursor a b u s) (hy : s.getReg .x27 = bv y) (aw : Window (a+d)) (dal : d%8=0) (ds : d+24 < 2048) (bw : Window b)
    (yw : Readable y) :
    Seg s (11+5*((u+r)/64)) 0 (fun v => At (p+16) v ∧ Stable s v ∧
      CursorX a (b+8*((u+r)/64)) ((u+r)%64) v ∧ v.getReg .x6 = s.getReg .x6) := by
  rw [fieldA,covers_append] at cov
  rw [show 11+5*((u+r)/64) = 10+(1+5*((u+r)/64)) by omega]
  refine (firstA6 pc cov.1 small c hy aw dal ds yw).bind (a := 1+5*((u+r)/64)) (b := 0) ?_
  rintro t ⟨ht,keep,cur,x,x6t⟩
  apply (tail_stepA6 ht cov.2 (by omega) hu small cur x (keep.x11.trans k64) bw).imp
  rintro v ⟨pv,sv,cv,x6v⟩
  exact ⟨pv,keep.trans sv,cv,x6v.trans x6t⟩

theorem field_stepA {p a d b u y r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldA d r) = true) (bd : p+16 ≤ 4937)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (c : Cursor a b u s) (hy : s.getReg .x27 = bv y) (aw : Window (a+d)) (dal : d%8=0) (ds : d+24 < 2048) (bw : Window b)
    (yw : Readable y) :
    Seg s (11+5*((u+r)/64)) 0 (fun v => At (p+16) v ∧ Stable s v ∧
      CursorX a (b+8*((u+r)/64)) ((u+r)%64) v) :=
  (field_stepA6 pc cov bd hu small k64 c hy aw dal ds bw yw).imp fun _ ⟨pv,sv,cv,_⟩ => ⟨pv,sv,cv⟩

theorem firstA32_ok {s : MachineState} {a d y : Nat} (r : Nat) (h : s.getReg .x15 = bv a)
    (hy : s.getReg .x27 = bv y) (aw : Window (a+d)) (dal : d%8=0) (ds : d+24 < 2048) (yw : Readable (y+32)) :
    linearOK s (writeFirstA32 d r) := by
  obtain ⟨hl,yl⟩ := yw
  have hy8 : y % 8 = 0 := by omega
  have r32 := offset8 (i := 32) (x := 32) hy rfl (by omega) hy8 (by decide)
  have r40 := offset8 (i := 40) (x := 40) hy rfl (by omega) hy8 (by decide)
  have r56 := offset8 (i := 56) (x := 56) hy rfl (by omega) hy8 (by decide)
  have r48 := offset8 (i := 48) (x := 48) hy rfl (by omega) hy8 (by decide)
  have w0 : accessValid (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 d)) 8 = true :=
    fastOk (k := 0) h aw dal ds (by decide) (by decide)
  have w8 := fastOk (k := 8) h aw dal ds (by decide) (by decide)
  have w16 := fastOk (k := 16) h aw dal ds (by decide) (by decide)
  simp (disch := decide) only [writeFirstA32,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,getReg_setMem,r32,r40,r56,r48,w0,w8,w16,↓reduceIte]
  simp

theorem frameA32 {s : MachineState} {a d : Nat} (r : Nat) (h : s.getReg .x15 = bv a)
    (aw : Window (a+d)) (ds : d+24 < 2048) : Protect s (seq s (writeFirstA32 d r)) := by
  intro p _ u
  have ne0 : p ≠ s.getReg .x15 + signExtend12 (BitVec.ofNat 12 d) :=
    fastNe (k := 0) h aw ds (by decide) u
  have ne8 := fastNe (k := 8) h aw ds (by decide) u
  have ne16 := fastNe (k := 16) h aw ds (by decide) u
  simp (disch := decide) only [seq,writeFirstA32,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
    MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
  simp only [memPC,memReg,memFar _ _ ne16,memFar _ _ ne8,memFar _ _ ne0]

theorem firstA32_x6 {s : MachineState} (d r : Nat) :
    (seq s (writeFirstA32 d r)).getReg .x6 = s.getReg .x6 := by
  simp (disch := decide) only [seq,writeFirstA32,List.foldl_cons,List.foldl_nil,execInstrBr,
    MachineState.getReg_setPC,MachineState.getReg_setReg_ne,getReg_setMem]

theorem firstA32_6 {s : MachineState} {a d b u y r p : Nat}
    (pc : At p s) (cov : covers p (writeFirstA32 d r) = true) (small : r < 64)
    (c : Cursor a b u s) (hy : s.getReg .x27 = bv y) (aw : Window (a+d)) (dal : d%8=0) (ds : d+24 < 2048) (yw : Readable (y+32)) :
    Seg s 10 0 (fun v => At (p+10) v ∧ Stable s v ∧ Cursor a b u v ∧
      v.getReg .x2 = bv (u+r) ∧ v.getReg .x6 = s.getReg .x6) := by
  apply (straight pc cov (firstA32_ok r c.fast hy aw dal ds yw)).imp
  rintro _ ⟨pt,rfl⟩
  have unused : s.getReg .x23 + signExtend12 (BitVec.ofNat 12 r) = bv (u+r) := by
    rw [c.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  exact ⟨pt,⟨frameA32 r c.fast aw ds,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨c.fast,c.slow,c.used⟩,unused,firstA32_x6 d r⟩

theorem field_stepA32_6 {p a d b u y r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldA32 d r) = true) (bd : p+16 ≤ 4937)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (c : Cursor a b u s) (hy : s.getReg .x27 = bv y) (aw : Window (a+d)) (dal : d%8=0) (ds : d+24 < 2048) (bw : Window b)
    (yw : Readable (y+32)) :
    Seg s (11+5*((u+r)/64)) 0 (fun v => At (p+16) v ∧ Stable s v ∧
      CursorX a (b+8*((u+r)/64)) ((u+r)%64) v ∧ v.getReg .x6 = s.getReg .x6) := by
  rw [fieldA32,covers_append] at cov
  rw [show 11+5*((u+r)/64) = 10+(1+5*((u+r)/64)) by omega]
  refine (firstA32_6 pc cov.1 small c hy aw dal ds yw).bind (a := 1+5*((u+r)/64)) (b := 0) ?_
  rintro t ⟨ht,keep,cur,x,x6t⟩
  apply (tail_stepA6 ht cov.2 (by omega) hu small cur x (keep.x11.trans k64) bw).imp
  rintro v ⟨pv,sv,cv,x6v⟩
  exact ⟨pv,keep.trans sv,cv,x6v.trans x6t⟩

theorem field_stepB6 {p a d b u y r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldB d r) = true) (bd : p+16 ≤ 4937)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (c : CursorX a b u s) (hy : s.getReg .x27 = bv y) (aw : Window (a+d)) (dal : d%8=0) (ds : d+24 < 2048) (bw : Window b)
    (yw : Readable y) :
    Seg s (11+5*((u+r)/64)) 0 (fun v => At (p+16) v ∧ Stable s v ∧
      Cursor a (b+8*((u+r)/64)) ((u+r)%64) v ∧ v.getReg .x6 = s.getReg .x6) := by
  rw [fieldB,covers_append] at cov
  rw [show 11+5*((u+r)/64) = 10+(1+5*((u+r)/64)) by omega]
  refine (firstB6 pc cov.1 small c hy aw dal ds yw).bind (a := 1+5*((u+r)/64)) (b := 0) ?_
  rintro t ⟨ht,keep,cur,x,x6t⟩
  apply (tail_stepB6 ht cov.2 (by omega) hu small cur x (keep.x11.trans k64) bw).imp
  rintro v ⟨pv,sv,cv,x6v⟩
  exact ⟨pv,keep.trans sv,cv,x6v.trans x6t⟩

theorem field_stepB {p a d b u y r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldB d r) = true) (bd : p+16 ≤ 4937)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (c : CursorX a b u s) (hy : s.getReg .x27 = bv y) (aw : Window (a+d)) (dal : d%8=0) (ds : d+24 < 2048) (bw : Window b)
    (yw : Readable y) :
    Seg s (11+5*((u+r)/64)) 0 (fun v => At (p+16) v ∧ Stable s v ∧
      Cursor a (b+8*((u+r)/64)) ((u+r)%64) v) :=
  (field_stepB6 pc cov bd hu small k64 c hy aw dal ds bw yw).imp fun _ ⟨pv,sv,cv,_⟩ => ⟨pv,sv,cv⟩

end C19B.Op
