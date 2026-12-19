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
def fieldA (r : Nat) : List Instr := writeFirstN r ++ tailA

def writeFirstB (r : Nat) : List Instr :=
  [.LD .x1 .x27 0, .SD .x15 .x1 0, .LD .x1 .x27 8, .SD .x15 .x1 8,
   .LD .x1 .x27 16, .SD .x15 .x1 16, .ADDI .x15 .x15 24,
   .LD .x1 .x27 24,
   .SLL .x3 .x1 .x2, .OR .x24 .x24 .x3, .ADDI .x23 .x2 (BitVec.ofNat 12 r)]

def spillB : List Instr :=
  [.SUB .x3 .x11 .x2, .SD .x22 .x24 0, .SRL .x24 .x1 .x3, .ADDI .x23 .x23 4032, .ADDI .x22 .x22 8]

def tailB : List Instr := .BLTU .x23 .x11 24 :: spillB
def fieldB (r : Nat) : List Instr := writeFirstB r ++ tailB

theorem fieldA_length (r : Nat) : (fieldA r).length = 17 := rfl
theorem fieldB_length (r : Nat) : (fieldB r).length = 17 := rfl

/-- The stream cursor with the bit count held in `x2`. -/
structure CursorX (a b u : Nat) (s : MachineState) : Prop where
  fast : s.getReg .x15 = bv a
  slow : s.getReg .x22 = bv b
  used : s.getReg .x2 = bv u

theorem firstB_ok {s : MachineState} {a y : Nat} (r : Nat) (h : s.getReg .x15 = bv a)
    (hy : s.getReg .x27 = bv y) (aw : Window a) (yw : Readable y) :
    linearOK s (writeFirstB r) := by
  obtain ⟨_,ha,al⟩ := aw
  obtain ⟨hl,yl⟩ := yw
  have r0 := offset8 (i := 0) (x := 0) hy rfl (by omega) yl (by decide)
  have r8 := offset8 (i := 8) (x := 8) hy rfl (by omega) yl (by decide)
  have r16 := offset8 (i := 16) (x := 16) hy rfl (by omega) yl (by decide)
  have r24 := offset8 (i := 24) (x := 24) hy rfl (by omega) yl (by decide)
  have w0 := offset8 (i := 0) (x := 0) h rfl (by omega) al (by decide)
  have w8 := offset8 (i := 8) (x := 8) h rfl (by omega) al (by decide)
  have w16 := offset8 (i := 16) (x := 16) h rfl (by omega) al (by decide)
  simp (disch := decide) only [writeFirstB,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,getReg_setMem,r0,r8,r16,r24,w0,w8,w16,↓reduceIte]
  simp

theorem frameB {s : MachineState} {a : Nat} (r : Nat) (h : s.getReg .x15 = bv a)
    (aw : Window a) : Protect s (seq s (writeFirstB r)) := by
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
  simp (disch := decide) only [seq,writeFirstB,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
    MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
  simp only [memPC,memReg,memFar _ _ ne16,memFar _ _ ne8,memFar _ _ ne0]

theorem firstB {s : MachineState} {a b u y r p : Nat}
    (pc : At p s) (cov : covers p (writeFirstB r) = true) (small : r < 64)
    (c : CursorX a b u s) (hy : s.getReg .x27 = bv y) (aw : Window a) (yw : Readable y) :
    Seg s 11 0 (fun v => At (p+11) v ∧ Stable s v ∧ CursorX (a+24) b u v ∧
      v.getReg .x23 = bv (u+r)) := by
  apply (straight pc cov (firstB_ok r c.fast hy aw yw)).imp
  rintro _ ⟨pt,rfl⟩
  have unused : s.getReg .x2 + signExtend12 (BitVec.ofNat 12 r) = bv (u+r) := by
    rw [c.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have fx : s.getReg .x15 + signExtend12 24 = bv (a+24) := by
    rw [c.fast]; exact BitVec.ofNat_add_ofNat a 24
  exact ⟨pt,⟨frameB r c.fast aw,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨fx,c.slow,c.used⟩,unused⟩

theorem store_nextB {s : MachineState} {p a b x : Nat} (pc : At p s)
    (code : covers p spillB = true)
    (fa : s.getReg .x15 = bv a) (sl : s.getReg .x22 = bv b)
    (num : s.getReg .x23 = bv x) (ge : 64 ≤ x) (bw : Window b) :
    Seg s 5 0 (fun v => At (p+5) v ∧ Stable s v ∧ v.getReg .x15 = bv a ∧
      v.getReg .x22 = bv (b+8) ∧ v.getReg .x23 = bv (x-64)) := by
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
  exact ⟨hp,⟨st,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,fa,add,sub⟩

/-- Field A's comparison and optional spill; the new count stays in `x2`. -/
theorem tail_stepA {p a b u r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p tailA = true) (bd : p+6 ≤ 4919)
    (hu : u < 64) (small : r < 64) (c : Cursor a b u s)
    (x2 : s.getReg .x2 = bv (u+r)) (k64 : s.getReg .x11 = 64) (bw : Window b) :
    Seg s (1+5*((u+r)/64)) 0 (fun v => At (p+6) v ∧ Stable s v ∧
      CursorX a (b+8*((u+r)/64)) ((u+r)%64) v) := by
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
    exact ⟨hp,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      ⟨c.fast,by rw [Nat.mul_zero,Nat.add_zero]; exact c.slow,x2⟩⟩
  · rw [show (u+r)/64=1 by omega,show (u+r)%64=u+r-64 by omega]
    let n := s.setPC (s.pc+4)
    have step : Seg s 1 0 (fun v => v=n) :=
      ord pc br (by simp) (t := n) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,
        execInstrBr,iff',lt,↓reduceIte,n]) rfl (by decide) rfl
    have hp : At (p+1) n := pc_next pc (by omega)
    refine step.bind (a := 5) (b := 0) ?_
    rintro _ rfl
    apply (store_nextK hp code (a := a) (b := b) (x := u+r) c.fast c.slow x2
      (by omega) bw).imp
    rintro v ⟨pv,hv,fv,sv,xv⟩
    have st : Stable s n := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨pv,st.trans hv,⟨fv,by simpa using sv,xv⟩⟩

/-- Field B's comparison and optional spill; the new count ends in `x23`. -/
theorem tail_stepB {p a b u r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p tailB = true) (bd : p+6 ≤ 4919)
    (hu : u < 64) (small : r < 64) (c : CursorX a b u s)
    (x23 : s.getReg .x23 = bv (u+r)) (k64 : s.getReg .x11 = 64) (bw : Window b) :
    Seg s (1+5*((u+r)/64)) 0 (fun v => At (p+6) v ∧ Stable s v ∧
      Cursor a (b+8*((u+r)/64)) ((u+r)%64) v) := by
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
    exact ⟨hp,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      ⟨c.fast,by rw [Nat.mul_zero,Nat.add_zero]; exact c.slow,x23⟩⟩
  · rw [show (u+r)/64=1 by omega,show (u+r)%64=u+r-64 by omega]
    let n := s.setPC (s.pc+4)
    have step : Seg s 1 0 (fun v => v=n) :=
      ord pc br (by simp) (t := n) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,
        execInstrBr,iff',lt,↓reduceIte,n]) rfl (by decide) rfl
    have hp : At (p+1) n := pc_next pc (by omega)
    refine step.bind (a := 5) (b := 0) ?_
    rintro _ rfl
    apply (store_nextB hp code (a := a) (b := b) (x := u+r) c.fast c.slow x23
      (by omega) bw).imp
    rintro v ⟨pv,hv,fv,sv,xv⟩
    have st : Stable s n := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨pv,st.trans hv,⟨fv,by simpa using sv,xv⟩⟩

theorem field_stepA {p a b u y r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldA r) = true) (bd : p+17 ≤ 4919)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (c : Cursor a b u s) (hy : s.getReg .x27 = bv y) (aw : Window a) (bw : Window b)
    (yw : Readable y) :
    Seg s (12+5*((u+r)/64)) 0 (fun v => At (p+17) v ∧ Stable s v ∧
      CursorX (a+24) (b+8*((u+r)/64)) ((u+r)%64) v) := by
  rw [fieldA,covers_append] at cov
  rw [show 12+5*((u+r)/64) = 11+(1+5*((u+r)/64)) by omega]
  refine (firstN pc cov.1 small c hy aw yw).bind (a := 1+5*((u+r)/64)) (b := 0) ?_
  rintro t ⟨ht,keep,cur,x⟩
  apply (tail_stepA ht cov.2 (by omega) hu small cur x (keep.x11.trans k64) bw).imp
  rintro v ⟨pv,sv,cv⟩
  exact ⟨pv,keep.trans sv,cv⟩

theorem field_stepB {p a b u y r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldB r) = true) (bd : p+17 ≤ 4919)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (c : CursorX a b u s) (hy : s.getReg .x27 = bv y) (aw : Window a) (bw : Window b)
    (yw : Readable y) :
    Seg s (12+5*((u+r)/64)) 0 (fun v => At (p+17) v ∧ Stable s v ∧
      Cursor (a+24) (b+8*((u+r)/64)) ((u+r)%64) v) := by
  rw [fieldB,covers_append] at cov
  rw [show 12+5*((u+r)/64) = 11+(1+5*((u+r)/64)) by omega]
  refine (firstB pc cov.1 small c hy aw yw).bind (a := 1+5*((u+r)/64)) (b := 0) ?_
  rintro t ⟨ht,keep,cur,x⟩
  apply (tail_stepB ht cov.2 (by omega) hu small cur x (keep.x11.trans k64) bw).imp
  rintro v ⟨pv,sv,cv⟩
  exact ⟨pv,keep.trans sv,cv⟩


def writeFirstND (d r : Nat) : List Instr :=
  [.LD .x1 .x27 0, .SD .x15 .x1 (BitVec.ofNat 12 d),
   .LD .x1 .x27 8, .SD .x15 .x1 (BitVec.ofNat 12 (d+8)),
   .LD .x1 .x27 16, .SD .x15 .x1 (BitVec.ofNat 12 (d+16)),
   .LD .x1 .x27 24,
   .SLL .x2 .x1 .x23, .OR .x24 .x24 .x2, .ADDI .x2 .x23 (BitVec.ofNat 12 r)]

def writeFirstBD (d r : Nat) : List Instr :=
  [.LD .x1 .x27 0, .SD .x15 .x1 (BitVec.ofNat 12 d),
   .LD .x1 .x27 8, .SD .x15 .x1 (BitVec.ofNat 12 (d+8)),
   .LD .x1 .x27 16, .SD .x15 .x1 (BitVec.ofNat 12 (d+16)),
   .LD .x1 .x27 24,
   .SLL .x3 .x1 .x2, .OR .x24 .x24 .x3, .ADDI .x23 .x2 (BitVec.ofNat 12 r)]

def fieldAD (d r : Nat) : List Instr := writeFirstND d r ++ tailA
def fieldBD (d r : Nat) : List Instr := writeFirstBD d r ++ tailB

theorem offD {s : MachineState} {a0 d k : Nat} (h0 : s.getReg .x15 = bv a0) (hd : d+16 < 2048)
    (hk : k ≤ 16) (room : a0+d+24 ≤ 68719476736) (a0al : a0%8=0) (dal : d%8=0) (kal : k%8=0) :
    accessValid (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 (d+k))) 8 = true :=
  offset8 (x := d+k) h0 (smallOff (by omega)) (by omega) a0al (by omega)

theorem apartD {p r : Word} {a0 off : Nat} (h0 : r = bv a0) (hoff : off < 2048)
    (lo : 34359738368 ≤ a0) (hi_a : a0 + off + 8 ≤ 68719476736) (u : p.toNat < 34359738368) :
    p ≠ r + signExtend12 (BitVec.ofNat 12 off) := by
  intro eq; rw [h0, smallOff hoff] at eq; unfold bv at eq; rw [BitVec.ofNat_add_ofNat] at eq
  rw [eq, BitVec.toNat_ofNat, two_pow_64] at u; omega

theorem firstND_ok {s : MachineState} {a0 d y : Nat} (r : Nat) (h0 : s.getReg .x15 = bv a0)
    (hy : s.getReg .x27 = bv y) (hd : d+16 < 2048) (dal : d%8=0)
    (aw : Space a0 (d+24)) (yw : Readable y) :
    linearOK s (writeFirstND d r) := by
  obtain ⟨_,ha,al⟩ := aw
  obtain ⟨hl,yl⟩ := yw
  have r0 := offset8 (i := 0) (x := 0) hy rfl (by omega) yl (by decide)
  have r8 := offset8 (i := 8) (x := 8) hy rfl (by omega) yl (by decide)
  have r16 := offset8 (i := 16) (x := 16) hy rfl (by omega) yl (by decide)
  have r24 := offset8 (i := 24) (x := 24) hy rfl (by omega) yl (by decide)
  have w0 : accessValid (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 d)) 8 = true :=
    offD (k := 0) h0 hd (by decide) (by omega) al dal (by decide)
  have w8 := offD (k := 8) h0 hd (by decide) (by omega) al dal (by decide)
  have w16 := offD (k := 16) h0 hd (by decide) (by omega) al dal (by decide)
  simp (disch := decide) only [writeFirstND,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,getReg_setMem,r0,r8,r16,r24,w0,w8,w16,↓reduceIte]
  simp

theorem firstBD_ok {s : MachineState} {a0 d y : Nat} (r : Nat) (h0 : s.getReg .x15 = bv a0)
    (hy : s.getReg .x27 = bv y) (hd : d+16 < 2048) (dal : d%8=0)
    (aw : Space a0 (d+24)) (yw : Readable y) :
    linearOK s (writeFirstBD d r) := by
  obtain ⟨_,ha,al⟩ := aw
  obtain ⟨hl,yl⟩ := yw
  have r0 := offset8 (i := 0) (x := 0) hy rfl (by omega) yl (by decide)
  have r8 := offset8 (i := 8) (x := 8) hy rfl (by omega) yl (by decide)
  have r16 := offset8 (i := 16) (x := 16) hy rfl (by omega) yl (by decide)
  have r24 := offset8 (i := 24) (x := 24) hy rfl (by omega) yl (by decide)
  have w0 : accessValid (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 d)) 8 = true :=
    offD (k := 0) h0 hd (by decide) (by omega) al dal (by decide)
  have w8 := offD (k := 8) h0 hd (by decide) (by omega) al dal (by decide)
  have w16 := offD (k := 16) h0 hd (by decide) (by omega) al dal (by decide)
  simp (disch := decide) only [writeFirstBD,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,getReg_setMem,r0,r8,r16,r24,w0,w8,w16,↓reduceIte]
  simp

theorem frameND {s : MachineState} {a0 d : Nat} (r : Nat) (h0 : s.getReg .x15 = bv a0)
    (hd : d+16 < 2048) (aw : Space a0 (d+24)) : Protect s (seq s (writeFirstND d r)) := by
  obtain ⟨lo,ha,_⟩ := aw
  intro p _ u
  have ne0 := apartD h0 (off := d) (by omega) lo (by omega) u
  have ne8 := apartD h0 (off := d+8) (by omega) lo (by omega) u
  have ne16 := apartD h0 (off := d+16) (by omega) lo (by omega) u
  simp (disch := decide) only [seq,writeFirstND,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
    MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
  simp only [memPC,memReg,memFar _ _ ne16,memFar _ _ ne8,memFar _ _ ne0]

theorem frameBD {s : MachineState} {a0 d : Nat} (r : Nat) (h0 : s.getReg .x15 = bv a0)
    (hd : d+16 < 2048) (aw : Space a0 (d+24)) : Protect s (seq s (writeFirstBD d r)) := by
  obtain ⟨lo,ha,_⟩ := aw
  intro p _ u
  have ne0 := apartD h0 (off := d) (by omega) lo (by omega) u
  have ne8 := apartD h0 (off := d+8) (by omega) lo (by omega) u
  have ne16 := apartD h0 (off := d+16) (by omega) lo (by omega) u
  simp (disch := decide) only [seq,writeFirstBD,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
    MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
  simp only [memPC,memReg,memFar _ _ ne16,memFar _ _ ne8,memFar _ _ ne0]

theorem field_stepAD {p a0 d b u y r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldAD d r) = true) (bd : p+16 ≤ 4919)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (h0 : s.getReg .x15 = bv a0) (c : Cursor (a0+d) b u (shiftF d s))
    (hy : s.getReg .x27 = bv y) (hd : d+16 < 2048) (dal : d%8=0)
    (aw : Space a0 (d+24)) (bw : Window b) (yw : Readable y) :
    Seg s (11+5*((u+r)/64)) 0 (fun v => At (p+16) v ∧ Stable s v ∧
      v.getReg .x15 = bv a0 ∧
      CursorX (a0+(d+24)) (b+8*((u+r)/64)) ((u+r)%64) (shiftF (d+24) v)) := by
  rw [fieldAD,covers_append] at cov
  rw [show 11+5*((u+r)/64) = 10+(1+5*((u+r)/64)) by omega]
  refine (straight pc cov.1 (firstND_ok r h0 hy hd dal aw yw)).bind (a := 1+5*((u+r)/64)) (b := 0) ?_
  rintro _ ⟨ht,rfl⟩
  let t := seq s (writeFirstND d r)
  have keep : Stable s t := ⟨frameND r h0 hd aw,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have su : s.getReg .x23 = bv u := (shiftF_reg d s (by decide)).symm.trans c.used
  have sl : s.getReg .x22 = bv b := (shiftF_reg d s (by decide)).symm.trans c.slow
  have x2 : t.getReg .x2 = bv (u+r) := by
    change s.getReg .x23 + signExtend12 (BitVec.ofNat 12 r) = _
    rw [su, smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have ct : Cursor a0 b u t := ⟨h0, sl, su⟩
  apply (tail_stepA (p := p+10) ht (by simpa [writeFirstND] using cov.2) (by omega) hu small ct x2
    (keep.x11.trans k64) bw).imp
  rintro v ⟨pv,sv,cv⟩
  rw [show p+10+6 = p+16 by omega] at pv
  have fv : (shiftF (d+24) v).getReg .x15 = bv (a0+(d+24)) := by
    rw [shiftF_x15, cv.fast]; exact BitVec.ofNat_add_ofNat a0 (d+24)
  exact ⟨pv, keep.trans sv, cv.fast, ⟨fv, (shiftF_reg (d+24) v (by decide)).trans cv.slow,
    (shiftF_reg (d+24) v (by decide)).trans cv.used⟩⟩

theorem field_stepBD {p a0 d b u y r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (fieldBD d r) = true) (bd : p+16 ≤ 4919)
    (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (h0 : s.getReg .x15 = bv a0) (c : CursorX (a0+d) b u (shiftF d s))
    (hy : s.getReg .x27 = bv y) (hd : d+16 < 2048) (dal : d%8=0)
    (aw : Space a0 (d+24)) (bw : Window b) (yw : Readable y) :
    Seg s (11+5*((u+r)/64)) 0 (fun v => At (p+16) v ∧ Stable s v ∧
      v.getReg .x15 = bv a0 ∧
      Cursor (a0+(d+24)) (b+8*((u+r)/64)) ((u+r)%64) (shiftF (d+24) v)) := by
  rw [fieldBD,covers_append] at cov
  rw [show 11+5*((u+r)/64) = 10+(1+5*((u+r)/64)) by omega]
  refine (straight pc cov.1 (firstBD_ok r h0 hy hd dal aw yw)).bind (a := 1+5*((u+r)/64)) (b := 0) ?_
  rintro _ ⟨ht,rfl⟩
  let t := seq s (writeFirstBD d r)
  have keep : Stable s t := ⟨frameBD r h0 hd aw,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have su : s.getReg .x2 = bv u := (shiftF_reg d s (by decide)).symm.trans c.used
  have sl : s.getReg .x22 = bv b := (shiftF_reg d s (by decide)).symm.trans c.slow
  have x23 : t.getReg .x23 = bv (u+r) := by
    change s.getReg .x2 + signExtend12 (BitVec.ofNat 12 r) = _
    rw [su, smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have ct : CursorX a0 b u t := ⟨h0, sl, su⟩
  apply (tail_stepB (p := p+10) ht (by simpa [writeFirstBD] using cov.2) (by omega) hu small ct x23
    (keep.x11.trans k64) bw).imp
  rintro v ⟨pv,sv,cv⟩
  rw [show p+10+6 = p+16 by omega] at pv
  have fv : (shiftF (d+24) v).getReg .x15 = bv (a0+(d+24)) := by
    rw [shiftF_x15, cv.fast]; exact BitVec.ofNat_add_ofNat a0 (d+24)
  exact ⟨pv, keep.trans sv, cv.fast, ⟨fv, (shiftF_reg (d+24) v (by decide)).trans cv.slow,
    (shiftF_reg (d+24) v (by decide)).trans cv.used⟩⟩

end C19B.Op
