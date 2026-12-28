import CommitGolfCandidate.C19B.OpenCall

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! A row of a height loop. The scratch write at offset 30 is present
only on the four higher levels. The source stride is 416 or 64. -/
structure Save (s v : MachineState) : Prop where
  rest : Rest s v
  x11 : v.getReg .x11 = s.getReg .x11
  x13 : v.getReg .x13 = s.getReg .x13
  x19 : v.getReg .x19 = s.getReg .x19
  x26 : v.getReg .x26 = s.getReg .x26

theorem Save.trans {s t v : MachineState} (h : Save s t) (g : Save t v) : Save s v :=
  ⟨h.rest.trans g.rest,g.x11.trans h.x11,g.x13.trans h.x13,g.x19.trans h.x19,g.x26.trans h.x26⟩
theorem Stable.save {s t : MachineState} (h : Stable s t) : Save s t :=
  ⟨h.rest,h.x11,h.x13,h.x19,h.x26⟩
theorem SameRegs.trans {s t v : MachineState} (h : SameRegs s t) (g : SameRegs t v) : SameRegs s v :=
  ⟨h.frame.trans g.frame,fun r => (g.reg r).trans (h.reg r)⟩

structure Row (x y n : Nat) (s : MachineState) : Prop where
  tag : s.getReg .x5 = 0
  source : s.getReg .x10 = bv x
  bytes : s.getReg .x11 = 64
  dst : s.getReg .x12 = bv y
  kind : s.getReg .x13 = 0
  count : s.getReg .x6 = bv n

theorem Row.move {x y n : Nat} {s t : MachineState} (h : Row x y n s) (g : SameRegs s t) :
    Row x y n t :=
  ⟨(g.reg _).trans h.tag,(g.reg _).trans h.source,(g.reg _).trans h.bytes,
   (g.reg _).trans h.dst,(g.reg _).trans h.kind,(g.reg _).trans h.count⟩

theorem compress {s : MachineState} {p x y n : Nat} (pc : At p s) (op : atWord p = some .ECALL)
    (row : Row x y n s) (xa : x%8=0) (ya : y%8=0)
    (xb : x+64 ≤ 68719476736) (yb : y ≤ 8192) :
    Seg s 8 1 (fun v => At (p+1) v ∧ SameRegs s v) := by
  have X : regs s .x10 = x := by
    rw [regs,row.source,bv,BitVec.toNat_ofNat,two_pow_64,Nat.mod_eq_of_lt (by omega)]
  have Y : regs s .x12 = y := by
    rw [regs,row.dst,bv,BitVec.toNat_ofNat,two_pow_64,Nat.mod_eq_of_lt (by omega)]
  refine ask pc op row.tag (Y.le.trans yb) ?_
  exact Prover.oracle_ok (k := 0) (by rw [regs,row.kind];rfl) (by decide)
    (by rw [regs,row.bytes];rfl) (X.symm ▸ xa) (Y.symm ▸ ya) (by rw [X];exact xb) (by rw [Y];simp;omega)

/-- Repack W2 at offset 16 to its low r bits; x5 is zero again before the next syscall. -/
def mask5 (r : Nat) : List Instr :=
  [.LD .x5 .x12 16, .SLLI .x5 .x5 (BitVec.ofNat 6 (64-r)),
   .SRLI .x5 .x5 (BitVec.ofNat 6 (64-r)), .SD .x12 .x5 16, .ADDI .x5 .x0 0]

theorem mask5_ok {s : MachineState} {y : Nat} (r : Nat) (dst : s.getReg .x12 = bv y)
    (al : y%8=0) (hi : y+40 ≤ 68719476736) : linearOK s (mask5 r) := by
  have good := offset8 (i := 16) (x := 16) dst rfl (by omega) al (by decide)
  simp (disch := decide) only [mask5,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,getReg_setMem,good,↓reduceIte]
  simp

theorem mask5_regs {s : MachineState} (r : Nat) (tag : s.getReg .x5 = 0) (a : Reg) :
    (seq s (mask5 r)).getReg a = s.getReg a := by
  cases a <;> first | rfl | exact tag.symm

theorem mask5_seg {s : MachineState} {p r y : Nat} (pc : At p s) (op : covers p (mask5 r) = true)
    (dst : s.getReg .x12 = bv y) (al : y%8=0) (hi : y+40 ≤ 68719476736)
    (sep : y+24 ≤ 17179869184 ∨ 34359738368 ≤ y+16) (tag : s.getReg .x5 = 0) :
    Seg s 5 0 (fun v => At (p+5) v ∧ SameRegs s v) := by
  apply (straight pc op (mask5_ok r dst al hi)).imp
  rintro _ ⟨pt,rfl⟩
  refine ⟨pt,?_,mask5_regs r tag⟩
  intro z lo up
  have ne : z ≠ s.getReg .x12 + signExtend12 16 := by
    intro eq
    rw [dst,show signExtend12 16 = bv 16 by rfl,bv,BitVec.ofNat_add_ofNat] at eq
    rw [eq,BitVec.toNat_ofNat,two_pow_64] at lo up; omega
  change z ≠ s.regs .x12 + signExtend12 16 at ne
  simp (disch := decide) [seq,mask5,execInstrBr,MachineState.setMem,MachineState.getReg,
    MachineState.setReg,MachineState.setPC]
  exact fun eq => (ne eq).elim

def trimOp (p extra : Nat) : Prop :=
  (extra = 5 ∧ covers p (mask5 46) = true) ∨ extra = 0 ∨ (extra = 1 ∧ atWord p = some (.SH .x12 .x0 22))

theorem trim {s : MachineState} {p extra y : Nat} (pc : At p s) (op : trimOp p extra)
    (dst : s.getReg .x12 = bv y) (ya : y%8=0) (yb : y ≤ 8192) (tag : s.getReg .x5 = 0) :
    Seg s extra 0 (fun v => At (p+extra) v ∧ SameRegs s v) := by
  rcases op with ⟨rfl,op⟩|rfl|⟨rfl,op⟩
  · exact mask5_seg pc op dst ya (by omega) (by omega) tag
  · exact Seg.refl ⟨pc,Protect.refl _,fun _ => rfl⟩
  have bound : p < 10819 := by by_contra h; simp [atWord,h] at op
  have loc : (s.getReg .x12+signExtend12 22).toNat = y+22 := by
    rw [dst,bv,show signExtend12 22=BitVec.ofNat 64 22 by rfl,BitVec.ofNat_add_ofNat,
      BitVec.toNat_ofNat,two_pow_64,Nat.mod_eq_of_lt (by omega)]
  have ok : accessValid (s.getReg .x12+signExtend12 22) 2 = true := by
    simp only [accessValid,rangeValid,loc,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq];omega
  apply ord pc op (by simp) (t := execInstrBr s (.SH .x12 .x0 22))
    (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,ok,↓reduceIte]) rfl (by decide)
  refine ⟨pc_next pc (by omega),?_,fun r => by cases r <;> rfl⟩
  intro a lo _
  have ne : a ≠ alignToDword (s.getReg .x12+signExtend12 22) := by
    intro eq; rw [eq,align_toNat,loc] at lo;omega
  change (s.setHalfword (s.getReg .x12 + signExtend12 22) _).mem a = _
  exact memFar _ _ ne

def incRow (d : Nat) : List Instr :=
  [.ADDI .x10 .x10 (BitVec.ofNat 12 d),.ADDI .x12 .x12 32,.ADDI .x6 .x6 4095]

theorem inc {s : MachineState} {p d x y n a b u : Nat} (pc : At p s)
    (cov : covers p (incRow d) = true) (hd : d < 2048)
    (h : Row x y (n+1) s) (cur : Cursor a b u s) :
    Seg s 3 0 (fun v => At (p+3) v ∧ Save s v ∧ Row (x+d) (y+32) n v ∧ Cursor a b u v) := by
  have ok : linearOK s (incRow d) := by
    simp only [incRow,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have e : s.getReg .x6 + signExtend12 4095 = bv n := by
    rw [h.count,bv,← BitVec.ofNat_add_ofNat,BitVec.add_assoc,
      show BitVec.ofNat 64 1 + signExtend12 4095 = 0#64 by rfl,BitVec.add_zero]
  have sx : s.getReg .x10 + signExtend12 (BitVec.ofNat 12 d) = bv (x+d) := by
    rw [h.source,smallOff hd];exact BitVec.ofNat_add_ofNat _ _
  have sy : s.getReg .x12 + signExtend12 32 = bv (y+32) := by
    rw [h.dst];exact BitVec.ofNat_add_ofNat y 32
  apply (straight pc cov ok).imp
  rintro _ ⟨pt,rfl⟩
  exact ⟨pt,⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,
    ⟨h.tag,sx,h.bytes,sy,h.kind,e⟩,cur.fast,cur.slow,cur.used⟩

end C19B.Op
