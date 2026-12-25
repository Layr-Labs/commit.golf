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

/-- The 238-bit trim of a scratch row: keep the low 46 bits of the top word. -/
def trim238 : List Instr := [.LD .x1 .x12 24, .SLLI .x1 .x1 18, .SRLI .x1 .x1 18, .SD .x12 .x1 24]

def trimOp (p extra : Nat) : Prop :=
  extra = 0 ∨ (extra = 1 ∧ atWord p = some (.SH .x12 .x0 30)) ∨
    (extra = 4 ∧ covers p trim238 = true)

/-- What a trim keeps: every register but the work register `x1`, and the protected memory. -/
structure SameX1 (s t : MachineState) : Prop where
  frame : Protect s t
  reg : ∀ r, r ≠ .x1 → t.getReg r = s.getReg r

theorem SameRegs.x1 {s t : MachineState} (h : SameRegs s t) : SameX1 s t :=
  ⟨h.frame,fun r _ => h.reg r⟩
theorem SameX1.trans {s t v : MachineState} (h : SameX1 s t) (g : SameX1 t v) : SameX1 s v :=
  ⟨h.frame.trans g.frame,fun r hr => (g.reg r hr).trans (h.reg r hr)⟩
theorem SameX1.stable {s t : MachineState} (h : SameX1 s t) : Stable s t :=
  ⟨h.frame,h.reg _ (by decide),h.reg _ (by decide),h.reg _ (by decide),h.reg _ (by decide),
    h.reg _ (by decide),h.reg _ (by decide),h.reg _ (by decide),h.reg _ (by decide),
    h.reg _ (by decide),h.reg _ (by decide),h.reg _ (by decide),h.reg _ (by decide),
    h.reg _ (by decide),h.reg _ (by decide),h.reg _ (by decide),
    by simp only [Hi,h.reg _ (by decide : Reg.x4 ≠ .x1),h.reg _ (by decide : Reg.x29 ≠ .x1),
      h.reg _ (by decide : Reg.x31 ≠ .x1),h.reg _ (by decide : Reg.x8 ≠ .x1),
      h.reg _ (by decide : Reg.x30 ≠ .x1),h.reg _ (by decide : Reg.x7 ≠ .x1)]⟩
theorem SameX1.cursor {s t : MachineState} (h : SameX1 s t) {a b u : Nat}
    (c : Cursor a b u s) : Cursor a b u t :=
  ⟨(h.reg _ (by decide)).trans c.fast,(h.reg _ (by decide)).trans c.slow,(h.reg _ (by decide)).trans c.used⟩

theorem Row.moveX {x y n : Nat} {s t : MachineState} (h : Row x y n s) (g : SameX1 s t) :
    Row x y n t :=
  ⟨(g.reg _ (by decide)).trans h.tag,(g.reg _ (by decide)).trans h.source,(g.reg _ (by decide)).trans h.bytes,
   (g.reg _ (by decide)).trans h.dst,(g.reg _ (by decide)).trans h.kind,(g.reg _ (by decide)).trans h.count⟩

theorem trim238_ok {s : MachineState} {y : Nat} (dst : s.getReg .x12 = bv y) (ya : y%8=0)
    (yb : y ≤ 8192) : linearOK s trim238 := by
  have r24 := offset8 (i := 24) (x := 24) dst rfl (by omega) ya (by decide)
  simp (disch := decide) only [trim238,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,r24,↓reduceIte]
  simp

theorem trim238_same {s : MachineState} {y : Nat} (dst : s.getReg .x12 = bv y)
    (yb : y ≤ 8192) : SameX1 s (seq s trim238) := by
  refine ⟨?_,fun r hr => ?_⟩
  · intro a lo _
    have ne : a ≠ s.getReg .x12 + signExtend12 24 := by
      intro eq
      rw [dst,show signExtend12 (24 : BitVec 12) = bv 24 from rfl] at eq
      unfold bv at eq; rw [BitVec.ofNat_add_ofNat] at eq
      rw [eq,BitVec.toNat_ofNat,two_pow_64] at lo
      omega
    simp (disch := decide) only [seq,trim238,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
    simp only [memPC,memReg,memFar _ _ ne]
  · cases r <;> first | exact absurd rfl hr | rfl

theorem trim {s : MachineState} {p extra y : Nat} (pc : At p s) (op : trimOp p extra)
    (dst : s.getReg .x12 = bv y) (ya : y%8=0) (yb : y ≤ 8192) :
    Seg s extra 0 (fun v => At (p+extra) v ∧ SameX1 s v) := by
  rcases op with rfl|⟨rfl,op⟩|⟨rfl,cov⟩
  · exact Seg.refl ⟨pc,Protect.refl _,fun _ _ => rfl⟩
  rotate_left
  · apply (straight pc cov (trim238_ok dst ya yb)).imp
    rintro _ ⟨pt,rfl⟩
    exact ⟨pt,trim238_same dst yb⟩
  have bound : p < 10819 := by by_contra h; simp [atWord,h] at op
  have loc : (s.getReg .x12+signExtend12 30).toNat = y+30 := by
    rw [dst,bv,show signExtend12 30=BitVec.ofNat 64 30 by rfl,BitVec.ofNat_add_ofNat,
      BitVec.toNat_ofNat,two_pow_64,Nat.mod_eq_of_lt (by omega)]
  have ok : accessValid (s.getReg .x12+signExtend12 30) 2 = true := by
    simp only [accessValid,rangeValid,loc,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq];omega
  apply ord pc op (by simp) (t := execInstrBr s (.SH .x12 .x0 30))
    (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,ok,↓reduceIte]) rfl (by decide)
  refine ⟨pc_next pc (by omega),?_,fun r _ => by cases r <;> rfl⟩
  intro a lo _
  have ne : a ≠ alignToDword (s.getReg .x12+signExtend12 30) := by
    intro eq; rw [eq,align_toNat,loc] at lo;omega
  change (s.setHalfword (s.getReg .x12 + signExtend12 30) _).mem a = _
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
