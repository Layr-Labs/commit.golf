import CommitGolfCandidate.C19B.OpenStep

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! Alignment and index-buffer frames used by the remainder writer.
A and B are absolute byte addresses. U is the number of bits in the carry. -/
abbrev bv := BitVec.ofNat 64

def Window (a : Nat) : Prop :=
  34359738368 ≤ a ∧ a + 40 ≤ 68719476736 ∧ a % 8 = 0

def Readable (a : Nat) : Prop :=
  a + 32 ≤ 68719476736 ∧ a % 8 = 0

def Protect (s v : MachineState) : Prop :=
  ∀ a : Word, 17179869184 ≤ a.toNat → a.toNat < 34359738368 → v.mem a = s.mem a

theorem Protect.trans {s t u : MachineState} (a : Protect s t) (b : Protect t u) :
    Protect s u := fun x l r => (b x l r).trans (a x l r)
theorem Protect.refl (s : MachineState) : Protect s s := fun _ _ _ => rfl

/-- Record-loop constants kept in otherwise unused registers: the salt mask (`x4`), the
pair stride `208` (`x29`) and the first height-one row source offset (`x31 = x28+168`). -/
def Hi (s : MachineState) : Word × Word × Word × Word × Word × Word :=
  (s.getReg .x4, s.getReg .x29, s.getReg .x31, s.getReg .x8, s.getReg .x30, s.getReg .x7)

structure Stable (s t : MachineState) : Prop where
  frame : Protect s t
  x5 : t.getReg .x5 = s.getReg .x5
  x9 : t.getReg .x9 = s.getReg .x9
  x11 : t.getReg .x11 = s.getReg .x11
  x12 : t.getReg .x12 = s.getReg .x12
  x13 : t.getReg .x13 = s.getReg .x13
  x14 : t.getReg .x14 = s.getReg .x14
  x16 : t.getReg .x16 = s.getReg .x16
  x17 : t.getReg .x17 = s.getReg .x17
  x18 : t.getReg .x18 = s.getReg .x18
  x19 : t.getReg .x19 = s.getReg .x19
  x20 : t.getReg .x20 = s.getReg .x20
  x21 : t.getReg .x21 = s.getReg .x21
  x25 : t.getReg .x25 = s.getReg .x25
  x26 : t.getReg .x26 = s.getReg .x26
  x28 : t.getReg .x28 = s.getReg .x28
  hi : Hi t = Hi s

theorem Stable.trans {s v t : MachineState} (a : Stable s v) (b : Stable v t) :
    Stable s t :=
  ⟨a.frame.trans b.frame,b.x5.trans a.x5,b.x9.trans a.x9,b.x11.trans a.x11,
    b.x12.trans a.x12,b.x13.trans a.x13,b.x14.trans a.x14,b.x16.trans a.x16,b.x17.trans a.x17,b.x18.trans a.x18,
    b.x19.trans a.x19,b.x20.trans a.x20,b.x21.trans a.x21,b.x25.trans a.x25,
    b.x26.trans a.x26,b.x28.trans a.x28,b.hi.trans a.hi⟩

structure Cursor (a b u : Nat) (s : MachineState) : Prop where
  fast : s.getReg .x15 = bv a
  slow : s.getReg .x22 = bv b
  used : s.getReg .x23 = bv u

theorem offset8 {a x : Nat} {r : Word} {i : BitVec 12} (h : r = bv a)
    (e : signExtend12 i = bv x) (room : a + x + 8 ≤ 68719476736)
    (align : a % 8 = 0) (off : x%8 = 0) :
    accessValid (r + signExtend12 i) 8 = true := by
  rw [h,e]
  unfold bv
  rw [BitVec.ofNat_add_ofNat]
  simp [accessValid,rangeValid,MEMORY_BYTES,BitVec.toNat_ofNat]; omega

theorem store8 {s : MachineState} {a x : Nat} {r : Word} {i : BitVec 12}
    (h : r = bv a) (e : signExtend12 i = bv x)
    (room : a+x+8 ≤ 68719476736)
    (safe : a+x+8 ≤ 17179869184 ∨ 34359738368 ≤ a+x) (v : Word) :
    Protect s (s.setMem (r + signExtend12 i) v) := by
  intro p lo hi
  have ne : p ≠ r + signExtend12 i := by
    intro eq
    rw [h,e] at eq
    unfold bv at eq
    rw [BitVec.ofNat_add_ofNat] at eq
    rw [eq,BitVec.toNat_ofNat,two_pow_64] at lo hi; omega
  simp [MachineState.setMem,ne]

theorem pcSet (s : MachineState) (x : Word) : (s.setPC x).pc = x := rfl

def writeFirst (r : Nat) : List Instr :=
  [.LD .x1 .x27 0, .SD .x15 .x1 0, .LD .x1 .x27 8, .SD .x15 .x1 8,
   .LD .x1 .x27 16, .SD .x15 .x1 16, .ADDI .x15 .x15 24,
   .LD .x1 .x27 24, .SLLI .x1 .x1 (BitVec.ofNat 6 (64-r)), .SRLI .x1 .x1 (BitVec.ofNat 6 (64-r)),
   .SLL .x2 .x1 .x23, .OR .x24 .x24 .x2, .ADDI .x2 .x23 (BitVec.ofNat 12 r), .ADDI .x3 .x0 64]

def spill : List Instr :=
  [.SUB .x3 .x3 .x23, .SD .x22 .x24 0, .SRL .x24 .x1 .x3, .ADDI .x2 .x2 4032, .ADDI .x22 .x22 8]
def field (r : Nat) : List Instr :=
  writeFirst r ++ (.BLTU .x2 .x3 24 :: (spill ++ [.ADDI .x23 .x2 0]))

theorem first_ok {s : MachineState} {a y : Nat} (r : Nat) (h : s.getReg .x15 = bv a)
    (hy : s.getReg .x27 = bv y) (aw : Window a) (yw : Readable y) :
    linearOK s (writeFirst r) := by
  obtain ⟨_,ha,al⟩ := aw
  obtain ⟨hl,yl⟩ := yw
  have r0 := offset8 (i := 0) (x := 0) hy rfl (by omega) yl (by decide)
  have r8 := offset8 (i := 8) (x := 8) hy rfl (by omega) yl (by decide)
  have r16 := offset8 (i := 16) (x := 16) hy rfl (by omega) yl (by decide)
  have r24 := offset8 (i := 24) (x := 24) hy rfl (by omega) yl (by decide)
  have w0 := offset8 (i := 0) (x := 0) h rfl (by omega) al (by decide)
  have w8 := offset8 (i := 8) (x := 8) h rfl (by omega) al (by decide)
  have w16 := offset8 (i := 16) (x := 16) h rfl (by omega) al (by decide)
  simp (disch := decide) only [writeFirst,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,getReg_setMem,r0,r8,r16,r24,w0,w8,w16,↓reduceIte]
  simp

theorem memPC (s : MachineState) (x : Word) : (s.setPC x).mem = s.mem := rfl
theorem memReg (s : MachineState) (r : Reg) (x : Word) : (s.setReg r x).mem = s.mem := by cases r <;> rfl
theorem memFar (s : MachineState) {a p : Word} (v : Word)
    (ne : p ≠ a) : (s.setMem a v).mem p = s.mem p := by simp [MachineState.setMem,ne]

theorem first_frame {s : MachineState} {a : Nat} (r : Nat) (h : s.getReg .x15 = bv a)
    (aw : Window a) : Protect s (seq s (writeFirst r)) := by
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
  simp (disch := decide) only [seq,writeFirst,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
    MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
  simp only [memPC,memReg,memFar _ _ ne16,memFar _ _ ne8,memFar _ _ ne0]

end C19B.Op
