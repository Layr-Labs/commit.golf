import CommitGolfCandidate.C19B.OpenMark

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! Effect of one unrolled DFS slot, including the unconditional halfword
store and the conditional increment of the height-16 count. -/
open GradedTwoPermutation.Sampling

structure Scan (k : Nat) (gs : List Nat) (f l : Nat) (s : MachineState) : Prop extends Base k s where
  flags : WMarks s gs
  begin : s.getReg .x20 = 8192
  endPtr : s.getReg .x21 = w (8192+2*f)
  count : s.getReg .x26 = w f
  lower : s.getReg .x27 = w l

def byteR (s : MachineState) (n : Nat) : Word :=
  (s.getByte (s.getReg .x0 + signExtend12 (BitVec.ofNat 12 (1024+n)))).zeroExtend 64

def pulse (s : MachineState) (n : Nat) : Word := byteR s (n/2) ^^^ byteR s n

theorem offset_of_small {x : Nat} (h : x < 2048) :
    signExtend12 (BitVec.ofNat 12 x) = w x := by
  apply BitVec.eq_of_toNat_eq
  rw [signExtend12,BitVec.toNat_signExtend,BitVec.msb_eq_decide,BitVec.toNat_setWidth_of_le (by decide)]
  simp only [w,BitVec.toNat_ofNat,two_pow_64]
  rw [decide_eq_false (by omega)]; simp; omega

theorem byte_addr (s : MachineState) (n : Nat) (lt : n < 1024) :
    s.getReg .x0 + signExtend12 (BitVec.ofNat 12 (1024+n)) = w (1024+n) := by
  rw [offset_of_small (by omega),show s.getReg .x0 = 0#64 by rfl,BitVec.zero_add]

theorem byte_valid (s : MachineState) (n : Nat) (lt : n < 1024) :
    accessValid (s.getReg .x0 + signExtend12 (BitVec.ofNat 12 (1024+n))) 1 = true := by
  rw [byte_addr s n lt]
  simp [accessValid,rangeValid,w,MEMORY_BYTES,BitVec.toNat_ofNat]; omega

theorem slot_ok {s : MachineState} {n f : Nat} (lt : n < 1024) (size : f ≤ 1000)
    (endPtr : s.getReg .x21 = w (8192+2*f)) : linearOK s (scanStep n) := by
  have ok : accessValid (s.getReg .x21 + signExtend12 0) 2 = true := by
    rw [endPtr,show signExtend12 0 = 0#64 by decide,BitVec.add_zero]
    simp [accessValid,rangeValid,w,MEMORY_BYTES,BitVec.toNat_ofNat]; omega
  have v := byte_valid s n lt
  have u := byte_valid s (n/2) (by omega)
  unfold scanStep; split <;>
    simp (disch := decide) only [scanHead,List.cons_append,List.nil_append,linearOK,ordinaryStep,
      memoryArgumentsValid,memAccess,execInstrBr,instructionCycles,pcPut,MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,ok,v,u,↓reduceIte] <;> simp

theorem slot_price (n : Nat) : price (scanStep n) = (scanStep n).length := by
  unfold scanStep; split <;> rfl

theorem low_store {s : MachineState} {k f : Nat} (ld : Loaded s k) (lim : k ≤ 16777216)
    (size : f ≤ 1000) (a : Word) (eq : a = w (8192+2*f)) (v : BitVec 16) :
    Loaded (s.setHalfword a v) k := by
  intro j hj
  have e : w (17179869184+8*j) ≠ alignToDword a := by
    intro e'
    have b := congrArg BitVec.toNat e'
    rw [eq,align_toNat] at b
    simp only [w,BitVec.toNat_ofNat,two_pow_64] at b
    omega
  have m : (s.setHalfword a v).getMem (w (17179869184+8*j)) = s.getMem (w (17179869184+8*j)) := by
    simp [MachineState.getMem,MachineState.setHalfword,MachineState.setMem,e]
  exact (congrArg BitVec.toNat m).trans_lt (ld j hj)

/-- A queue store keeps the full marking, which the checker's scan reads. -/
theorem store_marks {s : MachineState} {gs : List Nat} {f : Nat} (h : Marks s gs)
    (size : f ≤ 1000) (a : Word) (eq : a = w (8192+2*f)) (v : BitVec 16) :
    Marks (s.setHalfword a v) gs := by
  intro d n hd b
  have lt := lvl_lt b
  have lo : 8192 ≤ a.toNat := by rw [eq,w,BitVec.toNat_ofNat,two_pow_64]; omega
  rw [← h d n hd b]
  simp only [flag,mb,MachineState.getByte,MachineState.getMem]
  rw [setHalfword_low (by decide : 8192%8 = 0) lo _
    (by rw [align_toNat,BitVec.toNat_ofNat,two_pow_64]; omega)]

theorem store_flags {s : MachineState} {gs : List Nat} {f : Nat} (h : WMarks s gs)
    (size : f ≤ 1000) (a : Word) (eq : a = w (8192+2*f)) (v : BitVec 16) :
    WMarks (s.setHalfword a v) gs := by
  intro d n hd ok b
  have lt := lvl_lt b
  have lo : 8192 ≤ a.toNat := by rw [eq,w,BitVec.toNat_ofNat,two_pow_64]; omega
  rw [← h d n hd ok b]
  simp only [flag,mb,MachineState.getByte,MachineState.getMem]
  rw [setHalfword_low (by decide : 8192%8 = 0) lo _
    (by rw [align_toNat,BitVec.toNat_ofNat,two_pow_64]; omega)]

end C19B.Op
