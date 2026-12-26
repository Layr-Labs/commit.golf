import CommitGolfCandidate.C19B.OpenRoot
import CommitGolfCandidate.C19B.OpenPair

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000

/-! Two address calculations in the holes. The field-five writer selects the surviving
root or the newly built root at zero. Height seven always hashes the other block. -/
def fiveCode : List Instr := [
  .SRLI .x1 .x19 7,.MUL .x1 .x1 .x4,.ADD .x1 .x1 .x8,.SRLI .x3 .x19 6,
  .ANDI .x6 .x3 1,.SUB .x6 .x0 .x6,.ANDI .x10 .x6 576,.ADD .x10 .x1 .x10,
  .ADDI .x10 .x10 3776,.ANDI .x6 .x6 96,.ADD .x27 .x1 .x6,.ADDI .x27 .x27 4032,
  .SRLI .x1 .x19 5,.XOR .x1 .x1 .x3,.ANDI .x1 .x1 1,.SUB .x1 .x0 .x1,
  .AND .x27 .x27 .x1,.ADDI .x12 .x0 0]
def sevenCode : List Instr := [
  .SRLI .x1 .x19 7,.XORI .x1 .x1 1,.MUL .x1 .x1 .x4,.ADD .x10 .x1 .x8,
  .ADDI .x10 .x10 4064,.ADDI .x12 .x0 0,.ADDI .x27 .x0 0]
def sevenMask : List Instr := [.LD .x3 .x12 16,.SLLI .x3 .x3 18,.SRLI .x3 .x3 18,.SD .x12 .x3 16]
theorem five_code : covers 3550 fiveCode = true := by decide +kernel
theorem seven_code : covers 3590 sevenCode = true := by decide +kernel
theorem seven_mask : covers 3598 sevenMask = true := by decide +kernel

theorem five_ok (s : MachineState) : linearOK s fiveCode := by
  simp only [fiveCode,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
    instructionCycles,↓reduceIte,pcSet]; simp
theorem seven_ok (s : MachineState) : linearOK s sevenCode := by
  simp only [sevenCode,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
    instructionCycles,↓reduceIte,pcSet]; simp
theorem seven_mask_ok {s : MachineState} (h : s.getReg .x12 = bv 0) : linearOK s sevenMask := by
  have r16 := offset8 (i := 16) (x := 16) h rfl (by decide) (by decide) (by decide)
  simp (disch := decide) only [sevenMask,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,r16,↓reduceIte]
  simp

theorem xor_parts (n : Nat) : (n ^^^ 1) / 2 = n / 2 ∧ (n ^^^ 1) % 2 = 1 - n % 2 := by
  have half : (n ^^^ 1) / 2 = n / 2 := by
    have := Nat.shiftRight_xor_distrib (a := n) (b := 1) (i := 1)
    simpa [Nat.shiftRight_eq_div_pow] using this
  have md : (n ^^^ 1) % 2^1 = (n % 2^1) ^^^ (1 % 2^1) := Nat.xor_mod_two_pow
  rw [Nat.pow_one] at md
  refine ⟨half,?_⟩
  rcases Nat.mod_two_eq_zero_or_one n with h|h <;> rw [md,h] <;> rfl

def fiveX (n : Nat) := 4848661168+92160*(n/128)+576*(n/64%2)
def fiveY (n : Nat) := if n/32%2 = n/64%2 then 0 else 4848661424+92160*(n/128)+96*(n/64%2)
def sevenX (n : Nat) := 4848661456+92160*((n/128) ^^^ 1)

theorem lowBit (z : Word) : z &&& signExtend12 1 = bv (z.toNat%2) := by
  obtain ⟨n,e,h⟩ := bit1 z
  rw [← and1 e h]; exact e

theorem bv_mul_add (z : Word) (a : Word) (k : Nat) (hk : a = bv k) :
    z * 92160#64 + a = bv (k+92160*z.toNat) := by
  have hz : z = bv z.toNat := by simp [bv]
  conv_lhs => rw [hz,hk]
  rw [bv,BitVec.ofNat_mul_ofNat,BitVec.ofNat_add_ofNat,Nat.add_comm,Nat.mul_comm]

theorem x_five {s : MachineState} (x4 : s.getReg .x4 = 92160#64) (x8 : s.getReg .x8 = 4848661488#64) :
    (seq s fiveCode).getReg .x10 = bv (fiveX (s.getReg .x19).toNat) := by
  let z := s.getReg .x19
  change ((z >>> (7:Nat)) * s.getReg .x4 + s.getReg .x8 +
    ((0 - ((z >>> (6:Nat)) &&& signExtend12 1)) &&& signExtend12 576)) + signExtend12 3776 = bv (fiveX z.toNat)
  rw [x4,x8,lowBit,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  rw [BitVec.add_assoc,BitVec.add_assoc]
  unfold fiveX
  rw [show 2^6=64 by decide,Nat.add_right_comm 4848661168]
  rcases Nat.mod_two_eq_zero_or_one (z.toNat/64) with h|h
  · rw [h,bv_mul_add _ _ 4848661168 (by decide),BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  · rw [h,bv_mul_add _ _ 4848661744 (by decide),BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]

theorem y_five {s : MachineState} (x4 : s.getReg .x4 = 92160#64) (x8 : s.getReg .x8 = 4848661488#64) :
    (seq s fiveCode).getReg .x27 = bv (fiveY (s.getReg .x19).toNat) := by
  let z := s.getReg .x19
  change (((z >>> (7:Nat)) * s.getReg .x4 + s.getReg .x8 +
    ((0 - ((z >>> (6:Nat)) &&& signExtend12 1)) &&& signExtend12 96)) + signExtend12 4032) &&&
    (0 - (((z >>> (5:Nat)) ^^^ (z >>> (6:Nat))) &&& signExtend12 1)) = bv (fiveY z.toNat)
  have md : (z.toNat/32 ^^^ z.toNat/64) % 2 = z.toNat/32%2 ^^^ z.toNat/64%2 :=
    Nat.xor_mod_two_pow (n := 1)
  rw [x4,x8,lowBit,lowBit,BitVec.toNat_xor,BitVec.toNat_ushiftRight,BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,show 2^5=32 by decide,show 2^6=64 by decide,md]
  have one (v : Word) : v &&& (0 - bv 1) = v := by
    rw [show 0 - bv 1 = BitVec.allOnes 64 by decide,BitVec.and_allOnes]
  have zero (v : Word) : v &&& (0 - bv 0) = bv 0 := by simp [bv]
  unfold fiveY
  rcases Nat.mod_two_eq_zero_or_one (z.toNat/32) with h|h <;>
    rcases Nat.mod_two_eq_zero_or_one (z.toNat/64) with g|g <;> rw [h,g] <;>
    simp only [show (0:Nat) ^^^ 0=0 by decide,show (1:Nat) ^^^ 1=0 by decide,
      show (1:Nat) ^^^ 0=1 by decide,show (0:Nat) ^^^ 1=1 by decide,zero,one,↓reduceIte,Nat.zero_ne_one,Nat.one_ne_zero]
  all_goals
    rw [BitVec.add_assoc,BitVec.add_assoc,Nat.add_right_comm 4848661424]
    first | rw [bv_mul_add _ _ 4848661424 (by decide)] | rw [bv_mul_add _ _ 4848661520 (by decide)]
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]

theorem x_seven {s : MachineState} (x4 : s.getReg .x4 = 92160#64) (x8 : s.getReg .x8 = 4848661488#64) :
    (seq s sevenCode).getReg .x10 = bv (sevenX (s.getReg .x19).toNat) := by
  change ((s.getReg .x19 >>> (7:Nat)) ^^^ signExtend12 1) * s.getReg .x4 + s.getReg .x8 + signExtend12 4064 = _
  rw [x4,x8,BitVec.add_assoc,bv_mul_add _ _ 4848661456 (by decide),BitVec.toNat_xor,
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow];rfl

theorem five_row {s : MachineState} (lo : Low s) (k : Consts s) :
    Row (fiveX (s.getReg .x19).toNat) 0 ((seq s fiveCode).getReg .x6).toNat (seq s fiveCode) :=
  ⟨lo.tag,x_five k.x4 k.x8,lo.bytes,rfl,lo.kind,by rw [bv,BitVec.ofNat_toNat,BitVec.setWidth_eq]⟩

theorem seven_row {s : MachineState} (tag : s.getReg .x5 = 0) (len : s.getReg .x11 = 64)
    (kind : s.getReg .x13 = 0) (x4 : s.getReg .x4 = 92160#64) (x8 : s.getReg .x8 = 4848661488#64) :
    Row (sevenX (s.getReg .x19).toNat) 0 (s.getReg .x6).toNat (seq s sevenCode) :=
  ⟨tag,x_seven x4 x8,len,rfl,kind,by rw [bv,BitVec.ofNat_toNat,BitVec.setWidth_eq];rfl⟩

theorem sevenMaskStable {s : MachineState} (dst : s.getReg .x12 = bv 0) : Stable s (seq s sevenMask) := by
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have k := store8 (i:=16) (x:=16) (s:=s) dst rfl (by decide) (by decide +kernel)
  intro x lo hi
  exact k _ x lo hi

end C19B.Op
