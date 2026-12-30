import CommitGolfCandidate.C19B.OpenBudget
import CommitGolfCandidate.C20B.Carry

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem address_ne {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) (ne : a ≠ b) :
    bv a ≠ bv b := by
  intro h
  exact ne (by simpa only [bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    using congrArg BitVec.toNat h)

def storeFast (s : MachineState) (a y : Nat) : MachineState :=
  ((s.setMem (bv a) (s.getMem (bv y))).setMem (bv (a+8))
    (s.getMem (bv (y+8)))).setMem (bv (a+16)) (s.getMem (bv (y+24)))

/-- The first fourteen instructions copy three unchanged source words (`W0, W1, W3`) and
append the low width-many bits of the third word (`W2`) to the carry register. -/
theorem write_first_values {s : MachineState} {a b u y r : Nat}
    (c : Cursor a b u s) (src : s.getReg .x27 = bv y) (hi : a+24 < 2^64)
    (sep : y+32 ≤ a) (used : u < 64) :
    let t := seq s (writeFirst r)
    t.mem = (storeFast s a y).mem ∧
    t.getReg .x1 = maskRemainder (s.getMem (bv (y+16))) r ∧
    t.getReg .x24 = (s.getReg .x24 ||| (maskRemainder (s.getMem (bv (y+16))) r <<< u)) := by
  have addOff (base : Nat) (off : Nat) (h : off < 2048) :
      bv base + signExtend12 (BitVec.ofNat 12 off) = bv (base+off) := by
    rw [smallOff h]
    exact BitVec.ofNat_add_ofNat _ _
  have d8 : bv (y+8) ≠ bv a := address_ne (by omega) (by omega) (by omega)
  have d16 : bv (y+16) ≠ bv a := address_ne (by omega) (by omega) (by omega)
  have d16' : bv (y+16) ≠ bv (a+8) := address_ne (by omega) (by omega) (by omega)
  have d16'' : bv (y+16) ≠ bv (a+16) := address_ne (by omega) (by omega) (by omega)
  have d24 : bv (y+24) ≠ bv a := address_ne (by omega) (by omega) (by omega)
  have d24' : bv (y+24) ≠ bv (a+8) := address_ne (by omega) (by omega) (by omega)
  have shift : u % 18446744073709551616 % 64 = u := by omega
  have add0 (base : Nat) : bv base + signExtend12 0 = bv base := by
    simpa using addOff base 0 (by decide)
  have add8 (base : Nat) : bv base + signExtend12 8 = bv (base+8) := addOff base 8 (by decide)
  have add16 (base : Nat) : bv base + signExtend12 16 = bv (base+16) := addOff base 16 (by decide)
  have add24 (base : Nat) : bv base + signExtend12 24 = bv (base+24) := addOff base 24 (by decide)
  simp (disch := decide) only [seq, writeFirst, List.foldl_cons, List.foldl_nil, execInstrBr,
    MachineState.getReg_setPC, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq,
    getReg_setMem, MachineState.getMem_setPC, MachineState.getMem_setReg, memPC, memReg,
    c.fast, c.used, src, add0, add8, add16, add24, shift, BitVec.toNat_ofNat,
    MachineState.getMem_setMem_ne d8, MachineState.getMem_setMem_ne d16,
    MachineState.getMem_setMem_ne d16', MachineState.getMem_setMem_ne d16'',
    MachineState.getMem_setMem_ne d24, MachineState.getMem_setMem_ne d24',
    storeFast, maskRemainder, Nat.reducePow, and_true]
  rfl

/-- The spill writes the assembled word and retains only the bits beyond
the boundary. The shift count is strictly less than 64 on this branch. -/
theorem spill_values {s : MachineState} {b u r : Nat} (slow : s.getReg .x22 = bv b)
    (used : s.getReg .x23 = bv u) (size : s.getReg .x3 = bv 64)
    (hu : u < 64) (hr : r < 64) (h : 64 ≤ u+r) :
    let t := seq s spill
    t.mem = (s.setMem (bv b) (s.getReg .x24)).mem ∧
    t.getReg .x24 = (s.getReg .x1 >>> (64-u)) := by
  have sh : (s.getReg .x3 - s.getReg .x23).toNat % 64 = 64-u := by
    rw [used, size, bv, BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  simp (disch := decide) only [seq, spill, List.foldl_cons, List.foldl_nil, execInstrBr,
    MachineState.getReg_setPC, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq,
    getReg_setMem, memPC, memReg, slow, show signExtend12 0 = 0#64 by rfl, BitVec.add_zero, sh, and_true]
  rfl

/-- The terminal store does not realign or shift the partially occupied word. -/
theorem flush_values {s : MachineState} {b len : Nat} (slow : s.getReg .x22 = bv b)
    (lengthReg : s.getReg .x25 = bv len) :
    let t := seq s flush
    t.mem = (s.setMem (bv b) (s.getReg .x24)).mem ∧ t.getReg .x11 = bv len := by
  simp (disch := decide) only [seq, flush, List.foldl_cons, List.foldl_nil, execInstrBr,
    MachineState.getReg_setPC, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq,
    getReg_setMem, memPC, memReg, slow, lengthReg, show signExtend12 0 = 0#64 by rfl,
    BitVec.add_zero, and_true]

end C20B
