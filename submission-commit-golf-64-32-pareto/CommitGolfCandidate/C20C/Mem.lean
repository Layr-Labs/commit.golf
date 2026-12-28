import CommitGolfCandidate.C20C.Exec
set_option linter.deprecated false

/-! # C20-C. Byte-exact memory facts for the actual interpreter

Memory is a map from 64-bit words to words; byte accesses go through `alignToDword`.
All checker data accesses are naturally aligned (the trusted `accessValid` enforces it),
so the byte view `s.getByte (bv x)` determines every value the checker reads. -/
namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp GradedParent
open GradedTwoPermutation.Checker GradedTwoPermutation.Sampling
set_option autoImplicit false

notation "W64" => (18446744073709551616 : Nat)

/-! ### Registers -/

@[simp] theorem getReg_setMem' (s : MachineState) (a v : Word) (r : Reg) :
    (s.setMem a v).getReg r = s.getReg r := by cases r <;> rfl

@[simp] theorem getReg_setByte' (s : MachineState) (a : Word) (b : BitVec 8) (r : Reg) :
    (s.setByte a b).getReg r = s.getReg r := by cases r <;> rfl

@[simp] theorem getReg_setHalfword' (s : MachineState) (a : Word) (b : BitVec 16) (r : Reg) :
    (s.setHalfword a b).getReg r = s.getReg r := by cases r <;> rfl

theorem getReg_setReg_same (s : MachineState) (r : Reg) (v : Word) (h : r ≠ .x0) :
    (s.setReg r v).getReg r = v := MachineState.getReg_setReg_eq h

theorem getReg_setReg_other (s : MachineState) (r r' : Reg) (v : Word) (h : r ≠ r') :
    (s.setReg r v).getReg r' = s.getReg r' := MachineState.getReg_setReg_ne s r r' v h

@[simp] theorem getByte_setPC' (s : MachineState) (v a : Word) :
    (s.setPC v).getByte a = s.getByte a := rfl

@[simp] theorem getByte_setReg' (s : MachineState) (r : Reg) (v a : Word) :
    (s.setReg r v).getByte a = s.getByte a := by cases r <;> rfl

@[simp] theorem getMem_setPC' (s : MachineState) (v a : Word) :
    (s.setPC v).getMem a = s.getMem a := rfl

@[simp] theorem getMem_setReg' (s : MachineState) (r : Reg) (v a : Word) :
    (s.setReg r v).getMem a = s.getMem a := by cases r <;> rfl

@[simp] theorem pc_setReg' (s : MachineState) (r : Reg) (v : Word) :
    (s.setReg r v).pc = s.pc := by cases r <;> rfl

@[simp] theorem pc_setMem' (s : MachineState) (a v : Word) : (s.setMem a v).pc = s.pc := rfl

@[simp] theorem pc_setPC' (s : MachineState) (v : Word) : (s.setPC v).pc = v := rfl

/-! ### Words -/

theorem getMem_setMem_bv (s : MachineState) {a b : Nat} (v : Word)
    (ha : a < W64) (hb : b < W64) :
    (s.setMem (bv a) v).getMem (bv b) = if b = a then v else s.getMem (bv b) := by
  by_cases e : b = a
  · subst e; simp [MachineState.getMem, MachineState.setMem]
  · have ne : bv b ≠ bv a := fun h => e ((bv_inj hb ha).mp h)
    simp [MachineState.getMem, MachineState.setMem, ne, e]

theorem getMem_setMem_bv_ne (s : MachineState) {a b : Nat} (v : Word)
    (ha : a < W64) (hb : b < W64) (h : b ≠ a) :
    (s.setMem (bv a) v).getMem (bv b) = s.getMem (bv b) := by
  rw [getMem_setMem_bv s v ha hb, if_neg h]

theorem getMem_setMem_bv_eq (s : MachineState) (a : Nat) (v : Word) :
    (s.setMem (bv a) v).getMem (bv a) = v := by
  simp [MachineState.getMem, MachineState.setMem]

/-! ### Bytes -/

theorem getByte_bv (s : MachineState) {x : Nat} (hx : x < W64) :
    s.getByte (bv x) = extractByte (s.getMem (bv (x - x % 8))) (x % 8) := by
  unfold MachineState.getByte
  rw [C19B.align_ofNat hx, C19B.byteOffset_ofNat hx]

theorem extractByte_toNat (w : Word) (i : Nat) :
    (extractByte w i).toNat = w.toNat / 2 ^ (8 * i) % 256 := by
  simp only [extractByte, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mul_comm]

theorem byte_setMem (s : MachineState) {a x : Nat} (v : Word) (al : a % 8 = 0)
    (ha : a + 8 ≤ W64) (hx : x < W64) :
    (s.setMem (bv a) v).getByte (bv x) =
      if a ≤ x ∧ x < a + 8 then extractByte v (x % 8) else s.getByte (bv x) := by
  rw [getByte_bv _ hx, getMem_setMem_bv _ _ (by omega) (by omega)]
  by_cases h : a ≤ x ∧ x < a + 8
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h, getByte_bv _ hx]

theorem word_byte (s : MachineState) {a i : Nat} (al : a % 8 = 0) (hi : i < 8)
    (ha : a + 8 ≤ W64) :
    s.getByte (bv (a + i)) = extractByte (s.getMem (bv a)) i := by
  rw [getByte_bv _ (by omega), show a + i - (a + i) % 8 = a by omega,
    show (a + i) % 8 = i by omega]

theorem byte_setByte (s : MachineState) {a x : Nat} (b : BitVec 8) (ha : a < W64) (hx : x < W64) :
    (s.setByte (bv a) b).getByte (bv x) = if a = x then b else s.getByte (bv x) :=
  C19B.getByte_setByte s ha hx b

theorem word_ext {w v : Word} (h : ∀ i < 8, extractByte w i = extractByte v i) : w = v := by
  apply BitVec.eq_of_toNat_eq
  have dig : ∀ u : Word, u.toNat = ∑ i ∈ Finset.range 8, (extractByte u i).toNat * 2 ^ (8 * i) := by
    intro u
    simp only [extractByte_toNat]
    have := u.isLt
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    omega
  rw [dig w, dig v]
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

/-- Equal bytes give equal aligned words. -/
theorem word_congr {s t : MachineState} {a : Nat} (al : a % 8 = 0) (ha : a + 8 ≤ W64)
    (h : ∀ i < 8, t.getByte (bv (a + i)) = s.getByte (bv (a + i))) :
    t.getMem (bv a) = s.getMem (bv a) := by
  apply word_ext
  intro i hi
  rw [← word_byte t al hi ha, ← word_byte s al hi ha]
  exact h i hi

/-! ### Halfwords -/

theorem extractByte_replaceHalfword (w : Word) (h : BitVec 16) (p i : Nat) (hp : p < 4) (hi : i < 8) :
    extractByte (replaceHalfword w p h) i =
      if i / 2 = p then (if i % 2 = 0 then h.extractLsb' 0 8 else h.extractLsb' 8 8)
      else extractByte w i := by
  interval_cases p <;> interval_cases i <;>
    (apply BitVec.eq_of_getLsbD_eq; intro bit hb; interval_cases bit <;>
      simp [extractByte, replaceHalfword])

theorem byte_setHalfword (s : MachineState) {a x : Nat} (h : BitVec 16) (al : a % 2 = 0)
    (ha : a + 2 ≤ W64) (hx : x < W64) :
    (s.setHalfword (bv a) h).getByte (bv x) =
      if x = a then h.extractLsb' 0 8 else if x = a + 1 then h.extractLsb' 8 8
      else s.getByte (bv x) := by
  unfold MachineState.setHalfword
  have ha' : a < W64 := by omega
  rw [C19B.align_ofNat ha', C19B.byteOffset_ofNat ha', byte_setMem _ _ (by omega) (by omega) hx]
  by_cases blk : a - a % 8 ≤ x ∧ x < a - a % 8 + 8
  · rw [if_pos blk, extractByte_replaceHalfword _ _ _ _ (by omega) (by omega)]
    by_cases e0 : x = a
    · subst e0; rw [if_pos (by omega), if_pos (by omega), if_pos rfl]
    · by_cases e1 : x = a + 1
      · subst e1; rw [if_pos (by omega), if_neg (by omega), if_neg e0, if_pos rfl]
      · rw [if_neg (by omega), if_neg e0, if_neg e1, getByte_bv _ hx,
          show x - x % 8 = a - a % 8 by omega]
  · rw [if_neg blk, if_neg (by omega), if_neg (by omega)]

theorem getHalfword_bytes (s : MachineState) {a : Nat} (al : a % 2 = 0) (ha : a + 2 ≤ W64) :
    (s.getHalfword (bv a)).toNat =
      (s.getByte (bv a)).toNat + 256 * (s.getByte (bv (a + 1))).toNat := by
  have ha' : a < W64 := by omega
  unfold MachineState.getHalfword
  rw [C19B.align_ofNat ha', C19B.byteOffset_ofNat ha', getByte_bv _ ha',
    getByte_bv _ (show a + 1 < W64 by omega),
    show a + 1 - (a + 1) % 8 = a - a % 8 by omega, show (a + 1) % 8 = a % 8 + 1 by omega]
  generalize s.getMem (bv (a - a % 8)) = w
  have hp : a % 8 / 2 < 4 := by omega
  have e : a % 8 = 2 * (a % 8 / 2) := by omega
  rw [e]
  generalize a % 8 / 2 = p at hp ⊢
  simp only [extractHalfword, extractByte, BitVec.truncate, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  interval_cases p <;> simp <;> omega

theorem byte_shiftk (s : MachineState) {A B x k : Nat} (alA : A % 8 = 0) (alB : B % 8 = 0)
    (hk : k % 8 = 0) (lo : B + k ≤ x) (hi : x < B + k + 8) (mA : A + k + 8 ≤ W64) :
    extractByte (s.getMem (bv (A + k))) (x % 8) = s.getByte (bv (A + (x - B))) := by
  rw [getByte_bv _ (by omega), show A + (x - B) - (A + (x - B)) % 8 = A + k by omega,
    show (A + (x - B)) % 8 = x % 8 by omega]

theorem byte_shift0 (s : MachineState) {A B x : Nat} (alA : A % 8 = 0) (alB : B % 8 = 0)
    (lo : B ≤ x) (hi : x < B + 8) (mA : A + 8 ≤ W64) :
    extractByte (s.getMem (bv A)) (x % 8) = s.getByte (bv (A + (x - B))) := by
  have := byte_shiftk s (k := 0) alA alB rfl (by omega) (by omega) (by omega)
  simpa using this

end C20C

namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64

/-! ### Normal forms for symbolic execution -/

theorem setReg_setPC' (s : MachineState) (r : Reg) (v a : Word) :
    (s.setPC a).setReg r v = (s.setReg r v).setPC a := by cases r <;> rfl
theorem setMem_setPC' (s : MachineState) (x v a : Word) :
    (s.setPC a).setMem x v = (s.setMem x v).setPC a := rfl
theorem setPC_setPC' (s : MachineState) (a b : Word) : (s.setPC a).setPC b = s.setPC b := rfl
theorem setByte_setPC' (s : MachineState) (x a : Word) (b : BitVec 8) :
    (s.setPC a).setByte x b = (s.setByte x b).setPC a := rfl
theorem setHalfword_setPC' (s : MachineState) (x a : Word) (b : BitVec 16) :
    (s.setPC a).setHalfword x b = (s.setHalfword x b).setPC a := rfl
theorem getMem_setPC'' (s : MachineState) (a v : Word) : (s.setPC v).getMem a = s.getMem a := rfl
theorem add_lit (x : Word) (a b : Nat) :
    x + BitVec.ofNat 64 a + BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem at_of_pc {s : MachineState} {p k : Nat} (pc : At p s) (lt : p + k < 14344) :
    At (p + k) (s.setPC (s.pc + BitVec.ofNat 64 (4 * k))) := by
  unfold At C19B.At at *
  change (s.pc + BitVec.ofNat 64 (4 * k)).toNat = _
  rw [BitVec.toNat_add, pc, BitVec.toNat_ofNat, two64]
  omega

/-- A shifted byte of an aligned source word. -/
theorem byte_shift (s : MachineState) {A B x q : Nat} (alA : A % 8 = 0) (alB : B % 8 = 0)
    (lo : B + 8 * q ≤ x) (hi : x < B + 8 * q + 8) (mA : A + 8 * q + 8 ≤ W64) :
    extractByte (s.getMem (bv (A + 8 * q))) (x % 8) = s.getByte (bv (A + (x - B))) := by
  rw [getByte_bv _ (by omega), show A + (x - B) - (A + (x - B)) % 8 = A + 8 * q by omega,
    show (A + (x - B)) % 8 = x % 8 by omega]

end C20C
