import CommitGolfCandidate.C20C.Words
import CommitGolfCandidate.C20C.Copy
set_option linter.deprecated false

/-! # C20-C. One authentication level of a check record

Level code: orientation bit, copy of the current node into its slot of `[0,64)`, the sibling
field into the other slot, the compression call writing `[128,160)`, and the width mask. -/
namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp GradedParent
open GradedTwoPermutation.Checker GradedTwoPermutation.Sampling
set_option autoImplicit false
set_option maxHeartbeats 8000000

theorem getReg_x0' (s : MachineState) : s.getReg .x0 = 0 := rfl

def pre3 (sh : Nat) : List Instr :=
  [.SRLI .x27 .x19 (BitVec.ofNat 6 sh), .ANDI .x27 .x27 1, .SLLI .x27 .x27 5]

def maskc (mk : Nat) : List Instr :=
  [.LD .x1 .x0 152, .SLLI .x1 .x1 (BitVec.ofNat 6 mk), .SRLI .x1 .x1 (BitVec.ofNat 6 mk),
   .SD .x0 .x1 152]

/-- Setup of a level whose sibling is a full 256-bit field. -/
def setupF (sh : Nat) : List Instr :=
  pre3 sh ++ copy32 .x26 .x27 ++ [.XORI .x27 .x27 32] ++ fieldA4 .x27 ++
    [.ADDI .x10 .x0 0, .ADDI .x12 .x0 128]

theorem pre3_x27 (s : MachineState) (i sh : Nat) (r19 : s.getReg .x19 = bv i) (hi : i < W64)
    (hsh : sh < 64) :
    (seq s (pre3 sh)).getReg .x27 = bv (32 * (i / 2 ^ sh % 2)) := by
  have hsh' : (BitVec.ofNat 6 sh).toNat = sh := by rw [BitVec.toNat_ofNat]; omega
  simp only [seq, pre3, List.foldl, execInstrBr, signExtend12, r19, hsh',
    MachineState.getReg_setPC, getReg_setReg_same _ _ _ (show Reg.x27 ≠ .x0 by decide)]
  rw [← orient_bv i sh hi]
  rfl

theorem xor0 : bv 0 ^^^ 32#64 = bv 32 := by decide
theorem xor32 : bv 32 ^^^ 32#64 = bv 0 := by decide

/-- The orientation prefix only sets `x27`. -/
theorem pre3_run {o : Oracle} {s : MachineState} {p i sh : Nat} (pc : At p s)
    (code : covers p (pre3 sh) = true) (r19 : s.getReg .x19 = bv i) (hi : i < W64) (hsh : sh < 64) :
    ∃ s1, Reach o s s1 [] ∧ At (p + 3) s1 ∧ s1.getReg .x27 = bv (32 * (i / 2 ^ sh % 2)) ∧
      (∀ r, r ≠ .x27 → s1.getReg r = s.getReg r) ∧ (∀ a, s1.getMem a = s.getMem a) := by
  have ok : linearOK s (pre3 sh) := by sym [pre3]
  obtain ⟨R, A⟩ := straight (o := o) pc code ok
  refine ⟨_, R, A, pre3_x27 s i sh r19 hi hsh, ?_, ?_⟩
  · intro r h
    have h' := Ne.symm h
    sym [pre3, h, h']
  · intro a
    sym [pre3]

/-- The first level's orientation prefix: the shift by zero is dropped. -/
def pre1 : List Instr := [.ANDI .x27 .x19 1, .SLLI .x27 .x27 5]

theorem pre1_run {o : Oracle} {s : MachineState} {p i : Nat} (pc : At p s)
    (code : covers p pre1 = true) (r19 : s.getReg .x19 = bv i) (hi : i < W64) :
    ∃ s1, Reach o s s1 [] ∧ At (p + 2) s1 ∧ s1.getReg .x27 = bv (32 * (i / 2 ^ 0 % 2)) ∧
      (∀ r, r ≠ .x27 → s1.getReg r = s.getReg r) ∧ (∀ a, s1.getMem a = s.getMem a) := by
  have ok : linearOK s pre1 := by sym [pre1]
  obtain ⟨R, A⟩ := straight (o := o) pc code ok
  refine ⟨_, R, A, ?_, ?_, ?_⟩
  · have e := orient_bv i 0 hi
    simp only [seq, pre1, List.foldl, execInstrBr, signExtend12, r19,
      MachineState.getReg_setPC, getReg_setReg_same _ _ _ (show Reg.x27 ≠ .x0 by decide)]
    rw [← e]
    simp only [BitVec.ushiftRight_zero]
    rfl
  · intro r h
    have h' := Ne.symm h
    sym [pre1, h, h']
  · intro a
    sym [pre1]

/-- The words placed in `[0,64)` by the setup of a full-sibling level. -/
def restF : List Instr :=
  copy32 .x26 .x27 ++ [.XORI .x27 .x27 32] ++ fieldA4 .x27

theorem restF_run {o : Oracle} {s : MachineState} {p A D c : Nat} (pc : At p s)
    (code : covers p restF = true) (hc : c < 2)
    (r27 : s.getReg .x27 = bv (32 * c)) (r26 : s.getReg .x26 = bv D) (r15 : s.getReg .x15 = bv A)
    (alD : D % 8 = 0) (loD : 64 ≤ D) (hiD : D + 32 ≤ 32768)
    (alA : A % 8 = 0) (loA : 32768 ≤ A) (hiA : A + 32 ≤ 68719476736) :
    Reach o s (seq s restF) [] ∧ At (p + 18) (seq s restF) ∧
      ((seq s restF).getReg .x15 = bv (A + 32) ∧
        (seq s restF).getMem (bv (32 * c)) = s.getMem (bv D) ∧
        (seq s restF).getMem (bv (32 * c + 8)) = s.getMem (bv (D + 8)) ∧
        (seq s restF).getMem (bv (32 * c + 16)) = s.getMem (bv (D + 16)) ∧
        (seq s restF).getMem (bv (32 * c + 24)) = s.getMem (bv (D + 24)) ∧
        (seq s restF).getMem (bv (32 * (1 - c))) = s.getMem (bv A) ∧
        (seq s restF).getMem (bv (32 * (1 - c) + 8)) = s.getMem (bv (A + 8)) ∧
        (seq s restF).getMem (bv (32 * (1 - c) + 16)) = s.getMem (bv (A + 16)) ∧
        (seq s restF).getMem (bv (32 * (1 - c) + 24)) = s.getMem (bv (A + 24))) ∧
      (∀ r, r ≠ .x1 → r ≠ .x15 → r ≠ .x27 → (seq s restF).getReg r = s.getReg r) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → 64 ≤ a → (seq s restF).getMem (bv a) = s.getMem (bv a)) := by
  obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
  all_goals
    simp only [Nat.mul_zero, Nat.mul_one, Nat.sub_zero, Nat.sub_self, Nat.zero_add] at r27 ⊢
    have ok : linearOK s restF := by
      sym [restF, copy32, fieldA4, r27, r26, r15, getReg_x0', xor0, xor32]
    obtain ⟨R, Q⟩ := straight (o := o) pc code ok
    refine ⟨R, Q, ?_, ?_, ?_⟩
    · sym [restF, copy32, fieldA4, r27, r26, r15, getReg_x0', xor0, xor32]
    · intro r h1 h15 h27
      have h1' := Ne.symm h1
      have h15' := Ne.symm h15
      have h27' := Ne.symm h27
      sym [restF, copy32, fieldA4, h1, h15, h27, h1', h15', h27']
    · intro a al ha lo
      sym [restF, copy32, fieldA4, r27, r26, r15, getReg_x0', xor0, xor32]

end C20C
