import CommitGolfCandidate.C20C.Bits
set_option linter.deprecated false

/-! # C20-C. Proof-stream field readers of the check image

`x15` is the word stream A, `(x22, x23)` the byte pointer and bit offset of stream B.
Each reader is executed symbolically on the decoded instructions. -/
namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp GradedParent
open GradedTwoPermutation.Checker GradedTwoPermutation.Sampling
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- Read `m` full words from stream A to `off(pb)`, then advance A by `8m`. -/
def fieldA2 (pb : Reg) (off : Nat) : List Instr :=
  [.LD .x1 .x15 0, .SD pb .x1 (BitVec.ofNat 12 off), .LD .x1 .x15 8,
   .SD pb .x1 (BitVec.ofNat 12 (off + 8)), .ADDI .x15 .x15 16]

def fieldA4 (pb : Reg) : List Instr :=
  [.LD .x1 .x15 0, .SD pb .x1 0, .LD .x1 .x15 8, .SD pb .x1 8,
   .LD .x1 .x15 16, .SD pb .x1 16, .LD .x1 .x15 24, .SD pb .x1 24, .ADDI .x15 .x15 32]

def fp1 (pb : Reg) (r : Nat) : List Instr :=
  [.LD .x1 .x15 0, .SD pb .x1 0, .LD .x1 .x15 8, .SD pb .x1 8, .LD .x1 .x15 16, .SD pb .x1 24,
   .ADDI .x15 .x15 24,
   .LD .x1 .x22 0, .SRL .x1 .x1 .x23, .ADDI .x2 .x23 (BitVec.ofNat 12 r), .ADDI .x3 .x0 64]

def fp2 : List Instr :=
  [.SUB .x3 .x3 .x23, .LD .x4 .x22 8, .SLL .x4 .x4 .x3, .OR .x1 .x1 .x4, .ADDI .x2 .x2 4032,
   .ADDI .x22 .x22 8]

def fp3 (pb : Reg) (r : Nat) : List Instr :=
  [.ADDI .x23 .x2 0, .SLLI .x1 .x1 (BitVec.ofNat 6 (64 - r)),
   .SRLI .x1 .x1 (BitVec.ofNat 6 (64 - r)), .SD pb .x1 16]

/-- A `192 + r`-bit field: three words of A and `r` bits of B. -/
def fieldPart (pb : Reg) (r : Nat) : List Instr :=
  fp1 pb r ++ [.BLTU .x2 .x3 28] ++ fp2 ++ fp3 pb r

theorem fieldA4_run {o : Oracle} {s : MachineState} {p A D : Nat} {pb : Reg}
    (pc : At p s) (code : covers p (fieldA4 pb) = true)
    (n1 : pb ≠ .x1) (n15 : pb ≠ .x15)
    (hA : s.getReg .x15 = bv A) (hD : s.getReg pb = bv D)
    (alA : A % 8 = 0) (alD : D % 8 = 0) (mA : A + 32 ≤ 68719476736) (mD : D + 32 ≤ 68719476736)
    (disj : A + 32 ≤ D ∨ D + 32 ≤ A) :
    Reach o s (seq s (fieldA4 pb)) [] ∧ At (p + 9) (seq s (fieldA4 pb)) ∧
      (seq s (fieldA4 pb)).getReg .x15 = bv (A + 32) ∧
      (∀ q, q ≠ .x1 → q ≠ .x15 → (seq s (fieldA4 pb)).getReg q = s.getReg q) ∧
      (∀ x < W64, (seq s (fieldA4 pb)).getByte (bv x) =
        if D ≤ x ∧ x < D + 32 then s.getByte (bv (A + (x - D))) else s.getByte (bv x)) := by
  have n1' := Ne.symm n1
  have n15' := Ne.symm n15
  have ok : linearOK s (fieldA4 pb) := by sym [fieldA4, hA, hD]
  obtain ⟨r, a⟩ := straight (o := o) pc code ok
  refine ⟨r, a, ?_, ?_, ?_⟩
  · sym [fieldA4, hA, hD]
  · intro q h1 h15
    have h1' := Ne.symm h1
    have h15' := Ne.symm h15
    sym [fieldA4, h1, h15, h1', h15']
  · intro x hx
    sym [fieldA4, hA, hD, byte_setMem]
    split_ifs <;> first | omega | rfl |
      exact byte_shiftk s alA alD (by omega) (by omega) (by omega) (by omega) |
      exact byte_shift0 s alA alD (by omega) (by omega) (by omega)

theorem fieldA2_run {o : Oracle} {s : MachineState} {p A V off : Nat} {pb : Reg}
    (pc : At p s) (code : covers p (fieldA2 pb off) = true)
    (n0 : pb ≠ .x0) (n1 : pb ≠ .x1) (n15 : pb ≠ .x15) (small : off + 8 < 2048)
    (hA : s.getReg .x15 = bv A) (hV : s.getReg pb = bv V)
    (alA : A % 8 = 0) (alD : (V + off) % 8 = 0) (mA : A + 16 ≤ 68719476736)
    (mD : V + off + 16 ≤ 68719476736)
    (disj : A + 16 ≤ V + off ∨ V + off + 16 ≤ A) :
    Reach o s (seq s (fieldA2 pb off)) [] ∧ At (p + 5) (seq s (fieldA2 pb off)) ∧
      (seq s (fieldA2 pb off)).getReg .x15 = bv (A + 16) ∧
      (∀ q, q ≠ .x1 → q ≠ .x15 → (seq s (fieldA2 pb off)).getReg q = s.getReg q) ∧
      (∀ x < W64, (seq s (fieldA2 pb off)).getByte (bv x) =
        if V + off ≤ x ∧ x < V + off + 16 then s.getByte (bv (A + (x - (V + off))))
        else s.getByte (bv x)) := by
  have n1' := Ne.symm n1
  have n15' := Ne.symm n15
  have e1 : BitVec.signExtend 64 (BitVec.ofNat 12 off) = bv off := se12 off (by omega)
  have e2 : BitVec.signExtend 64 (BitVec.ofNat 12 (off + 8)) = bv (off + 8) := se12 _ (by omega)
  have ok : linearOK s (fieldA2 pb off) := by sym [fieldA2, hA, hV, e1, e2]
  obtain ⟨r, a⟩ := straight (o := o) pc code ok
  refine ⟨r, a, ?_, ?_, ?_⟩
  · sym [fieldA2, hA, hV]
  · intro q h1 h15
    have h1' := Ne.symm h1
    have h15' := Ne.symm h15
    sym [fieldA2, h1, h15, h1', h15']
  · intro x hx
    sym [fieldA2, hA, hV, e1, e2, byte_setMem]
    split_ifs <;> first | omega | rfl |
      exact byte_shiftk s alA alD (by omega) (by omega) (by omega) (by omega) |
      exact byte_shift0 s alA alD (by omega) (by omega) (by omega)

end C20C
