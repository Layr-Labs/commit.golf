import CommitGolfCandidate.C20E.RecordState
namespace C20E
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (fastBits slowBits proofBase slowBase)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

set_option maxHeartbeats 4000000

def FPKept (q : Reg) := q ≠ .x1 ∧ q ≠ .x2 ∧ q ≠ .x3 ∧ q ≠ .x4 ∧
  q ≠ .x15 ∧ q ≠ .x22 ∧ q ≠ .x23

structure FieldStart (s t : MachineState) (A B D u r : Nat) : Prop where
  x1 : t.getReg .x1 = s.getMem (bv B) >>> u
  x2 : t.getReg .x2 = bv (u+r)
  x3 : t.getReg .x3 = bv 64
  x15 : t.getReg .x15 = bv (A+24)
  x22 : t.getReg .x22 = bv B
  x23 : t.getReg .x23 = bv u
  x27 : t.getReg .x27 = bv D
  mem0 : t.getMem (bv D) = s.getMem (bv A)
  mem1 : t.getMem (bv (D+8)) = s.getMem (bv (A+8))
  mem2 : t.getMem (bv (D+24)) = s.getMem (bv (A+16))
  regs : ∀ q, FPKept q → t.getReg q = s.getReg q
  mem : ∀ a, a%8=0 → a+8 ≤ W64 → (a+8 ≤ D ∨ a = D+16 ∨ D+32 ≤ a) → t.getMem (bv a) = s.getMem (bv a)

/-- Frontier nodes use the level bit reader with a variable destination
in the cap array. -/
theorem start_field (o : Oracle) {p A B D u r : Nat} {s : MachineState}
    (pc : At p s) (code : covers p (fp1 .x27 r) = true)
    (r15 : s.getReg .x15 = bv A) (r22 : s.getReg .x22 = bv B)
    (r23 : s.getReg .x23 = bv u) (r27 : s.getReg .x27 = bv D)
    (hu : u < 64) (hr : r < 64)
    (ad : D%8=0) (hd : D+32 ≤ 49152)
    (aa : A%8=0) (la : 49152 ≤ A) (ha : A+32 ≤ 68719476736)
    (ab : B%8=0) (lb : 49152 ≤ B) (hb : B+16 ≤ 68719476736) :
    ∃ t, Reach o s t [] ∧ At (p+11) t ∧ FieldStart s t A B D u r := by
  have er := se12 r (by omega)
  have eu : (bv u).toNat % 64 = u := by rw [bv_toNat (by omega)];omega
  have ok : linearOK s (fp1 .x27 r) := by sym [fp1,r15,r22,r23,r27,er,eu]
  obtain ⟨run,a⟩ := straight (o := o) pc code ok
  refine ⟨_,run,a,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try (sym [fp1,r15,r22,r23,r27,er,eu];first | done | rfl)
  · rintro q ⟨h1,h2,h3,_,h15,_,_⟩
    have a1 := Ne.symm h1
    have a2 := Ne.symm h2
    have a3 := Ne.symm h3
    have a15 := Ne.symm h15
    sym [fp1,h1,h2,h3,h15,a1,a2,a3,a15]
  · intro x ax hx out;sym [fp1,r15,r22,r23,r27,er,eu]

end C20E
