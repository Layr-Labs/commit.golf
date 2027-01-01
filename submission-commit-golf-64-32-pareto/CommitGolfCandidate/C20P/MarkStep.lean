import CommitGolfCandidate.C20P.Init
import CommitGolfCandidate.C20P.Step

/-! # C20-P. Pieces of the P93 check mark loop (pc 13..31). -/
namespace C20P
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/-- Memory only gains 1-bytes inside the mark area. -/
def Grow (s t : MachineState) : Prop :=
  ∀ y, y < W64 → t.getByte (bv y) = s.getByte (bv y) ∨ (1024 ≤ y ∧ y < 2048 ∧ t.getByte (bv y) = 1)

theorem Grow.refl (s : MachineState) : Grow s s := fun _ _ => Or.inl rfl
theorem Grow.trans {s t u : MachineState} (a : Grow s t) (b : Grow t u) : Grow s u := by
  intro y hy
  rcases b y hy with e | e
  · rcases a y hy with e' | e'
    · exact Or.inl (e.trans e')
    · exact Or.inr ⟨e'.1, e'.2.1, e.trans e'.2.2⟩
  · exact Or.inr e
theorem Grow.ofMem {s t : MachineState} (h : t.mem = s.mem) : Grow s t :=
  fun y _ => Or.inl (byte_congr h _)
theorem Grow.up {s t : MachineState} (h : Grow s t) : Up s t := by
  intro y lo hy
  rcases h y hy with e | e
  · exact e
  · omega
theorem Grow.bits {s t : MachineState} (h : Grow s t) (b : ∀ n, n < 1024 → Bit (flagOf s n)) :
    ∀ n, n < 1024 → Bit (flagOf t n) := by
  intro n hn
  rcases h (1024 + n) (by omega) with e | e
  · unfold flagOf; rw [e]; exact b n hn
  · exact Or.inr e.2.2
theorem Grow.one {s t : MachineState} (h : Grow s t) {y : Nat} (hy : y < W64)
    (e : s.getByte (bv y) = 1) : t.getByte (bv y) = 1 := by
  rcases h y hy with e' | e'
  · rw [e', e]
  · exact e'.2.2

/-- One `sb x3, off(rs1)` with `x3 = 1`. -/
theorem sb_run {o : Oracle} {s : MachineState} {P v off : Nat} {rs : Reg}
    (pc : At P s) (op : instr P = some (.SB rs .x3 (BitVec.ofNat 12 off))) (hoff : off < 2048)
    (r : s.getReg rs = bv v) (x3 : s.getReg .x3 = 1) (lo : 1024 ≤ v + off) (hv : v + off < 2048) :
    ∃ t, Reach o s t [] ∧ At (P + 1) t ∧ (∀ q, t.getReg q = s.getReg q) ∧ Grow s t ∧
      t.getByte (bv (v + off)) = 1 ∧
      (∀ y, y < W64 → t.getByte (bv y) = if v + off = y then 1 else s.getByte (bv y)) := by
  have ok : linearOK s [.SB rs .x3 (BitVec.ofNat 12 off)] := by
    sym [r, se12 _ hoff]
  obtain ⟨run, at'⟩ := straight (o := o) pc (by simp [covers, op]) ok
  have te : seq s [.SB rs .x3 (BitVec.ofNat 12 off)] =
      (s.setByte (bv (v + off)) 1).setPC (s.pc + 4) := by
    simp only [seq, List.foldl, execInstrBr, r, signExtend12, se12 _ hoff, bv_add, x3,
      show BitVec.truncate 8 (1 : Word) = 1 by decide]
  refine ⟨_, run, at', ?_, ?_, ?_, ?_⟩
  · intro q; rw [te]; simp
  · intro y hy
    rw [te, getByte_setPC', byte_setByte _ _ (by omega) hy]
    by_cases e : v + off = y
    · right; subst e; rw [if_pos rfl]; exact ⟨lo, hv, rfl⟩
    · left; rw [if_neg e]
  · rw [te, getByte_setPC', byte_setByte _ _ (by omega) (by omega), if_pos rfl]
  · intro y hy
    rw [te, getByte_setPC', byte_setByte _ _ (by omega) hy]

end C20P
