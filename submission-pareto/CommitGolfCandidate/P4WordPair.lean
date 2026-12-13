import RiscvZkvm.Rv64.Logic.ByteOps
import Mathlib.Tactic.IntervalCases

namespace TwoPermutationPrototype.WordTransfer
open RiscvZkvm.Rv64
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

private theorem offset_mod (a : Word) : byteOffset a = a.toNat % 8 := by
  unfold byteOffset
  rw [BitVec.toNat_and]
  change a.toNat &&& 7 = a.toNat % 8
  rw [show (7 : Nat) = 2^3-1 by decide, Nat.and_two_pow_sub_one_eq_mod]

private theorem slots (a : Word) (aligned : a.toNat % 4 = 0) :
    alignToDword (a+2) = alignToDword a ∧
    byteOffset a / 2 = 2 * (byteOffset a / 4) ∧
    byteOffset (a+2) / 2 = 2 * (byteOffset a / 4) + 1 := by
  have limit := a.isLt
  have succ : (a+2).toNat = a.toNat + 2 := by
    rw [BitVec.toNat_add]
    change (a.toNat + 2) % 2^64 = a.toNat + 2
    exact Nat.mod_eq_of_lt (by omega)
  have shift : byteOffset (a+2) = byteOffset a + 2 := by
    rw [offset_mod, offset_mod, succ]
    omega
  have split := alignToDword_add_byteOffset (a+2)
  rw [shift, BitVec.ofNat_add, ← BitVec.add_assoc] at split
  have eq : alignToDword (a+2) + BitVec.ofNat 64 (byteOffset a) + 2 =
      alignToDword a + BitVec.ofNat 64 (byteOffset a) + 2 :=
    split.trans (congrArg (· + 2) (alignToDword_add_byteOffset a)).symm
  have same := congrArg (fun w : Word => w - 2 - BitVec.ofNat 64 (byteOffset a)) eq
  refine ⟨by simpa only [BitVec.add_sub_cancel] using same, ?_, ?_⟩
  · rw [offset_mod]; omega
  · rw [shift, offset_mod]; omega

private theorem odd_half (w : Word) (v : BitVec 16) (p q : Nat) (hp : p < 2) (hq : q < 2) :
    extractHalfword (replaceHalfword w (2*p) v) (2*q+1) =
      extractHalfword w (2*q+1) := by
  interval_cases p <;> interval_cases q <;>
    apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;> interval_cases i <;>
    simp [extractHalfword, replaceHalfword]

private theorem combine (src dst : Word) (p q : Nat) (hp : p < 2) (hq : q < 2) :
    replaceWord32 dst q (extractWord32 src p) =
      replaceHalfword (replaceHalfword dst (2*q) (extractHalfword src (2*p)))
        (2*q+1) (extractHalfword src (2*p+1)) := by
  interval_cases p <;> interval_cases q <;>
    apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;> interval_cases i <;>
    simp [extractHalfword, replaceHalfword, extractWord32, replaceWord32]

theorem pair_memory (s : MachineState) (src dst : Word)
    (ha : src.toNat % 4 = 0) (hb : dst.toNat % 4 = 0) :
    let mid := s.setHalfword dst (s.getHalfword src)
    (s.setWord32 dst (s.getWord32 src)).mem =
      (mid.setHalfword (dst+2) (mid.getHalfword (src+2))).mem := by
  have ⟨sa, s0, s1⟩ := slots src ha
  have ⟨da, d0, d1⟩ := slots dst hb
  have sp : byteOffset src / 4 < 2 := by have h : byteOffset src < 8 := byteOffset_lt_8; omega
  have dp : byteOffset dst / 4 < 2 := by have h : byteOffset dst < 8 := byteOffset_lt_8; omega
  have keep : (s.setHalfword dst (s.getHalfword src)).getHalfword (src+2) =
      extractHalfword (s.getMem (alignToDword src)) (2*(byteOffset src/4)+1) := by
    simp only [MachineState.getHalfword, MachineState.setHalfword, sa, s1, d0]
    by_cases same : alignToDword src = alignToDword dst
    · rw [same, MachineState.getMem_setMem_eq]
      exact odd_half _ _ _ _ dp sp
    · rw [MachineState.getMem_setMem_ne same]
  dsimp only
  rw [keep]
  simp only [MachineState.setWord32, MachineState.getWord32, MachineState.setHalfword,
    MachineState.getHalfword, da, s0, d0, d1, MachineState.getMem_setMem_eq,
    combine _ _ _ _ sp dp]
  funext a
  simp only [MachineState.setMem]
  split <;> rfl

end TwoPermutationPrototype.WordTransfer
