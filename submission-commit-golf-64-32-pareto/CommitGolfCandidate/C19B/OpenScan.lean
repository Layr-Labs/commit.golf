import CommitGolfCandidate.C19B.OpenTree
import CommitGolfCandidate.C19B.OpenMarkLoop

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! The completed prefix reaches the length calculation with exact counters.
Marked and unmarked roots are both covered. -/
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18 GradedParent.C4

structure Caps (f l : Nat) : Prop where
  count : f ≤ 256
  subset : l ≤ f
  bits : 238*f ≤ 59136 + 7*l

theorem caps (g : List Nat) :
    let a := picked g 2 8
    let b := picked g 3 8
    Caps (a.length + b.length) (leaves16 a + leaves16 b) := by
  have h := frontier_count_le g
  have bits := frontier_bits_le g
  have wts := node_sums (capFrontierNodes g 1 9)
  have eq : capFrontierNodes g 1 9 =
      if capIsMarked g 1 9 then capFrontierNodes g 2 8 ++ capFrontierNodes g 3 8 else [1] := by
    rw [show (9:Nat) = 8+1 by rfl,capFrontierNodes]
  dsimp only [picked]
  by_cases ok : capIsMarked g 1 9 = true
  · rw [eq,ite_eq_left ok] at h bits wts
    change Caps ((if capIsMarked g 1 9 then capFrontierNodes g 2 8 else []).length +
      (if capIsMarked g 1 9 then capFrontierNodes g 3 8 else []).length) _
    simp only [List.length_append,leaves16,List.filter_append] at h wts
    simp only [show 2/2 = (1:Nat) by rfl,ok,↓reduceIte,leaves16]
    constructor <;> omega
  · simp only [show 2/2 = (1:Nat) by rfl,ok,Bool.false_eq_true,↓reduceIte]
    constructor <;> decide

def Total (k : Nat) (s : MachineState) :=
  ∃ gs f l, Scan k gs f l s ∧ Caps f l

theorem left_len : (dfs 2 8).length = 4472 := by decide +kernel
theorem right_len : (dfs 3 8).length = 4472 := by decide +kernel

end C19B.Op
