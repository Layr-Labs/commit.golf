import CommitGolfCandidate.G93.Pairs

/-! # P93 permutation cap: code of the T blocks (5316 + 65 j, j ≤ 20) and helpers. -/
namespace G93
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

/-- Window copy: children words 0..20 straight, then `c5.w1 → 176`, `c5.w2 → 192`, `c5.w3 → 184`. -/
def tWin : List (Nat × Nat) :=
  (List.range 21).map (fun k => (8 * k, 8 * k)) ++ [(168, 176), (176, 192), (184, 184)]

def tConst : List Instr :=
  [.ADDI .x1 .x0 1, .SLLI .x1 .x1 48, .SD .x0 .x1 168, .ADDI .x10 .x0 0, .ADDI .x12 .x0 256]

def tOut (j : Nat) : List (Nat × Nat) := (List.range 4).map (fun m => (256 + 8 * m, 1024 + 32 * j + 8 * m))

def tBody (j : Nat) : List Instr :=
  pairCode .x14 .x0 tWin ++ tConst ++ [.ECALL] ++ pairCode .x0 .x9 (tOut j)

def tHead (j : Nat) : List Instr := [.LBU .x1 .x0 (BitVec.ofNat 12 (1056 + j)), .BEQ .x1 .x0 252]

theorem tWin_length : tWin.length = 24 := rfl
theorem tBody_length (j : Nat) : (tBody j).length = 62 := rfl

theorem t_head (j : Nat) (hj : j ≤ 20) : covers (5316 + 65 * j) (tHead j) = true := by
  interval_cases j <;> decide +kernel

theorem t_body (j : Nat) (hj : j ≤ 20) : covers (5316 + 65 * j + 2) (tBody j) = true := by
  interval_cases j <;> decide +kernel

theorem t_tail (j : Nat) (hj : j ≤ 21) : covers (5316 + 65 * j + 64 - (if j = 21 then 16 else 0)) [.ADDI .x14 .x14 192] = true := by
  interval_cases j <;> decide +kernel

end G93
