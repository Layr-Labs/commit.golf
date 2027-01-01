import CommitGolfCandidate.C19B.OpenMarkLoop

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! P93: the record loop's state. The lengths are computed by the frontier generator (opening words
4937..8828, which joins R1's length tail at 4388), so this file keeps only the loop state.
`o` is the start of section B (the slow cursor of record 0) and `n` the reported proof length. -/

/-- Bounds on the section-B origin `o` of a `k`-record proof whose section A has at most 8192 frontier bytes. -/
def OrgOK (k o : Nat) : Prop :=
  34359738368 + 392*k ≤ o ∧ o ≤ 34359738368 + 392*k + 8192 ∧ o%8 = 0

/-- The record loop's state. `e` is the value of `x16`: the batch size when the
lengths are computed, then the end of the index buffer inside the loop. -/
structure LiveAt (e k f o n j : Nat) (s : MachineState) : Prop where
  loaded : Loaded s k
  tag : s.getReg .x5 = 0
  trap : s.getReg .x9 = 4311744512
  left : s.getReg .x16 = w e
  index : s.getReg .x18 = w (17179869184+8*j)
  begin : s.getReg .x20 = 8192
  endPtr : s.getReg .x21 = w (8192+2*f)
  len : s.getReg .x25 = w n
  pairs : s.getReg .x28 = 4848615424
  fast : s.getReg .x15 = w (34359738368+392*j)
  slow : s.getReg .x22 = w (o+8*(572*j/64))
  bit : s.getReg .x23 = w ((572*j)%64)

abbrev Live (k f o n j : Nat) (s : MachineState) : Prop := LiveAt (17179869184+8*k) k f o n j s

end C19B.Op
