import CommitGolfCandidate.C20C.Interface
import CommitGolfCandidate.C20C.Grade
import CommitGolfCandidate.C20C.HardTail
set_option linter.deprecated false

/-! # C20-C. The cap-path interface (heights 17–24 and the root)

`CapSpec` is the exact obligation for the cap loop (pc 5281–5292) and the root comparison
(5293–5315) of an arbitrary input. Entering the cap loop in a `CapEntry` state, every successful
halting run emits rows `ts` that contain, for every requested position, the 8 graded narrow steps
from its group-slot value (node `nodeAt i 16`, height 16) to the commitment. -/
namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open GradedTwoPermutation.Checker GradedTwoPermutation.Sampling GradedParent.C2
set_option autoImplicit false

/-- Cap slot address of heap node `n`. -/
def capAddr (n : Nat) : Nat := 16384 + 32 * n

/-- The machine state at the cap loop entry (pc 14287, first node 511). -/
structure CapEntry (x : CheckInput) (s : MachineState) : Prop where
  pc : At 14287 s
  x5 : s.getReg .x5 = 0
  x8 : s.getReg .x8 = bv 4294971392
  x9 : s.getReg .x9 = bv 16384
  x11 : s.getReg .x11 = 64
  x13 : s.getReg .x13 = 0
  x26 : s.getReg .x26 = bv 511
  /-- The cap ancestors (heights 15–24) of every requested position are marked. -/
  occupied : ∀ i ∈ x.positions, ∀ h, 15 ≤ h → h ≤ 24 →
    s.getByte (bv (1024 + nodeAt i.val h)) ≠ 0
  /-- Every cap slot satisfies the 238-bit `drop22_23` bound (`W2 < 2^46`). -/
  slots : ∀ n, n < 1024 → w2Bound (nw s (capAddr n) 4) 46
  /-- The commitment buffer. -/
  commitment : nw s 4294971392 4 = x.commitment.toNat
  /-- The hardened continuation pad words `[160, 192)` are zero below the tag halfword. -/
  pad : PadOK s

/-- The cap obligation. -/
def CapSpec : Prop :=
  ∀ (o : Oracle) (x : CheckInput) (s : MachineState), CapEntry x s →
    WP o s (fun e ts => e = .success → ∀ i ∈ x.positions,
      T.Rows.Path (T.Rows.GradedStep ts) (nodeAt i.val 15) 15 9
        (BitVec.ofNat 256 (nw s (capAddr (nodeAt i.val 15)) 4)) x.commitment)

end C20C
