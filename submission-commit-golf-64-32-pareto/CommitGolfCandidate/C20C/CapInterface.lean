import CommitGolfCandidate.C20C.Interface
import CommitGolfCandidate.C20C.Grade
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

/-- The machine state at the cap loop entry (pc 5281, first node 255). -/
structure CapEntry (x : CheckInput) (s : MachineState) : Prop where
  pc : At 5281 s
  x5 : s.getReg .x5 = 0
  x8 : s.getReg .x8 = bv 4294971392
  x9 : s.getReg .x9 = bv 16384
  x11 : s.getReg .x11 = 64
  x13 : s.getReg .x13 = 0
  x26 : s.getReg .x26 = bv 255
  /-- The cap ancestors (heights 16–24) of every requested position are marked. -/
  occupied : ∀ i ∈ x.positions, ∀ h, 16 ≤ h → h ≤ 24 →
    s.getByte (bv (1024 + nodeAt i.val h)) ≠ 0
  /-- Every cap slot holds a value below `2^240`. -/
  slots : ∀ n, n < 512 → nw s (capAddr n) 4 < 2 ^ 240
  /-- The commitment buffer. -/
  commitment : nw s 4294971392 4 = x.commitment.toNat

/-- The cap obligation. -/
def CapSpec : Prop :=
  ∀ (o : Oracle) (x : CheckInput) (s : MachineState), CapEntry x s →
    WP o s (fun e ts => e = .success → ∀ i ∈ x.positions,
      T.Rows.Path (T.Rows.GradedStep ts) (nodeAt i.val 16) 16 8
        (BitVec.ofNat 256 (nw s (capAddr (nodeAt i.val 16)) 4)) x.commitment)

end C20C
