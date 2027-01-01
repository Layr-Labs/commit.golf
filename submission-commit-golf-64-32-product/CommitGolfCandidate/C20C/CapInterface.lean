import CommitGolfCandidate.C20C.Interface
import CommitGolfCandidate.C20C.Grade
import CommitGolfCandidate.C20C.HardTail
import CommitGolfCandidate.C18.CapReplay
set_option linter.deprecated false

/-! # C20-C. The P93 cap interface (heights 15–17, the permutation cap and the root)

`CapSpec` is the obligation for the binary cap loop (pc 15305–15363 and 5296–5308, nodes
511..128), the permutation cap stage (5309–7075: T_j = node 32+j, U_k = node 16+k, root) and
the root comparison (7076–7098) of an arbitrary input. Entering the cap loop in a `CapEntry`
state, every successful halting run emits rows `ts` that contain, for every requested position,
the 2 graded steps from its group-slot value (node `nodeAt i 15`, height 15) to the height-17
node `mid`, and the three permutation-cap steps (BIND's `CapPath`) from `mid` to the commitment. -/
namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open GradedTwoPermutation.Checker GradedTwoPermutation.Sampling GradedParent.C2
set_option autoImplicit false

/-- Cap slot address of heap node `n`. -/
def capAddr (n : Nat) : Nat := 16384 + 32 * n

/-- The machine state at the cap loop entry (pc 15305, first node 511). -/
structure CapEntry (x : CheckInput) (s : MachineState) : Prop where
  pc : At 15305 s
  x5 : s.getReg .x5 = 0
  x8 : s.getReg .x8 = bv 4294971392
  x9 : s.getReg .x9 = bv 16384
  x11 : s.getReg .x11 = 64
  x13 : s.getReg .x13 = 0
  x26 : s.getReg .x26 = bv 511
  /-- The cap ancestors of every requested position are marked: heap nodes at heights 15–17,
  T (`32 + c/6`) and U (`16 + c/30`) with `c = i / 2^17`. -/
  occupied : ∀ i ∈ x.positions, (∀ h, 15 ≤ h → h ≤ 17 →
    s.getByte (bv (1024 + nodeAt i.val h)) ≠ 0) ∧
    s.getByte (bv (1024 + 32 + i.val / 2 ^ 17 / 6)) ≠ 0 ∧
    s.getByte (bv (1024 + 16 + i.val / 2 ^ 17 / 30)) ≠ 0
  /-- Every binary-cap slot (nodes 128..1023) satisfies the 238-bit `drop22_23` bound. -/
  slots : ∀ n, 128 ≤ n → n < 1024 → w2Bound (nw s (capAddr n) 4) 46
  /-- The commitment buffer. -/
  commitment : nw s 4294971392 4 = x.commitment.toNat
  /-- The hardened continuation pad words `[160, 192)` are zero below the tag halfword. -/
  pad : PadOK s

/-- The cap obligation. -/
def CapSpec : Prop :=
  ∀ (o : Oracle) (x : CheckInput) (s : MachineState), CapEntry x s →
    WP o s (fun e ts => e = .success → ∀ i ∈ x.positions, ∃ mid : BitVec 256,
      T.Rows.Path (T.Rows.GradedStep ts) (nodeAt i.val 15) 15 2
        (BitVec.ofNat 256 (nw s (capAddr (nodeAt i.val 15)) 4)) mid ∧
      C18.CapPath ts (i.val / 2 ^ 17) mid x.commitment)

end C20C
