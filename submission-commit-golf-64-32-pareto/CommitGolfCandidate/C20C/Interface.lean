import CommitGolfCandidate.C20C.Setup
set_option linter.deprecated false

/-! # C20-C. The pre-record interface

`PreRecordSpec` is the exact obligation for the general checker setup (head, marking loop,
frontier scan, length check and the initial-state facts) of an arbitrary nonempty input within
the ABI size limit. The record loop, frontier filling, padding, cap and root composition of
`RecordedPaths` are proved against it in `C20C.Paths`.

Every fact is about the actual machine state at pc 4398 (`record`) reached from the actual
initial state with no recorded rows. -/
namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false

/-- Address of index word `j`. -/
def ixAddr (j : Nat) : Nat := 17179869184 + 8 * j
/-- Address of value block `j`. -/
def valAddr (j : Nat) : Nat := 17314086912 + 256 * j
/-- The 64-bit chunk `m` of a natural number. -/
def chunk (a m : Nat) : Nat := a / 2 ^ (64 * m) % 2 ^ 64

/-- The machine state at the record loop entry for input `x` with `f` frontier entries. -/
structure PreRecord (x : CheckInput) (f g : Nat) (s : MachineState) : Prop where
  pc : At 4396 s
  x5 : s.getReg .x5 = 0
  x8 : s.getReg .x8 = bv 4294971392
  x9 : s.getReg .x9 = bv 16384
  x14 : s.getReg .x14 = bv 17314086912
  x15 : s.getReg .x15 = bv 34359738368
  x16 : s.getReg .x16 = bv x.positions.card
  x18 : s.getReg .x18 = bv 17179869184
  x20 : s.getReg .x20 = bv 8192
  x21 : s.getReg .x21 = bv (8192 + 2 * f)
  x22 : s.getReg .x22 = bv (34359738368 + 392 * x.positions.card + 24 * f + 8 * g)
  x23 : s.getReg .x23 = 0
  front : f ≤ 1022
  /-- `g` of the listed frontier entries are full 256-bit nodes (node < 128). -/
  gle : g ≤ f
  full : g = ((List.range f).filter (fun t => (s.getHalfword (bv (8192 + 2 * t))).toNat < 128)).length
  /-- Every record slot holds some index and some 256-byte entry. -/
  record : ∀ j, j < x.positions.card → ∃ (i : Index) (e : Entry),
    s.getMem (bv (ixAddr j)) = bv i.val ∧
    ∀ m, m < 32 → (s.getMem (bv (valAddr j + 8 * m))).toNat = chunk e.toNat m
  /-- Every requested position is some record, with its supplied value. -/
  cover : ∀ i : {i // i ∈ x.positions}, ∃ j, j < x.positions.card ∧
    s.getMem (bv (ixAddr j)) = bv i.val.val ∧
    ∀ m, m < 32 → (s.getMem (bv (valAddr j + 8 * m))).toNat = chunk (x.values i).toNat m
  /-- The cap ancestors of every requested position are marked: heights 15–17 (heap nodes
  `nodeAt i h`), the permutation-cap node T (`32 + c/6`) and U (`16 + c/30`), `c = i / 2^17`. -/
  occupied : ∀ i ∈ x.positions, (∀ h, 15 ≤ h → h ≤ 17 →
    s.getByte (bv (1024 + nodeAt i.val h)) ≠ 0) ∧
    s.getByte (bv (1024 + 32 + i.val / 2 ^ 17 / 6)) ≠ 0 ∧
    s.getByte (bv (1024 + 16 + i.val / 2 ^ 17 / 30)) ≠ 0
  /-- Listed frontier nodes are cap nodes and never a requested group node. -/
  listed : ∀ t, t < f → 16 ≤ (s.getHalfword (bv (8192 + 2 * t))).toNat ∧ (s.getHalfword (bv (8192 + 2 * t))).toNat < 1024 ∧
    ∀ i ∈ x.positions, (s.getHalfword (bv (8192 + 2 * t))).toNat ≠ nodeAt i.val 15
  /-- All cap slots satisfy the 238-bit `drop22_23` bound (they are zero initially). -/
  slots : ∀ n, n < 1024 → w2Bound (nw s (16384 + 32 * n) 4) 46
  /-- The commitment buffer. -/
  commitment : nw s 4294971392 4 = x.commitment.toNat

/-- The pre-record obligation: an accepted-size nonempty input either reaches `reject` or the
record loop entry, without recorded rows. -/
def PreRecordSpec : Prop :=
  ∀ (o : Oracle) (x : CheckInput), x.proof.length ≤ Artifact.submission.sizes.proof →
    0 < x.positions.card →
    (∃ t, Reach o (Artifact.submission.initialState .check x) t [] ∧ At 7096 t) ∨
    (∃ t f g, Reach o (Artifact.submission.initialState .check x) t [] ∧ PreRecord x f g t)

end C20C
