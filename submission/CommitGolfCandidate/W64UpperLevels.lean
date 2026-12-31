import CommitGolfCandidate.W64UpperPasses

namespace CommitGolfCandidate.W64.Upper
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Grouped TwoPermutationPrototype.Sampling
open Seg Straight
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 750000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode QuartetCommit.physicalHeap

structure Retains (heap : Nat → BitVec 256) (before : Memory) (k : Nat) (s : MachineState) : Prop where
  nodes : ∀ j, 2 ^ k ≤ j → j < 131072 → nodeDigest s j = heap j
  high : ∀ w, 537133572 ≤ w → w < 2 ^ 33 → memoryView s w = before w

attribute [local irreducible] rows fixedRows passes fixedPasses

/-- Two rows execute once before the loop. Its 71 passes each consume 923 rows. -/
def levels (_ : Nat) (s : MachineState) : Trace :=
  rows 2 uTotal s >>= passes (uTotal - 2) uGroups

def finalState (o : Oracle) (_ : Nat) (s : MachineState) : MachineState :=
  fixedPasses o (uTotal - 2) uGroups (fixedRows o 2 uTotal s)

def stepTotal (_ : Nat) : Nat := 6 * 2 + passSteps uGroups
def callTotal (_ : Nat) : Nat := 2 + uGroups * uWidth

theorem totals : stepTotal 16 = 393351 ∧ callTotal 16 = 65535 := by decide +kernel

private theorem total_inv : uTotal - 2 = uGroups * uWidth := by decide

private theorem pass_entry (s t : MachineState) (r : BaseRegs s) (cur : Cursor s uTotal)
    (pc : s.pc = wordPC rowWord) (hit : t ∈ support (rows 2 uTotal s)) :
    PassEntry (uTotal - 2) uGroups t := by
  have regs := base_cursor_row s r cur
  obtain ⟨afterRows, pt⟩ := rows_post false 2 uTotal 0 rowWord s t regs pc (by decide) hit
  exact ⟨afterRows.toBaseRegs, pt, afterRows.cursor⟩

theorem run_all (_k : Nat) (s : MachineState) (_small : _k ≤ 16) (r : BaseRegs s)
    (cur : 0 < 16 → Cursor s (2 ^ 16 - 1)) (pc : s.pc = wordPC rowWord) :
    Runs Group.img s (levels 16 s) (stepTotal 16) (callTotal 16) := by
  have c65 : Cursor s uTotal := cur (by decide)
  have regs := base_cursor_row s r c65
  have front : Runs Group.img s (rows 2 uTotal s) (6 * 2) 2 := by
    intro fuel
    exact run_rows 0 uTotal 2 fuel s (by decide) (by decide) (by decide) regs.toParentRegs regs.mask pc
  exact compose (next := passes (uTotal - 2) uGroups) (n := passSteps uGroups)
    (q := uGroups * uWidth) front (fun t hit =>
      passes_run (uTotal - 2) uGroups t (le_refl _) total_inv (pass_entry s t r c65 pc hit))

theorem post_all (_k : Nat) (s t : MachineState) (_small : _k ≤ 16) (r : BaseRegs s)
    (cur : 0 < 16 → Cursor s (2 ^ 16 - 1)) (pc : s.pc = wordPC rowWord)
    (hit : t ∈ support (levels 16 s)) : BaseRegs t ∧ t.pc = wordPC 261995 := by
  have c65 : Cursor s uTotal := cur (by decide)
  rw [levels, mem_support_bind_iff] at hit
  obtain ⟨u, front, rest⟩ := hit
  obtain ⟨base, _, pt⟩ := passes_post (uTotal - 2) uGroups u t (le_refl _)
    total_inv (pass_entry s u r c65 pc front) rest
  exact ⟨base, pt⟩

theorem counted_all (o : Oracle) (_k : Nat) (s : MachineState) (_hi : _k ≤ 16) :
    o.run (levels 16 s) = pure (finalState o 16 s, callTotal 16) := by
  rw [levels, oracle_run_bind, counted_rows, pure_bind]
  simp only [counted_passes, pure_bind, finalState, callTotal]

theorem content_all (o : Oracle) (msg : Message) (salts : CompleteSaltTape) (before : Memory)
    (_k : Nat) (s : MachineState) (_small : _k ≤ 16) (r : BaseRegs s)
    (cur : 0 < 16 → Cursor s (2 ^ 16 - 1)) (pc : s.pc = wordPC rowWord)
    (content : Retains (QuartetCommit.physicalHeap o msg salts) before 16 s) :
    Retains (QuartetCommit.physicalHeap o msg salts) before 0 (finalState o 16 s) := by
  have c65 : Cursor s uTotal := cur (by decide)
  have m : LevelMem (QuartetCommit.physicalHeap o msg salts) before uTotal s := by
    refine ⟨?_, content.high⟩
    intro j lo hi
    exact content.nodes j (by unfold uTotal at lo; omega) hi
  let t := fixedRows o 2 uTotal s
  have hit : t ∈ support (rows 2 uTotal s) := by
    apply writer_support (o.world.withAddCost Oracle.callCost) _ (t, (2 : Nat))
    change (_, _) ∈ support (o.run (rows 2 uTotal s))
    rw [counted_rows]
    simp [t]
  have front := rows_content o msg salts before false uTotal 2 0 (by decide) (by decide)
    s (base_cursor_row s r c65) m
  have res := passes_content o msg salts before (uTotal - 2) uGroups t
    (pass_entry s t r c65 pc hit) (le_refl _) total_inv front
  exact ⟨fun j lo hi => res.nodes j (by change 1 ≤ j at lo; omega) hi, res.high⟩

end CommitGolfCandidate.W64.Upper
