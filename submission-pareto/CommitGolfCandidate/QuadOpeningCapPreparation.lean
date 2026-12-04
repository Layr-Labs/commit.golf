import CommitGolfCandidate.QuadByteSweep
import CommitGolfCandidate.QuadOpeningWide

/-! # Cap preparation

After the last record the exit stub jumps straight to the unrolled byte sweep (word 3021), which
builds every internal cap mark and enters the cap cursor at the root in 647 cycles
(63 · 10 + 3 · 4 + 5); the last words also point `x14` at the emission block of the cap's first
destination. -/

namespace TwoPermutationPrototype.QuadOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64 OracleComp

open QOpening (markBase markWord trapdoorBase nat_address_injective)

attribute [local simp] QOpening.getReg_setReg QOpening.getReg_setMem

def capPreparation (state : MachineState) : MachineState := cursorEntry (sweepMachine state)

theorem execute_cap_preparation (state : MachineState) (pc : state.pc = 0x3f34)
    (base : state.getReg .x26 = BitVec.ofNat 64 markBase) (fuel : Nat) (allowCoins : Bool) :
    execute openingImage (647 + fuel) state allowCoins =
      (do let result ← execute openingImage fuel (capPreparation state) allowCoins
          return result.charge 647 0) :=
  execute_sweep state (by rw [pc]; rfl) base fuel allowCoins

theorem cap_preparation_register (state : MachineState) (reg : Reg)
    (a : reg ≠ .x6) (b : reg ≠ .x14) (c : reg ≠ .x28) (d : reg ≠ .x29) :
    (capPreparation state).getReg reg = state.getReg reg := by
  unfold capPreparation
  rw [cursor_entry_register _ reg a b]
  exact sweep_register state reg c d

private theorem cap_shift_low (m : Nat) (small : m < 8) :
    BitVec.ofNat 64 m <<< (7 : BitVec 6).toNat + BitVec.ofNat 64 capTable =
      BitVec.ofNat 64 (capTable+128*m) := by
  unfold capTable
  interval_cases m <;> decide

/-- The cap cursor enters the exact traversal with all marks, the heap and the output cursor. -/
theorem cap_preparation_context (state : MachineState) (groups : List Nat) (dest : Nat)
    (pc : state.pc = 0x3f34)
    (markBaseReg : state.getReg .x26 = BitVec.ofNat 64 markBase)
    (heap : state.getReg .x25 = BitVec.ofNat 64 QOpening.trapdoorBase)
    (leaves : state.getReg .x27 = 256#64)
    (proofStart : state.getReg .x20 = BitVec.ofNat 64 QOpening.proofBase)
    (pointer : state.getReg .x21 = BitVec.ofNat 64 dest) (fit : dest < 2^64)
    (table : state.getReg .x17 = BitVec.ofNat 64 capTable)
    (marks : ∀ node, 255 < node → node < 512 → machineMarks state node = markWord groups node) :
    let after := capPreparation state
    after.pc = chainPC 0 ∧ CapPosition groups after 1 dest := by
  have preserve (reg : Reg) (a : reg ≠ .x6) (b : reg ≠ .x14) (c : reg ≠ .x28) (d : reg ≠ .x29) :=
    cap_preparation_register state reg a b c d
  have endPC := sweep_pc state (by rw [pc]; rfl)
  refine ⟨cursor_entry_pc _ endPC, ⟨⟨(preserve .x25 (by decide) (by decide) (by decide) (by decide)).trans heap,
      (preserve .x26 (by decide) (by decide) (by decide) (by decide)).trans markBaseReg,
      (preserve .x27 (by decide) (by decide) (by decide) (by decide)).trans leaves,
      (preserve .x20 (by decide) (by decide) (by decide) (by decide)).trans proofStart,
      sweep_marks state groups markBaseReg marks⟩, cursor_entry_node _,
    (preserve .x21 (by decide) (by decide) (by decide) (by decide)).trans pointer, ?_⟩⟩
  change (cursorEntry (sweepMachine state)).getReg .x14 = _
  rw [cursor_entry_path, sweep_register state .x21 (by decide) (by decide),
    sweep_register state .x17 (by decide) (by decide), low_bits _ dest fit pointer, table,
    cap_shift_low _ (Nat.mod_lt _ (by decide))]
  rfl

theorem cap_preparation_frame (state : MachineState) (address : Nat) (above : trapdoorBase ≤ address)
    (fit : address < 2^64) (pc : state.pc = 0x3f34)
    (base : state.getReg .x26 = BitVec.ofNat 64 markBase) :
    (capPreparation state).getMem (BitVec.ofNat 64 address) =
      state.getMem (BitVec.ofNat 64 address) := by
  apply sweep_frame state base
  intro n bounded same
  have := mark_dword_before_trapdoor n (by omega)
  have := nat_address_injective fit (by unfold markDword markBase; omega) same
  omega

end TwoPermutationPrototype.QuadOpening
