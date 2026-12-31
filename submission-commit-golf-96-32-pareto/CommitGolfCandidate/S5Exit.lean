import CommitGolfCandidate.S5ParentBuffers
import CommitGolfCandidate.S5Root
import CommitGolfCandidate.S5Gates

set_option Elab.async false
namespace CommitGolfCandidate.S5Machine
open CommitGolfCandidate.Chained
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option maxRecDepth 16000

/-- The final compression leaves the source pointer in x22.
    Copy straight from that pointer at the next instruction. -/
def rootPrepared (s : MachineState) := s
def exited (s : MachineState) := haltState (rootCopy (rootPrepared s))

theorem root_registers (s : MachineState) (src22 : s.getReg .x22 = BitVec.ofNat 64 rootSource)
    (root : s.getReg .x9 = 4294971392) :
    (rootPrepared s).getReg .x22 = BitVec.ofNat 64 rootSource ∧
    (rootPrepared s).getReg .x9 = BitVec.ofNat 64 rootDestination :=
  ⟨src22, root⟩

theorem root_exit (s : MachineState) (pc : s.pc = pcAt 228277) (root : s.getReg .x9 = 4294971392)
    (src22 : s.getReg .x22 = BitVec.ofNat 64 rootSource) (fuel : Nat) :
    execute commitImage (fuel + 11) s true = pure ⟨.success, exited s, 11, 0⟩ :=
  commit_exit s pc src22 root fuel

theorem exited_root (s : MachineState) (root : s.getReg .x9 = 4294971392)
    (src22 : s.getReg .x22 = BitVec.ofNat 64 rootSource) :
    readBuffer (exited s) rootDestination 32 = readBuffer s rootSource 32 := by
  obtain ⟨from_, to_⟩ := root_registers s src22 root
  exact (root_copy_contents _ from_ to_).trans (read_congr_mem (rootPrepared s) s _ _ rfl)

theorem exited_retains (s : MachineState) (root : s.getReg .x9 = 4294971392)
    (src22 : s.getReg .x22 = BitVec.ofNat 64 rootSource) (a : Nat) (low : tdBase ≤ a)
    (small : a + 32 ≤ MEMORY_BYTES) (aligned : a % 8 = 0) :
    readBuffer (exited s) a 32 = readBuffer s a 32 := by
  obtain ⟨src, dst⟩ := root_registers s src22 root
  apply (read_digest_eq_iff _ _ _ _ aligned aligned).mpr
  intro j hj
  have bound : a + 8 * j < 2 ^ 64 := by change _ ≤ 2 ^ 36 at small; omega
  exact (root_copy_away (rootPrepared s) src dst (BitVec.ofNat 64 (a + 8 * j))
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]; unfold rootDestination tdBase at *; omega)).trans
      (show (rootPrepared s).getMem (BitVec.ofNat 64 (a + 8 * j)) = s.getMem _ from rfl)
end CommitGolfCandidate.S5Machine
