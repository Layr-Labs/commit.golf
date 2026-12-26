import CommitGolfCandidate.C19B.Paths
import CommitGolfCandidate.C19B.Periodic
import CommitGolfCandidate.C19B.SegC

namespace C19B.Prover
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

def entry : Site := ⟨0,
  [(.x10,some (con 4096)), (.x11,some (con 4294971392)), (.x12,some (con 8589934592)), (.x5,some (con 0))]⟩

def header7 : Site := ⟨180917,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592))]⟩

def tileZero : Site := ⟨31,
  [(.x1,some (con 3120)), (.x2,some (con 3952)), (.x3,some (con 4784)), (.x4,some (con 5616)), (.x5,some (con 0)), (.x6,some (con 6448)), (.x8,some (con 4294971392)), (.x9,some (con 4096)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 6864)), (.x15,some (con 7696)), (.x16,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 8528)), (.x21,some (con 8589934592)), (.x22,some (con 8598324224)), (.x23,some (con 9126818784)), (.x24,some (con 9360)), (.x25,some (con 10192)), (.x26,some (con 11440)), (.x27,some (con 16383)), (.x28,some (con 26624)), (.x31,some (con 18446744073709538336)), (.x10,some (con 4096))]⟩

theorem initPath : Path 0 entry tileZero 31 0 :=
  plain 31 rfl (by decide) (by decide +kernel)

theorem boot (m : Message) : Ready entry 0 0 (Artifact.submission.initialState .commit m) := by
  refine ⟨rfl,?_⟩
  intro r v h
  cases r <;> simp [get,entry,lookup] at h <;> subst v <;> rfl

end C19B.Prover
