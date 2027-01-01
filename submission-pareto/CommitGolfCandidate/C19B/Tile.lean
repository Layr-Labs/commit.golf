import CommitGolfCandidate.C19B.Paths
import CommitGolfCandidate.C19B.Chunk
import CommitGolfCandidate.C19B.SegC

/-! Build A commit entry: the rival b25c prologue (key block, one RANDOM of 24 bytes, x7 = 4096) and the
jump into the leaf loop; the upper-phase entry site. -/
namespace C19B.Prover
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

def entry : Site := ⟨0,
  [(.x10,some (con 4096)), (.x11,some (con 4294971392)), (.x12,some (con 8589934592)), (.x5,some (con 0))]⟩
def leafJump : Site := ⟨21,
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some (con 4096)), (.x11,some (con 200)), (.x12,some (con 8589934592)), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some (con 9126807552)), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]⟩
def header7 : Site := ⟨115372,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592))]⟩

theorem initPath : Path 0 entry leafJump 24 0 :=
  plain 21 rfl (by decide) (by decide +kernel)

theorem boot (m : Message) : Ready entry 0 0 (Artifact.submission.initialState .commit m) := by
  refine ⟨rfl,?_⟩
  intro r v h
  cases r <;> simp [get,entry,lookup] at h <;> subst v <;> rfl

end C19B.Prover
