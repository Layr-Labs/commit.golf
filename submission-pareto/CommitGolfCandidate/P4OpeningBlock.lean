import CommitGolfCandidate.TwoPermutationPackedOpeningImage

namespace TwoPermutationPrototype.PackedOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64 OracleComp

def RunsOpeningBlock (before after : MachineState) (cycles : Nat) : Prop :=
  ∀ fuel allowCoins, execute openingImage (cycles + fuel) before allowCoins =
    (do let result ← execute openingImage fuel after allowCoins
        return result.charge cycles 0)

attribute [local irreducible] execute

theorem RunsOpeningBlock.next {first middle last : MachineState} {a b : Nat}
    (head : RunsOpeningBlock first middle a) (tail : RunsOpeningBlock middle last b) :
    RunsOpeningBlock first last (a + b) := by
  intro fuel coins
  rw [Nat.add_assoc, head (b+fuel) coins, tail fuel coins]
  simp [Execution.charge, ← Nat.add_assoc]

end TwoPermutationPrototype.PackedOpening
