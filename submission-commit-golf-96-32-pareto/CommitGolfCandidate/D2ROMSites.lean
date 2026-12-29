import CommitGolfCandidate.D2CoreFull
import CommitGolfCandidate.D2ROMSites0
import CommitGolfCandidate.D2ROMSites1
import CommitGolfCandidate.D2ROMSites2
import CommitGolfCandidate.D2CoreRagged
import CommitGolfCandidate.RDGroup
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 24000000
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
theorem bulkListed (j : Fin 126) : listed (refPC j) (instructions j.val fullCore) := by
  have copy:=Bool.and_eq_true_iff.mp (stripeCopies j)
  have first : listed (refPC j) (instructions j.val stripeActions) := by
    rw [stripeEq j]
    exact transfer (stripeSize _) (threeSites j) (of_decide_eq_true copy.1) copy.2
  have last : listed (refPC j + (instructions j.val stripeActions).length) (instructions j.val tailActions) := by
    rw [stripeSize];exact fastSound (tailSites j)
  unfold fullCore instructions
  rw [List.flatMap_append]
  exact catListed first last
theorem finishListed : ∀ j : Fin 126, listed (refPC j + 1158) (instructions j.val (finishOps (j.val % 42))) := by decide +kernel
theorem raggedListed : listed 229687 (instructions 0 raggedCore) ∧ listed 230524 (instructions 0 (finishOps 0)) :=
  ⟨fastSound (by decide +kernel), by decide +kernel⟩
end CommitGolfCandidate.RungD.Tile
