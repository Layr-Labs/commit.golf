import CommitGolfCandidate.C20A.HalfCertCommon

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

private theorem groupCode48 : Connects 4095 groupSite48 groupSite49 604 (bottomOps.map (subAct 0 48)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 48)) ht 163 rfl (by decide) (by decide +kernel) tr

private theorem groupCode49 : Connects 4095 groupSite49 groupSite50 605 (bottomOps.map (subAct 0 49)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 49)) ht 164 rfl (by decide) (by decide +kernel) tr

private theorem groupCode50 : Connects 4095 groupSite50 groupSite51 604 (bottomOps.map (subAct 0 50)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 50)) ht 163 rfl (by decide) (by decide +kernel) tr

private theorem groupCode51 : Connects 4095 groupSite51 groupSite52 604 (bottomOps.map (subAct 0 51)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 51)) ht 163 rfl (by decide) (by decide +kernel) tr

private theorem groupCode52 : Connects 4095 groupSite52 groupSite53 605 (bottomOps.map (subAct 0 52)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 52)) ht 164 rfl (by decide) (by decide +kernel) tr

private theorem groupCode53 : Connects 4095 groupSite53 groupSite54 604 (bottomOps.map (subAct 0 53)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 53)) ht 163 rfl (by decide) (by decide +kernel) tr

private theorem groupCode54 : Connects 4095 groupSite54 groupSite55 604 (bottomOps.map (subAct 0 54)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 54)) ht 163 rfl (by decide) (by decide +kernel) tr

private theorem groupCode55 : Connects 4095 groupSite55 groupSite56 605 (bottomOps.map (subAct 0 55)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 55)) ht 164 rfl (by decide) (by decide +kernel) tr

theorem halfBlock6 {b : Ctx} {t : Nat} (ht : t ≤ 4095) {P : Nat → Inv}
    (step : ∀ k, k ≤ 63 → Maps b t k bottomOps (P k) (P (k + 1))) :
    Way b t groupSite48 groupSite56 4835 (P 48) (P 56) := by
  have h48 := groupCode48 b t ht (P 48) (P 49) (mapGroup0 (step 48 (by decide)))
  have h49 := groupCode49 b t ht (P 49) (P 50) (mapGroup0 (step 49 (by decide)))
  have h50 := groupCode50 b t ht (P 50) (P 51) (mapGroup0 (step 50 (by decide)))
  have h51 := groupCode51 b t ht (P 51) (P 52) (mapGroup0 (step 51 (by decide)))
  have h52 := groupCode52 b t ht (P 52) (P 53) (mapGroup0 (step 52 (by decide)))
  have h53 := groupCode53 b t ht (P 53) (P 54) (mapGroup0 (step 53 (by decide)))
  have h54 := groupCode54 b t ht (P 54) (P 55) (mapGroup0 (step 54 (by decide)))
  have h55 := groupCode55 b t ht (P 55) (P 56) (mapGroup0 (step 55 (by decide)))
  exact (((h48.join h49).join (h50.join h51)).join ((h52.join h53).join (h54.join h55)))

end C20A
