import CommitGolfCandidate.C20A.HalfCertCommon

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

private theorem groupCode8 : Connects 4095 groupSite8 groupSite9 604 (bottomOps.map (subAct 0 8)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 8)) ht 163 rfl (by decide) (by decide +kernel) tr

private theorem groupCode9 : Connects 4095 groupSite9 groupSite10 604 (bottomOps.map (subAct 0 9)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 9)) ht 163 rfl (by decide) (by decide +kernel) tr

private theorem groupCode10 : Connects 4095 groupSite10 groupSite11 605 (bottomOps.map (subAct 0 10)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 10)) ht 164 rfl (by decide) (by decide +kernel) tr

private theorem groupCode11 : Connects 4095 groupSite11 groupSite12 604 (bottomOps.map (subAct 0 11)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 11)) ht 163 rfl (by decide) (by decide +kernel) tr

private theorem groupCode12 : Connects 4095 groupSite12 groupSite13 604 (bottomOps.map (subAct 0 12)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 12)) ht 163 rfl (by decide) (by decide +kernel) tr

private theorem groupCode13 : Connects 4095 groupSite13 groupSite14 605 (bottomOps.map (subAct 0 13)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 13)) ht 164 rfl (by decide) (by decide +kernel) tr

private theorem groupCode14 : Connects 4095 groupSite14 groupSite15 604 (bottomOps.map (subAct 0 14)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 14)) ht 163 rfl (by decide) (by decide +kernel) tr

private theorem groupCode15 : Connects 4095 groupSite15 groupSite16 604 (bottomOps.map (subAct 0 15)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 15)) ht 163 rfl (by decide) (by decide +kernel) tr

theorem halfBlock1 {b : Ctx} {t : Nat} (ht : t ≤ 4095) {P : Nat → Inv}
    (step : ∀ k, k ≤ 63 → Maps b t k bottomOps (P k) (P (k + 1))) :
    Way b t groupSite8 groupSite16 4834 (P 8) (P 16) := by
  have h8 := groupCode8 b t ht (P 8) (P 9) (mapGroup0 (step 8 (by decide)))
  have h9 := groupCode9 b t ht (P 9) (P 10) (mapGroup0 (step 9 (by decide)))
  have h10 := groupCode10 b t ht (P 10) (P 11) (mapGroup0 (step 10 (by decide)))
  have h11 := groupCode11 b t ht (P 11) (P 12) (mapGroup0 (step 11 (by decide)))
  have h12 := groupCode12 b t ht (P 12) (P 13) (mapGroup0 (step 12 (by decide)))
  have h13 := groupCode13 b t ht (P 13) (P 14) (mapGroup0 (step 13 (by decide)))
  have h14 := groupCode14 b t ht (P 14) (P 15) (mapGroup0 (step 14 (by decide)))
  have h15 := groupCode15 b t ht (P 15) (P 16) (mapGroup0 (step 15 (by decide)))
  exact (((h8.join h9).join (h10.join h11)).join ((h12.join h13).join (h14.join h15)))

end C20A
