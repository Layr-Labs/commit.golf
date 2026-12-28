import CommitGolfCandidate.C20A.HalfCertCommon

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

private theorem groupCode56 : Connects 4095 groupSite56 groupSite57 604 (bottomOps.map (subAct 0 56)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 56)) ht 163 rfl (by decide) (by decide +kernel) tr

private theorem groupCode57 : Connects 4095 groupSite57 groupSite58 604 (bottomOps.map (subAct 0 57)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 57)) ht 163 rfl (by decide) (by decide +kernel) tr

private theorem groupCode58 : Connects 4095 groupSite58 groupSite59 605 (bottomOps.map (subAct 0 58)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 58)) ht 164 rfl (by decide) (by decide +kernel) tr

private theorem groupCode59 : Connects 4095 groupSite59 groupSite60 604 (bottomOps.map (subAct 0 59)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 59)) ht 163 rfl (by decide) (by decide +kernel) tr

private theorem groupCode60 : Connects 4095 groupSite60 groupSite61 604 (bottomOps.map (subAct 0 60)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 60)) ht 163 rfl (by decide) (by decide +kernel) tr

private theorem groupCode61 : Connects 4095 groupSite61 groupSite62 605 (bottomOps.map (subAct 0 61)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 61)) ht 164 rfl (by decide) (by decide +kernel) tr

private theorem groupCode62 : Connects 4095 groupSite62 groupSite63 604 (bottomOps.map (subAct 0 62)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 62)) ht 163 rfl (by decide) (by decide +kernel) tr

private theorem groupCode63 : Connects 4095 groupSite63 latch 606 (bottomOps.map (subAct 0 63)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 63)) ht 165 rfl (by decide) (by decide +kernel) tr

theorem halfBlock7 {b : Ctx} {t : Nat} (ht : t ≤ 4095) {P : Nat → Inv}
    (step : ∀ k, k ≤ 63 → Maps b t k bottomOps (P k) (P (k + 1))) :
    Way b t groupSite56 latch 4836 (P 56) (P 64) := by
  have h56 := groupCode56 b t ht (P 56) (P 57) (mapGroup0 (step 56 (by decide)))
  have h57 := groupCode57 b t ht (P 57) (P 58) (mapGroup0 (step 57 (by decide)))
  have h58 := groupCode58 b t ht (P 58) (P 59) (mapGroup0 (step 58 (by decide)))
  have h59 := groupCode59 b t ht (P 59) (P 60) (mapGroup0 (step 59 (by decide)))
  have h60 := groupCode60 b t ht (P 60) (P 61) (mapGroup0 (step 60 (by decide)))
  have h61 := groupCode61 b t ht (P 61) (P 62) (mapGroup0 (step 61 (by decide)))
  have h62 := groupCode62 b t ht (P 62) (P 63) (mapGroup0 (step 62 (by decide)))
  have h63 := groupCode63 b t ht (P 63) (P 64) (mapGroup0 (step 63 (by decide)))
  exact (((h56.join h57).join (h58.join h59)).join ((h60.join h61).join (h62.join h63)))

end C20A
