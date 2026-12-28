import CommitGolfCandidate.C20A.HalfCertCommon

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

private theorem groupCode16 : Connects 4095 groupSite16 groupSite17 605 (bottomOps.map (subAct 0 16)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 16)) ht 164 rfl (by decide) (by decide +kernel) tr

private theorem groupCode17 : Connects 4095 groupSite17 groupSite18 604 (bottomOps.map (subAct 0 17)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 17)) ht 163 rfl (by decide) (by decide +kernel) tr

private theorem groupCode18 : Connects 4095 groupSite18 groupSite19 604 (bottomOps.map (subAct 0 18)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 18)) ht 163 rfl (by decide) (by decide +kernel) tr

private theorem groupCode19 : Connects 4095 groupSite19 groupSite20 605 (bottomOps.map (subAct 0 19)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 19)) ht 164 rfl (by decide) (by decide +kernel) tr

private theorem groupCode20 : Connects 4095 groupSite20 groupSite21 604 (bottomOps.map (subAct 0 20)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 20)) ht 163 rfl (by decide) (by decide +kernel) tr

private theorem groupCode21 : Connects 4095 groupSite21 groupSite22 604 (bottomOps.map (subAct 0 21)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 21)) ht 163 rfl (by decide) (by decide +kernel) tr

private theorem groupCode22 : Connects 4095 groupSite22 groupSite23 605 (bottomOps.map (subAct 0 22)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 22)) ht 164 rfl (by decide) (by decide +kernel) tr

private theorem groupCode23 : Connects 4095 groupSite23 groupSite24 604 (bottomOps.map (subAct 0 23)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 23)) ht 163 rfl (by decide) (by decide +kernel) tr

theorem halfBlock2 {b : Ctx} {t : Nat} (ht : t ≤ 4095) {P : Nat → Inv}
    (step : ∀ k, k ≤ 63 → Maps b t k bottomOps (P k) (P (k + 1))) :
    Way b t groupSite16 groupSite24 4835 (P 16) (P 24) := by
  have h16 := groupCode16 b t ht (P 16) (P 17) (mapGroup0 (step 16 (by decide)))
  have h17 := groupCode17 b t ht (P 17) (P 18) (mapGroup0 (step 17 (by decide)))
  have h18 := groupCode18 b t ht (P 18) (P 19) (mapGroup0 (step 18 (by decide)))
  have h19 := groupCode19 b t ht (P 19) (P 20) (mapGroup0 (step 19 (by decide)))
  have h20 := groupCode20 b t ht (P 20) (P 21) (mapGroup0 (step 20 (by decide)))
  have h21 := groupCode21 b t ht (P 21) (P 22) (mapGroup0 (step 21 (by decide)))
  have h22 := groupCode22 b t ht (P 22) (P 23) (mapGroup0 (step 22 (by decide)))
  have h23 := groupCode23 b t ht (P 23) (P 24) (mapGroup0 (step 23 (by decide)))
  exact (((h16.join h17).join (h18.join h19)).join ((h20.join h21).join (h22.join h23)))

end C20A
