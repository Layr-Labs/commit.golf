import CommitGolfCandidate.C20A.HalfCertCommon

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

private theorem groupCode40 : Connects 4095 groupSite40 groupSite41 605 (bottomOps.map (subAct 0 40)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 40)) ht 164 rfl (by decide) (by decide +kernel) tr

private theorem groupCode41 : Connects 4095 groupSite41 groupSite42 604 (bottomOps.map (subAct 0 41)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 41)) ht 163 rfl (by decide) (by decide +kernel) tr

private theorem groupCode42 : Connects 4095 groupSite42 groupSite43 604 (bottomOps.map (subAct 0 42)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 42)) ht 163 rfl (by decide) (by decide +kernel) tr

private theorem groupCode43 : Connects 4095 groupSite43 groupSite44 605 (bottomOps.map (subAct 0 43)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 43)) ht 164 rfl (by decide) (by decide +kernel) tr

private theorem groupCode44 : Connects 4095 groupSite44 groupSite45 604 (bottomOps.map (subAct 0 44)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 44)) ht 163 rfl (by decide) (by decide +kernel) tr

private theorem groupCode45 : Connects 4095 groupSite45 groupSite46 604 (bottomOps.map (subAct 0 45)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 45)) ht 163 rfl (by decide) (by decide +kernel) tr

private theorem groupCode46 : Connects 4095 groupSite46 groupSite47 605 (bottomOps.map (subAct 0 46)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 46)) ht 164 rfl (by decide) (by decide +kernel) tr

private theorem groupCode47 : Connects 4095 groupSite47 groupSite48 604 (bottomOps.map (subAct 0 47)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 47)) ht 163 rfl (by decide) (by decide +kernel) tr

theorem halfBlock5 {b : Ctx} {t : Nat} (ht : t ≤ 4095) {P : Nat → Inv}
    (step : ∀ k, k ≤ 63 → Maps b t k bottomOps (P k) (P (k + 1))) :
    Way b t groupSite40 groupSite48 4835 (P 40) (P 48) := by
  have h40 := groupCode40 b t ht (P 40) (P 41) (mapGroup0 (step 40 (by decide)))
  have h41 := groupCode41 b t ht (P 41) (P 42) (mapGroup0 (step 41 (by decide)))
  have h42 := groupCode42 b t ht (P 42) (P 43) (mapGroup0 (step 42 (by decide)))
  have h43 := groupCode43 b t ht (P 43) (P 44) (mapGroup0 (step 43 (by decide)))
  have h44 := groupCode44 b t ht (P 44) (P 45) (mapGroup0 (step 44 (by decide)))
  have h45 := groupCode45 b t ht (P 45) (P 46) (mapGroup0 (step 45 (by decide)))
  have h46 := groupCode46 b t ht (P 46) (P 47) (mapGroup0 (step 46 (by decide)))
  have h47 := groupCode47 b t ht (P 47) (P 48) (mapGroup0 (step 47 (by decide)))
  exact (((h40.join h41).join (h42.join h43)).join ((h44.join h45).join (h46.join h47)))

end C20A
