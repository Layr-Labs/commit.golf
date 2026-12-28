import CommitGolfCandidate.C20A.HalfCertCommon

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

private theorem groupCode24 : Connects 4095 groupSite24 groupSite25 604 (bottomOps.map (subAct 0 24)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 24)) ht 163 rfl (by decide) (by decide +kernel) tr

private theorem groupCode25 : Connects 4095 groupSite25 groupSite26 605 (bottomOps.map (subAct 0 25)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 25)) ht 164 rfl (by decide) (by decide +kernel) tr

private theorem groupCode26 : Connects 4095 groupSite26 groupSite27 604 (bottomOps.map (subAct 0 26)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 26)) ht 163 rfl (by decide) (by decide +kernel) tr

private theorem groupCode27 : Connects 4095 groupSite27 groupSite28 604 (bottomOps.map (subAct 0 27)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 27)) ht 163 rfl (by decide) (by decide +kernel) tr

private theorem groupCode28 : Connects 4095 groupSite28 groupSite29 605 (bottomOps.map (subAct 0 28)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 28)) ht 164 rfl (by decide) (by decide +kernel) tr

private theorem groupCode29 : Connects 4095 groupSite29 groupSite30 604 (bottomOps.map (subAct 0 29)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 29)) ht 163 rfl (by decide) (by decide +kernel) tr

private theorem groupCode30 : Connects 4095 groupSite30 groupSite31 604 (bottomOps.map (subAct 0 30)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 30)) ht 163 rfl (by decide) (by decide +kernel) tr

private theorem groupCode31 : Connects 4095 groupSite31 groupSite32 605 (bottomOps.map (subAct 0 31)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 31)) ht 164 rfl (by decide) (by decide +kernel) tr

theorem halfBlock3 {b : Ctx} {t : Nat} (ht : t ≤ 4095) {P : Nat → Inv}
    (step : ∀ k, k ≤ 63 → Maps b t k bottomOps (P k) (P (k + 1))) :
    Way b t groupSite24 groupSite32 4835 (P 24) (P 32) := by
  have h24 := groupCode24 b t ht (P 24) (P 25) (mapGroup0 (step 24 (by decide)))
  have h25 := groupCode25 b t ht (P 25) (P 26) (mapGroup0 (step 25 (by decide)))
  have h26 := groupCode26 b t ht (P 26) (P 27) (mapGroup0 (step 26 (by decide)))
  have h27 := groupCode27 b t ht (P 27) (P 28) (mapGroup0 (step 27 (by decide)))
  have h28 := groupCode28 b t ht (P 28) (P 29) (mapGroup0 (step 28 (by decide)))
  have h29 := groupCode29 b t ht (P 29) (P 30) (mapGroup0 (step 29 (by decide)))
  have h30 := groupCode30 b t ht (P 30) (P 31) (mapGroup0 (step 30 (by decide)))
  have h31 := groupCode31 b t ht (P 31) (P 32) (mapGroup0 (step 31 (by decide)))
  exact (((h24.join h25).join (h26.join h27)).join ((h28.join h29).join (h30.join h31)))

end C20A
