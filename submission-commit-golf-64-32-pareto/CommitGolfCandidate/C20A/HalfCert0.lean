import CommitGolfCandidate.C20A.HalfCertCommon

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

private theorem groupCode0 : Connects 4095 groups64 groupSite1 604 (bottomOps.map (subAct 0 0)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 0)) ht 163 rfl (by decide) (by decide +kernel) tr

private theorem groupCode1 : Connects 4095 groupSite1 groupSite2 605 (bottomOps.map (subAct 0 1)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 1)) ht 164 rfl (by decide) (by decide +kernel) tr

private theorem groupCode2 : Connects 4095 groupSite2 groupSite3 604 (bottomOps.map (subAct 0 2)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 2)) ht 163 rfl (by decide) (by decide +kernel) tr

private theorem groupCode3 : Connects 4095 groupSite3 groupSite4 604 (bottomOps.map (subAct 0 3)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 3)) ht 163 rfl (by decide) (by decide +kernel) tr

private theorem groupCode4 : Connects 4095 groupSite4 groupSite5 605 (bottomOps.map (subAct 0 4)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 4)) ht 164 rfl (by decide) (by decide +kernel) tr

private theorem groupCode5 : Connects 4095 groupSite5 groupSite6 604 (bottomOps.map (subAct 0 5)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 5)) ht 163 rfl (by decide) (by decide +kernel) tr

private theorem groupCode6 : Connects 4095 groupSite6 groupSite7 604 (bottomOps.map (subAct 0 6)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 6)) ht 163 rfl (by decide) (by decide +kernel) tr

private theorem groupCode7 : Connects 4095 groupSite7 groupSite8 605 (bottomOps.map (subAct 0 7)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 7)) ht 164 rfl (by decide) (by decide +kernel) tr

theorem halfBlock0 {b : Ctx} {t : Nat} (ht : t ≤ 4095) {P : Nat → Inv}
    (step : ∀ k, k ≤ 63 → Maps b t k bottomOps (P k) (P (k + 1))) :
    Way b t groups64 groupSite8 4835 (P 0) (P 8) := by
  have h0 := groupCode0 b t ht (P 0) (P 1) (mapGroup0 (step 0 (by decide)))
  have h1 := groupCode1 b t ht (P 1) (P 2) (mapGroup0 (step 1 (by decide)))
  have h2 := groupCode2 b t ht (P 2) (P 3) (mapGroup0 (step 2 (by decide)))
  have h3 := groupCode3 b t ht (P 3) (P 4) (mapGroup0 (step 3 (by decide)))
  have h4 := groupCode4 b t ht (P 4) (P 5) (mapGroup0 (step 4 (by decide)))
  have h5 := groupCode5 b t ht (P 5) (P 6) (mapGroup0 (step 5 (by decide)))
  have h6 := groupCode6 b t ht (P 6) (P 7) (mapGroup0 (step 6 (by decide)))
  have h7 := groupCode7 b t ht (P 7) (P 8) (mapGroup0 (step 7 (by decide)))
  exact (((h0.join h1).join (h2.join h3)).join ((h4.join h5).join (h6.join h7)))

end C20A
