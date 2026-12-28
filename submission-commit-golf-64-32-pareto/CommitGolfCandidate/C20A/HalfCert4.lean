import CommitGolfCandidate.C20A.HalfCertCommon

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

private theorem groupCode32 : Connects 4095 groupSite32 groupSite33 604 (bottomOps.map (subAct 0 32)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 32)) ht 163 rfl (by decide) (by decide +kernel) tr

private theorem groupCode33 : Connects 4095 groupSite33 groupSite34 604 (bottomOps.map (subAct 0 33)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 33)) ht 163 rfl (by decide) (by decide +kernel) tr

private theorem groupCode34 : Connects 4095 groupSite34 groupSite35 605 (bottomOps.map (subAct 0 34)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 34)) ht 164 rfl (by decide) (by decide +kernel) tr

private theorem groupCode35 : Connects 4095 groupSite35 groupSite36 604 (bottomOps.map (subAct 0 35)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 35)) ht 163 rfl (by decide) (by decide +kernel) tr

private theorem groupCode36 : Connects 4095 groupSite36 groupSite37 604 (bottomOps.map (subAct 0 36)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 36)) ht 163 rfl (by decide) (by decide +kernel) tr

private theorem groupCode37 : Connects 4095 groupSite37 groupSite38 605 (bottomOps.map (subAct 0 37)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 37)) ht 164 rfl (by decide) (by decide +kernel) tr

private theorem groupCode38 : Connects 4095 groupSite38 groupSite39 604 (bottomOps.map (subAct 0 38)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 38)) ht 163 rfl (by decide) (by decide +kernel) tr

private theorem groupCode39 : Connects 4095 groupSite39 groupSite40 604 (bottomOps.map (subAct 0 39)) := by
  intro b t ht P Q tr
  exact straight (ops := bottomOps.map (subAct 0 39)) ht 163 rfl (by decide) (by decide +kernel) tr

theorem halfBlock4 {b : Ctx} {t : Nat} (ht : t ≤ 4095) {P : Nat → Inv}
    (step : ∀ k, k ≤ 63 → Maps b t k bottomOps (P k) (P (k + 1))) :
    Way b t groupSite32 groupSite40 4834 (P 32) (P 40) := by
  have h32 := groupCode32 b t ht (P 32) (P 33) (mapGroup0 (step 32 (by decide)))
  have h33 := groupCode33 b t ht (P 33) (P 34) (mapGroup0 (step 33 (by decide)))
  have h34 := groupCode34 b t ht (P 34) (P 35) (mapGroup0 (step 34 (by decide)))
  have h35 := groupCode35 b t ht (P 35) (P 36) (mapGroup0 (step 35 (by decide)))
  have h36 := groupCode36 b t ht (P 36) (P 37) (mapGroup0 (step 36 (by decide)))
  have h37 := groupCode37 b t ht (P 37) (P 38) (mapGroup0 (step 37 (by decide)))
  have h38 := groupCode38 b t ht (P 38) (P 39) (mapGroup0 (step 38 (by decide)))
  have h39 := groupCode39 b t ht (P 39) (P 40) (mapGroup0 (step 39 (by decide)))
  exact (((h32.join h33).join (h34.join h35)).join ((h36.join h37).join (h38.join h39)))

end C20A
