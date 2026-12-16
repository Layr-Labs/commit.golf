import CommitGolfCandidate.C20A.Blocks

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

theorem check_initPath : Connects 0 entry tileZero 31 [] := by
  intro b t ht P Q tr
  exact straight (ops := []) ht 31 rfl (by decide) (by decide +kernel) tr

theorem check_compEntry : Connects 4095 tile compress 2 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 2 compEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_compPath : Repeats 4095 4094 compress compEnd 20 firstOps :=
  unrolled (c := 20) 4094 6 compPathStep rfl (by decide) compressPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem check_compTail : Connects 4095 compEnd drawPrep 18 (firstOps.map (subAct 0 4095)) := by
  intro b t ht P Q tr
  exact straight (ops := firstOps.map (subAct 0 4095)) ht 4 rfl (by decide) (by decide +kernel) tr

theorem check_drawEntry : Connects 4095 drawPrep draws 3 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 3 drawEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_drawPath : Repeats 4095 4094 draws drawEnd 4 coinOps :=
  unrolled (c := 4) 4094 2 drawPathStep rfl (by decide) drawPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem check_drawTail : Connects 4095 drawEnd permPrep 3 (coinOps.map (subAct 0 4095)) := by
  intro b t ht P Q tr
  exact straight (ops := coinOps.map (subAct 0 4095)) ht 1 rfl (by decide) (by decide +kernel) tr

theorem check_permEntry : Connects 4095 permPrep perms 5 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 5 permEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_permPath : Repeats 4095 2046 perms permEnd 78 pairOps :=
  unrolled (c := 78) 2046 20 permPathStep rfl (by decide) permPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem check_permTail : Connects 4095 permEnd groupPrep 77 (pairOps.map (subAct 0 2047)) := by
  intro b t ht P Q tr
  exact straight (ops := pairOps.map (subAct 0 2047)) ht 19 rfl (by decide) (by decide +kernel) tr

theorem check_groupEntry : Connects 4095 groupPrep groups64 3 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 3 groupEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_groupPath : Repeats 4095 15 groups64 latch 2554 (batchOps 4 bottomOps 4) :=
  looped (c := 2553) 15 789 groupPathStep .x22 .x20 5036 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x22 ⟨8598323328,2048,128⟩ rfl
      have hz := h .x20 ⟨8598325248,2048,0⟩ rfl
      rw [hr,hz]
      simp only [F.val,F.raw,modulus]
      omega)

theorem check_latchPath : Connects 4095 latch tileTest 1 [] := by
  intro b t ht P Q tr
  exact straight (ops := []) ht 1 rfl (by decide) (by decide +kernel) tr
end C20A
