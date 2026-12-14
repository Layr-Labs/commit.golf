import CommitGolfCandidate.C20A.Blocks

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

/-! Segment boundaries and loop tests are inherited from C19-B.
The new certificates include all payload instructions. -/
theorem check_initPath : Connects 0 entry tileZero 42 [] := by
  intro b t ht P Q tr
  exact straight (ops := []) ht 42 rfl (by decide) (by decide +kernel) tr

theorem check_compEntry : Connects 4095 tile compress 2 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 2 compEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_compPath : Repeats 4095 4095 compress drawPrep 20 firstOps :=
  unrolled (c := 20) 4095 6 compPathStep rfl (by decide) compressPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem check_drawEntry : Connects 4095 drawPrep draws 3 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 3 drawEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_drawPath : Repeats 4095 4095 draws permPrep 4 coinOps :=
  unrolled (c := 4) 4095 2 drawPathStep rfl (by decide) drawPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem check_permEntry : Connects 4095 permPrep perms 5 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 5 permEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_permPath : Repeats 4095 2047 perms groupPrep 78 pairOps :=
  unrolled (c := 78) 2047 20 permPathStep rfl (by decide) permPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem check_groupEntry : Connects 4095 groupPrep groups64 3 [.set29 (con 64)] := by
  intro b t ht P Q tr
  exact enterWay (ops := [.set29 (con 64)]) ht 3 groupEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_groupPath : Repeats 4095 63 groups64 latch 641 bottomOps :=
  looped (c := 640) 63 199 groupPathStep .x29 .x0 7396 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x29 ⟨63,0,18446744073709551615⟩ rfl
      have hz := h .x0 (con 0) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

theorem check_latchPath : Connects 4095 latch tileTest 3 [] := by
  intro b t ht P Q tr
  exact straight (ops := []) ht 3 rfl (by decide) (by decide +kernel) tr
end C20A
