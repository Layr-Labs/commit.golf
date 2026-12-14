import CommitGolfCandidate.C19B.OpenLower
import CommitGolfCandidate.C19B.OpenUpper

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! The remaining four rebuild levels and all fourteen split fields. -/
theorem low2 : Piece (Ready 2048 3072) (Ready 3072 3584) 4467 4502 24 48 232 16 :=
  lower (p := 4467) (n := 15) (i := 2) (m := 15) (x := 2048) (y := 3072)
    (by decide +kernel)
    ⟨rfl,Or.inr ⟨rfl,rfl⟩,by decide +kernel,rfl,rfl,by decide,by decide,by decide⟩
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem low3 : Piece (Ready 3072 3584) (Ready 3584 3840) 4502 4537 24 48 128 8 :=
  lower (p := 4502) (n := 7) (i := 3) (m := 7) (x := 3072) (y := 3584)
    (by decide +kernel)
    ⟨rfl,Or.inr ⟨rfl,rfl⟩,by decide +kernel,rfl,rfl,by decide,by decide,by decide⟩
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem low4 : Piece (Ready 3584 3840) (Ready 3840 3968) 4537 4572 24 48 76 4 :=
  lower (p := 4537) (n := 3) (i := 4) (m := 3) (x := 3584) (y := 3840)
    (by decide +kernel)
    ⟨rfl,Or.inr ⟨rfl,rfl⟩,by decide +kernel,rfl,rfl,by decide,by decide,by decide⟩
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem low5 : Piece (Ready 3840 3968) (Ready 3968 4032) 4572 4607 24 48 50 2 :=
  lower (p := 4572) (n := 1) (i := 5) (m := 1) (x := 3840) (y := 3968)
    (by decide +kernel)
    ⟨rfl,Or.inr ⟨rfl,rfl⟩,by decide +kernel,rfl,rfl,by decide,by decide,by decide⟩
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem path : Piece (Ready 2048 3072) Tall 4467 4859 336 610 688 30 :=
  low2.join (low3.join (low4.join (low5.join (@upper 3968 4032) (by decide))
    (by decide)) (by decide)) (by decide)

end C19B.Op
