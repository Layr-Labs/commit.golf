import CommitGolfCandidate.C19B.Chunk

namespace C19B.Prover
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem fusionPeriod : Periodic 230488 8717 0 := periodic_zero 230488 8717

theorem loop9Period : Periodic 239225 1411 3 :=
  periodic_of_shift (from_slice (by decide) (by decide +kernel))

theorem loop10Period : Periodic 244882 1411 1 :=
  periodic_of_shift (from_slice (by decide) (by decide +kernel))

theorem loop11Period : Periodic 247718 1795 0 := periodic_zero 247718 1795

theorem loop12Period : Periodic 249526 1795 0 := periodic_zero 249526 1795

theorem loop13Period : Periodic 251335 2563 0 := periodic_zero 251335 2563

theorem loop14Period : Periodic 253912 1602 0 := periodic_zero 253912 1602

theorem loop15Period : Periodic 255526 1602 0 := periodic_zero 255526 1602

theorem loop16Period : Periodic 257140 1602 0 := periodic_zero 257140 1602

end C19B.Prover
