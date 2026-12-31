import CommitGolfCandidate.C19B.Chunk

namespace C19B.Prover
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem fusionPeriod : Periodic 230488 8717 0 := periodic_zero 230488 8717

theorem loop9Period : Periodic 239225 1411 3 :=
  periodic_of_shift (from_slice (by decide) (by decide +kernel))

theorem loop10Period : Periodic 244882 1411 1 :=
  periodic_of_shift (from_slice (by decide) (by decide +kernel))

theorem loop11Period : Periodic 247718 1795 1 :=
  periodic_of_shift (from_slice (by decide) (by decide +kernel))

theorem loop12Period : Periodic 251321 1795 0 := periodic_zero 251321 1795

theorem loop13Period : Periodic 253130 2563 0 := periodic_zero 253130 2563

theorem loop14Period : Periodic 255707 1602 0 := periodic_zero 255707 1602

theorem loop15Period : Periodic 257321 1602 0 := periodic_zero 257321 1602

theorem loop16Period : Periodic 258935 1602 0 := periodic_zero 258935 1602

end C19B.Prover
