import CommitGolfCandidate.C19B.Chunk

namespace C19B.Prover
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem fusionPeriod : Periodic 230488 8717 0 := periodic_zero 230488 8717

theorem loop9Period : Periodic 239226 1411 7 :=
  periodic_of_shift (from_slice (by decide) (by decide +kernel))

theorem loop11Period : Periodic 250536 1795 1 :=
  periodic_of_shift (from_slice (by decide) (by decide +kernel))

theorem loop13Period : Periodic 254147 2563 0 := periodic_zero 254147 2563

theorem loop14Period : Periodic 256722 3203 0 := periodic_zero 256722 3203

end C19B.Prover
