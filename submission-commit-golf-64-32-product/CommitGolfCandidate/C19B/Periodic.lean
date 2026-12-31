import CommitGolfCandidate.C19B.Chunk

namespace C19B.Prover
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem fusionPeriod : Periodic 230488 8717 0 := periodic_zero 230488 8717

theorem loop9Period : Periodic 239225 1411 1 :=
  periodic_of_shift (from_slice (by decide) (by decide +kernel))

theorem loop10Period : Periodic 242060 1411 0 := periodic_zero 242060 1411

theorem loop11Period : Periodic 243485 1795 0 := periodic_zero 243485 1795

theorem loop12Period : Periodic 245293 1795 0 := periodic_zero 245293 1795

theorem loop13Period : Periodic 247102 2563 0 := periodic_zero 247102 2563

theorem loop14Period : Periodic 249680 3203 0 := periodic_zero 249680 3203

theorem loop15Period : Periodic 252896 3203 0 := periodic_zero 252896 3203

theorem loop16Period : Periodic 256112 3203 0 := periodic_zero 256112 3203

end C19B.Prover
