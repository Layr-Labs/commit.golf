import CommitGolfCandidate.C19B.Chunk

namespace C19B.Prover
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/-- A 256-row half consists of six 37-row runs and one 34-row run. -/
private theorem fuseSlice0 : ∀ i, i < 2200 → read (234846+i) = read (230487+i) :=
  from_slice (by decide) (by decide +kernel)
private theorem fuseSlice1 : ∀ i, i < 2159 → read (237046+i) = read (232687+i) :=
  from_slice (by decide) (by decide +kernel)

theorem fusionPeriod : Periodic 230487 4359 1 := by
  apply periodic_of_shift
  intro k hk
  by_cases h0 : k < 2200
  · exact fuseSlice0 k h0
  · simpa [show 230487+4359+k = 237046+(k-2200) by omega,
           show 230487+k = 232687+(k-2200) by omega] using fuseSlice1 (k-2200) (by omega)

theorem loop9Period : Periodic 239224 1411 1 :=
  periodic_of_shift (from_slice (by decide) (by decide +kernel))

theorem loop10Period : Periodic 242059 1411 0 := periodic_zero 242059 1411

theorem loop11Period : Periodic 243484 1795 0 := periodic_zero 243484 1795

theorem loop12Period : Periodic 245292 1795 0 := periodic_zero 245292 1795

theorem loop13Period : Periodic 247101 2563 0 := periodic_zero 247101 2563

theorem loop14Period : Periodic 249679 3203 0 := periodic_zero 249679 3203

theorem loop15Period : Periodic 252895 3203 0 := periodic_zero 252895 3203

theorem loop16Period : Periodic 256111 3203 0 := periodic_zero 256111 3203

end C19B.Prover
