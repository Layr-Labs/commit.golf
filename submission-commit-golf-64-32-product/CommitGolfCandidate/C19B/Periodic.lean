import CommitGolfCandidate.C19B.Chunk

namespace C19B.Prover
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

private theorem fuseSlice0 : ∀ i, i < 3300 → read (231029+i) = read (230484+i) :=
  from_slice (by decide) (by decide +kernel)
private theorem fuseSlice1 : ∀ i, i < 3300 → read (234329+i) = read (233784+i) :=
  from_slice (by decide) (by decide +kernel)
private theorem fuseSlice2 : ∀ i, i < 1575 → read (237629+i) = read (237084+i) :=
  from_slice (by decide) (by decide +kernel)
theorem fusionPeriod : Periodic 230484 545 15 := by
  apply periodic_of_shift
  intro k hk
  by_cases h0 : k < 3300
  · exact fuseSlice0 k h0
  by_cases h1 : k < 6600
  · simpa [show 230484+545+k = 234329+(k-3300) by omega,
           show 230484+k = 233784+(k-3300) by omega] using fuseSlice1 (k-3300) (by omega)
  · simpa [show 230484+545+k = 237629+(k-6600) by omega,
           show 230484+k = 237084+(k-6600) by omega] using fuseSlice2 (k-6600) (by omega)

theorem loop9Period : Periodic 239222 1411 1 :=
  periodic_of_shift (from_slice (by decide) (by decide +kernel))

theorem loop10Period : Periodic 242057 1411 0 := periodic_zero 242057 1411

theorem loop11Period : Periodic 243483 1795 0 := periodic_zero 243483 1795

theorem loop12Period : Periodic 245291 1795 0 := periodic_zero 245291 1795

theorem loop13Period : Periodic 247101 2563 0 := periodic_zero 247101 2563

theorem loop14Period : Periodic 249679 3203 0 := periodic_zero 249679 3203

theorem loop15Period : Periodic 252895 3203 0 := periodic_zero 252895 3203

theorem loop16Period : Periodic 256111 3203 0 := periodic_zero 256111 3203

end C19B.Prover
