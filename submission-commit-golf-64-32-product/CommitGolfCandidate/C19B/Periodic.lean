import CommitGolfCandidate.C19B.Chunk

namespace C19B.Prover
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

private theorem fuseSlice0 : ∀ i, i < 3300 → read (231030+i) = read (230485+i) :=
  from_slice (by decide) (by decide +kernel)
private theorem fuseSlice1 : ∀ i, i < 3300 → read (234330+i) = read (233785+i) :=
  from_slice (by decide) (by decide +kernel)
private theorem fuseSlice2 : ∀ i, i < 1575 → read (237630+i) = read (237085+i) :=
  from_slice (by decide) (by decide +kernel)
theorem fusionPeriod : Periodic 230485 545 15 := by
  apply periodic_of_shift
  intro k hk
  by_cases h0 : k < 3300
  · exact fuseSlice0 k h0
  by_cases h1 : k < 6600
  · simpa [show 230485+545+k = 234330+(k-3300) by omega,
           show 230485+k = 233785+(k-3300) by omega] using fuseSlice1 (k-3300) (by omega)
  · simpa [show 230485+545+k = 237630+(k-6600) by omega,
           show 230485+k = 237085+(k-6600) by omega] using fuseSlice2 (k-6600) (by omega)

theorem loop9Period : Periodic 239223 1411 1 :=
  periodic_of_shift (from_slice (by decide) (by decide +kernel))

theorem loop10Period : Periodic 242058 1411 0 := periodic_zero 242058 1411

theorem loop11Period : Periodic 243484 1795 0 := periodic_zero 243484 1795

theorem loop12Period : Periodic 245292 1795 0 := periodic_zero 245292 1795

theorem loop13Period : Periodic 247102 2563 0 := periodic_zero 247102 2563

theorem loop14Period : Periodic 249680 3203 0 := periodic_zero 249680 3203

theorem loop15Period : Periodic 252896 3203 0 := periodic_zero 252896 3203

theorem loop16Period : Periodic 256112 3203 0 := periodic_zero 256112 3203

end C19B.Prover
