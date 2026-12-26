import CommitGolfCandidate.C19B.Chunk

namespace C19B.Prover
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

private theorem fuseSlice0 : ∀ i, i < 3300 → read (210008+i) = read (209463+i) :=
  from_slice (by decide) (by decide +kernel)
private theorem fuseSlice1 : ∀ i, i < 3300 → read (213308+i) = read (212763+i) :=
  from_slice (by decide) (by decide +kernel)
private theorem fuseSlice2 : ∀ i, i < 1575 → read (216608+i) = read (216063+i) :=
  from_slice (by decide) (by decide +kernel)
theorem fusionPeriod : Periodic 209463 545 15 := by
  apply periodic_of_shift
  intro k hk
  by_cases h0 : k < 3300
  · exact fuseSlice0 k h0
  by_cases h1 : k < 6600
  · simpa [show 209463+545+k = 213308+(k-3300) by omega,
           show 209463+k = 212763+(k-3300) by omega] using fuseSlice1 (k-3300) (by omega)
  · simpa [show 209463+545+k = 216608+(k-6600) by omega,
           show 209463+k = 216063+(k-6600) by omega] using fuseSlice2 (k-6600) (by omega)

private theorem l9s0 : ∀ i, i < 3300 → read (219612+i) = read (218201+i) :=
  from_slice (by decide) (by decide +kernel)
private theorem l9s1 : ∀ i, i < 3300 → read (222912+i) = read (221501+i) :=
  from_slice (by decide) (by decide +kernel)
private theorem l9s2 : ∀ i, i < 3277 → read (226212+i) = read (224801+i) :=
  from_slice (by decide) (by decide +kernel)
theorem loop9Period : Periodic 218201 1411 7 := by
  apply periodic_of_shift
  intro k hk
  by_cases h0 : k < 3300
  · exact l9s0 k h0
  by_cases h1 : k < 6600
  · simpa [show 218201+1411+k = 222912+(k-3300) by omega,
           show 218201+k = 221501+(k-3300) by omega] using l9s1 (k-3300) (by omega)
  · simpa [show 218201+1411+k = 226212+(k-6600) by omega,
           show 218201+k = 224801+(k-6600) by omega] using l9s2 (k-6600) (by omega)

private theorem l10s0 : ∀ i, i < 3300 → read (230913+i) = read (229502+i) :=
  from_slice (by decide) (by decide +kernel)
private theorem l10s1 : ∀ i, i < 933 → read (234213+i) = read (232802+i) :=
  from_slice (by decide) (by decide +kernel)
theorem loop10Period : Periodic 229502 1411 3 := by
  apply periodic_of_shift
  intro k hk
  by_cases h0 : k < 3300
  · exact l10s0 k h0
  · simpa [show 229502+1411+k = 234213+(k-3300) by omega,
           show 229502+k = 232802+(k-3300) by omega] using l10s1 (k-3300) (by omega)

private theorem l11s0 : ∀ i, i < 3300 → read (236956+i) = read (235161+i) :=
  from_slice (by decide) (by decide +kernel)
private theorem l11s1 : ∀ i, i < 2085 → read (240256+i) = read (238461+i) :=
  from_slice (by decide) (by decide +kernel)
theorem loop11Period : Periodic 235161 1795 3 := by
  apply periodic_of_shift
  intro k hk
  by_cases h0 : k < 3300
  · exact l11s0 k h0
  · simpa [show 235161+1795+k = 240256+(k-3300) by omega,
           show 235161+k = 238461+(k-3300) by omega] using l11s1 (k-3300) (by omega)

theorem loop12Period : Periodic 242354 1795 1 :=
  periodic_of_shift (from_slice (by decide) (by decide +kernel))

theorem loop13Period : Periodic 245959 2563 0 := periodic_zero 245959 2563

theorem loop14Period : Periodic 248537 3203 0 := periodic_zero 248537 3203

theorem loop15Period : Periodic 251753 3203 0 := periodic_zero 251753 3203

theorem loop16Period : Periodic 254969 3203 0 := periodic_zero 254969 3203

end C19B.Prover
