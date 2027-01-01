import CommitGolfCandidate.C19B.Chunk

/-! Both loop bodies of build A are two identical halves. -/
namespace C19B.Prover
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

private theorem ls0 : ∀ i, i < 3300 → read (45110+i) = read (22+i) :=
  from_slice (by decide) (by decide +kernel)
private theorem ls1 : ∀ i, i < 3300 → read (48410+i) = read (3322+i) :=
  from_slice (by decide) (by decide +kernel)
private theorem ls2 : ∀ i, i < 3300 → read (51710+i) = read (6622+i) :=
  from_slice (by decide) (by decide +kernel)
private theorem ls3 : ∀ i, i < 3300 → read (55010+i) = read (9922+i) :=
  from_slice (by decide) (by decide +kernel)
private theorem ls4 : ∀ i, i < 3300 → read (58310+i) = read (13222+i) :=
  from_slice (by decide) (by decide +kernel)
private theorem ls5 : ∀ i, i < 3300 → read (61610+i) = read (16522+i) :=
  from_slice (by decide) (by decide +kernel)
private theorem ls6 : ∀ i, i < 3300 → read (64910+i) = read (19822+i) :=
  from_slice (by decide) (by decide +kernel)
private theorem ls7 : ∀ i, i < 3300 → read (68210+i) = read (23122+i) :=
  from_slice (by decide) (by decide +kernel)
private theorem ls8 : ∀ i, i < 3300 → read (71510+i) = read (26422+i) :=
  from_slice (by decide) (by decide +kernel)
private theorem ls9 : ∀ i, i < 3300 → read (74810+i) = read (29722+i) :=
  from_slice (by decide) (by decide +kernel)
private theorem ls10 : ∀ i, i < 3300 → read (78110+i) = read (33022+i) :=
  from_slice (by decide) (by decide +kernel)
private theorem ls11 : ∀ i, i < 3300 → read (81410+i) = read (36322+i) :=
  from_slice (by decide) (by decide +kernel)
private theorem ls12 : ∀ i, i < 3300 → read (84710+i) = read (39622+i) :=
  from_slice (by decide) (by decide +kernel)
private theorem ls13 : ∀ i, i < 2188 → read (88010+i) = read (42922+i) :=
  from_slice (by decide) (by decide +kernel)
theorem leafPeriod : Periodic 22 45088 1 := by
  apply periodic_of_shift
  intro k hk
  by_cases h0 : k < 3300
  · exact ls0 k h0
  by_cases h1 : k < 6600
  · simpa [show 22+45088+k = 48410+(k-3300) by omega,
           show 22+k = 3322+(k-3300) by omega] using ls1 (k-3300) (by omega)
  by_cases h2 : k < 9900
  · simpa [show 22+45088+k = 51710+(k-6600) by omega,
           show 22+k = 6622+(k-6600) by omega] using ls2 (k-6600) (by omega)
  by_cases h3 : k < 13200
  · simpa [show 22+45088+k = 55010+(k-9900) by omega,
           show 22+k = 9922+(k-9900) by omega] using ls3 (k-9900) (by omega)
  by_cases h4 : k < 16500
  · simpa [show 22+45088+k = 58310+(k-13200) by omega,
           show 22+k = 13222+(k-13200) by omega] using ls4 (k-13200) (by omega)
  by_cases h5 : k < 19800
  · simpa [show 22+45088+k = 61610+(k-16500) by omega,
           show 22+k = 16522+(k-16500) by omega] using ls5 (k-16500) (by omega)
  by_cases h6 : k < 23100
  · simpa [show 22+45088+k = 64910+(k-19800) by omega,
           show 22+k = 19822+(k-19800) by omega] using ls6 (k-19800) (by omega)
  by_cases h7 : k < 26400
  · simpa [show 22+45088+k = 68210+(k-23100) by omega,
           show 22+k = 23122+(k-23100) by omega] using ls7 (k-23100) (by omega)
  by_cases h8 : k < 29700
  · simpa [show 22+45088+k = 71510+(k-26400) by omega,
           show 22+k = 26422+(k-26400) by omega] using ls8 (k-26400) (by omega)
  by_cases h9 : k < 33000
  · simpa [show 22+45088+k = 74810+(k-29700) by omega,
           show 22+k = 29722+(k-29700) by omega] using ls9 (k-29700) (by omega)
  by_cases h10 : k < 36300
  · simpa [show 22+45088+k = 78110+(k-33000) by omega,
           show 22+k = 33022+(k-33000) by omega] using ls10 (k-33000) (by omega)
  by_cases h11 : k < 39600
  · simpa [show 22+45088+k = 81410+(k-36300) by omega,
           show 22+k = 36322+(k-36300) by omega] using ls11 (k-36300) (by omega)
  by_cases h12 : k < 42900
  · simpa [show 22+45088+k = 84710+(k-39600) by omega,
           show 22+k = 39622+(k-39600) by omega] using ls12 (k-39600) (by omega)
  · simpa [show 22+45088+k = 88010+(k-42900) by omega,
           show 22+k = 42922+(k-42900) by omega] using ls13 (k-42900) (by omega)

private theorem gs0 : ∀ i, i < 3300 → read (102793+i) = read (90216+i) :=
  from_slice (by decide) (by decide +kernel)
private theorem gs1 : ∀ i, i < 3300 → read (106093+i) = read (93516+i) :=
  from_slice (by decide) (by decide +kernel)
private theorem gs2 : ∀ i, i < 3300 → read (109393+i) = read (96816+i) :=
  from_slice (by decide) (by decide +kernel)
private theorem gs3 : ∀ i, i < 2677 → read (112693+i) = read (100116+i) :=
  from_slice (by decide) (by decide +kernel)
theorem groupPeriod : Periodic 90216 12577 1 := by
  apply periodic_of_shift
  intro k hk
  by_cases h0 : k < 3300
  · exact gs0 k h0
  by_cases h1 : k < 6600
  · simpa [show 90216+12577+k = 106093+(k-3300) by omega,
           show 90216+k = 93516+(k-3300) by omega] using gs1 (k-3300) (by omega)
  by_cases h2 : k < 9900
  · simpa [show 90216+12577+k = 109393+(k-6600) by omega,
           show 90216+k = 96816+(k-6600) by omega] using gs2 (k-6600) (by omega)
  · simpa [show 90216+12577+k = 112693+(k-9900) by omega,
           show 90216+k = 100116+(k-9900) by omega] using gs3 (k-9900) (by omega)

end C19B.Prover
