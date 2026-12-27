import CommitGolfCandidate.MixedRadixSpec

/-! Pure Octopus topology, mixed-radix proof codec, worst-case `proofBytes ≤ 65,321`
bound at `BATCH = 128`, and reference `specCommit` / `specOpen` / `specCheck`. -/

namespace CommitGolfCandidate
open CommitGolf

/-! ### Octopus Topology & Exact Worst-Case Proof Size (`65,321 B`) -/

/-- One bottom-up Octopus level step over strictly increasing active indices.
Returns `(nextActive, siblingIndices)` where `siblingIndices` are the unpaired siblings `u ^^^ 1`. -/
def octopusStep : List Nat → List Nat × List Nat
  | [] => ([], [])
  | [u] => ([u / 2], [u ^^^ 1])
  | u :: v :: rest =>
      if u % 2 = 0 ∧ v = u + 1 then
        (u / 2 :: (octopusStep rest).1, (octopusStep rest).2)
      else
        (u / 2 :: (octopusStep (v :: rest)).1, (u ^^^ 1) :: (octopusStep (v :: rest)).2)

/-- Exact Euler identity at a single level: `sibs.length + active.length = 2 * next.length`. -/
theorem octopusStep_euler (active : List Nat) :
    (octopusStep active).2.length + active.length = 2 * (octopusStep active).1.length := by
  induction active using octopusStep.induct with
  | case1 => simp [octopusStep]
  | case2 u => simp [octopusStep]
  | case3 u v rest h ih =>
    simp [octopusStep, h] at ih ⊢
    omega
  | case4 u v rest h ih =>
    simp [octopusStep, h] at ih ⊢
    omega

/-- Active list never grows: `(octopusStep active).1.length ≤ active.length`. -/
theorem octopusStep_length_le (active : List Nat) :
    (octopusStep active).1.length ≤ active.length := by
  induction active using octopusStep.induct with
  | case1 => simp [octopusStep]
  | case2 u => simp [octopusStep]
  | case3 u v rest h ih =>
    simp [octopusStep, h] at ih ⊢
    omega
  | case4 u v rest h ih =>
    simp [octopusStep, h] at ih ⊢
    omega

/-- Non-emptiness is preserved by `octopusStep`. -/
theorem octopusStep_nonempty {active : List Nat} (hne : active ≠ []) :
    (octopusStep active).1 ≠ [] := by
  cases active with
  | nil => exact (hne rfl).elim
  | cons u rest =>
    cases rest with
    | nil => simp [octopusStep]
    | cons v tl =>
      unfold octopusStep
      split_ifs <;> simp

/-- Every element of `(octopusStep l).1` is `w / 2` for some `w ∈ l`. -/
theorem octopusStep_fst_mem (l : List Nat) :
    ∀ z ∈ (octopusStep l).1, ∃ w ∈ l, z = w / 2 := by
  induction l using octopusStep.induct with
  | case1 => intro z hz; simp [octopusStep] at hz
  | case2 a => intro z hz; simp [octopusStep] at hz; exact ⟨a, by simp, hz⟩
  | case3 a b t hab ih =>
    intro z hz
    simp only [octopusStep, hab, and_self, ↓reduceIte, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨a, by simp, rfl⟩
    · obtain ⟨w, hw, rfl⟩ := ih z hz
      exact ⟨w, by simp [hw], rfl⟩
  | case4 a b t hab ih =>
    intro z hz
    simp only [octopusStep, hab, ↓reduceIte, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨a, by simp, rfl⟩
    · obtain ⟨w, hw, rfl⟩ := ih z hz
      exact ⟨w, by simp [hw], rfl⟩

/-- Every element in `(octopusStep active).1` is strictly bounded by `B` when elements of `active` are `< 2 * B`. -/
theorem octopusStep_lt {active : List Nat} {B : Nat}
    (hlt : ∀ u ∈ active, u < 2 * B) :
    ∀ u ∈ (octopusStep active).1, u < B := by
  intro x hx
  obtain ⟨w, hw, rfl⟩ := octopusStep_fst_mem active x hx
  have := hlt w hw
  omega

/-- `octopusStep` preserves strict monotonicity (`List.Pairwise (· < ·)`). -/
theorem octopusStep_sorted {active : List Nat} (hsort : active.Pairwise (· < ·)) :
    (octopusStep active).1.Pairwise (· < ·) := by
  revert hsort
  induction active using octopusStep.induct with
  | case1 => intro _; simp [octopusStep]
  | case2 u => intro _; simp [octopusStep]
  | case3 u v rest h ih =>
    intro hsort
    simp only [octopusStep, h, and_self, ↓reduceIte]
    have hrest_sort : rest.Pairwise (· < ·) := (List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).2
    have h_v_lt : ∀ w ∈ rest, v < w := (List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).1
    refine List.pairwise_cons.mpr ⟨?_, ih hrest_sort⟩
    intro x hx
    obtain ⟨w, hw, rfl⟩ := octopusStep_fst_mem rest x hx
    have hv := h_v_lt w hw
    omega
  | case4 u v rest h ih =>
    intro hsort
    simp only [octopusStep, h, ↓reduceIte]
    have hcons := List.pairwise_cons.mp hsort
    have huv : u < v := hcons.1 v (by simp)
    refine List.pairwise_cons.mpr ⟨?_, ih hcons.2⟩
    intro x hx
    obtain ⟨w, hw, rfl⟩ := octopusStep_fst_mem (v :: rest) x hx
    rcases List.mem_cons.mp hw with rfl | hwr
    · omega
    · have hv_lt : v < w := (List.pairwise_cons.mp hcons.2).1 w hwr
      omega

/-- A strictly increasing list of naturals all `< B` has length `≤ B`. -/
theorem pairwise_lt_length_le {l : List Nat} {B : Nat}
    (hsort : l.Pairwise (· < ·)) (hlt : ∀ u ∈ l, u < B) : l.length ≤ B := by
  have hnodup : l.Nodup := hsort.imp (fun {a b} h => Nat.ne_of_lt h)
  have hsub : l.toFinset ⊆ Finset.range B := by
    intro x hx
    exact Finset.mem_range.mpr (hlt x (List.mem_toFinset.mp hx))
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnodup, Finset.card_range] at hcard
  exact hcard

/-- Active list at height `h` starting from sorted leaf list `active0`. -/
def activeAt (active0 : List Nat) : Nat → List Nat
  | 0 => active0
  | h + 1 => (octopusStep (activeAt active0 h)).1

/-- Sibling list emitted at height `h`. -/
def sibsAt (active0 : List Nat) (h : Nat) : List Nat :=
  (octopusStep (activeAt active0 h)).2

theorem activeAt_length_le (active0 : List Nat) (h : Nat) :
    (activeAt active0 h).length ≤ active0.length := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact (octopusStep_length_le _).trans ih

theorem activeAt_sorted {active0 : List Nat} (hsort : active0.Pairwise (· < ·)) (h : Nat) :
    (activeAt active0 h).Pairwise (· < ·) := by
  induction h with
  | zero => exact hsort
  | succ h ih => exact octopusStep_sorted ih

theorem activeAt_lt {active0 : List Nat} (hlt : ∀ u ∈ active0, u < 2 ^ DEPTH) (h : Nat)
    (hle : h ≤ DEPTH) :
    ∀ u ∈ activeAt active0 h, u < 2 ^ (DEPTH - h) := by
  induction h with
  | zero => simpa [activeAt] using hlt
  | succ h ih =>
    have hprev := ih (by omega)
    have hpow : 2 ^ (DEPTH - h) = 2 * 2 ^ (DEPTH - (h + 1)) := by
      have : DEPTH - h = (DEPTH - (h + 1)) + 1 := by omega
      rw [this, pow_succ']
    rw [hpow] at hprev
    exact octopusStep_lt hprev

theorem activeAt_length_le_pow {active0 : List Nat}
    (hsort : active0.Pairwise (· < ·)) (hlt : ∀ u ∈ active0, u < 2 ^ DEPTH)
    (h : Nat) (hle : h ≤ DEPTH) :
    (activeAt active0 h).length ≤ 2 ^ (DEPTH - h) :=
  pairwise_lt_length_le (activeAt_sorted hsort h) (activeAt_lt hlt h hle)

theorem activeAt_nonempty {active0 : List Nat} (hne : active0 ≠ []) (h : Nat) :
    activeAt active0 h ≠ [] := by
  induction h with
  | zero => exact hne
  | succ h ih => exact octopusStep_nonempty ih

theorem activeAt_depth_eq_singleton {active0 : List Nat}
    (hsort : active0.Pairwise (· < ·)) (hlt : ∀ u ∈ active0, u < 2 ^ DEPTH)
    (hne : active0 ≠ []) :
    activeAt active0 DEPTH = [0] := by
  have hlen : (activeAt active0 DEPTH).length ≤ 1 := by
    simpa [DEPTH] using activeAt_length_le_pow hsort hlt DEPTH le_rfl
  have hne' := activeAt_nonempty hne DEPTH
  cases hact : activeAt active0 DEPTH with
  | nil => exact (hne' hact).elim
  | cons u rest =>
    cases rest with
    | cons _ _ => simp [hact] at hlen
    | nil =>
      have hu : u < 1 := by
        have := activeAt_lt hlt DEPTH le_rfl u (by simp [hact])
        simpa using this
      have : u = 0 := by omega
      subst this
      rfl

/-- Total lower siblings (`h = 0..16`) and cap siblings (`h = 17..23`). -/
def mLow (active0 : List Nat) : Nat :=
  ∑ h ∈ Finset.range CAP_START, (sibsAt active0 h).length

def mHigh (active0 : List Nat) : Nat :=
  ∑ h ∈ Finset.Ico CAP_START DEPTH, (sibsAt active0 h).length

/-- Exact serialized proof byte length for `k` positions, `ml` lower siblings, `mh` cap siblings (D1 format):
14-byte salts, 28-byte sibling bodies, one 11-byte chunk per 15 base-67 digits, one byte per leftover digit,
a 5-bit stream (salt tops), a 3-bit stream (sibling bits 224..226 and chunk bits 88..90), 31-byte cap siblings. -/
def expectedProofLen (k ml mh : Nat) : Nat :=
  if k = 0 then 0
  else
    14 * k + 28 * ml + (11 * (ml / 15) + ml % 15) + (5 * k + 7) / 8 + (3 * (ml + ml / 15) + 7) / 8 + 31 * mh

/-- Telescoping Euler sum over `[a, b)`:
`∑_{h=a}^{b-1} sibs(h) + n(a) = 2 * n(b) + ∑_{h=a+1}^{b-1} n(h)` (for `a < b`). -/
private theorem sum_sibs_euler (active0 : List Nat) (a b : Nat) (hab : a ≤ b) :
    (∑ h ∈ Finset.Ico a b, (sibsAt active0 h).length) + (activeAt active0 a).length =
      (activeAt active0 b).length + ∑ h ∈ Finset.Ico a b, (activeAt active0 (h + 1)).length := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this
    simp
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq
      simp
    · have hle : a ≤ b := by omega
      rw [Finset.sum_Ico_succ_top hle, Finset.sum_Ico_succ_top hle]
      have hstep := octopusStep_euler (activeAt active0 b)
      change (sibsAt active0 b).length + (activeAt active0 b).length =
        2 * (activeAt active0 (b + 1)).length at hstep
      have hih := ih hle
      omega

/-- The two sibling counts share the same frontier at height 17. -/
theorem batch_sibling_bounds {active0 : List Nat}
    (hsort : active0.Pairwise (· < ·)) (hlt : ∀ u ∈ active0, u < 2 ^ DEPTH)
    (hcard : active0.length = BATCH) :
    mLow active0 ≤ 2 * (activeAt active0 CAP_START).length + 1920 ∧
    mHigh active0 + (activeAt active0 CAP_START).length ≤ 128 := by
  have hlow_euler : mLow active0 + active0.length =
      (activeAt active0 CAP_START).length +
        ∑ h ∈ Finset.range CAP_START, (activeAt active0 (h + 1)).length := by
    unfold mLow
    have := sum_sibs_euler active0 0 CAP_START (by decide)
    simpa [Nat.Ico_zero_eq_range, activeAt] using this
  have hhigh_euler : mHigh active0 + (activeAt active0 CAP_START).length =
      (activeAt active0 DEPTH).length +
        ∑ h ∈ Finset.Ico CAP_START DEPTH, (activeAt active0 (h + 1)).length :=
    sum_sibs_euler active0 CAP_START DEPTH (by decide)
  -- Bound ∑_{h=0..15} n(h+1) ≤ 16 * 128 and separate h = 16 (which is n(17)!)
  have hsum_low : ∑ h ∈ Finset.range CAP_START, (activeAt active0 (h + 1)).length ≤
      16 * 128 + (activeAt active0 CAP_START).length := by
    rw [show CAP_START = 16 + 1 by rfl, Finset.sum_range_succ]
    have h16 : ∑ h ∈ Finset.range 16, (activeAt active0 (h + 1)).length ≤
        ∑ _h ∈ Finset.range 16, 128 := by
      apply Finset.sum_le_sum
      intro h _
      exact (activeAt_length_le active0 (h + 1)).trans (by simp [hcard, BATCH])
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h16
    omega
  -- Bound ∑_{h=17..23} n(h+1) ≤ 64 + 32 + 16 + 8 + 4 + 2 + 1 = 127
  have hsum_high : ∑ h ∈ Finset.Ico CAP_START DEPTH, (activeAt active0 (h + 1)).length ≤ 127 := by
    have hle : ∑ h ∈ Finset.Ico CAP_START DEPTH, (activeAt active0 (h + 1)).length ≤
        ∑ h ∈ Finset.Ico CAP_START DEPTH, 2 ^ (DEPTH - (h + 1)) := by
      apply Finset.sum_le_sum
      intro h hh
      have hmem := Finset.mem_Ico.mp hh
      exact activeAt_length_le_pow hsort hlt (h + 1) (by omega)
    have hval : ∑ h ∈ Finset.Ico CAP_START DEPTH, 2 ^ (DEPTH - (h + 1)) = 127 := by decide
    omega
  have hn24 : (activeAt active0 DEPTH).length ≤ 1 := by
    simpa [DEPTH] using activeAt_length_le_pow hsort hlt DEPTH le_rfl
  rw [hcard, BATCH] at hlow_euler
  constructor <;> omega

theorem expectedProofLen_le_65267 {active0 : List Nat}
    (hsort : active0.Pairwise (· < ·)) (hlt : ∀ u ∈ active0, u < 2 ^ DEPTH)
    (hcard : active0.length = BATCH) :
    expectedProofLen BATCH (mLow active0) (mHigh active0) ≤ 65267 := by
  obtain ⟨hml, hmh⟩ := batch_sibling_bounds hsort hlt hcard
  simp only [expectedProofLen, BATCH, OfNat.ofNat_ne_zero, ↓reduceIte]
  by_cases he : mLow active0 = 2176
  · rw [he, show mHigh active0 = 0 by omega]
  · omega

/-- Universal bounds on `mLow`, `mHigh`, and `expectedProofLen` for ANY sorted subset of `Fin (2^24)`. -/
theorem octopus_universal_bounds {active0 : List Nat}
    (hsort : active0.Pairwise (· < ·)) (hlt : ∀ u ∈ active0, u < 2 ^ DEPTH) :
    mLow active0 < LENGTH ∧
    mHigh active0 < 128 ∧
    expectedProofLen active0.length (mLow active0) (mHigh active0) ≤ 48 * LENGTH := by
  have hk : active0.length ≤ LENGTH := by
    simpa [LENGTH, DEPTH] using pairwise_lt_length_le hsort hlt
  have hsib_le : ∀ h < DEPTH, (sibsAt active0 h).length ≤ 2 ^ (DEPTH - h - 1) := by
    intro h hh
    have heu := octopusStep_euler (activeAt active0 h)
    have hn1 : (activeAt active0 (h + 1)).length ≤ 2 ^ (DEPTH - (h + 1)) :=
      activeAt_length_le_pow hsort hlt (h + 1) (by omega)
    -- Wait: sibs + n_h = 2 * n_{h+1}, and n_{h+1} ≤ n_h, so sibs ≤ n_{h+1} ≤ 2^(DEPTH - h - 1)!
    have hmono := octopusStep_length_le (activeAt active0 h)
    change (activeAt active0 (h + 1)).length ≤ (activeAt active0 h).length at hmono
    change (sibsAt active0 h).length + (activeAt active0 h).length =
      2 * (activeAt active0 (h + 1)).length at heu
    have : DEPTH - (h + 1) = DEPTH - h - 1 := by omega
    rw [← this]
    omega
  have hml : mLow active0 < LENGTH := by
    unfold mLow
    have hsum : ∑ h ∈ Finset.range CAP_START, (sibsAt active0 h).length ≤
        ∑ h ∈ Finset.range CAP_START, 2 ^ (DEPTH - h - 1) := by
      apply Finset.sum_le_sum
      intro h hh
      exact hsib_le h (by have := Finset.mem_range.mp hh; unfold CAP_START DEPTH LOG_LENGTH at *; omega)
    have hval : ∑ h ∈ Finset.range CAP_START, 2 ^ (DEPTH - h - 1) < LENGTH := by decide
    omega
  have hmh : mHigh active0 < 128 := by
    unfold mHigh
    have hsum : ∑ h ∈ Finset.Ico CAP_START DEPTH, (sibsAt active0 h).length ≤
        ∑ h ∈ Finset.Ico CAP_START DEPTH, 2 ^ (DEPTH - h - 1) := by
      apply Finset.sum_le_sum
      intro h hh
      exact hsib_le h (Finset.mem_Ico.mp hh).2
    have hval : ∑ h ∈ Finset.Ico CAP_START DEPTH, 2 ^ (DEPTH - h - 1) = 127 := by decide
    omega
  refine ⟨hml, hmh, ?_⟩
  unfold expectedProofLen
  split_ifs
  · exact Nat.zero_le _
  · unfold LENGTH LOG_LENGTH at *
    omega

/-! ### Bit-Exact 5-Bit & Base-17 Proof Codec -/

/-- Pack a list of 5-bit values (`< 32`) into little-endian bytes (`ceil(5*n/8)` bytes). -/
def pack5Loop : List Nat → Nat → Nat → List Byte
  | [], buf, bits => if bits = 0 then [] else [BitVec.ofNat 8 buf]
  | v :: rest, buf, bits =>
      let buf' := buf ||| (v <<< bits)
      let bits' := bits + 5
      if bits' ≥ 8 then
        BitVec.ofNat 8 buf' :: pack5Loop rest (buf' >>> 8) (bits' - 8)
      else
        pack5Loop rest buf' bits'

def pack5 (vals : List Nat) : List Byte := pack5Loop vals 0 0

/-- Unpack `n` 5-bit values from a byte stream, requiring exact byte consumption and zero trailing padding bits. -/
def unpack5Loop : Nat → List Byte → Nat → Nat → Option (List Nat)
  | 0, rest, buf, _ => if rest.isEmpty ∧ buf = 0 then some [] else none
  | n + 1, bytes, buf, bits =>
      if bits < 5 then
        match bytes with
        | [] => none
        | b :: rest =>
            let buf' := buf ||| (b.toNat <<< bits)
            let bits' := bits + 8
            let v := buf' % 32
            (unpack5Loop n rest (buf' >>> 5) (bits' - 5)).map (v :: ·)
      else
        let v := buf % 32
        (unpack5Loop n bytes (buf >>> 5) (bits - 5)).map (v :: ·)

def unpack5 (bytes : List Byte) (n : Nat) : Option (List Nat) :=
  unpack5Loop n bytes 0 0

private theorem pack5Loop_length (vals : List Nat) (buf bits : Nat) (hbits : bits < 8) :
    (pack5Loop vals buf bits).length = (bits + 5 * vals.length + 7) / 8 := by
  induction vals generalizing buf bits with
  | nil =>
    simp only [pack5Loop, List.length_nil, Nat.mul_zero, Nat.add_zero]
    split_ifs <;> simp <;> omega
  | cons v rest ih =>
    simp only [pack5Loop, List.length_cons]
    split_ifs with hge
    · rw [List.length_cons, ih _ _ (by omega)]
      omega
    · rw [ih _ _ (by omega)]
      congr 1
      omega

theorem pack5_length (vals : List Nat) :
    (pack5 vals).length = (5 * vals.length + 7) / 8 := by
  simpa [pack5] using pack5Loop_length vals 0 0 (by decide)

/-! ### Clean Bit-Stream Exact Invariant for `pack5` / `unpack5` -/

/-- Value of a little-endian bit stream of `vals` (5 bits each) prepended with `buf` (`bits` low bits). -/
def bitStreamVal (buf bits : Nat) : List Nat → Nat
  | [] => buf
  | v :: rest => buf + 2 ^ bits * (v + 32 * bitStreamVal 0 0 rest)

private theorem bitStreamVal_cons (buf bits v : Nat) (rest : List Nat) :
    bitStreamVal buf bits (v :: rest) =
      bitStreamVal (buf + v * 2 ^ bits) (bits + 5) rest := by
  cases rest with
  | nil => simp [bitStreamVal]; ring
  | cons w tl =>
    simp only [bitStreamVal, Nat.pow_add, Nat.zero_add, pow_zero, Nat.one_mul]
    ring

/-- Value of a little-endian byte list `bytes` prepended with `buf` (`bits` low bits). -/
def byteStreamVal (buf bits : Nat) : List Byte → Nat
  | [] => buf
  | b :: rest => buf + 2 ^ bits * (b.toNat + 256 * byteStreamVal 0 0 rest)

private theorem pack5Loop_stream_eq (vals : List Nat) (hvals : ∀ v ∈ vals, v < 32)
    (buf bits : Nat) (hbits : bits < 8) (hbuf : buf < 2 ^ bits) :
    byteStreamVal 0 0 (pack5Loop vals buf bits) = bitStreamVal buf bits vals := by
  induction vals generalizing buf bits with
  | nil =>
    simp only [pack5Loop, bitStreamVal]
    split_ifs with hz
    · simp [byteStreamVal]
      subst hz; simp at hbuf; omega
    · simp only [byteStreamVal, pow_zero, Nat.zero_add, Nat.one_mul, Nat.mul_zero, Nat.add_zero,
        BitVec.toNat_ofNat]
      have : buf < 256 := lt_of_lt_of_le hbuf (Nat.pow_le_pow_right (by decide : 0 < 2) (show bits ≤ 8 by omega))
      exact Nat.mod_eq_of_lt this
  | cons v rest ih =>
    have hv : v < 32 := hvals v (by simp)
    have hrest : ∀ w ∈ rest, w < 32 := fun w hw => hvals w (by simp [hw])
    have hor : (buf ||| (v <<< bits)) = buf + v * 2 ^ bits := by
      rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hbuf, Nat.shiftLeft_eq, Nat.add_comm]
    have hbound : buf + v * 2 ^ bits < 2 ^ (bits + 5) := by
      rw [pow_add]
      have : v ≤ 31 := by omega
      nlinarith
    simp only [pack5Loop, hor]
    split_ifs with hge
    · simp only [byteStreamVal, pow_zero, Nat.zero_add, Nat.one_mul]
      have hdiv_lt : (buf + v * 2 ^ bits) >>> 8 < 2 ^ (bits + 5 - 8) := by
        rw [Nat.shiftRight_eq_div_pow]
        apply Nat.div_lt_of_lt_mul
        have : 2 ^ 8 * 2 ^ (bits + 5 - 8) = 2 ^ (bits + 5) := by rw [← pow_add]; congr 1; omega
        omega
      rw [ih hrest _ _ (by omega) hdiv_lt, bitStreamVal_cons]
      have hdiv_add : ((buf + v * 2 ^ bits) % 256) + 256 * ((buf + v * 2 ^ bits) / 256) =
          buf + v * 2 ^ bits := by omega
      have hshift : (buf + v * 2 ^ bits) >>> 8 = (buf + v * 2 ^ bits) / 256 :=
        Nat.shiftRight_eq_div_pow _ 8
      -- Relate bitStreamVal of (q, bits+5-8) scaled by 256 + rem to bitStreamVal of (buf+v*2^bits, bits+5)
      cases rest with
      | nil =>
        simp only [bitStreamVal, BitVec.toNat_ofNat, hshift]
        omega
      | cons w tl =>
        simp only [bitStreamVal, BitVec.toNat_ofNat, hshift]
        have hpow : 256 * 2 ^ (bits + 5 - 8) = 2 ^ (bits + 5) := by
          have : 256 = 2 ^ 8 := by decide
          rw [this, ← pow_add]; congr 1; omega
        calc (buf + v * 2 ^ bits) % 256 +
              256 * ((buf + v * 2 ^ bits) / 256 + 2 ^ (bits + 5 - 8) * (w + 32 * bitStreamVal 0 0 tl))
            = ((buf + v * 2 ^ bits) % 256 + 256 * ((buf + v * 2 ^ bits) / 256)) +
              (256 * 2 ^ (bits + 5 - 8)) * (w + 32 * bitStreamVal 0 0 tl) := by ring
          _ = buf + v * 2 ^ bits + 2 ^ (bits + 5) * (w + 32 * bitStreamVal 0 0 tl) := by
              rw [hdiv_add, hpow]
    · rw [ih hrest _ _ (by omega) hbound, bitStreamVal_cons]

/-! ### Exact Self-Contained `unpack5_pack5` Proof (Stream Equation with RHS `bitStreamVal 0 0 vals`) -/

private theorem unpack5Loop_exact (vals : List Nat) (hvals : ∀ v ∈ vals, v < 32)
    (bytes : List Byte) (buf bits : Nat) (hbits : bits < 8) (hbuf : buf < 2 ^ bits)
    (hlen : bytes.length = (5 * vals.length + 7 - bits) / 8)
    (hval : byteStreamVal buf bits bytes = bitStreamVal 0 0 vals) :
    unpack5Loop vals.length bytes buf bits = some vals := by
  induction vals generalizing bytes buf bits with
  | nil =>
    simp only [List.length_nil] at hlen
    have hb0 : bytes.length = 0 := by omega
    cases bytes with
    | cons _ _ => simp at hb0
    | nil =>
      simp only [byteStreamVal, bitStreamVal] at hval
      simp [unpack5Loop, hval]
  | cons v rest ih =>
    have hv : v < 32 := hvals v (by simp)
    have hrest : ∀ w ∈ rest, w < 32 := fun w hw => hvals w (by simp [hw])
    have hrhs : bitStreamVal 0 0 (v :: rest) = v + 32 * bitStreamVal 0 0 rest := by
      simp [bitStreamVal]
    rw [hrhs] at hval
    simp only [List.length_cons, unpack5Loop]
    split_ifs with hlt5
    · -- bits < 5: must pull 1 byte from bytes
      simp only [List.length_cons] at hlen
      have hpos : 0 < bytes.length := by omega
      cases bytes with
      | nil => simp at hpos
      | cons b tl =>
        simp only [List.length_cons] at hlen
        have hor : (buf ||| (b.toNat <<< bits)) = buf + b.toNat * 2 ^ bits := by
          rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hbuf, Nat.shiftLeft_eq, Nat.add_comm]
        have hbuf'_lt : buf + b.toNat * 2 ^ bits < 2 ^ (bits + 8) := by
          rw [pow_add]
          have : b.toNat ≤ 255 := by have := b.isLt; omega
          nlinarith
        have hstream' : byteStreamVal (buf + b.toNat * 2 ^ bits) (bits + 8) tl =
            v + 32 * bitStreamVal 0 0 rest := by
          cases tl with
          | nil =>
            simp only [byteStreamVal] at hval ⊢
            linarith
          | cons b2 tl2 =>
            simp only [byteStreamVal] at hval ⊢
            have hpow : 2 ^ (bits + 8) = 2 ^ bits * 256 := by rw [pow_add]; rfl
            rw [hpow]
            linarith
        -- Now divide stream by 32: low 5 bits = v, quotient = byteStreamVal (buf' / 32) (bits + 3) tl
        have hmod32 : (buf + b.toNat * 2 ^ bits) % 32 = v := by
          have h32 : 32 ∣ 2 ^ (bits + 8) := by
            have : bits + 8 = 5 + (bits + 3) := by omega
            rw [this, pow_add]; exact Nat.dvd_mul_right 32 _
          have hm := congrArg (· % 32) hstream'
          cases tl with
          | nil =>
            simp only [byteStreamVal] at hm
            simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv] using hm
          | cons b2 tl2 =>
            simp only [byteStreamVal] at hm
            obtain ⟨k, hk⟩ := h32
            rw [hk, Nat.mul_assoc, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt hv] at hm
            exact hm
        have hdiv32 : byteStreamVal ((buf + b.toNat * 2 ^ bits) / 32) (bits + 3) tl =
            bitStreamVal 0 0 rest := by
          have hpow : 2 ^ (bits + 8) = 32 * 2 ^ (bits + 3) := by
            have : bits + 8 = 5 + (bits + 3) := by omega
            rw [this, pow_add]; rfl
          have hd := congrArg (· / 32) hstream'
          cases tl with
          | nil =>
            simp only [byteStreamVal] at hd ⊢
            rw [Nat.add_mul_div_left _ _ (by decide : 0 < 32), Nat.div_eq_of_lt hv, Nat.zero_add] at hd
            exact hd
          | cons b2 tl2 =>
            simp only [byteStreamVal] at hd ⊢
            rw [hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by decide : 0 < 32),
              Nat.add_mul_div_left _ _ (by decide : 0 < 32), Nat.div_eq_of_lt hv, Nat.zero_add] at hd
            exact hd
        have hq_lt : (buf + b.toNat * 2 ^ bits) / 32 < 2 ^ (bits + 3) := by
          apply Nat.div_lt_of_lt_mul
          have : 32 * 2 ^ (bits + 3) = 2 ^ (bits + 8) := by
            have h1 : bits + 8 = 5 + (bits + 3) := by omega
            conv_rhs => rw [h1, pow_add]
            rfl
          omega
        have hsh5 : (buf + b.toNat * 2 ^ bits) >>> 5 = (buf + b.toNat * 2 ^ bits) / 32 :=
          Nat.shiftRight_eq_div_pow _ 5
        simp only [hor, hmod32, hsh5, show bits + 8 - 5 = bits + 3 by omega]
        rw [ih hrest tl _ (bits + 3) (by omega) hq_lt (by omega) hdiv32]
        rfl
    · -- bits ≥ 5: no new byte needed
      simp only [List.length_cons] at hlen
      have h32 : 32 ∣ 2 ^ bits := by
        have h1 : bits = 5 + (bits - 5) := by omega
        conv_rhs => rw [h1, pow_add]
        exact Nat.dvd_mul_right 32 _
      have hpow : 2 ^ bits = 32 * 2 ^ (bits - 5) := by
        have h1 : bits = 5 + (bits - 5) := by omega
        conv_lhs => rw [h1, pow_add]
        rfl
      have hmod32 : buf % 32 = v := by
        have hm := congrArg (· % 32) hval
        cases bytes with
        | nil =>
          simp only [byteStreamVal] at hm
          simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv] using hm
        | cons b tl =>
          simp only [byteStreamVal] at hm
          obtain ⟨k, hk⟩ := h32
          rw [hk, Nat.mul_assoc, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hv] at hm
          exact hm
      have hdiv32 : byteStreamVal (buf / 32) (bits - 5) bytes = bitStreamVal 0 0 rest := by
        have hd := congrArg (· / 32) hval
        cases bytes with
        | nil =>
          simp only [byteStreamVal] at hd ⊢
          rw [Nat.add_mul_div_left _ _ (by decide : 0 < 32), Nat.div_eq_of_lt hv, Nat.zero_add] at hd
          exact hd
        | cons b tl =>
          simp only [byteStreamVal] at hd ⊢
          rw [hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by decide : 0 < 32),
            Nat.add_mul_div_left _ _ (by decide : 0 < 32), Nat.div_eq_of_lt hv, Nat.zero_add] at hd
          exact hd
      have hq_lt : buf / 32 < 2 ^ (bits - 5) := by
        apply Nat.div_lt_of_lt_mul
        omega
      have hsh5 : buf >>> 5 = buf / 32 := Nat.shiftRight_eq_div_pow _ 5
      simp only [hmod32, hsh5]
      rw [ih hrest bytes _ (bits - 5) (by omega) hq_lt (by omega) hdiv32]
      rfl

theorem unpack5_pack5 (vals : List Nat) (hvals : ∀ v ∈ vals, v < 32) :
    unpack5 (pack5 vals) vals.length = some vals := by
  unfold unpack5 pack5
  exact unpack5Loop_exact vals hvals (pack5Loop vals 0 0) 0 0 (by decide) (by decide)
    (by simpa [pack5] using pack5_length vals)
    (pack5Loop_stream_eq vals hvals 0 0 (by decide) (by decide))

/-! ### 3-Bit Stream Codec (`pack3` / `unpack3`, mechanical copy of the 5-bit codec) -/

/-- Pack a list of 3-bit values (`< 8`) into little-endian bytes (`ceil(3*n/8)` bytes). -/
def pack3Loop : List Nat → Nat → Nat → List Byte
  | [], buf, bits => if bits = 0 then [] else [BitVec.ofNat 8 buf]
  | v :: rest, buf, bits =>
      let buf' := buf ||| (v <<< bits)
      let bits' := bits + 3
      if bits' ≥ 8 then
        BitVec.ofNat 8 buf' :: pack3Loop rest (buf' >>> 8) (bits' - 8)
      else
        pack3Loop rest buf' bits'

def pack3 (vals : List Nat) : List Byte := pack3Loop vals 0 0

/-- Unpack `n` 3-bit values from a byte stream, requiring exact byte consumption and zero trailing padding bits. -/
def unpack3Loop : Nat → List Byte → Nat → Nat → Option (List Nat)
  | 0, rest, buf, _ => if rest.isEmpty ∧ buf = 0 then some [] else none
  | n + 1, bytes, buf, bits =>
      if bits < 3 then
        match bytes with
        | [] => none
        | b :: rest =>
            let buf' := buf ||| (b.toNat <<< bits)
            let bits' := bits + 8
            let v := buf' % 8
            (unpack3Loop n rest (buf' >>> 3) (bits' - 3)).map (v :: ·)
      else
        let v := buf % 8
        (unpack3Loop n bytes (buf >>> 3) (bits - 3)).map (v :: ·)

def unpack3 (bytes : List Byte) (n : Nat) : Option (List Nat) :=
  unpack3Loop n bytes 0 0

theorem pack3Loop_length (vals : List Nat) (buf bits : Nat) (hbits : bits < 8) :
    (pack3Loop vals buf bits).length = (bits + 3 * vals.length + 7) / 8 := by
  induction vals generalizing buf bits with
  | nil =>
    simp only [pack3Loop, List.length_nil, Nat.mul_zero, Nat.add_zero]
    split_ifs <;> simp <;> omega
  | cons v rest ih =>
    simp only [pack3Loop, List.length_cons]
    split_ifs with hge
    · rw [List.length_cons, ih _ _ (by omega)]
      omega
    · rw [ih _ _ (by omega)]
      congr 1
      omega

theorem pack3_length (vals : List Nat) :
    (pack3 vals).length = (3 * vals.length + 7) / 8 := by
  simpa [pack3] using pack3Loop_length vals 0 0 (by decide)

/-! ### Clean Bit-Stream Exact Invariant for `pack3` / `unpack3` -/

/-- Value of a little-endian bit stream of `vals` (3 bits each) prepended with `buf` (`bits` low bits). -/
def bitStreamVal3 (buf bits : Nat) : List Nat → Nat
  | [] => buf
  | v :: rest => buf + 2 ^ bits * (v + 8 * bitStreamVal3 0 0 rest)

theorem bitStreamVal3_cons (buf bits v : Nat) (rest : List Nat) :
    bitStreamVal3 buf bits (v :: rest) =
      bitStreamVal3 (buf + v * 2 ^ bits) (bits + 3) rest := by
  cases rest with
  | nil => simp [bitStreamVal3]; ring
  | cons w tl =>
    simp only [bitStreamVal3, Nat.pow_add, Nat.zero_add, pow_zero, Nat.one_mul]
    ring

theorem pack3Loop_stream_eq (vals : List Nat) (hvals : ∀ v ∈ vals, v < 8)
    (buf bits : Nat) (hbits : bits < 8) (hbuf : buf < 2 ^ bits) :
    byteStreamVal 0 0 (pack3Loop vals buf bits) = bitStreamVal3 buf bits vals := by
  induction vals generalizing buf bits with
  | nil =>
    simp only [pack3Loop, bitStreamVal3]
    split_ifs with hz
    · simp [byteStreamVal]
      subst hz; simp at hbuf; omega
    · simp only [byteStreamVal, pow_zero, Nat.zero_add, Nat.one_mul, Nat.mul_zero, Nat.add_zero,
        BitVec.toNat_ofNat]
      have : buf < 256 := lt_of_lt_of_le hbuf (Nat.pow_le_pow_right (by decide : 0 < 2) (show bits ≤ 8 by omega))
      exact Nat.mod_eq_of_lt this
  | cons v rest ih =>
    have hv : v < 8 := hvals v (by simp)
    have hrest : ∀ w ∈ rest, w < 8 := fun w hw => hvals w (by simp [hw])
    have hor : (buf ||| (v <<< bits)) = buf + v * 2 ^ bits := by
      rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hbuf, Nat.shiftLeft_eq, Nat.add_comm]
    have hbound : buf + v * 2 ^ bits < 2 ^ (bits + 3) := by
      rw [pow_add]
      have : v ≤ 7 := by omega
      nlinarith
    simp only [pack3Loop, hor]
    split_ifs with hge
    · simp only [byteStreamVal, pow_zero, Nat.zero_add, Nat.one_mul]
      have hdiv_lt : (buf + v * 2 ^ bits) >>> 8 < 2 ^ (bits + 3 - 8) := by
        rw [Nat.shiftRight_eq_div_pow]
        apply Nat.div_lt_of_lt_mul
        have : 2 ^ 8 * 2 ^ (bits + 3 - 8) = 2 ^ (bits + 3) := by rw [← pow_add]; congr 1; omega
        omega
      rw [ih hrest _ _ (by omega) hdiv_lt, bitStreamVal3_cons]
      have hdiv_add : ((buf + v * 2 ^ bits) % 256) + 256 * ((buf + v * 2 ^ bits) / 256) =
          buf + v * 2 ^ bits := by omega
      have hshift : (buf + v * 2 ^ bits) >>> 8 = (buf + v * 2 ^ bits) / 256 :=
        Nat.shiftRight_eq_div_pow _ 8
      -- Relate bitStreamVal3 of (q, bits+3-8) scaled by 256 + rem to bitStreamVal3 of (buf+v*2^bits, bits+3)
      cases rest with
      | nil =>
        simp only [bitStreamVal3, BitVec.toNat_ofNat, hshift]
        omega
      | cons w tl =>
        simp only [bitStreamVal3, BitVec.toNat_ofNat, hshift]
        have hpow : 256 * 2 ^ (bits + 3 - 8) = 2 ^ (bits + 3) := by
          have : 256 = 2 ^ 8 := by decide
          rw [this, ← pow_add]; congr 1; omega
        calc (buf + v * 2 ^ bits) % 256 +
              256 * ((buf + v * 2 ^ bits) / 256 + 2 ^ (bits + 3 - 8) * (w + 8 * bitStreamVal3 0 0 tl))
            = ((buf + v * 2 ^ bits) % 256 + 256 * ((buf + v * 2 ^ bits) / 256)) +
              (256 * 2 ^ (bits + 3 - 8)) * (w + 8 * bitStreamVal3 0 0 tl) := by ring
          _ = buf + v * 2 ^ bits + 2 ^ (bits + 3) * (w + 8 * bitStreamVal3 0 0 tl) := by
              rw [hdiv_add, hpow]
    · rw [ih hrest _ _ (by omega) hbound, bitStreamVal3_cons]

/-! ### Exact Self-Contained `unpack3_pack3` Proof (Stream Equation with RHS `bitStreamVal3 0 0 vals`) -/

theorem unpack3Loop_exact (vals : List Nat) (hvals : ∀ v ∈ vals, v < 8)
    (bytes : List Byte) (buf bits : Nat) (hbits : bits < 8) (hbuf : buf < 2 ^ bits)
    (hlen : bytes.length = (3 * vals.length + 7 - bits) / 8)
    (hval : byteStreamVal buf bits bytes = bitStreamVal3 0 0 vals) :
    unpack3Loop vals.length bytes buf bits = some vals := by
  induction vals generalizing bytes buf bits with
  | nil =>
    simp only [List.length_nil] at hlen
    have hb0 : bytes.length = 0 := by omega
    cases bytes with
    | cons _ _ => simp at hb0
    | nil =>
      simp only [byteStreamVal, bitStreamVal3] at hval
      simp [unpack3Loop, hval]
  | cons v rest ih =>
    have hv : v < 8 := hvals v (by simp)
    have hrest : ∀ w ∈ rest, w < 8 := fun w hw => hvals w (by simp [hw])
    have hrhs : bitStreamVal3 0 0 (v :: rest) = v + 8 * bitStreamVal3 0 0 rest := by
      simp [bitStreamVal3]
    rw [hrhs] at hval
    simp only [List.length_cons, unpack3Loop]
    split_ifs with hlt5
    · -- bits < 3: must pull 1 byte from bytes
      simp only [List.length_cons] at hlen
      have hpos : 0 < bytes.length := by omega
      cases bytes with
      | nil => simp at hpos
      | cons b tl =>
        simp only [List.length_cons] at hlen
        have hor : (buf ||| (b.toNat <<< bits)) = buf + b.toNat * 2 ^ bits := by
          rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hbuf, Nat.shiftLeft_eq, Nat.add_comm]
        have hbuf'_lt : buf + b.toNat * 2 ^ bits < 2 ^ (bits + 8) := by
          rw [pow_add]
          have : b.toNat ≤ 255 := by have := b.isLt; omega
          nlinarith
        have hstream' : byteStreamVal (buf + b.toNat * 2 ^ bits) (bits + 8) tl =
            v + 8 * bitStreamVal3 0 0 rest := by
          cases tl with
          | nil =>
            simp only [byteStreamVal] at hval ⊢
            linarith
          | cons b2 tl2 =>
            simp only [byteStreamVal] at hval ⊢
            have hpow : 2 ^ (bits + 8) = 2 ^ bits * 256 := by rw [pow_add]; rfl
            rw [hpow]
            linarith
        -- Now divide stream by 8: low 3 bits = v, quotient = byteStreamVal (buf' / 8) (bits + 5) tl
        have hmod32 : (buf + b.toNat * 2 ^ bits) % 8 = v := by
          have h32 : 8 ∣ 2 ^ (bits + 8) := by
            have : bits + 8 = 3 + (bits + 5) := by omega
            rw [this, pow_add]; exact Nat.dvd_mul_right 8 _
          have hm := congrArg (· % 8) hstream'
          cases tl with
          | nil =>
            simp only [byteStreamVal] at hm
            simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv] using hm
          | cons b2 tl2 =>
            simp only [byteStreamVal] at hm
            obtain ⟨k, hk⟩ := h32
            rw [hk, Nat.mul_assoc, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt hv] at hm
            exact hm
        have hdiv32 : byteStreamVal ((buf + b.toNat * 2 ^ bits) / 8) (bits + 5) tl =
            bitStreamVal3 0 0 rest := by
          have hpow : 2 ^ (bits + 8) = 8 * 2 ^ (bits + 5) := by
            have : bits + 8 = 3 + (bits + 5) := by omega
            rw [this, pow_add]; rfl
          have hd := congrArg (· / 8) hstream'
          cases tl with
          | nil =>
            simp only [byteStreamVal] at hd ⊢
            rw [Nat.add_mul_div_left _ _ (by decide : 0 < 8), Nat.div_eq_of_lt hv, Nat.zero_add] at hd
            exact hd
          | cons b2 tl2 =>
            simp only [byteStreamVal] at hd ⊢
            rw [hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by decide : 0 < 8),
              Nat.add_mul_div_left _ _ (by decide : 0 < 8), Nat.div_eq_of_lt hv, Nat.zero_add] at hd
            exact hd
        have hq_lt : (buf + b.toNat * 2 ^ bits) / 8 < 2 ^ (bits + 5) := by
          apply Nat.div_lt_of_lt_mul
          have : 8 * 2 ^ (bits + 5) = 2 ^ (bits + 8) := by
            have h1 : bits + 8 = 3 + (bits + 5) := by omega
            conv_rhs => rw [h1, pow_add]
            rfl
          omega
        have hsh5 : (buf + b.toNat * 2 ^ bits) >>> 3 = (buf + b.toNat * 2 ^ bits) / 8 :=
          Nat.shiftRight_eq_div_pow _ 3
        simp only [hor, hmod32, hsh5, show bits + 8 - 3 = bits + 5 by omega]
        rw [ih hrest tl _ (bits + 5) (by omega) hq_lt (by omega) hdiv32]
        rfl
    · -- bits ≥ 3: no new byte needed
      simp only [List.length_cons] at hlen
      have h32 : 8 ∣ 2 ^ bits := by
        have h1 : bits = 3 + (bits - 3) := by omega
        conv_rhs => rw [h1, pow_add]
        exact Nat.dvd_mul_right 8 _
      have hpow : 2 ^ bits = 8 * 2 ^ (bits - 3) := by
        have h1 : bits = 3 + (bits - 3) := by omega
        conv_lhs => rw [h1, pow_add]
        rfl
      have hmod32 : buf % 8 = v := by
        have hm := congrArg (· % 8) hval
        cases bytes with
        | nil =>
          simp only [byteStreamVal] at hm
          simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv] using hm
        | cons b tl =>
          simp only [byteStreamVal] at hm
          obtain ⟨k, hk⟩ := h32
          rw [hk, Nat.mul_assoc, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hv] at hm
          exact hm
      have hdiv32 : byteStreamVal (buf / 8) (bits - 3) bytes = bitStreamVal3 0 0 rest := by
        have hd := congrArg (· / 8) hval
        cases bytes with
        | nil =>
          simp only [byteStreamVal] at hd ⊢
          rw [Nat.add_mul_div_left _ _ (by decide : 0 < 8), Nat.div_eq_of_lt hv, Nat.zero_add] at hd
          exact hd
        | cons b tl =>
          simp only [byteStreamVal] at hd ⊢
          rw [hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by decide : 0 < 8),
            Nat.add_mul_div_left _ _ (by decide : 0 < 8), Nat.div_eq_of_lt hv, Nat.zero_add] at hd
          exact hd
      have hq_lt : buf / 8 < 2 ^ (bits - 3) := by
        apply Nat.div_lt_of_lt_mul
        omega
      have hsh5 : buf >>> 3 = buf / 8 := Nat.shiftRight_eq_div_pow _ 3
      simp only [hmod32, hsh5]
      rw [ih hrest bytes _ (bits - 3) (by omega) hq_lt (by omega) hdiv32]
      rfl

theorem unpack3_pack3 (vals : List Nat) (hvals : ∀ v ∈ vals, v < 8) :
    unpack3 (pack3 vals) vals.length = some vals := by
  unfold unpack3 pack3
  exact unpack3Loop_exact vals hvals (pack3Loop vals 0 0) 0 0 (by decide) (by decide)
    (by simpa [pack3] using pack3_length vals)
    (pack3Loop_stream_eq vals hvals 0 0 (by decide) (by decide))


/-! ### Base-17 Chunk Codec (`11` digits per `45`-bit chunk) -/

/-- Encode a list of digits (`< 17`, length `≤ 11`) into a little-endian base-17 integer `< 2^45`. -/
def encodeBase17 : List Nat → Nat
  | [] => 0
  | d :: rest => d + 17 * encodeBase17 rest

/-- Decode `len` digits in base 17, rejecting non-zero remainder (`acc ≥ 17^len`). -/
def decodeBase17 : Nat → Nat → Option (List Nat)
  | 0, acc => if acc = 0 then some [] else none
  | len + 1, acc => (decodeBase17 len (acc / 17)).map ((acc % 17) :: ·)

theorem encodeBase17_lt (ds : List Nat) (hds : ∀ d ∈ ds, d < 17) :
    encodeBase17 ds < 17 ^ ds.length := by
  induction ds with
  | nil => simp [encodeBase17]
  | cons d rest ih =>
    have hd : d < 17 := hds d (by simp)
    have hih := ih (fun x hx => hds x (by simp [hx]))
    simp only [encodeBase17, List.length_cons, pow_succ']
    omega

theorem encodeBase17_lt_pow45 (ds : List Nat) (hds : ∀ d ∈ ds, d < 17) (hlen : ds.length ≤ 11) :
    encodeBase17 ds < 2 ^ 45 := by
  have h1 := encodeBase17_lt ds hds
  have h2 : 17 ^ ds.length ≤ 17 ^ 11 := Nat.pow_le_pow_right (by decide) hlen
  have h3 : 17 ^ 11 < 2 ^ 45 := by decide
  omega

theorem decodeBase17_encodeBase17 (ds : List Nat) (hds : ∀ d ∈ ds, d < 17) :
    decodeBase17 ds.length (encodeBase17 ds) = some ds := by
  induction ds with
  | nil => simp [encodeBase17, decodeBase17]
  | cons d rest ih =>
    have hd : d < 17 := hds d (by simp)
    have hih := ih (fun x hx => hds x (by simp [hx]))
    simp only [List.length_cons, encodeBase17, decodeBase17]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd,
      Nat.add_mul_div_left _ _ (by decide : 0 < 17), Nat.div_eq_of_lt hd, Nat.zero_add, hih]
    rfl

theorem decodeBase17_digits_lt {len acc : Nat} {ds : List Nat}
    (h : decodeBase17 len acc = some ds) :
    ds.length = len ∧ ∀ d ∈ ds, d < 17 := by
  induction len generalizing acc ds with
  | zero =>
    simp only [decodeBase17] at h
    split_ifs at h
    cases h; simp
  | succ len ih =>
    simp only [decodeBase17, Option.map_eq_some_iff] at h
    obtain ⟨rest, hrest, rfl⟩ := h
    obtain ⟨hlen, hall⟩ := ih hrest
    refine ⟨by simp [hlen], ?_⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hmem
    · exact Nat.mod_lt _ (by decide)
    · exact hall d hmem

/-! ### Base-67 Chunk Codec (`15` digits per `91`-bit chunk, D1) -/

/-- Encode a list of digits (`< 67`, length `≤ 15`) into a little-endian base-67 integer `< 2^91`. -/
def encodeBase67 : List Nat → Nat
  | [] => 0
  | d :: rest => d + 67 * encodeBase67 rest

/-- Decode `len` digits in base 67, rejecting non-zero remainder (`acc ≥ 67^len`). -/
def decodeBase67 : Nat → Nat → Option (List Nat)
  | 0, acc => if acc = 0 then some [] else none
  | len + 1, acc => (decodeBase67 len (acc / 67)).map ((acc % 67) :: ·)

theorem encodeBase67_lt (ds : List Nat) (hds : ∀ d ∈ ds, d < 67) :
    encodeBase67 ds < 67 ^ ds.length := by
  induction ds with
  | nil => simp [encodeBase67]
  | cons d rest ih =>
    have hd : d < 67 := hds d (by simp)
    have hih := ih (fun x hx => hds x (by simp [hx]))
    simp only [encodeBase67, List.length_cons, pow_succ']
    omega

theorem encodeBase67_lt_pow91 (ds : List Nat) (hds : ∀ d ∈ ds, d < 67) (hlen : ds.length ≤ 15) :
    encodeBase67 ds < 2 ^ 91 := by
  have h1 := encodeBase67_lt ds hds
  have h2 : 67 ^ ds.length ≤ 67 ^ 15 := Nat.pow_le_pow_right (by decide) hlen
  have h3 : 67 ^ 15 < 2 ^ 91 := by decide
  omega

theorem decodeBase67_encodeBase67 (ds : List Nat) (hds : ∀ d ∈ ds, d < 67) :
    decodeBase67 ds.length (encodeBase67 ds) = some ds := by
  induction ds with
  | nil => simp [encodeBase67, decodeBase67]
  | cons d rest ih =>
    have hd : d < 67 := hds d (by simp)
    have hih := ih (fun x hx => hds x (by simp [hx]))
    simp only [List.length_cons, encodeBase67, decodeBase67]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd,
      Nat.add_mul_div_left _ _ (by decide : 0 < 67), Nat.div_eq_of_lt hd, Nat.zero_add, hih]
    rfl

theorem decodeBase67_digits_lt {len acc : Nat} {ds : List Nat}
    (h : decodeBase67 len acc = some ds) :
    ds.length = len ∧ ∀ d ∈ ds, d < 67 := by
  induction len generalizing acc ds with
  | zero =>
    simp only [decodeBase67] at h
    split_ifs at h
    cases h; simp
  | succ len ih =>
    simp only [decodeBase67, Option.map_eq_some_iff] at h
    obtain ⟨rest, hrest, rfl⟩ := h
    obtain ⟨hlen, hall⟩ := ih hrest
    refine ⟨by simp [hlen], ?_⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hmem
    · exact Nat.mod_lt _ (by decide)
    · exact hall d hmem

/-! ### Two-limb chunk arithmetic (X = hi * 2^64 + lo < 2^91, d = 67^5) -/

/-- Schoolbook division of a 91-bit value by `d = 67^5` in 32-bit steps, exactly as the D1 `check` image
computes it (`t1 = hi<<32 | lo>>32`, `q1 = t1 / d`, `r1 = t1 % d`, `t0 = r1<<32 | lo & (2^32-1)`). -/
theorem schoolbook_div_67pow5 (hi lo : Nat) (hhi : hi < 2 ^ 27) (hlo : lo < 2 ^ 64) :
    let t1 := hi * 2 ^ 32 + lo / 2 ^ 32
    let t0 := (t1 % 1350125107) * 2 ^ 32 + lo % 2 ^ 32
    (t1 / 1350125107) * 2 ^ 32 + t0 / 1350125107 = (hi * 2 ^ 64 + lo) / 1350125107 ∧
    t0 % 1350125107 = (hi * 2 ^ 64 + lo) % 1350125107 ∧
    t1 < 2 ^ 59 ∧ t0 < 2 ^ 63 ∧ t0 / 1350125107 < 2 ^ 32 ∧
    (t1 / 1350125107) * 2 ^ 32 + t0 / 1350125107 < 2 ^ 61 := by
  intro t1 t0
  have ht1 : t1 = hi * 2 ^ 32 + lo / 2 ^ 32 := rfl
  have ht0 : t0 = (t1 % 1350125107) * 2 ^ 32 + lo % 2 ^ 32 := rfl
  norm_num at ht1 ht0 hhi hlo ⊢
  omega

/-- Two-limb combine used by the D1 `opening` image: `X = g0 + d * Y` with `g0 < 67^5`, `d = 67^5`, `Y < 67^10`
never overflows 91 bits; `mul`/`mulhu`/`sltu` give its low and high limbs. -/
theorem combine_67pow5 (g0 y : Nat) (hg : g0 < 1350125107) (hy : y < 1350125107 * 1350125107) :
    g0 + 1350125107 * y < 2 ^ 91 ∧
    (1350125107 * y) / 2 ^ 64 + (if (1350125107 * y % 2 ^ 64 + g0) % 2 ^ 64 < 1350125107 * y % 2 ^ 64 then 1 else 0) =
      (g0 + 1350125107 * y) / 2 ^ 64 ∧
    (1350125107 * y % 2 ^ 64 + g0) % 2 ^ 64 = (g0 + 1350125107 * y) % 2 ^ 64 := by
  norm_num at hy ⊢
  split_ifs <;> omega

end CommitGolfCandidate
