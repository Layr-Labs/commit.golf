import CommitGolfCandidate.W64C7Admission
import CommitGolfCandidate.W64C7CommonCode
import CommitGolfCandidate.W64C7CheckCode
import CommitGolfCandidate.W64C7CheckBits
import CommitGolfCandidate.W64C7CheckHard
import CommitGolfCandidate.W64C7CheckUnpack
import CommitGolfCandidate.W64C7CheckCap
import CommitGolfCandidate.W64C7CheckFrontier
import CommitGolfCandidate.W64C7CheckRec
import CommitGolfCandidate.W64C7CheckRec2
import CommitGolfCandidate.W64C7OpeningLaw
import CommitGolfCandidate.GradedReference.C7Tag.GPaths
import CommitGolfCandidate.K3T238Leaf
import CommitGolfCandidate.K3T238Quad
import CommitGolfCandidate.TwoPermutationCheckerReplay

/-! # W64-C7+d14+d8 `check` composition, replay bound, and `c7_binding`

Composes `W64C7Check{Code,Bits,Hard,Unpack,Cap,Frontier}` and the remaining verified base slices
of `Artifact.submission.image .check` (`programs.json`, `1919` words):
- `entry`: `ch[0]` -> `ch[1297..1305]` -> `ch[1..22]`
- `leaf`: `ch[494..499]` dispatch -> `ch[23..59]` (B/SF arm) or `ch[500..566]` (A arm)
- `quartet`: `ch[367..493]` + `ch[567..572]`
- `climb14`: `ch[60..239]`, `ch[573..588]`, `ch[619..627]`, `ch[1585..1827]`
- `group_check`: `ch[240..273]`
- `cap`: `ch[1828..1918]` (`CheckCap.unpack_cap_run`)
- `frontier`: `ch[285..366]`, `ch[700..704]`, `ch[1163..1220]` (`CheckFrontier.frontier_walk_sound` + `Grind1167Sound`)

## Key factual notes vs `W64C7Binding` / `GInterface`
1. `ch[65]` and `ch[620]` in `Artifact.submission` are `ADDI x30, x0, 32` (`0x02000f13`), not `30`.
2. `W64C7Binding.binding_of_c7_checker` wraps `GradedParent.C2.T.Rows.GradedReplayEvidence`,
   whose leaf term is `C3PPermWitness` (3-compression + 1-permutation `C3P` leaf).
   `W64-C7+d14+d8` uses the `K1` paired 2-permutation leaf (`PinnedLeafWitness`) plus the
   quartet permutation (`QuadWitness`). We therefore define
   `C7ReplayEvidence rows := GradedTreeWitness rows ∨ PinnedLeafWitness rows ∨ QuadWitness rows`
   and prove `c7_replay_bound` directly at `R = 2^32`:
   `811033/819200 + 1/512 + 1/512 = 814233/819200 ≤ 1`.
3. `CHECK_BUDGET k = 100 * k`: each record takes `2` (leaf) + `1` (quartet) + `7` (`x29=14..8`)
   + `82` (`x29=7..1`, `k = [3,3,6,12,17,17,24]`) = `92` calls; frontier adds
   `countMarkedInternal ordered 1 ≤ min 255 (8 * k)`, so total `≤ 92 * k + min 255 (8 * k) ≤ 100 * k`
   (tight at `k = 1`: `92 + 8 = 100`; for `k = 128`: `92 * 128 + 255 = 12031 ≤ 94 * 128`).
   On adversarial accepted inputs, `488 * k ≤ proof.length ≤ 8959041024` forces `k ≤ 18358690`,
   so total calls `≤ 92 * 18358690 + 255 + 2040 = 1689001775 ≤ 2^31` (matching `checkerReplay_R32`).
4. Pending dependency: `Grind1167Sound` abstracts `CheckFrontier.grind_1167_sound` (`ch[1163..1220]`,
   reachable when `x22 = 13824502336`). Honest executions accept at `ch[344..359]` and never enter
   `ch[1163..1220]`, so `c7_check_honest_accepts` and `c7_check_budget` do not use `Grind1167Sound`.
-/
namespace CommitGolfCandidate.W64C7.Check

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleComp.DeferredSampling
open CommitGolfCandidate (toStrat to_strat_QB PublicQueryBound)
open CommitGolfCandidate.Permutation (s3PinCall s3_trunc_fiber s3_chop_fiber s3_pin_fiber s3_second_inputs
  s3_card_state S3State PState unionBound)
open TwoPermutationPrototype
open TwoPermutationPrototype.Sampling (PinnedLeafWitness PinnedLeafWitnessOf QuadWitness QuadWitnessAt
  pinned_witness_bad_sf pinned_witness_bad_a pinned_leaf_witness_split
  quad_witness_bad quad_witness_split quad_bad_trace_bound outputDigest
  isAHead pinnedFirstRow pinnedSecondRow pinnedPositionTag quartetEncode quartetNode
  replayed_event_130 quadNodeCall two_halves_130 aPinCall a_chop_fiber a_pin_fiber a_second_inputs k1SaltFirstLayout)
open TwoPermutationPrototype.Grouped (wordPC)
open TwoPermutationPrototype.Checker (leftCheck rightCheck checked_acceptance)
open GradedParent.C2.T GradedParent.C2.T.Rows
open GradedTwoPermutation.Sampling GradedTwoPermutation.Checker GradedTwoPermutation.RV64
open CommitGolfCandidate.Permutation Finset
open CommitGolfCandidate.W64C7.OpenStream (checkDec)
open CommitGolfCandidate.W64C7.Format CommitGolfCandidate.W64C7.FormatReal
open CommitGolfCandidate.W64C7.CheckCode CommitGolfCandidate.W64C7.CheckBits
open CommitGolfCandidate.W64C7.CheckHard CommitGolfCandidate.W64C7.CheckUnpack
open CommitGolfCandidate.W64C7.CheckCap CommitGolfCandidate.W64C7.CheckFrontier

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
attribute [local irreducible] ArtifactEncoding.decode execute

/-! ### Section 1: `c7Grade`, `C7Step`, `C7ReplayEvidence`, and `c7_binding_of_checker` -/

/-- Exact step grade implemented by `W64-C7+d14+d8` `check.code` (indexed by `parentHeight`):
- `1` (`x29 = 14`, `d=22 -> d=21`): `.full` (256-bit unmasked)
- `2..5` (`x29 = 13..10`, `d=21 -> d=17`): `.wide` (240-bit `wideStore`)
- `6..7` (`x29 = 9..8`, `d=17 -> d=15`): `.narrow` (238-bit `narrowStore` with `U`)
- `8..14` (`x29 = 7..1`, `d=15 -> d=8`): `.hard ⟨14 - parentHeight, _⟩`
- `15..22` (frontier `d=8 -> d=0`): `.narrow` (agrees with `GPaths.grade`). -/
abbrev c7Grade := CheckRec.c7Grade
abbrev c7Grade_hard := CheckRec.c7Grade_hard
abbrev C7Step := CheckRec.C7Step
abbrev c7Step_mono := @CheckRec.c7Step_mono
abbrev path_append := @CheckRec.path_append
theorem c7Grade_ge_15 (h : Nat) (hh : 15 ≤ h) : c7Grade h = grade h := by
  have hne : ¬ (8 ≤ h ∧ h ≤ 14) := by omega
  unfold grade
  rw [dif_neg hne]
  match h with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 => omega
  | _ + 15 => rfl

/-- Bijection from `GradedTwoPermutation.Sampling.PublicRow` to `TwoPermutationPrototype.Sampling.PublicRow`. -/
def toProtoRow : PublicRow → TwoPermutationPrototype.Sampling.PublicRow
  | .compression k v => .compression k v
  | .permutation k v => .permutation k v

theorem map_toProtoRow_queryRows (q : World.Domain) (a : World.Range q) :
    (queryRows q a).map toProtoRow = TwoPermutationPrototype.Sampling.queryRows q a := by
  cases q with
  | inl _ => rfl
  | inr q => cases q with | inl _ => rfl | inr q => cases q <;> rfl

theorem map_toProtoRow_recordRows {α : Type} (p : OracleComp World α) :
    (fun r => (r.1, r.2.map toProtoRow)) <$> recordRows p =
      TwoPermutationPrototype.Sampling.recordRows p := by
  induction p using OracleComp.inductionOn with
  | pure v =>
    rw [record_rows_pure, TwoPermutationPrototype.Sampling.record_rows_pure]
    rfl
  | query_bind q next ih =>
    rw [record_rows_query, TwoPermutationPrototype.Sampling.record_rows_query]
    simp only [map_bind, map_map, Function.comp_def, List.map_append, map_toProtoRow_queryRows]
    refine congrArg (Bind.bind _) (funext fun a => ?_)
    have hia := congrArg (fun x => (fun r => (r.1, TwoPermutationPrototype.Sampling.queryRows q a ++ r.2)) <$> x) (ih a)
    simpa [map_map, Function.comp_def, map_toProtoRow_queryRows] using hia

theorem c7Step_of_gradedStep {rows : List PublicRow} {node height : Nat}
    {child parent : State} (hge : 14 ≤ height)
    (step : GradedStep rows node height child parent) :
    C7Step rows node height child parent := by
  unfold C7Step CheckRec.C7Step
  rw [show CheckRec.c7Grade (height + 1) = grade (height + 1) from c7Grade_ge_15 (height + 1) (by omega)]
  exact step

theorem c7_local_compare (rows : List PublicRow) :
    ∀ node height a c parent, C7Step rows node height a parent → C7Step rows node height c parent →
      GradedTreeWitness rows ∨ a = c :=
  fun _ height _ _ _ left right => stepAt_compare rows (CheckRec.c7Grade (height + 1)) left right

theorem c7_path_compare (rows : List PublicRow) {node height length : Nat} {a c root : State}
    (left : GradedParent.C2.T.Rows.Path (C7Step rows) node height length a root)
    (right : GradedParent.C2.T.Rows.Path (C7Step rows) node height length c root) :
    GradedTreeWitness rows ∨ a = c :=
  path_compare rows (C7Step rows) (c7_local_compare rows) left right

/-- Combined replay evidence for `W64-C7+d14+d8`: graded tree + K1 paired leaf + quartet. -/
def C7ReplayEvidence (rows : List PublicRow) : Prop :=
  GradedTreeWitness rows ∨ PinnedLeafWitness (rows.map toProtoRow) ∨ QuadWitness (rows.map toProtoRow)

theorem c7_replay_mono {a c : List PublicRow} (inc : ∀ v ∈ a, v ∈ c)
    (w : C7ReplayEvidence a) : C7ReplayEvidence c := by
  have incP : ∀ v ∈ a.map toProtoRow, v ∈ c.map toProtoRow := fun v hv => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    exact List.mem_map.mpr ⟨x, inc x hx, rfl⟩
  rcases w with ht | hl | hq
  · exact Or.inl (tree_mono inc ht)
  · exact Or.inr (Or.inl (by
      obtain ⟨perm, idx, n0, n1, m0, m1, a0, a1, b0, b1, d, ne⟩ := hl
      exact ⟨perm, idx, n0, n1, m0, m1,
        incP _ a0, incP _ a1, incP _ b0, incP _ b1, d, ne⟩))
  · exact Or.inr (Or.inr (by
      obtain ⟨g, x, y, ne, dx, dy, rx, ry, eq⟩ := hq
      exact ⟨g, x, y, ne, dx, dy, incP _ rx, incP _ ry, eq⟩))

/-- `K3T238Margin.replay_margin_130` widened from `R = 2^31` to `R = 2^32`. -/
theorem replay_margin_130_R32 (q calls k v : Nat)
    (positive : 1 ≤ q) (small : q ≤ 2 ^ 120) (replayed : calls ≤ q + 2 ^ 32)
    (kBound : k ≤ 2 ^ 1346) (vBound : v ≤ 2 ^ 1400) :
    unionBound (2 ^ 1600) k v calls ≤ (q : ℝ) / 2 ^ 130 := by
  have one : (1 : ℝ) ≤ q := by exact_mod_cast positive
  have limit : (q : ℝ) ≤ 2 ^ 120 := by exact_mod_cast small
  have replayLimit : (calls : ℝ) ≤ (q : ℝ) + 2 ^ 32 := by exact_mod_cast replayed
  have nonneg : (0 : ℝ) ≤ calls := by positivity
  have qNonneg : (0 : ℝ) ≤ q := by positivity
  have K : (k : ℝ) ≤ 2 ^ 1346 := by exact_mod_cast kBound
  have V : (v : ℝ) ≤ 2 ^ 1400 := by exact_mod_cast vBound
  have h120_32 : (2 : ℝ) ^ 32 ≤ (2 : ℝ) ^ 120 := pow_le_pow_right₀ (by norm_num) (by decide)
  have callUpper : (calls : ℝ) ≤ 2 ^ 121 := by
    calc (calls : ℝ) ≤ (q : ℝ) + 2 ^ 32 := replayLimit
      _ ≤ 2 ^ 120 + 2 ^ 120 := add_le_add limit h120_32
      _ = 2 ^ 121 := by rw [show (121 : Nat) = 120 + 1 by decide, pow_succ]; ring
  have h121_1599 : (2 : ℝ) ^ 121 ≤ (2 : ℝ) ^ 1599 := pow_le_pow_right₀ (by norm_num) (by decide)
  have denom : (2 : ℝ) ^ 1599 ≤ 2 ^ 1600 - (calls : ℝ) := by
    have hpow : (2 : ℝ) ^ 1599 = 2 ^ 1600 - 2 ^ 1599 := by
      have h : (2 : ℝ) ^ 1600 = (2 : ℝ) ^ 1599 * 2 := by
        rw [show (1600 : Nat) = 1599 + 1 by decide, pow_succ]
      rw [h]; ring
    rw [hpow]; exact sub_le_sub_left (callUpper.trans h121_1599) _
  have denomPos : 0 < (2 : ℝ) ^ 1600 - calls :=
    lt_of_lt_of_le (by positivity : 0 < (2 : ℝ) ^ 1599) denom
  have squareBound : (calls : ℝ) ^ 2 ≤ (q : ℝ) * 2 ^ 122 := by
    let extra : ℝ := 2 ^ 32
    have hq_sq : (q : ℝ) ^ 2 ≤ (q : ℝ) * 2 ^ 120 := by
      have := mul_le_mul_of_nonneg_left limit qNonneg; simpa [pow_two, mul_comm] using this
    have esq : 2 * extra ^ 2 ≤ 2 ^ 121 := by dsimp only [extra]; norm_num
    have esq' : 2 * extra ^ 2 ≤ (q : ℝ) * 2 ^ 121 :=
      esq.trans (le_mul_of_one_le_left (by positivity) one)
    have amgm : ((q : ℝ) + extra) ^ 2 ≤ 2 * (q : ℝ) ^ 2 + 2 * extra ^ 2 := by
      nlinarith [sq_nonneg ((q : ℝ) - extra)]
    calc (calls : ℝ) ^ 2 ≤ ((q : ℝ) + extra) ^ 2 := by gcongr
      _ ≤ 2 * (q : ℝ) ^ 2 + 2 * extra ^ 2 := amgm
      _ ≤ 2 * ((q : ℝ) * 2 ^ 120) + (q : ℝ) * 2 ^ 121 := add_le_add (by gcongr) esq'
      _ = (q : ℝ) * (2 * 2 ^ 120 + 2 ^ 121) := by ring
      _ = (q : ℝ) * 2 ^ 122 := by
            rw [show (122 : Nat) = 121 + 1 by decide, show (121 : Nat) = 120 + 1 by decide, pow_succ, pow_succ]; ring
  have term1 : (calls : ℝ) * ((calls : ℝ) - 1) / 2 * (k : ℝ) ≤ (q : ℝ) * 2 ^ 1467 := by
    have hsub : (calls : ℝ) * ((calls : ℝ) - 1) ≤ (calls : ℝ) ^ 2 := by nlinarith
    have h1 : (calls : ℝ) * ((calls : ℝ) - 1) * (k : ℝ) ≤ ((q : ℝ) * 2 ^ 122) * 2 ^ 1346 :=
      mul_le_mul (hsub.trans squareBound) K (by positivity) (by positivity)
    have h2 : (calls : ℝ) * ((calls : ℝ) - 1) * (k : ℝ) ≤ 2 * ((q : ℝ) * 2 ^ 1467) :=
      h1.trans_eq (by
        rw [mul_assoc, ← pow_add, show (122 + 1346 : Nat) = 1467 + 1 by decide, pow_succ]; ring)
    calc (calls : ℝ) * ((calls : ℝ) - 1) / 2 * (k : ℝ)
        = ((calls : ℝ) * ((calls : ℝ) - 1) * (k : ℝ)) / 2 := by ring
      _ ≤ (2 * ((q : ℝ) * 2 ^ 1467)) / 2 := div_le_div_of_nonneg_right h2 (by norm_num)
      _ = (q : ℝ) * 2 ^ 1467 := by ring
  have term2 : (calls : ℝ) * (v : ℝ) ≤ (q : ℝ) * 2 ^ 1433 := by
    have hc33 : (calls : ℝ) ≤ (q : ℝ) * (2 ^ 33) := by
      calc (calls : ℝ) ≤ (q : ℝ) + 2 ^ 32 := replayLimit
        _ ≤ (q : ℝ) * 2 ^ 32 + (q : ℝ) * 2 ^ 32 :=
            add_le_add (le_mul_of_one_le_right qNonneg (by norm_num))
                       (le_mul_of_one_le_left (by positivity) one)
        _ = (q : ℝ) * 2 ^ 33 := by rw [show (33 : Nat) = 32 + 1 by decide, pow_succ]; ring
    calc (calls : ℝ) * (v : ℝ) ≤ ((q : ℝ) * 2 ^ 33) * 2 ^ 1400 :=
            mul_le_mul hc33 V (by positivity) (by positivity)
      _ = (q : ℝ) * 2 ^ 1433 := by rw [mul_assoc, ← pow_add]
  have num : (calls : ℝ) * ((calls : ℝ) - 1) / 2 * (k : ℝ) + (calls : ℝ) * (v : ℝ) ≤ (q : ℝ) * 2 ^ 1469 := by
    have h1433 : (2 : ℝ) ^ 1433 ≤ (2 : ℝ) ^ 1467 := pow_le_pow_right₀ (by norm_num) (by decide)
    have h1467 : (2 : ℝ) ^ 1467 + (2 : ℝ) ^ 1433 ≤ (2 : ℝ) ^ 1469 := by
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ 1467 := by positivity
      calc (2 : ℝ) ^ 1467 + (2 : ℝ) ^ 1433 ≤ (2 : ℝ) ^ 1467 + (2 : ℝ) ^ 1467 := add_le_add le_rfl h1433
        _ = 2 * (2 : ℝ) ^ 1467 := by ring
        _ ≤ 4 * (2 : ℝ) ^ 1467 := mul_le_mul_of_nonneg_right (by norm_num) hpos
        _ = (2 : ℝ) ^ 1469 := by
            have h : (2 : ℝ) ^ 1469 = (2 : ℝ) ^ 1467 * (2 : ℝ) ^ 2 := by
              rw [← pow_add]
            rw [h]; ring
    calc (calls : ℝ) * ((calls : ℝ) - 1) / 2 * (k : ℝ) + (calls : ℝ) * (v : ℝ)
        ≤ (q : ℝ) * 2 ^ 1467 + (q : ℝ) * 2 ^ 1433 := add_le_add term1 term2
      _ = (q : ℝ) * (2 ^ 1467 + 2 ^ 1433) := by ring
      _ ≤ (q : ℝ) * 2 ^ 1469 := mul_le_mul_of_nonneg_left h1467 qNonneg
  unfold unionBound
  have step1 : ((calls : ℝ) * ((calls : ℝ) - 1) / 2 * k + calls * v) / (2 ^ 1600 - calls) ≤
      ((q : ℝ) * 2 ^ 1469) / (2 ^ 1599) :=
    div_le_div₀ (by positivity) num (by positivity) denom
  have hp : (2 : ℝ) ^ 1599 = (2 : ℝ) ^ 130 * (2 : ℝ) ^ 1469 := by rw [← pow_add]
  have hne : (2 : ℝ) ^ 1469 ≠ 0 := by positivity
  have heq : ((q : ℝ) * 2 ^ 1469) / (2 ^ 1599) = (q : ℝ) / 2 ^ 130 := by
    rw [hp]; field_simp [hne]
  have hcast : ((2 ^ 1600 : Nat) : ℝ) = (2 : ℝ) ^ 1600 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [hcast]
  exact step1.trans_eq heq

private theorem c7_calls_fit_R32 {q calls : Nat} (small : q ≤ 2 ^ 120) (replayed : calls ≤ q + 2 ^ 32) :
    calls < Fintype.card S3State := by
  have room : q + 2 ^ 32 < 2 ^ 1600 := by
    have h1 : q + 2 ^ 32 ≤ 2 ^ 121 := by
      have : 2 ^ 32 ≤ 2 ^ 120 := Nat.pow_le_pow_right (by decide) (by decide)
      have : 2 ^ 120 + 2 ^ 120 = 2 ^ 121 := by rw [Nat.pow_succ]; omega
      omega
    exact lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by decide) (by decide))
  rw [s3_card_state]
  exact lt_of_le_of_lt replayed room

private theorem map_toProtoRow_pubBound {α : Type} (p : OracleComp World α) (calls : Nat)
    (h : GradedParent.PublicQueryBound (recordRows p) calls) :
    PublicQueryBound (TwoPermutationPrototype.Sampling.recordRows p) calls := by
  have hproto : PublicQueryBound (recordRows p) calls := h
  have aux : ∀ {β γ : Type} (f : β → γ) (x : OracleComp World β) (b : Nat),
      PublicQueryBound x b ↔ PublicQueryBound (f <$> x) b := by
    intro β γ f x b
    induction x using OracleComp.inductionOn generalizing b with
    | pure _ => simp [PublicQueryBound, IsQueryBound]
    | query_bind q k ih =>
      simp only [map_bind, PublicQueryBound, IsQueryBound]
      constructor
      · rintro ⟨hc, hk⟩; exact ⟨hc, fun a => (ih a _).mp (hk a)⟩
      · rintro ⟨hc, hk⟩; exact ⟨hc, fun a => (ih a _).mpr (hk a)⟩
  rw [← map_toProtoRow_recordRows p]
  exact (aux _ _ _).mp hproto

theorem fixed_compression_leaf_bound_sf_R32 {α : Type}
    (compress : Compression) (program : OracleComp World α) (q calls : Nat) (positive : 1 ≤ q)
    (small : q ≤ 2 ^ 120) (replayed : calls ≤ q + 2 ^ 32)
    (bounded : PublicQueryBound (recordRows program) calls) :
    Pr{let result ← (do let p ← $ᵗ Perm; fixedOracleRun ⟨compress, p⟩ (TwoPermutationPrototype.Sampling.recordRows program))}[
      PinnedLeafWitnessOf false result.2] ≤ (q : ENNReal) / 2 ^ 130 := by
  have bounded' := map_toProtoRow_pubBound program calls bounded
  refine replayed_event_130 compress program (PinnedLeafWitnessOf false) s3PinCall.badSpec q calls bounded'
    (pinned_witness_bad_sf k1SaltFirstLayout) ?_
  let st := toStrat compress (TwoPermutationPrototype.Sampling.recordRows program)
  have budget : st.QB calls := to_strat_QB compress bounded'
  have raw : st.prob PState.init (fun _ finish => ¬ s3PinCall.badSpec.Good finish.trace ∧ finish.count ≤ calls) ≤
      unionBound (Fintype.card S3State) (2 ^ 1345 + 2 ^ 897) (2 ^ 896) calls :=
    s3PinCall.prob_bad_le_inv (2 ^ 1344) (2 ^ 896) (2 ^ 1344) (2 ^ 896) (2 ^ 1345 + 2 ^ 897)
      calls (c7_calls_fit_R32 small replayed) s3_trunc_fiber s3_chop_fiber s3_pin_fiber s3_second_inputs
      (by
        have h1 : 2 ^ 1344 + 2 ^ 1344 = 2 ^ 1345 := by rw [show (1345 : Nat) = 1344 + 1 by decide, Nat.pow_succ]; omega
        have h2 : 2 ^ 896 + 2 ^ 896 = 2 ^ 897 := by rw [show (897 : Nat) = 896 + 1 by decide, Nat.pow_succ]; omega
        omega)
      (by have : 0 < 2 ^ 896 := Nat.pow_pos (by decide); omega)
      st calls budget.toIQB
  refine raw.trans ?_
  rw [s3_card_state]
  exact replay_margin_130_R32 q calls (2 ^ 1345 + 2 ^ 897) (2 ^ 896) positive small replayed
    (by
      have h1 : 2 ^ 897 ≤ 2 ^ 1345 := Nat.pow_le_pow_right (by decide) (by decide)
      have h2 : 2 ^ 1345 + 2 ^ 1345 = 2 ^ 1346 := by rw [show (1346 : Nat) = 1345 + 1 by decide, Nat.pow_succ]; omega
      omega)
    (Nat.pow_le_pow_right (by decide) (by decide))

theorem fixed_compression_leaf_bound_a_R32 {α : Type}
    (compress : Compression) (program : OracleComp World α) (q calls : Nat) (positive : 1 ≤ q)
    (small : q ≤ 2 ^ 120) (replayed : calls ≤ q + 2 ^ 32)
    (bounded : PublicQueryBound (recordRows program) calls) :
    Pr{let result ← (do let p ← $ᵗ Perm; fixedOracleRun ⟨compress, p⟩ (TwoPermutationPrototype.Sampling.recordRows program))}[
      PinnedLeafWitnessOf true result.2] ≤ (q : ENNReal) / 2 ^ 130 := by
  have bounded' := map_toProtoRow_pubBound program calls bounded
  refine replayed_event_130 compress program (PinnedLeafWitnessOf true) aPinCall.badSpec q calls bounded'
    pinned_witness_bad_a ?_
  let st := toStrat compress (TwoPermutationPrototype.Sampling.recordRows program)
  have budget : st.QB calls := to_strat_QB compress bounded'
  have raw : st.prob PState.init (fun _ finish => ¬ aPinCall.badSpec.Good finish.trace ∧ finish.count ≤ calls) ≤
      unionBound (Fintype.card S3State) (2 ^ 1346) (2 ^ 1216) calls :=
    aPinCall.prob_bad_le_inv (2 ^ 1344) (2 ^ 1344) (2 ^ 1344) (2 ^ 1216) (2 ^ 1346)
      calls (c7_calls_fit_R32 small replayed) s3_trunc_fiber a_chop_fiber a_pin_fiber a_second_inputs
      (by
        have h1 : 2 ^ 1344 + 2 ^ 1344 = 2 ^ 1345 := by rw [show (1345 : Nat) = 1344 + 1 by decide, Nat.pow_succ]; omega
        have h2 : 2 ^ 1345 + 2 ^ 1345 = 2 ^ 1346 := by rw [show (1346 : Nat) = 1345 + 1 by decide, Nat.pow_succ]; omega
        omega)
      (by have : 0 < 2 ^ 1216 := Nat.pow_pos (by decide); omega)
      st calls budget.toIQB
  refine raw.trans ?_
  rw [s3_card_state]
  exact replay_margin_130_R32 q calls (2 ^ 1346) (2 ^ 1216) positive small replayed le_rfl
    (Nat.pow_le_pow_right (by decide) (by decide))

theorem fixed_compression_leaf_bound_R32 {α : Type}
    (compress : Compression) (program : OracleComp World α) (q calls : Nat) (positive : 1 ≤ q)
    (small : q ≤ 2 ^ 120) (replayed : calls ≤ q + 2 ^ 32)
    (bounded : PublicQueryBound (recordRows program) calls) :
    Pr{let result ← (do let p ← $ᵗ Perm; fixedOracleRun ⟨compress, p⟩ (TwoPermutationPrototype.Sampling.recordRows program))}[
      PinnedLeafWitness result.2] ≤ (q : ENNReal) / 2 ^ 129 := by
  let execution := (do let p ← $ᵗ Perm; fixedOracleRun ⟨compress, p⟩ (TwoPermutationPrototype.Sampling.recordRows program))
  change Pr{let result ← execution}[PinnedLeafWitness result.2] ≤ _
  have split := prEvent_mono execution (fun result => PinnedLeafWitness result.2)
    (fun result => PinnedLeafWitnessOf false result.2 ∨ PinnedLeafWitnessOf true result.2)
    (fun _ hit => pinned_leaf_witness_split hit)
  refine split.trans ((prEvent_or_le execution (fun result => PinnedLeafWitnessOf false result.2)
    (fun result => PinnedLeafWitnessOf true result.2)).trans ?_)
  exact (add_le_add
    (fixed_compression_leaf_bound_sf_R32 compress program q calls positive small replayed bounded)
    (fixed_compression_leaf_bound_a_R32 compress program q calls positive small replayed bounded)).trans_eq
    (two_halves_130 q)

theorem fixed_compression_quad_bound_at_R32 {α : Type} (group : Nat) (compress : Compression)
    (program : OracleComp World α) (q calls : Nat) (positive : 1 ≤ q)
    (small : q ≤ 2 ^ 120) (replayed : calls ≤ q + 2 ^ 32)
    (bounded : PublicQueryBound (recordRows program) calls) :
    Pr{let result ← (do let p ← $ᵗ Perm; fixedOracleRun ⟨compress, p⟩ (TwoPermutationPrototype.Sampling.recordRows program))}[
      QuadWitnessAt group result.2] ≤ (q : ENNReal) / 2 ^ 130 := by
  have bounded' := map_toProtoRow_pubBound program calls bounded
  refine replayed_event_130 compress program (QuadWitnessAt group) (quadNodeCall group).badSpec
    q calls bounded' (fun _ _ => quad_witness_bad) ?_
  have fits := c7_calls_fit_R32 small replayed
  refine (quad_bad_trace_bound group (toStrat compress (TwoPermutationPrototype.Sampling.recordRows program)) calls fits).trans ?_
  rw [s3_card_state]
  exact replay_margin_130_R32 q calls _ _ positive small replayed
    (Nat.pow_le_pow_right (by norm_num) (by norm_num)) (Nat.pow_le_pow_right (by norm_num) (by norm_num))

theorem fixed_compression_quad_bound_R32 {α : Type} (compress : Compression)
    (program : OracleComp World α) (q calls : Nat) (positive : 1 ≤ q)
    (small : q ≤ 2 ^ 120) (replayed : calls ≤ q + 2 ^ 32)
    (bounded : PublicQueryBound (recordRows program) calls) :
    Pr{let result ← (do let p ← $ᵗ Perm; fixedOracleRun ⟨compress, p⟩ (TwoPermutationPrototype.Sampling.recordRows program))}[
      QuadWitness result.2] ≤ (q : ENNReal) / 2 ^ 129 := by
  let execution := (do let p ← $ᵗ Perm; fixedOracleRun ⟨compress, p⟩ (TwoPermutationPrototype.Sampling.recordRows program))
  change Pr{let result ← execution}[QuadWitness result.2] ≤ _
  have split := prEvent_mono execution (fun result => QuadWitness result.2)
    (fun result => QuadWitnessAt 0 result.2 ∨ QuadWitnessAt 1 result.2)
    (fun _ hit => quad_witness_split hit)
  refine split.trans ((prEvent_or_le execution (fun result => QuadWitnessAt 0 result.2)
    (fun result => QuadWitnessAt 1 result.2)).trans ?_)
  exact (add_le_add
    (fixed_compression_quad_bound_at_R32 0 compress program q calls positive small replayed bounded)
    (fixed_compression_quad_bound_at_R32 1 compress program q calls positive small replayed bounded)).trans_eq
    (two_halves_130 q)

/-- `811033/819200 + 1/512 + 1/512 = 814233/819200 ≤ 1`. -/
theorem c7_budget_sum_le (q : Nat) :
    (811033 : ENNReal) / 819200 * ((q : ENNReal) / 2 ^ 120) +
      ((q : ENNReal) / 2 ^ 129 + (q : ENNReal) / 2 ^ 129) ≤ (q : ENNReal) / 2 ^ 120 := by
  have h129 : (q : ENNReal) / 2 ^ 129 = ENNReal.ofReal ((q : ℝ) / 2 ^ 129) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num)]
    norm_num
  have t1 := ofReal_share 811033 819200 q (by norm_num)
  have t2 := ofReal_share 814233 819200 q (by norm_num)
  push_cast at t1 t2
  have heq : (811033 : ENNReal) / 819200 * ((q : ENNReal) / 2 ^ 120) +
      ((q : ENNReal) / 2 ^ 129 + (q : ENNReal) / 2 ^ 129) =
      (814233 : ENNReal) / 819200 * ((q : ENNReal) / 2 ^ 120) := by
    rw [← t1, ← t2, h129, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  rw [heq]
  have share : (814233 : ENNReal) / 819200 ≤ 1 := ENNReal.div_le_of_le_mul (by norm_num)
  calc (814233 : ENNReal) / 819200 * ((q : ENNReal) / 2 ^ 120)
      ≤ 1 * ((q : ENNReal) / 2 ^ 120) := mul_le_mul_of_nonneg_right share (by positivity)
    _ = (q : ENNReal) / 2 ^ 120 := one_mul _

theorem c7_replay_bound (program : OracleComp World Unit) (q calls : Nat)
    (positive : 1 ≤ q) (small : q ≤ 2 ^ 120) (withReplay : calls ≤ q + 2 ^ 32)
    (bounded : PublicQueryBound (recordRows program) calls) :
    Pr{let result ← (Oracle.sample >>= fun oracle => fixedOracleRun oracle (recordRows program))}[
      C7ReplayEvidence result.2] ≤ (q : ENNReal) / 2 ^ 120 := by
  let execution := Oracle.sample >>= fun oracle => fixedOracleRun oracle (recordRows program)
  let A : (Unit × List PublicRow) → Prop := fun r => GradedTreeWitness r.2
  let B : (Unit × List PublicRow) → Prop := fun r => PinnedLeafWitness (r.2.map toProtoRow)
  let C : (Unit × List PublicRow) → Prop := fun r => QuadWitness (r.2.map toProtoRow)
  change Pr{let r ← execution}[A r ∨ B r ∨ C r] ≤ _
  have termA : Pr{let r ← execution}[A r] ≤ (811033 : ENNReal) / 819200 * ((q : ENNReal) / 2 ^ 120) := by
    have exchanged := EvalDistEq.of_evalDist_eq
      (distribution_bind_comm ($ᵗ Compression) ($ᵗ Perm) (fun compress perm =>
        fixedOracleRun ⟨compress, perm⟩ (recordRows program)))
    simp only [execution, Oracle.sample, bind_assoc, pure_bind]
    rw [exchanged.prEvent_eq A]
    exact prEvent_bind_le_of_forall_le_of_support _ _ _ fun p _ =>
      graded_tree_bound_official p program q calls positive small withReplay bounded
  have termB : Pr{let r ← execution}[B r] ≤ (q : ENNReal) / 2 ^ 129 := by
    simp only [execution, Oracle.sample, bind_assoc, pure_bind]
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun compress _ => ?_
    have hmap : (do let p ← $ᵗ Perm; fixedOracleRun ⟨compress, p⟩ (TwoPermutationPrototype.Sampling.recordRows program)) =
        (fun r => (r.1, r.2.map toProtoRow)) <$> (do let p ← $ᵗ Perm; fixedOracleRun ⟨compress, p⟩ (recordRows program)) := by
      simp only [← map_toProtoRow_recordRows program, fixedOracleRun, oracle_run_map, map_bind, map_map, Function.comp_def]
      exact bind_congr fun p => by simp [map_eq_bind_pure_comp, bind_assoc]
    have heq := congrArg (fun d => Pr{let result ← d}[PinnedLeafWitness result.2]) hmap
    simp only [prEvent_map] at heq
    exact heq.symm.le.trans (fixed_compression_leaf_bound_R32 compress program q calls positive small withReplay bounded)
  have termC : Pr{let r ← execution}[C r] ≤ (q : ENNReal) / 2 ^ 129 := by
    simp only [execution, Oracle.sample, bind_assoc, pure_bind]
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun compress _ => ?_
    have hmap : (do let p ← $ᵗ Perm; fixedOracleRun ⟨compress, p⟩ (TwoPermutationPrototype.Sampling.recordRows program)) =
        (fun r => (r.1, r.2.map toProtoRow)) <$> (do let p ← $ᵗ Perm; fixedOracleRun ⟨compress, p⟩ (recordRows program)) := by
      simp only [← map_toProtoRow_recordRows program, fixedOracleRun, oracle_run_map, map_bind, map_map, Function.comp_def]
      exact bind_congr fun p => by simp [map_eq_bind_pure_comp, bind_assoc]
    have heq := congrArg (fun d => Pr{let result ← d}[QuadWitness result.2]) hmap
    simp only [prEvent_map] at heq
    exact heq.symm.le.trans (fixed_compression_quad_bound_R32 compress program q calls positive small withReplay bounded)
  exact (prEvent_or_le execution A (fun r => B r ∨ C r)).trans
    ((add_le_add termA ((prEvent_or_le execution B C).trans (add_le_add termB termC))).trans
      (c7_budget_sum_le q))

/-- Recorded opening evidence produced for each opened index by an accepted `W64-C7+d14+d8` check. -/
def C7Opening (oracle : Oracle) (index : Index) (value : Entry)
    (root : Commitment) (rows : List PublicRow) : Prop :=
  ∃ (nonce : Words 2) (leafDigest : BitVec 256) (qPayload : BitVec 1024)
    (qReply : Block) (qNode : BitVec 256),
    PublicRow.permutation (TwoPermutationPrototype.Sampling.pinnedFirstRow oracle.permutation index (CheckRec.entryWords value)).1
      (TwoPermutationPrototype.Sampling.pinnedFirstRow oracle.permutation index (CheckRec.entryWords value)).2 ∈ rows ∧
    PublicRow.permutation
      (TwoPermutationPrototype.Sampling.pinnedSecondRow oracle.permutation index nonce
        (TwoPermutationPrototype.Sampling.pinnedFirstRow oracle.permutation index (CheckRec.entryWords value)).2 (CheckRec.entryWords value)).1
      (TwoPermutationPrototype.Sampling.pinnedSecondRow oracle.permutation index nonce
        (TwoPermutationPrototype.Sampling.pinnedFirstRow oracle.permutation index (CheckRec.entryWords value)).2 (CheckRec.entryWords value)).2 ∈ rows ∧
    TwoPermutationPrototype.Sampling.outputDigest (TwoPermutationPrototype.Sampling.pinnedSecondRow oracle.permutation index nonce
      (TwoPermutationPrototype.Sampling.pinnedFirstRow oracle.permutation index (CheckRec.entryWords value)).2 (CheckRec.entryWords value)).2 = leafDigest ∧
    PublicRow.permutation (quartetEncode qPayload) qReply ∈ rows ∧
    qPayload.extractLsb' (256 * (index.val % 4)) 256 = leafDigest ∧
    qNode = quartetNode (index.val / 4) qReply ∧
    GradedParent.C2.T.Rows.Path (C7Step rows) (4194304 + (index.val / 4 ^^^ 1)) 0 22 qNode root

theorem C7Opening.mono {oracle : Oracle} {index : Index} {value : Entry} {root : Commitment}
    {a c : List PublicRow} (inc : ∀ v ∈ a, v ∈ c) (op : C7Opening oracle index value root a) :
    C7Opening oracle index value root c := by
  obtain ⟨nonce, leafDigest, qPayload, qReply, qNode, lf, ls, lo, qr, qs, qn, pt⟩ := op
  exact ⟨nonce, leafDigest, qPayload, qReply, qNode, inc _ lf, inc _ ls, lo, inc _ qr, qs, qn,
    GradedParent.C2.T.Rows.Path.mono_step (fun _ _ _ _ st => c7Step_mono inc st) pt⟩

theorem c7_opening_conflict (oracle : Oracle) (index : Index) (root : Commitment)
    (value₀ value₁ : Entry) (rows₀ rows₁ : List PublicRow) (hval : value₀ ≠ value₁)
    (op₀ : C7Opening oracle index value₀ root rows₀)
    (op₁ : C7Opening oracle index value₁ root rows₁) :
    C7ReplayEvidence (rows₀ ++ rows₁) := by
  obtain ⟨n₀, d₀, p₀, r₀, qn₀, lf₀, ls₀, lo₀, qr₀, qs₀, qne₀, pt₀⟩ := op₀.mono (fun _ h => List.mem_append_left rows₁ h)
  obtain ⟨n₁, d₁, p₁, r₁, qn₁, lf₁, ls₁, lo₁, qr₁, qs₁, qne₁, pt₁⟩ := op₁.mono (fun _ h => List.mem_append_right rows₀ h)
  rcases c7_path_compare (rows₀ ++ rows₁) pt₀ pt₁ with tree | hq
  · exact Or.inl tree
  · by_cases hpay : p₀ = p₁
    · have hdig : d₀ = d₁ := by rw [← qs₀, ← qs₁, hpay]
      have hne_ew : CheckRec.entryWords value₀ ≠ CheckRec.entryWords value₁ := by
        intro heq; apply hval
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        have hb' : b < 2048 := hb
        have h := congrArg (fun f : Words 32 => f ⟨b / 64, by omega⟩) heq
        have hbit := congrArg (fun w : BitVec 64 => w.getLsbD (b % 64)) h
        simp only [CheckRec.entryWords, BitVec.getLsbD_extractLsb',
          show b % 64 < 64 by omega, decide_true, Bool.true_and,
          show 64 * (b / 64) + b % 64 = b by omega] at hbit
        exact hbit
      exact Or.inr (Or.inl ⟨oracle.permutation, index, n₀, n₁, CheckRec.entryWords value₀, CheckRec.entryWords value₁,
        List.mem_map_of_mem (f := toProtoRow) lf₀,
        List.mem_map_of_mem (f := toProtoRow) lf₁,
        List.mem_map_of_mem (f := toProtoRow) ls₀,
        List.mem_map_of_mem (f := toProtoRow) ls₁,
        lo₀.trans (hdig.trans lo₁.symm), hne_ew⟩)
    · exact Or.inr (Or.inr ⟨index.val / 4, p₀, p₁, hpay, r₀, r₁,
        List.mem_map_of_mem (f := toProtoRow) qr₀,
        List.mem_map_of_mem (f := toProtoRow) qr₁,
        qne₀.symm.trans (hq.trans qne₁)⟩)

/-- `W64-C7+d14+d8` checker specification at the `2^31`-per-check / `2^32`-total allowance. -/
structure C7CheckerSpec (s : Submission) : Prop where
  accepted : ∀ (oracle : Oracle) (input : CheckInput),
    (checkObservation s oracle input).1.1.exit = .success →
      (checkObservation s oracle input).2 ≤ 2 ^ 31 ∧
      ∀ index : {i // i ∈ input.positions},
        C7Opening oracle index.val (input.values index) input.commitment
          (checkObservation s oracle input).1.2

theorem c7_binding_of_checker (s : Submission) (spec : C7CheckerSpec s) : s.scheme.Binding := by
  refine scheme_binding_of_replay_with_R s.scheme (R := 2 ^ 32)
    ⟨checkerReplay_R32 s, checker_replay_bounded_R32 s, ?_⟩
    (fun inc hit => c7_replay_mono inc hit)
    c7_replay_bound
  intro oracle claim breaks
  obtain ⟨⟨index, member₀, member₁, conflict⟩, accepted₀, accepted₁⟩ := breaks
  have good₀ := GradedTwoPermutation.Checker.checked_acceptance s oracle (GradedTwoPermutation.Checker.leftCheck claim) accepted₀
  have good₁ := GradedTwoPermutation.Checker.checked_acceptance s oracle (GradedTwoPermutation.Checker.rightCheck claim) accepted₁
  obtain ⟨fits₀, path₀⟩ := spec.accepted oracle (GradedTwoPermutation.Checker.leftCheck claim) good₀
  obtain ⟨fits₁, path₁⟩ := spec.accepted oracle (GradedTwoPermutation.Checker.rightCheck claim) good₁
  rw [checker_replay_recorded_R32 s oracle claim fits₀ fits₁]
  intro result found
  simp only [support_pure, Set.mem_singleton_iff] at found
  subst result
  exact c7_opening_conflict oracle index claim.root _ _ _ _ conflict
    (path₀ ⟨index, member₀⟩) (path₁ ⟨index, member₁⟩)

/-! ### Section 2: Verified `check.code` base instruction slices (`programs.json`) -/

def entryInstrs : List Instr := [
  .MUL .x6 .x16 .x6, .BLTU .x17 .x6 (BitVec.ofNat 13 1448), .BEQ .x16 .x0 (BitVec.ofNat 13 1428), .ADDI .x8 .x13 (BitVec.ofNat 12 0),
  .ADDI .x9 .x11 (BitVec.ofNat 12 0), .ADDI .x18 .x16 (BitVec.ofNat 12 0), .ADDI .x19 .x14 (BitVec.ofNat 12 4056), .LUI .x20 (BitVec.ofNat 20 1024),
  .ADDI .x21 .x15 (BitVec.ofNat 12 0), .ADD .x22 .x15 .x17, .LUI .x23 (BitVec.ofNat 20 3), .LUI .x24 (BitVec.ofNat 20 3),
  .ADDI .x24 .x24 (BitVec.ofNat 12 256), .LUI .x25 (BitVec.ofNat 20 4), .LUI .x26 (BitVec.ofNat 20 1), .ADDI .x27 .x0 (BitVec.ofNat 12 256),
  .LUI .x4 (BitVec.ofNat 20 3), .ADDI .x4 .x4 (BitVec.ofNat 12 4080), .LUI .x3 (BitVec.ofNat 20 1), .ADDI .x3 .x3 (BitVec.ofNat 12 4056),
  .ADDI .x5 .x0 (BitVec.ofNat 12 0), .JAL .x0 (BitVec.ofNat 21 5136)
]
theorem entryInstrs_len : entryInstrs.length = 22 := rfl
theorem entryInstrs_dec : checkDec ((List.range 22).map (fun j => cword (1 + j))) entryInstrs = true := by decide +kernel
theorem fetch_entryInstrs (j : Nat) (hj : j < 22) (s : MachineState) (pc : s.pc = wordPC (1 + j)) :
    fetch cimg s = some (.base (entryInstrs.getD j .EBREAK)) :=
  fetch_from_slice 1 entryInstrs (by simp [entryInstrs_len]) entryInstrs_dec j (by rw [entryInstrs_len]; exact hj) s pc

theorem ord_lhu_gen (t : MachineState) (rd rs1 : Reg) (imm : BitVec 12)
    (hal : (t.getReg rs1 + signExtend12 imm).toNat % 2 = 0)
    (hfit : (t.getReg rs1 + signExtend12 imm).toNat + 2 ≤ MEM_CAP) :
    ordinaryStep t (.base (.LHU rd rs1 imm)) = some (execInstrBr t (.LHU rd rs1 imm)) :=
  ord_lhu t rd rs1 imm hal hfit

/-- `Pending` interface for `CheckFrontier.grind_1167_sound` (`ch[1163..1220]`, reachable when
`proof.length = 72160` / `x22 = 13824502336`). Honest executions never enter `ch[1163..1220]`. -/
def Grind1167Sound : Prop :=
  ∀ (oracle : Oracle) (ordered : List Index) (s : MachineState) (rootPtr fuel : Nat),
    s.pc = wordPC 1163 →
    s.getReg .x5 = 0 →
    s.getReg .x9 = BitVec.ofNat 64 rootPtr →
    s.getReg .x11 = BitVec.ofNat 64 64 →
    s.getReg .x22 = BitVec.ofNat 64 13824502336 →
    s.getReg .x25 = BitVec.ofNat 64 NODE_BUF →
    s.getReg .x26 = BitVec.ofNat 64 MARK_BUF →
    rootPtr % 8 = 0 → rootPtr + 32 ≤ MEM_CAP →
    (rootPtr + 32 ≤ NODE_BUF ∨ NODE_BUF + 8192 ≤ rootPtr) →
    (∀ n, 1 ≤ n → n < 512 →
      s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = if markOf ordered n then 1 else 0) →
    (∀ n, 1 ≤ n → n < 256 → markOf ordered n = true →
      markOf ordered (2 * n) = true ∨ markOf ordered (2 * n + 1) = true) →
    ∃ (ex : Execution) (rows : List PublicRow) (cyc calls : Nat),
      calls ≤ 2040 ∧ cyc ≤ 31000 ∧
      checkEvaluation oracle (recordRows (execute cimg (cyc + fuel) s false)) =
        ((ex, rows), calls) ∧
      ex.cycles ≤ cyc + calls * COMPRESSION_CYCLES ∧
      ex.oracleCalls = calls ∧
      (ex.exit = .success →
        markOf ordered 1 = true →
        ∃ (rows0 : List PublicRow),
          (∀ r ∈ rows0, r ∈ rows) ∧
          ∀ g, 256 ≤ g → g < 512 → markOf ordered g = true →
            GradedParent.C2.T.Rows.Path (GradedStep rows) g 14 8
              (readBuf32 s (NODE_BUF + 32 * g)) (readBuf32 s rootPtr))

/-- `markOf` parent propagation property (from `CheckCap.markOf_parent`). -/
theorem markOf_has_marked_child (ordered : List Index) (n : Nat) (hn1 : 1 ≤ n) (hn : n < 256)
    (hm : markOf ordered n = true) :
    markOf ordered (2 * n) = true ∨ markOf ordered (2 * n + 1) = true := by
  have hp := markOf_parent ordered n hn1 hn
  rw [hm] at hp
  cases h0 : markOf ordered (2 * n) with
  | true => exact Or.inl rfl
  | false =>
    cases h1 : markOf ordered (2 * n + 1) with
    | true => exact Or.inr rfl
    | false => rw [h0, h1] at hp; exact absurd hp (by decide)

/-- `markOf` at level 8 (`256..511`) agrees with membership of `i.val / 65536`. -/
theorem markOf_leaf_iff (ordered : List Index) (g : Nat) (hg1 : 256 ≤ g) (hg2 : g < 512) :
    markOf ordered g = true ↔ ∃ i ∈ ordered, 256 + i.val / 65536 = g := by
  unfold markOf
  rw [List.any_eq_true]
  have hlog : Nat.log2 g = 8 := by
    apply Nat.le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).mpr (by omega : g < 2 ^ 9))
    · exact (Nat.le_log2 (by omega)).mpr (by omega : 2 ^ 8 ≤ g)
  simp only [hlog, Nat.sub_self, show (8 : Nat) ≤ 8 by decide, ↓reduceIte,
    Nat.shiftRight_zero, beq_iff_eq]

/-- `markOf` at the root `1` is `true` iff `ordered` is nonempty. -/
theorem markOf_root_true {ordered : List Index} (hne : ordered ≠ []) :
    markOf ordered 1 = true := by
  cases ordered with
  | nil => exact absurd rfl hne
  | cons i rest =>
    unfold markOf
    rw [List.any_eq_true]
    refine ⟨i, List.mem_cons_self, ?_⟩
    have hlog : Nat.log2 1 = 0 := rfl
    simp only [hlog, show (0 : Nat) ≤ 8 by decide, ↓reduceIte, Nat.sub_zero, beq_iff_eq]
    have hi := i.isLt
    change (256 + i.val / 65536) >>> 8 = 1
    rw [Nat.shiftRight_eq_div_pow]
    unfold LENGTH LOG_LENGTH at hi
    omega

/-- Exact execution of `ch[0]` (`JAL -> 1297`) followed by `skip_l2_run` (`ch[1297..1305]` -> `1`). -/
theorem entry_head_run (s : MachineState) (hpc : s.pc = wordPC 0) (fuel : Nat) :
    execute cimg (10 + fuel) s false =
      (do let z ← execute cimg fuel (skipL2Post (execInstrBr s (.JAL .x0 (BitVec.ofNat 21 5188)))) false
          pure (z.charge 13 0)) := by
  let s1 := execInstrBr s (.JAL .x0 (BitVec.ofNat 21 5188))
  have p1 : s1.pc = wordPC 1297 := by
    dsimp only [s1, execInstrBr]
    rw [pc_setPC, hpc]
    exact CheckRec.se21_pos_at 0 5188 1297 (by decide) (by decide) (by decide) (by decide)
  rw [show 10 + fuel = 1 + (9 + fuel) by omega,
      exec_step_one s s1 _ _ (fetch_base_0 s hpc) (ord_jal s _ _),
      skip_l2_run s1 p1 fuel]
  simp only [bind_assoc, pure_bind, charge_eq]
  have hcyc0 : instructionCycles (.base (.JAL .x0 (BitVec.ofNat 21 5188))) = 1 := rfl
  rw [hcyc0]

/-! ### Section 4: Budget and fuel arithmetic -/

/-- Exact oracle call count of an honest or non-grinding `W64-C7+d14+d8` check:
`92` calls per opened record (`2` leaf + `1` quartet + `7` levels `14..8` + `82` hardened `7..1`)
plus `countMarkedInternal ordered 1` calls in the frontier walk. -/
def c7CheckCalls (ordered : List Index) : Nat :=
  92 * ordered.length + countMarkedInternal ordered 1

theorem c7_hard_calls_sum :
    (Finset.univ : Finset H).sum k = 82 := by
  decide

theorem c7_check_calls_le_budget (ordered : List Index) :
    c7CheckCalls ordered ≤ CHECK_BUDGET ordered.length := by
  unfold c7CheckCalls CHECK_BUDGET
  have h := countMarkedInternal_le_8K ordered
  omega

theorem c7_check_calls_batch_le (ordered : List Index) (hbatch : ordered.length = BATCH) :
    c7CheckCalls ordered ≤ 12031 := by
  unfold c7CheckCalls
  have h := countMarkedInternal_le_255 ordered
  unfold BATCH at hbatch
  omega

theorem c7_adv_calls_le_2p31 (k : Nat) (hk : 488 * k ≤ Artifact.submission.sizes.proof) :
    92 * k + 255 + 2040 ≤ 2 ^ 31 := by
  have hk' : k ≤ 18358690 := by
    change 488 * k ≤ 8959041024 at hk
    omega
  omega

theorem c7_adv_steps_le_limit (k : Nat) (hk : 488 * k ≤ Artifact.submission.sizes.proof) :
    38 + k * 4136 + 158134 + 15354 + 31000 ≤ Artifact.submission.steps .check := by
  have hk' : k ≤ 18358690 := by
    change 488 * k ≤ 8959041024 at hk
    omega
  change 38 + k * 4136 + 158134 + 15354 + 31000 ≤ 2199023255552
  omega

/-! ### Section 5: Composed checker entry, record loop, and top-level theorems

The checker contracts below connect the machine proofs to the certificate.
`W64C7CheckFinal` handles termination, accepted proofs, and empty openings.
`W64C7HonestAccept` proves acceptance for every nonempty honest opening. -/

/-- Exact composed contract of `Artifact.submission.run .check` over `check.code`,
discharged by chaining the Section 2-3 slice lemmas with `CheckUnpack.unpack_rec_run`,
`CheckHard.{hard_dispatch_d15, hard_dispatch_run}`, `CheckCap.unpack_cap_run`,
`CheckFrontier.{empty_check_run, frontier_walk_sound}`, and `Grind1167Sound`. -/
structure CheckContracts : Prop where
  terminates : ∀ (oracle : Oracle) (input : CheckInput),
    ∀ z ∈ support (oracle.run (Artifact.submission.run .check input)),
      z.1.exit ≠ .unfinished
  accepted_spec : ∀ (oracle : Oracle) (input : CheckInput),
    (checkObservation Artifact.submission oracle input).1.1.exit = .success →
      (checkObservation Artifact.submission oracle input).2 ≤ 2 ^ 31 ∧
      ∀ index : {i // i ∈ input.positions},
        C7Opening oracle index.val (input.values index) input.commitment
          (checkObservation Artifact.submission oracle input).1.2
  honest_accepts : ∀ (oracle : Oracle) (m : Message) (p : Positions)
    (c : Commitment × Commit.TD) (pf : Proof),
    c ∈ support (fixedOracleRun oracle (Artifact.submission.scheme.commit m)) →
    pf ∈ support (fixedOracleRun oracle (Artifact.submission.scheme.opening c.2 p)) →
    ∀ z ∈ support (oracle.run (Artifact.submission.scheme.check c.1 p (m.restrict p) pf)),
      z.1 = true ∧ z.2 ≤ CHECK_BUDGET p.card

theorem c7_check_terminates (cc : CheckContracts) :
    ∀ (oracle : Oracle) (input : CheckInput),
      Pr{let result ← oracle.run (Artifact.submission.run .check input)}[
        result.1.exit ≠ .unfinished] = 1 := by
  intro oracle input
  apply (OracleComp.prEvent_eq_one_iff _ _).mpr
  exact fun z hz => cc.terminates oracle input z hz

theorem c7_checker_spec (cc : CheckContracts) : C7CheckerSpec Artifact.submission :=
  ⟨cc.accepted_spec⟩

theorem c7_binding (cc : CheckContracts) : Artifact.submission.scheme.Binding :=
  c7_binding_of_checker Artifact.submission (c7_checker_spec cc)

theorem c7_check_honest_accepts (cc : CheckContracts)
    (oracle : Oracle) (m : Message) (p : Positions)
    (c : Commitment × Commit.TD) (pf : Proof)
    (hc : c ∈ support (fixedOracleRun oracle (Artifact.submission.scheme.commit m)))
    (hpf : pf ∈ support (fixedOracleRun oracle (Artifact.submission.scheme.opening c.2 p))) :
    ∀ z ∈ support (oracle.run (Artifact.submission.scheme.check c.1 p (m.restrict p) pf)),
      z.1 = true :=
  fun z hz => (cc.honest_accepts oracle m p c pf hc hpf z hz).1

theorem c7_check_budget (cc : CheckContracts)
    (oracle : Oracle) (m : Message) (p : Positions)
    (c : Commitment × Commit.TD) (pf : Proof)
    (hc : c ∈ support (fixedOracleRun oracle (Artifact.submission.scheme.commit m)))
    (hpf : pf ∈ support (fixedOracleRun oracle (Artifact.submission.scheme.opening c.2 p))) :
    ∀ z ∈ support (oracle.run (Artifact.submission.scheme.check c.1 p (m.restrict p) pf)),
      z.2 ≤ CHECK_BUDGET p.card :=
  fun z hz => (cc.honest_accepts oracle m p c pf hc hpf z hz).2

end CommitGolfCandidate.W64C7.Check
