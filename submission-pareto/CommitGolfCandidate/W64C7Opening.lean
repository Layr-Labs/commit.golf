import CommitGolfCandidate.W64C7OpeningPre
import CommitGolfCandidate.W64C7CapRun
import CommitGolfCandidate.W64C7FormatReal
import CommitGolfCandidate.W64C7Commit
import CommitGolfCandidate.W64OpeningHandoff
import CommitGolfCandidate.W64Empty
import CommitGolfCandidate.W64WriterContext
import CommitGolfCandidate.K3OpenChainPost
import CommitGolfCandidate.Layout2FusedStep

/-! # Full `W64-C7+d14+d8` opening proof (`OpeningLaw`)

Proves for `Artifact.submission`:
- `K = 0`: delegates to `W64.OpeningZero` (`11` cycles, `0` calls, `proof = []`).
- `K > 0`: `W64.OpenRun.replay_run` → `OpenPre.epi10_run` (`10`) → `OpenLoops.init_stream_run` (`14`)
  → `K` × (`OpenPre.head_inv_post_run` [`22`, `1` call] → `OpenPre.chain_run_c7` [`≤ 279`, `≤ 34` calls]
           → `OpenPre.salt4_writer75_run` [`79`] → `OpenBandB.bandB_run` [`bandBTotal 0 128 = 23180`])
  → `OpenLoops.prop_loop_run` (`1782`) → `CapRun.cap_loop_run` (`4631/256/512/37` + `4702/2/256/46`, `≤ 10234`)
  → `OpenLoops.flush_loop_run` (`≤ 66`).
- Worst-case `K = 128`: `cycles ≤ 151813`, `proofBytes ≤ 71544`, `oracleCalls ≤ 97 * K` (`86 * K`).
- Exact `fixedOracleRun` output equals `(honestView c7BuilderReal ...).2` under `C7Retained`.
-/
namespace CommitGolfCandidate.W64C7.OpenRun
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Grouped
open TwoPermutationPrototype.GroupedOpening
open TwoPermutationPrototype.Sampling TwoPermutationPrototype.Sampling.Quartet
open CommitGolfCandidate.W64C7.Format
open CommitGolfCandidate.W64C7.FormatReal
open CommitGolfCandidate.W64C7.OpenStream
open CommitGolfCandidate.W64C7.OpenLoops
open CommitGolfCandidate.W64C7.OpenBandB
open CommitGolfCandidate.W64C7.OpenPre
open CommitGolfCandidate.W64C7.Commit

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
attribute [local irreducible] ArtifactEncoding.decode execute readBuffer writeBits


/-! ### Constants & exact arithmetic bounds -/

abbrev proofBaseC7 : Nat := 13824430176
abbrev heapBaseC7 : Nat := 4294971424
abbrev markBaseC7 : Nat := 4096
abbrev MAX_OPEN_CYCLES : Nat := 151813
abbrev MAX_PROOF_BYTES : Nat := 71544

private def pairCost (ms : Nat → Bool) (u : Nat) : Nat :=
  (if ms (2 * u) then 5 else if ms (2 * u + 1) then 52 else 9) +
  (if ms (2 * u + 1) then 5 else if ms (2 * u) then 52 else 9)

private def pairBit (ms : Nat → Bool) (u : Nat) : Nat :=
  (if !ms (2 * u) && ms (2 * u + 1) then 1 else 0) +
  (if !ms (2 * u + 1) && ms (2 * u) then 1 else 0)

private def rowSum (f : Nat → Nat) (lo count : Nat) : Nat :=
  ((List.range count).map (fun x => f (lo + x))).sum

private theorem rowSum_add (f : Nat → Nat) (lo a b : Nat) :
    rowSum f lo (a + b) = rowSum f lo a + rowSum f (lo + a) b := by
  unfold rowSum
  rw [List.range_add, List.map_append, List.sum_append]
  congr 1; congr 1; rw [List.map_map]; apply List.map_congr_left; intro x _; dsimp only [Function.comp_def]; congr 1; omega

private theorem rowSum_pair (g : Nat → Nat) (p : Nat → Nat)
    (hp : ∀ u, g (2 * u) + g (2 * u + 1) = p u) (base m : Nat) :
    rowSum g (2 * base) (2 * m) = rowSum p base m := by
  induction m generalizing base with
  | zero => simp [rowSum]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 + 2 * m by omega, rowSum_add, show 2 * base + 2 = 2 * (base + 1) by omega,
        ih (base + 1), show m + 1 = 1 + m by omega, rowSum_add, show base + 1 = base + 1 from rfl]
    simp only [rowSum, List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.zero_add]
    have := hp base; omega

private theorem capRangeCost_eq_rowSum (ms : Nat → Bool) (lo hi : Nat) :
    capRangeCost ms lo hi = rowSum (capNodeCost ms) lo (hi - lo) := by
  unfold capRangeCost rowSum; congr 1; simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left; intro x _; congr 1; omega

private theorem filter_len_eq_rowSum (ms : Nat → Bool) (lo count : Nat) :
    ((List.range count).map (· + lo) |>.filter (fun n => !ms n && ms (n ^^^ 1))).length =
      rowSum (fun n => if !ms n && ms (n ^^^ 1) then 1 else 0) lo count := by
  unfold rowSum
  induction count generalizing lo with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.filter_append, List.length_append, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      List.filter_cons, List.filter_nil]
    rw [ih lo]
    cases h1 : ms (lo + n) <;> cases h2 : ms ((lo + n) ^^^ 1) <;> simp [Nat.add_comm n lo, h1, h2]

private theorem rowSum_subtree (p : Nat → Nat) : ∀ (h u : Nat),
    rowSum p (2 ^ h * u) (2 ^ h) =
      rowSum p (2 ^ h * u) (2 ^ h) := fun _ _ => rfl

private theorem subtreeCost_eq (ms : Nat → Bool) (h u : Nat) :
    subtreeCost ms h u = ((List.range h).map (fun d => rowSum (pairCost ms) (2 ^ d * u) (2 ^ d))).sum := by
  induction h generalizing u with
  | zero => simp [subtreeCost]
  | succ h ih =>
    rw [subtreeCost, ih (2 * u), ih (2 * u + 1), List.range_succ_eq_map]
    simp only [List.map_cons, List.sum_cons, pow_zero, Nat.one_mul, rowSum, List.range_one,
      Nat.add_zero]
    have hpair : pairCost ms u =
        (if ms (2 * u) then 5 else if ms (2 * u + 1) then 52 else 9) +
        (if ms (2 * u + 1) then 5 else if ms (2 * u) then 52 else 9) := rfl
    have hmerge : ∀ (ds : List Nat),
        (ds.map (fun d => rowSum (pairCost ms) (2 ^ d * (2 * u)) (2 ^ d))).sum +
        (ds.map (fun d => rowSum (pairCost ms) (2 ^ d * (2 * u + 1)) (2 ^ d))).sum =
        (ds.map (fun d => rowSum (pairCost ms) (2 ^ (d + 1) * u) (2 ^ (d + 1)))).sum := by
      intro ds; induction ds with
      | nil => simp
      | cons d ds ihd =>
        simp only [List.map_cons, List.sum_cons]
        have he : rowSum (pairCost ms) (2 ^ (d + 1) * u) (2 ^ (d + 1)) =
            rowSum (pairCost ms) (2 ^ d * (2 * u)) (2 ^ d) +
            rowSum (pairCost ms) (2 ^ d * (2 * u + 1)) (2 ^ d) := by
          rw [show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by rw [pow_succ']; omega, rowSum_add]
          congr 1 <;> (congr 1; ring)
        omega
    have hsum := hmerge (List.range h)
    have h0 : rowSum (pairCost ms) u 1 = pairCost ms u := by simp [rowSum]
    have hmap : (List.map ((fun d => (List.map (fun x => pairCost ms (2 ^ d * u + x)) (List.range (2 ^ d))).sum) ∘ Nat.succ) (List.range h)) =
        List.map (fun d => rowSum (pairCost ms) (2 ^ (d + 1) * u) (2 ^ (d + 1))) (List.range h) := rfl
    rw [List.map_map, hmap, hpair, ← hsum]
    dsimp only [rowSum] at hsum ⊢
    simp only [List.map_nil, List.sum_nil, Nat.add_zero]
    omega

private theorem subtreeBits_eq (ms : Nat → Bool) (h u : Nat) (hh : 1 ≤ h) :
    subtreeBits ms h u =
      229 * rowSum (pairBit ms) (2 ^ (h - 1) * u) (2 ^ (h - 1)) +
      238 * ((List.range (h - 1)).map (fun d => rowSum (pairBit ms) (2 ^ d * u) (2 ^ d))).sum := by
  induction h generalizing u with
  | zero => omega
  | succ h ih =>
    cases h with
    | zero =>
      simp only [Nat.add_sub_cancel, subtreeBits, ite_true, pow_zero, Nat.one_mul, rowSum,
        List.range_one, List.map_singleton, List.sum_singleton, List.range_zero, List.map_nil,
        List.sum_nil, Nat.add_zero, Nat.mul_zero, pairBit]
      cases ms (2 * u) <;> cases ms (2 * u + 1) <;> simp
    | succ h' =>
      rw [subtreeBits, ih (2 * u) (by omega), ih (2 * u + 1) (by omega)]
      simp only [Nat.add_sub_cancel, ite_false, show h' + 1 ≠ 0 by omega]
      conv_rhs => rw [List.range_succ_eq_map]
      simp only [List.map_cons, List.sum_cons, pow_zero, Nat.one_mul]
      have htop : (if ms (2 * u) then 0 else if ms (2 * u + 1) then 238 else 0) +
          (if ms (2 * u + 1) then 0 else if ms (2 * u) then 238 else 0) = 238 * pairBit ms u := by
        unfold pairBit; cases ms (2 * u) <;> cases ms (2 * u + 1) <;> simp
      have hbot : rowSum (pairBit ms) (2 ^ (h' + 1) * u) (2 ^ (h' + 1)) =
          rowSum (pairBit ms) (2 ^ h' * (2 * u)) (2 ^ h') +
          rowSum (pairBit ms) (2 ^ h' * (2 * u + 1)) (2 ^ h') := by
        rw [show 2 ^ (h' + 1) = 2 ^ h' + 2 ^ h' by rw [pow_succ']; omega, rowSum_add]
        congr 1 <;> (congr 1; ring)
      have hmerge : ∀ (ds : List Nat),
          (ds.map (fun d => rowSum (pairBit ms) (2 ^ d * (2 * u)) (2 ^ d))).sum +
          (ds.map (fun d => rowSum (pairBit ms) (2 ^ d * (2 * u + 1)) (2 ^ d))).sum =
          (ds.map (fun d => rowSum (pairBit ms) (2 ^ (d + 1) * u) (2 ^ (d + 1)))).sum := by
        intro ds; induction ds with
        | nil => simp
        | cons d ds ihd =>
          simp only [List.map_cons, List.sum_cons]
          have he : rowSum (pairBit ms) (2 ^ (d + 1) * u) (2 ^ (d + 1)) =
              rowSum (pairBit ms) (2 ^ d * (2 * u)) (2 ^ d) +
              rowSum (pairBit ms) (2 ^ d * (2 * u + 1)) (2 ^ d) := by
            rw [show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by rw [pow_succ']; omega, rowSum_add]
            congr 1 <;> (congr 1; ring)
          omega
      have h0 : rowSum (pairBit ms) u 1 = pairBit ms u := by simp [rowSum]
      have hsum := hmerge (List.range h')
      rw [List.map_map]
      have hmap : (List.map ((fun d => rowSum (pairBit ms) (2 ^ d * u) (2 ^ d)) ∘ Nat.succ) (List.range h')) =
          List.map (fun d => rowSum (pairBit ms) (2 ^ (d + 1) * u) (2 ^ (d + 1))) (List.range h') := rfl
      rw [hmap, h0, hbot, ← hsum]
      have htop' : (if (!ms (2 * u) && ms (2 * u + 1)) = true then 238 else 0) +
          (if (!ms (2 * u + 1) && ms (2 * u)) = true then 238 else 0) = 238 * pairBit ms u := by
        unfold pairBit; cases ms (2 * u) <;> cases ms (2 * u + 1) <;> simp
      linarith

private theorem cap_pair_cost (ms : Nat → Bool) (u : Nat) :
    capNodeCost ms (2 * u) + capNodeCost ms (2 * u + 1) = pairCost ms u := by
  unfold capNodeCost pairCost
  have hx0 : (2 * u) ^^^ 1 = 2 * u + 1 := by rw [nat_xor_one]; simp
  have hx1 : (2 * u + 1) ^^^ 1 = 2 * u := by rw [nat_xor_one]; simp
  rw [hx0, hx1]

private theorem cap_pair_bit (ms : Nat → Bool) (u : Nat) :
    (if !ms (2 * u) && ms ((2 * u) ^^^ 1) then 1 else 0) +
    (if !ms (2 * u + 1) && ms ((2 * u + 1) ^^^ 1) then 1 else 0) = pairBit ms u := by
  unfold pairBit
  have hx0 : (2 * u) ^^^ 1 = 2 * u + 1 := by rw [nat_xor_one]; simp
  have hx1 : (2 * u + 1) ^^^ 1 = 2 * u := by rw [nat_xor_one]; simp
  rw [hx0, hx1]

theorem cap_cost_split (ms : Nat → Bool) :
    capRangeCost ms 256 512 + capRangeCost ms 2 256 = subtreeCost ms 8 1 := by
  rw [capRangeCost_eq_rowSum, capRangeCost_eq_rowSum, subtreeCost_eq]
  rw [show (512 - 256 : Nat) = 2 * 128 by decide, show (256 : Nat) = 2 * 128 by decide,
      rowSum_pair (capNodeCost ms) (pairCost ms) (cap_pair_cost ms) 128 128]
  rw [show (256 - 2 : Nat) = 2 * 127 by decide, show (2 : Nat) = 2 * 1 by decide,
      rowSum_pair (capNodeCost ms) (pairCost ms) (cap_pair_cost ms) 1 127]
  rw [show (127 : Nat) = 1 + (2 + (4 + (8 + (16 + (32 + 64))))) by decide,
      rowSum_add, rowSum_add, rowSum_add, rowSum_add, rowSum_add, rowSum_add]
  simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.zero_add, Nat.mul_one]
  norm_num; omega

theorem cap_bits_split (ms : Nat → Bool) :
    229 * ((List.range 256).map (· + 256) |>.filter (fun n => !ms n && ms (n ^^^ 1))).length +
    238 * ((List.range 254).map (· + 2) |>.filter (fun n => !ms n && ms (n ^^^ 1))).length =
      subtreeBits ms 8 1 := by
  rw [filter_len_eq_rowSum, filter_len_eq_rowSum, subtreeBits_eq ms 8 1 (by decide)]
  rw [show (256 : Nat) = 2 * 128 by decide,
      rowSum_pair _ (pairBit ms) (cap_pair_bit ms) 128 128]
  rw [show (254 : Nat) = 2 * 127 by decide, show (2 : Nat) = 2 * 1 by decide,
      rowSum_pair _ (pairBit ms) (cap_pair_bit ms) 1 127]
  rw [show (127 : Nat) = 1 + (2 + (4 + (8 + (16 + (32 + 64))))) by decide,
      rowSum_add, rowSum_add, rowSum_add, rowSum_add, rowSum_add, rowSum_add]
  simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.zero_add, Nat.mul_one]
  norm_num; omega

/-! ### Cycle & byte helpers for `c7RecPrefixReal` -/

theorem chainCycles_le (i : Index) : chainCycles i ≤ 279 := by
  have h := links_lt i
  unfold chainCycles chainSteps chainCalls; omega

theorem chainCalls_le (i : Index) : chainCalls i ≤ 34 := by
  have h := links_lt i
  unfold chainCalls; omega

theorem capRangeBits_length (ms : Nat → Bool) (heap : Nat → BitVec 256) (width lo hi : Nat) :
    (capRangeBits ms heap width lo hi).length =
      width * ((List.range (hi - lo)).map (· + lo) |>.filter (fun n => !ms n && ms (n ^^^ 1))).length := by
  unfold capRangeBits
  rw [List.length_flatMap]
  simp [bitsOfNat_length]
  ring

theorem capRangeBits_eq_nodes (ms : Nat → Bool) (heap : Nat → BitVec 256) (ordered : List Index)
    (hmark : ∀ n, 2 ≤ n → n < 512 → ms n = markOf ordered n) :
    capRangeBits ms heap 229 256 512 =
      (capD8Nodes ordered).flatMap (fun n => bitsOfNat 229 (heap n).toNat) ∧
    capRangeBits ms heap 238 2 256 =
      (capHiNodes ordered).flatMap (fun n => bitsOfNat 238 (heap n).toNat) := by
  constructor
  · unfold capRangeBits capD8Nodes
    congr 1; apply List.filter_congr; intro n hn
    simp only [List.mem_map, List.mem_range] at hn
    obtain ⟨k, hk, rfl⟩ := hn
    have hx : (k + 256) ^^^ 1 < 512 ∧ 2 ≤ (k + 256) ^^^ 1 := by rw [nat_xor_one]; split <;> omega
    rw [hmark (k + 256) (by omega) (by omega), hmark _ hx.2 hx.1]
  · unfold capRangeBits capHiNodes
    congr 1; apply List.filter_congr; intro n hn
    simp only [List.mem_map, List.mem_range] at hn
    obtain ⟨k, hk, rfl⟩ := hn
    have hx : (k + 2) ^^^ 1 < 512 ∧ 2 ≤ (k + 2) ^^^ 1 := by rw [nat_xor_one]; split <;> omega
    rw [hmark (k + 2) (by omega) (by omega), hmark _ hx.2 hx.1]

/-- Any `nodeKeep` node at level `l = 2..5` (`2^17 ≤ n < 2^21`) has zero top 16 bits. -/
theorem nodeKeep_h240 (n : Nat) (hlo : 2 ^ 17 ≤ n) (hhi : n < 2 ^ 21) (x : BitVec 256) :
    (nodeKeep n x).extractLsb' 192 64 = (0 : BitVec 16) ++ (nodeKeep n x).extractLsb' 192 48 := by
  rw [node_keep_240 hlo hhi]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, show b < 64 from hb, decide_true, Bool.true_and]
  by_cases h48 : b < 48
  · simp [h48]
  · simp only [h48, decide_false, ite_false]
    have h_l : (ShortTree.padLow x).getLsbD (192 + b) = false := by
      rw [ShortTree.padLow, BitVec.getLsbD_append, ite_eq_right (show ¬ 192 + b < 240 by omega)]
      simp
    simp [h_l]

theorem mark_after_insert (ordered : List Index) (ord : Nat) (hord : ord < ordered.length) (n : Nat)
    (hlo : 256 ≤ n) (hhi : n < 512) :
    ((ordered.take (ord + 1)).any fun i =>
      let g := 256 + i.val / 65536
      let h := Nat.log2 n
      if h ≤ 8 then g >>> (8 - h) == n else false) =
    (((ordered.take ord).any fun i =>
      let g := 256 + i.val / 65536
      let h := Nat.log2 n
      if h ≤ 8 then g >>> (8 - h) == n else false) || (n == 256 + (ordered[ord]).val / 65536)) := by
  have hlog : Nat.log2 n = 8 := by
    apply le_antisymm
    · by_contra hc; push Not at hc
      have : 2 ^ 9 ≤ n := (Nat.pow_le_pow_right (by decide) hc).trans (Nat.log2_self_le (by omega))
      omega
    · have : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
      by_contra hc; push Not at hc
      have : 2 ^ (Nat.log2 n + 1) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  rw [List.take_add_one, List.getElem?_eq_getElem hord, Option.toList_some, List.any_append,
      List.any_cons, List.any_nil, Bool.or_false]
  simp only [hlog, show (8 : Nat) ≤ 8 by decide, ite_true, Nat.sub_self, Nat.shiftRight_zero]; congr 1; rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact eq_comm

theorem markOf_prop (ordered : List Index) (n : Nat) (hlo : 2 ≤ n) (hhi : n < 256) :
    markOf ordered n = (markOf ordered (2 * n) || markOf ordered (2 * n + 1)) := by
  unfold markOf
  induction ordered with
  | nil => simp
  | cons i rest ih =>
    simp only [List.any_cons]
    have hlog_ge : ∀ x, 2 ≤ x → x < 256 → Nat.log2 (2 * x) = Nat.log2 x + 1 ∧ Nat.log2 (2 * x + 1) = Nat.log2 x + 1 := by
      intro x hx1 hx2
      have hpos : x ≠ 0 := by omega
      have h1 : 2 ^ (Nat.log2 x) ≤ x := Nat.log2_self_le hpos
      have h2 : x < 2 ^ (Nat.log2 x + 1) := Nat.lt_log2_self
      constructor
      · apply le_antisymm
        · by_contra hc; push Not at hc
          have : 2 ^ (Nat.log2 x + 2) ≤ 2 * x := (Nat.pow_le_pow_right (by decide) hc).trans (Nat.log2_self_le (by omega))
          rw [pow_succ'] at this; omega
        · have : 2 * x < 2 ^ (Nat.log2 (2 * x) + 1) := Nat.lt_log2_self
          by_contra hc; push Not at hc
          have : 2 ^ (Nat.log2 (2 * x) + 1) ≤ 2 ^ (Nat.log2 x + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
      · apply le_antisymm
        · by_contra hc; push Not at hc
          have : 2 ^ (Nat.log2 x + 2) ≤ 2 * x + 1 := (Nat.pow_le_pow_right (by decide) hc).trans (Nat.log2_self_le (by omega))
          rw [pow_succ'] at this; omega
        · have : 2 * x + 1 < 2 ^ (Nat.log2 (2 * x + 1) + 1) := Nat.lt_log2_self
          by_contra hc; push Not at hc
          have : 2 ^ (Nat.log2 (2 * x + 1) + 1) ≤ 2 ^ (Nat.log2 x + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
    obtain ⟨hl0, hl1⟩ := hlog_ge n hlo hhi
    have hlt7 : Nat.log2 n ≤ 7 := by
      by_contra hc; push Not at hc
      have : 2 ^ 8 ≤ n := (Nat.pow_le_pow_right (by decide) hc).trans (Nat.log2_self_le (by omega))
      omega
    have hshift : ((256 + i.val / 65536) >>> (8 - (Nat.log2 n + 1)) == 2 * n ||
        (256 + i.val / 65536) >>> (8 - (Nat.log2 n + 1)) == 2 * n + 1) =
        ((256 + i.val / 65536) >>> (8 - Nat.log2 n) == n) := by
      set v := (256 + i.val / 65536) >>> (8 - (Nat.log2 n + 1))
      have hv : (256 + i.val / 65536) >>> (8 - Nat.log2 n) = v / 2 := by
        dsimp only [v]
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
            show 8 - Nat.log2 n = (8 - (Nat.log2 n + 1)) + 1 by omega, pow_succ, Nat.div_div_eq_div_mul]
      rw [hv]; by_cases h0 : v = 2 * n
      · simp [h0]
      · by_cases h1 : v = 2 * n + 1
        · rw [h1, show (2 * n + 1) / 2 = n by omega]; simp
        · have : v / 2 ≠ n := by omega
          rw [beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne this]; rfl
    simp only [hl0, hl1, show Nat.log2 n ≤ 8 by omega, show Nat.log2 n + 1 ≤ 8 by omega, ite_true]
    have hstep :
        (((256 + i.val / 65536) >>> (8 - Nat.log2 n) == n) ||
          (rest.any fun j => let g := 256 + j.val / 65536; let h := Nat.log2 n; if h ≤ 8 then g >>> (8 - h) == n else false)) =
        ((((256 + i.val / 65536) >>> (8 - (Nat.log2 n + 1)) == 2 * n) ||
          ((256 + i.val / 65536) >>> (8 - (Nat.log2 n + 1)) == 2 * n + 1)) ||
          ((rest.any fun j => let g := 256 + j.val / 65536; let h := Nat.log2 n + 1; if h ≤ 8 then g >>> (8 - h) == 2 * n else false) ||
           (rest.any fun j => let g := 256 + j.val / 65536; let h := Nat.log2 n + 1; if h ≤ 8 then g >>> (8 - h) == 2 * n + 1 else false))) := by
      have ih' : markOf rest n = (markOf rest (2 * n) || markOf rest (2 * n + 1)) := ih
      simp only [markOf, hl0, hl1, show Nat.log2 n ≤ 8 by omega, show Nat.log2 n + 1 ≤ 8 by omega, ite_true] at ih' ⊢
      rw [hshift, ih']
    have hstep' := hstep
    simp only [show Nat.log2 n ≤ 8 by omega, show Nat.log2 n + 1 ≤ 8 by omega, ite_true] at hstep'
    rw [hstep']
    cases ((256 + i.val / 65536) >>> (8 - (Nat.log2 n + 1)) == 2 * n) <;>
      cases ((256 + i.val / 65536) >>> (8 - (Nat.log2 n + 1)) == 2 * n + 1) <;>
      cases (rest.any fun j => (256 + j.val / 65536) >>> (8 - (Nat.log2 n + 1)) == 2 * n) <;>
      cases (rest.any fun j => (256 + j.val / 65536) >>> (8 - (Nat.log2 n + 1)) == 2 * n + 1) <;>
      rfl

theorem markOf_eq_pos (ordered : List Index) (hord : 0 < ordered.length) :
    0 < markedLeaves (markOf ordered) 8 1 := by
  have hmem : ∃ i ∈ ordered, True := ⟨ordered[0], List.getElem_mem hord, trivial⟩
  obtain ⟨i, hi, _⟩ := hmem
  have hmk : markOf ordered (256 + i.val / 65536) = true := by
    unfold markOf
    have hlog : Nat.log2 (256 + i.val / 65536) = 8 := by
      have hi' : i.val < 16777216 := i.isLt
      apply le_antisymm
      · by_contra hc; push Not at hc
        have := (Nat.pow_le_pow_right (by decide : 0 < 2) hc).trans (Nat.log2_self_le (by omega))
        omega
      · have := Nat.lt_log2_self (n := 256 + i.val / 65536)
        by_contra hc; push Not at hc
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show Nat.log2 (256 + i.val / 65536) + 1 ≤ 8 by omega)
        omega
    exact List.any_eq_true.mpr ⟨i, hi, by simp [hlog]⟩
  have hpos : ∀ h u n, u * 2 ^ h ≤ n → n < (u + 1) * 2 ^ h → markOf ordered n = true → 0 < markedLeaves (markOf ordered) h u := by
    intro h
    induction h with
    | zero =>
      intro u n h1 h2 hm
      have : n = u := by simp at h1 h2; omega
      subst this; simp [markedLeaves, hm]
    | succ h ih =>
      intro u n h1 h2 hm
      simp only [markedLeaves]
      have hmid := u * 2 ^ (h + 1) + 2 ^ h
      by_cases hl : n < u * 2 ^ (h + 1) + 2 ^ h
      · have hL : (2 * u) * 2 ^ h = u * 2 ^ (h + 1) := by ring
        have hR : (2 * u + 1) * 2 ^ h = u * 2 ^ (h + 1) + 2 ^ h := by ring
        have := ih (2 * u) n (by linarith) (by linarith) hm
        omega
      · have hL : (2 * u + 1) * 2 ^ h = u * 2 ^ (h + 1) + 2 ^ h := by ring
        have hR : (2 * u + 1 + 1) * 2 ^ h = (u + 1) * 2 ^ (h + 1) := by ring
        have := ih (2 * u + 1) n (by linarith) (by linarith) hm
        omega
  have hi' : i.val < 16777216 := i.isLt
  exact hpos 8 1 (256 + i.val / 65536) (by omega) (by omega) hmk

theorem markedLeaves_le_card (ordered : List Index) :
    markedLeaves (markOf ordered) 8 1 ≤ ordered.length := by
  have hsum : ∀ h u, markedLeaves (markOf ordered) h u =
      ((List.range (2 ^ h)).map (· + u * 2 ^ h)).countP (markOf ordered) := by
    intro h
    induction h with
    | zero => intro u; simp [markedLeaves]
    | succ h ih =>
      intro u
      rw [markedLeaves, ih (2 * u), ih (2 * u + 1),
          show 2 ^ (h + 1) = 2 ^ h + 2 ^ h by rw [pow_succ']; omega,
          List.range_add, List.map_append, List.countP_append]
      have hm1 : 2 * u * 2 ^ h = u * (2 ^ h + 2 ^ h) := by ring
      have hm2 : (2 * u + 1) * 2 ^ h = 2 ^ h + u * (2 ^ h + 2 ^ h) := by ring
      rw [hm1, hm2]; congr 1; congr 1; simp only [List.map_map, Function.comp_def]
      apply List.map_congr_left; intro x _; omega
  rw [hsum 8 1]
  have hsub : ((List.range 256).map (· + 256)).filter (markOf ordered) ⊆
      ordered.map (fun i => 256 + i.val / 65536) := by
    intro n hn
    rw [List.mem_filter] at hn
    obtain ⟨hmem, hmk⟩ := hn
    simp only [List.mem_map, List.mem_range] at hmem
    obtain ⟨k, hk, rfl⟩ := hmem
    have hlog : Nat.log2 (k + 256) = 8 := by
      apply le_antisymm
      · by_contra hc; push Not at hc
        have := (Nat.pow_le_pow_right (by decide : 0 < 2) hc).trans (Nat.log2_self_le (by omega))
        omega
      · have := Nat.lt_log2_self (n := k + 256)
        by_contra hc; push Not at hc
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show Nat.log2 (k + 256) + 1 ≤ 8 by omega)
        omega
    obtain ⟨i, hi, hp⟩ := List.any_eq_true.mp hmk
    simp only [hlog, show (8 : Nat) ≤ 8 by decide, ite_true, Nat.sub_self, Nat.shiftRight_zero, beq_iff_eq] at hp
    exact List.mem_map.mpr ⟨i, hi, hp⟩
  have hnodup : ((List.range 256).map (· + 256) |>.filter (markOf ordered)).Nodup :=
    (List.Nodup.map (fun _ _ h => by omega) List.nodup_range).filter _
  calc ((List.range 256).map (· + 256)).countP (markOf ordered)
      = ((List.range 256).map (· + 256) |>.filter (markOf ordered)).length := List.countP_eq_length_filter
    _ = ((List.range 256).map (· + 256) |>.filter (markOf ordered)).toFinset.card :=
        (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ (ordered.map (fun i => 256 + i.val / 65536)).toFinset.card :=
        Finset.card_le_card (fun n hn => List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hn)))
    _ ≤ (ordered.map (fun i => 256 + i.val / 65536)).length := List.toFinset_card_le _
    _ = ordered.length := List.length_map _



/-! ### Part 2: Empty opening, replay + `h240`, epi/init, loop, tail, and resource bounds -/

open TwoPermutationPrototype.Grouped (wordPC)
open TwoPermutationPrototype.GroupedOpening.Layout2 (posAt)
open CommitGolfCandidate.W64.ReplayStep (LoopAt MemoryAt midState returned run_enter mid_run mid_pc
  return_mem return_other return_regs modified)
open CommitGolfCandidate.W64.ReplayRow (Job plan node width sibling)
open CommitGolfCandidate.W64.Initial (orig entered beginAt nonzero entered_pc entered_low
  begin_mem begin_reg above cells pairs index)
open CommitGolfCandidate.W64.ReplayStep (positions posSteps pos_steps_le pos_steps_batch
  run_positions post_positions entries entry_length entry_value all_entries fixed_positions_memory)

private theorem c7_open_eq (a : Submission) (td : BitVec (8 * a.sizes.trapdoor)) (p : Positions) :
    a.run .opening (td, p) = execute (a.image .opening) (a.steps .opening) (a.initialState .opening (td, p)) true := rfl

private theorem c7_empty_finish (td : TD) (p : Positions) (s : MachineState)
    (run : W64.actual.run .opening (td, p) = Pure.pure ⟨.success, s, 11, 0⟩)
    (len : s.getReg .x11 = 0) :
    ∃ z, W64.actual.run .opening (td, p) = Pure.pure z ∧ z.exit = .success ∧
      W64.actual.openingSucceeded z = true ∧ z.cycles = 11 ∧ z.oracleCalls = 0 ∧
      W64.actual.readProof z = [] := by
  refine ⟨_, run, rfl, ?_, rfl, rfl, ?_⟩
  · simp [Submission.openingSucceeded, len]
  · simp [Submission.readProof, Submission.openingSucceeded, len]

/-- `K = 0`: `11` cycles, `0` oracle calls, empty proof `[]`. -/
theorem c7_empty_result (td : TD) (p : Positions) (empty : p.card = 0) :
    ∃ z, Artifact.submission.run .opening (td, p) = Pure.pure z ∧ z.exit = .success ∧
      Artifact.submission.openingSucceeded z = true ∧ z.cycles = 11 ∧ z.oracleCalls = 0 ∧
      Artifact.submission.readProof z = [] := by
  let s := W64.actual.initialState .opening (td, p)
  have e : s.getReg .x16 = 0 := by change BitVec.ofNat 64 p.card = 0; rw [empty]; rfl
  apply c7_empty_finish td p _ _ (W64.Empty.empty_length s e)
  have fuel : W64.actual.steps .opening = 11 + (549755813888 - 11) := by decide
  have steps := congrArg (fun n => execute (W64.actual.image .opening) n s true) fuel
  exact (c7_open_eq W64.actual td p).trans (steps.trans (W64.Empty.empty_run s rfl e (549755813888 - 11)))

/-! #### Universal `h240` guarantee from replay (`∀ td : TD`) -/

def Node240 (v : BitVec 256) : Prop :=
  v.extractLsb' 192 64 = (0 : BitVec 16) ++ v.extractLsb' 192 48

theorem projectReply_node240 (y : BitVec 256) : Node240 (TwoPermutationPrototype.RV64.projectReply y) := by
  unfold Node240 TwoPermutationPrototype.RV64.projectReply
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, show b < 64 from hb, decide_true, Bool.true_and]
  by_cases h48 : b < 48
  · simp [h48]
  · simp [h48, show ¬ 192 + b < 240 by omega]

def Has240 (h : W64.ReplayStep.Heap) (xs : List Index) : Prop :=
  ∀ i ∈ xs, ∀ l, 2 ≤ l → l ≤ 5 → Node240 (h (((4194304 + i.val / 4) / 2 ^ l) ^^^ 1))

private theorem node_pos_of_h_zero (g j : Nat) : 2 ^ 21 ≤ node g 0 j := by
  unfold node width; simp; omega

private theorem plan_has_level (v : Fin 32) (r : Nat) (hr1 : 1 ≤ r) (hr4 : r ≤ 4) :
    ∃ a ∈ W64.ReplayRow.plan v.val, a.dst = 0 ∧ a.h = r ∧ a.j = sibling v.val r := by
  refine ⟨⟨r, 0 + sibling v.val r * 2 ^ (r - r), 1, 0, decide (v.val % 2 = 1), decide (r = 4)⟩, ?_, rfl, rfl, by simp⟩
  unfold W64.ReplayRow.plan
  refine List.mem_flatMap.mpr ⟨r, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_map.mpr ⟨(r, 0, 1, 0), ?_, rfl⟩
  interval_cases r <;> simp [W64.ReplayRow.template]

private theorem roll_node240 {g p s m t origin heap} {xs : List Job}
    (hg : g < 65536) (b : W64.ReplayStep.Ready g p s) (ok : W64.ReplayRow.valid m p xs = true)
    (old : MemoryAt origin s heap) (hit : t ∈ support (W64.ReplayStep.roll g p xs s)) :
    ∃ h', MemoryAt origin t h' ∧
      (∀ n, n < 2 ^ 21 → h' n = heap n ∨ Node240 (h' n)) ∧
      (∀ a ∈ xs, a.dst = 0 → node g a.h a.j < 2 ^ 21 → Node240 (h' (node g a.h a.j))) := by
  induction xs generalizing p s m heap with
  | nil =>
    simp only [W64.ReplayStep.roll, support_pure, Set.mem_singleton_iff] at hit; subst t
    exact ⟨heap, old, fun _ _ => Or.inl rfl, fun _ h => absurd h (List.not_mem_nil)⟩
  | cons a xs ih =>
    rw [W64.ReplayStep.roll, mem_support_bind_iff] at hit
    obtain ⟨u, hu, tail⟩ := hit
    obtain ⟨y, rfl⟩ := W64.ReplayStep.cell_hit hu
    simp only [W64.ReplayRow.valid, Bool.and_eq_true, decide_eq_true_eq] at ok
    have hstep := W64.ReplayStep.store hg b ok.1 y old
    obtain ⟨h', hm', hpres, hnew⟩ := ih (W64.ReplayStep.after_ready hg b ok.1 y) ok.2 hstep tail
    have hplace_240 : ∀ n, n < 2 ^ 21 →
        W64.ReplayStep.place g a (W64.ReplayStep.saved a.h y) heap n = heap n ∨
          Node240 (W64.ReplayStep.place g a (W64.ReplayStep.saved a.h y) heap n) := by
      intro n hn
      unfold W64.ReplayStep.place
      split
      · rename_i cond
        have hhpos : 1 ≤ a.h := by
          by_contra hc; push Not at hc
          have : a.h = 0 := by omega
          have hge := node_pos_of_h_zero g a.j
          rw [this] at cond; omega
        right; rw [W64.ReplayStep.saved, ite_eq_right (by omega)]; exact projectReply_node240 y
      · left; rfl
    refine ⟨h', hm', ?_, ?_⟩
    · intro n hn
      rcases hpres n hn with heq | h240
      · rw [heq]; exact hplace_240 n hn
      · right; exact h240
    · intro c hc cd hlt
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hrest
      · rcases hpres (node g c.h c.j) hlt with heq | h240
        · rw [heq]
          have hhpos : 1 ≤ c.h := by
            by_contra hc'; push Not at hc'
            have : c.h = 0 := by omega
            have hge := node_pos_of_h_zero g c.j
            rw [this] at hlt; omega
          unfold W64.ReplayStep.place
          rw [ite_eq_left ⟨cd, rfl⟩, W64.ReplayStep.saved, ite_eq_right (by omega)]
          exact projectReply_node240 y
        · exact h240
      · exact hnew c hrest cd hlt

private theorem at_group_ready (i : Index) (s : MachineState) (j left : Nat) (st : LoopAt j (left + 1) s)
    (v : s.getMem (indexAt j) = BitVec.ofNat 64 i.val) :
    W64.ReplayStep.Ready (W64.ReplayStep.groupId i) W64.ReplayRow.init
      (W64.ReplayStep.indexed (W64.ReplayStep.copyOf (left + 1)) (W64.ReplayStep.variantOf i) s) := by
  let c := W64.ReplayStep.copyOf (left + 1)
  let vf := W64.ReplayStep.variantOf i
  have ⟨q, a⟩ := W64.ReplayStep.index_regs c s i (by rw [st.indexPtr]; exact v) st.pairBase st.stride
  have keep (r : Reg) (h : r ∉ [Reg.x7, .x10, .x29, .x1]) :
      (W64.ReplayStep.indexed c vf s).getReg r = s.getReg r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    exact W64.ReplayStep.index_keep c vf s r (Ne.symm h.1) (Ne.symm h.2.1) (Ne.symm h.2.2.1) (Ne.symm h.2.2.2)
  refine ⟨⟨q, (keep _ (by decide)).trans st.tdBase, a, (keep _ (by decide)).trans st.mode,
    (keep _ (by decide)).trans st.size, (keep _ (by decide)).trans st.kind, ?_, ?_⟩,
    by simp [W64.ReplayRow.init], by simp [W64.ReplayRow.init]⟩
  · intro k hk; exact (keep _ (by interval_cases k <;> decide)).trans (st.bases ⟨k, hk⟩)
  · intro k hk; apply (keep _ (by interval_cases k <;> decide)).trans
    interval_cases k
    · rfl
    · exact st.stride2
    · exact st.basesPlus 0
    · exact st.basesPlus 1
    · exact st.basesPlus 2
    · exact st.basesPlus 3
    · exact st.basesPlus 4
    · exact st.pairBase1
    · exact st.stride

theorem positions_h240 (origin s t : MachineState) (p : Positions) (k j : Nat) (room : j + k ≤ p.card)
    (st : LoopAt j k s) (heap : W64.ReplayStep.Heap) (mem : MemoryAt origin s heap)
    (indices : W64.ReplayStep.IndexWords origin p)
    (prev : List Index) (hprev : Has240 heap prev)
    (hit : t ∈ support (positions p k j s)) :
    ∃ h', MemoryAt origin t h' ∧ Has240 h' (prev ++ entries p k j) := by
  induction k generalizing s j heap prev with
  | zero =>
    simp only [positions, support_pure, Set.mem_singleton_iff] at hit; subst t
    exact ⟨heap, mem, by simpa [entries] using hprev⟩
  | succ k ih =>
    rw [positions, mem_support_bind_iff] at hit
    obtain ⟨u, one_, more⟩ := hit
    have card := GroupedOpening.Layout2.card_bound p
    have v := indices _ _ mem j (by omega)
    obtain ⟨c, _⟩ := W64.ReplayStep.one_post _ _ _ j k (by omega) st v one_
    let i := posAt p j
    have one_mem : ∃ h1, MemoryAt origin u h1 ∧ Has240 h1 (prev ++ [i]) := by
      simp only [W64.ReplayStep.one, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at one_
      obtain ⟨w, seen, rfl⟩ := one_
      obtain ⟨h1, hm1, hpres, hnew⟩ := roll_node240
        (W64.ReplayStep.group_bound i)
        (at_group_ready i s j k st v)
        (W64.ReplayRow.plan_ok (W64.ReplayStep.path (W64.ReplayStep.variantOf i)))
        (mem.congr (W64.ReplayStep.index_mem _ _ s)) seen
      refine ⟨h1, hm1.congr ((W64.ReplayStep.finish_mem ..).trans rfl), ?_⟩
      intro x hx l hl2 hl5
      have hnd_lt : ((4194304 + x.val / 4) / 2 ^ l) ^^^ 1 < 2 ^ 21 := by
        have hxi : x.val < 16777216 := x.isLt
        have hcases : l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 := by omega
        rcases hcases with rfl | rfl | rfl | rfl <;> (rw [nat_xor_one]; split <;> omega)
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hp | rfl
      · rcases hpres _ hnd_lt with heq | h240
        · rw [heq]; exact hprev x hp l hl2 hl5
        · exact h240
      · obtain ⟨a, ha, had, hah, haj⟩ := plan_has_level (W64.ReplayStep.path (W64.ReplayStep.variantOf i))
          (l - 1) (by omega) (by omega)
        have hnode_eq : node (W64.ReplayStep.groupId i) a.h a.j = ((4194304 + i.val / 4) / 2 ^ l) ^^^ 1 := by
          rw [hah, haj]
          have hxi : i.val < 16777216 := i.isLt
          have hpath : (W64.ReplayStep.path (W64.ReplayStep.variantOf i)).val = i.val / 8 % 32 := by
            simp only [W64.ReplayStep.path, W64.ReplayStep.variantOf]; omega
          rw [hpath]; unfold node width sibling W64.ReplayStep.groupId
          have hcases : l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 := by omega
          rcases hcases with rfl | rfl | rfl | rfl <;> (simp only [nat_xor_one]; split <;> split <;> omega)
        have h := hnew a ha had (by rwa [hnode_eq])
        rwa [hnode_eq] at h
    obtain ⟨h1, hm1, h240_1⟩ := one_mem
    obtain ⟨h', hm', h240'⟩ := ih u (j + 1) (by omega) c h1 hm1 (prev ++ [i]) h240_1 more
    exact ⟨h', hm', by simpa [entries, List.append_assoc, i] using h240'⟩

end CommitGolfCandidate.W64C7.OpenRun
