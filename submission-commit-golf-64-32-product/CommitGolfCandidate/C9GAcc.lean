import CommitGolfCandidate.C9GLay
import CommitGolfCandidate.C9Term

/-! # C9 Phase C: `HonestAccepted` for the frozen checker

The corrected builder's honest check input satisfies every hypothesis of the forward checker run
`gcheck` (records and stream encode the honest heap, split-codec length, stream ends at the
frontier, commitment is the honest root), so the frozen check image reaches its accepting halt;
with `C9.checkTerminates` and the official observation this is `C8.HonestAccepted`. -/

namespace CommitGolfCandidate.C9
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec CommitGolfCandidate
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open CommitGolfCandidate.C7 CommitGolfCandidate.ShortTree CommitGolfCandidate.C2.T CommitGolfCandidate.C2.T.Rows

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! ### The context of an input with at least one position -/

theorem c4Group_eq (a : Index) : C8.c4Group a = 256 + a.val / 2 ^ 16 := by
  unfold C8.c4Group
  generalize a.val = v
  have hL : (LENGTH : Nat) = 16777216 := rfl
  have h16 : (2 : Nat) ^ 16 = 65536 := by norm_num
  rw [hL, h16]
  omega

theorem sortedGroups_mem (P : Positions) (x : Nat) : x ∈ C8.sortedGroups P ↔ x ∈ C8.grpO P := by
  have e : C8.sortedGroups P = (P.sort (· ≤ ·)).map C8.c4Group := by
    unfold C8.sortedGroups
    rw [← ordP_map P, List.map_map]
  rw [e, List.mem_map]
  unfold C8.grpO
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
    refine ⟨j, Finset.mem_range.mpr (by rwa [Finset.length_sort] at hj), ?_⟩
    rw [c4Group_eq]
    unfold C8.posO C8.sortedO
    rw [List.getD_eq_getElem _ _ hj]
  · rintro ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    have hj' : j < (P.sort (· ≤ ·)).length := by rwa [Finset.length_sort]
    refine ⟨(P.sort (· ≤ ·))[j], List.getElem_mem hj', ?_⟩
    rw [c4Group_eq]
    unfold C8.posO C8.sortedO
    rw [List.getD_eq_getElem _ _ hj']

theorem flList_FL (input : CheckInput) (hK : 1 ≤ input.positions.card) :
    flList (grpSet input) = FL input.positions :=
  C8.flL_eq input.positions hK _ (sortedGroups_mem input.positions)

theorem ctx_cnt (input : CheckInput) (hK : 1 ≤ input.positions.card) :
    C6.cntP (grpSet input) 510 = (FL input.positions).length := by
  rw [← flPre_length]
  exact congrArg List.length (flList_FL input hK)

theorem ctx_fl (input : CheckInput) (hK : 1 ≤ input.positions.card) (i : Nat) :
    (ctxOf input).fl i = (FL input.positions).getD i 0 := by
  show (flList (grpSet input)).getD i 0 = _
  rw [flList_FL input hK]

theorem cnt16_FL (input : CheckInput) (hK : 1 ≤ input.positions.card) :
    cnt16 (grpSet input) 510 = ((FL input.positions).filter (fun n => decide (256 ≤ n))).length := by
  show ((flList (grpSet input)).filter (fun n => decide (256 ≤ n))).length = _
  rw [flList_FL input hK]

theorem FL_range (input : CheckInput) (hK : 1 ≤ input.positions.card) {n : Nat} (hn : n ∈ FL input.positions) :
    2 ≤ n ∧ n < 512 := by
  rw [← flList_FL input hK] at hn
  unfold flList at hn
  obtain ⟨-, -, hr⟩ := C6.fsOrder_spec
  exact hr n (List.mem_of_mem_take (List.mem_filter.mp hn).1)

theorem frOff_FL (input : CheckInput) (hK : 1 ≤ input.positions.card) :
    ∀ i, i ≤ (FL input.positions).length → frOff (ctxOf input) i = (((FL input.positions).map frW).take i).sum
  | 0, _ => by simp [frOff]
  | i + 1, hi => by
    rw [frOff, frOff_FL input hK i (by omega), ctx_fl input hK, List.getD_eq_getElem _ _ (by omega),
      List.sum_take_succ _ _ (by simp; omega), List.getElem_map]

theorem frOff_all (input : CheckInput) (hK : 1 ≤ input.positions.card) :
    frOff (ctxOf input) (C6.cntP (grpSet input) 510) = ((FL input.positions).map frW).sum := by
  rw [ctx_cnt input hK, frOff_FL input hK _ le_rfl, List.take_of_length_le (by simp)]

theorem frOff_le (c : Ctx) : ∀ i, frOff c i ≤ 46 * i
  | 0 => by simp [frOff]
  | i + 1 => by
    rw [frOff]
    have := frOff_le c i
    have := frW_le (c.fl i)
    omega

theorem frW_cap (n : Nat) : frW n = C8.capWidth n - 192 := by
  unfold frW C8.capWidth; split <;> rfl

theorem posOf_ord (input : CheckInput) {j : Nat} (hj : j < (ordP input.positions).length) :
    posOf input j = ((ordP input.positions)[j]'hj).val := by
  have h1 : (sortedPos input)[j]? = some ((ordP input.positions)[j]'hj).val := by
    rw [show sortedPos input = (ordP input.positions).map Subtype.val from (ordP_map _).symm,
      List.getElem?_map, List.getElem?_eq_getElem hj]
    try rfl
  have h2 := posOf_eq input (by rwa [ordP_length] at hj)
  rw [h1] at h2
  exact (Option.some.inj h2).symm

/-! ### Width and leaf facts -/

theorem sib_range {p l : Nat} (hp : p < LENGTH) (h3 : l < 16) :
    2 ^ (24 - l) ≤ ((LENGTH + p) / 2 ^ l) ^^^ 1 ∧ ((LENGTH + p) / 2 ^ l) ^^^ 1 < 2 ^ (25 - l) := by
  have hL : (LENGTH : Nat) = 16777216 := rfl
  rw [hL] at hp ⊢
  have e1 : 2 ^ (24 - l) * 2 ^ l = 16777216 := by rw [← pow_add, show 24 - l + l = 24 by omega]; norm_num
  have e2 : 2 ^ (25 - l) * 2 ^ l = 33554432 := by rw [← pow_add, show 25 - l + l = 25 by omega]; norm_num
  have lo : 2 ^ (24 - l) ≤ (16777216 + p) / 2 ^ l :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [e1]; omega)
  have hi : (16777216 + p) / 2 ^ l < 2 ^ (25 - l) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [e2]; omega)
  have ev1 : 2 ^ (24 - l) % 2 = 0 := by
    rw [show 24 - l = (23 - l) + 1 by omega, pow_succ]; simp
  have ev2 : 2 ^ (25 - l) % 2 = 0 := by
    rw [show 25 - l = (24 - l) + 1 by omega, pow_succ]; simp
  rcases Nat.mod_two_eq_zero_or_one ((16777216 + p) / 2 ^ l) with h | h
  · rw [xor1_even h]
    generalize (16777216 + p) / 2 ^ l = x at lo hi h ⊢
    generalize 2 ^ (24 - l) = A at lo ev1 ⊢
    generalize 2 ^ (25 - l) = B at hi ev2 ⊢
    omega
  · rw [xor1_odd h]
    generalize (16777216 + p) / 2 ^ l = x at lo hi h ⊢
    generalize 2 ^ (24 - l) = A at lo ev1 ⊢
    generalize 2 ^ (25 - l) = B at hi ev2 ⊢
    omega

theorem salt_word (s : BitVec 128) (i : Fin 2) :
    BitVec.ofNat 64 ((s.setWidth 256).toNat / 2 ^ (64 * i.val) % 2 ^ 64) = saltWords s i := by
  apply BitVec.eq_of_toNat_eq
  have hs := s.isLt
  rw [BitVec.toNat_ofNat, Nat.mod_mod, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans hs (by norm_num))]
  unfold saltWords
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

/-! ### `HRec` for an input carrying the honest proof -/

set_option maxHeartbeats 2000000 in
theorem hrec_of (oracle : Oracle) (input : CheckInput) (heap : Nat → Digest) (salts : OpenedSalts input.positions)
    (hpf : input.proof = C8.c4Proof heap input.positions salts) (hK : 1 ≤ input.positions.card)
    (hlt : ∀ node, 1 ≤ node → node < 16777216 → (heap node).toNat < 2 ^ nW node)
    (hleaf : ∀ x : {i // i ∈ input.positions}, c3pLeafDigest oracle.compression oracle.permutation x.val
      (saltWords (salts x)) (entryWords (input.values x)) = heap (LENGTH + x.val.val)) :
    HRec oracle heap (ctxOf input) (bval (bBits (hF heap input.positions salts)))
      (bwOf input.positions.card (C6.cntP (grpSet input) 510)) (memoryView (st0 input)) := by
  have hK0 : input.positions.card ≠ 0 := by omega
  have hb := card_le input
  have hF128 := FL_le input.positions
  have hcnt := ctx_cnt input hK
  have hoK : (ordP input.positions).length = input.positions.card := ordP_length _
  have hpos : ∀ j (hj : j < (ordP input.positions).length), (ctxOf input).pos j = ((ordP input.positions)[j]'hj).val :=
    fun j hj => posOf_ord input hj
  have hKc : (ctxOf input).K = input.positions.card := rfl
  have hfo := frOff_le (ctxOf input) (C6.cntP (grpSet input) 510)
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ⟨?_, fun l h2 h3 => ?_⟩, ?_, ?_, ?_, fun i hi => ?_, ?_, ?_⟩
  · -- leaf
    have hj' : j < (ordP input.positions).length := by rw [hoK]; exact hj
    have hs : (fun i : Fin 2 => memoryView (st0 input) (PRFw + 52 * j + i.val)) =
        saltWords (salts ((ordP input.positions)[j]'hj')) := by
      funext i
      have hi := i.isLt
      rw [show PRFw + 52 * j + i.val = PRFw + 52 * j + (0 + i.val) by rw [Nat.zero_add],
        hrec_field input heap salts hpf hK0 hj' (pf_get0 _ _ _) (by simp)
          (by show i.val < 128 / 64; omega) (by omega)]
      exact salt_word _ i
    rw [hpos j hj', ctx_vals input hj, hs]
    exact hleaf _
  · -- level-0 sibling
    have hj' : j < (ordP input.positions).length := by rw [hoK]; exact hj
    rw [hpos j hj']
    refine W4_of_nat _ _ _ fun k hk => ?_
    have hf := pf_get heap ((ordP input.positions)[j]'hj').val (salts ((ordP input.positions)[j]'hj'))
      (l := 0) (by norm_num)
    rw [pow_zero, Nat.div_one] at hf
    rw [show PRFw + 52 * j + 2 + k = PRFw + 52 * j + (2 + k) by omega,
      hrec_field input heap salts hpf hK0 hj' hf (pf_aoff1 _ _ _)
        (by show k < C8.levelWidth 0 / 64; rw [show C8.levelWidth 0 / 64 = 4 by decide]; exact hk) (by omega)]
  · -- level-1 sibling
    have hj' : j < (ordP input.positions).length := by rw [hoK]; exact hj
    rw [hpos j hj']
    refine W4_of_nat _ _ _ fun k hk => ?_
    have hf := pf_get heap ((ordP input.positions)[j]'hj').val (salts ((ordP input.positions)[j]'hj'))
      (l := 1) (by norm_num)
    rw [show PRFw + 52 * j + 6 + k = PRFw + 52 * j + (6 + k) by omega,
      hrec_field input heap salts hpf hK0 hj' hf (pf_aoff2 _ _ _)
        (by show k < C8.levelWidth 1 / 64; rw [show C8.levelWidth 1 / 64 = 4 by decide]; exact hk) (by omega)]
  · -- levels 2–15
    have hj' : j < (ordP input.positions).length := by rw [hoK]; exact hj
    rw [hpos j hj']
    have hx := ((ordP input.positions)[j]'hj').val.isLt
    obtain ⟨lo, hi⟩ := sib_range hx h3
    rw [hrec_top input heap salts hj' h2 h3]
    have hw := lw_ge h2 h3
    refine sib3_of _ _ _ _ hw.1 hw.2 ?_ fun k hk => ?_
    · have h25 : 2 ^ (25 - l) ≤ 2 ^ 23 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := hlt _ (le_trans Nat.one_le_two_pow lo) (by omega)
      rwa [nW_level h2 h3 lo hi] at this
    · rw [show PRFw + 52 * j + (10 + 3 * (l - 2)) + k = PRFw + 52 * j + (10 + 3 * (l - 2) + k) by omega]
      exact hrec_field input heap salts hpf hK0 hj' (pf_get _ _ _ h3) (pf_aoff _ _ _ h2 h3)
        (by show k < C8.levelWidth l / 64; rw [lw_div h2 h3]; exact hk) (by omega)
  · -- the stream
    unfold bwOf
    rw [hcnt]
    exact hsm input heap salts hpf hK0
  · show PRFw + 52 * input.positions.card ≤ bwOf _ _
    unfold bwOf; omega
  · show bwOf _ _ + 610 * input.positions.card / 64 + 1 < 2 ^ 33
    unfold bwOf PRFw; rw [hcnt]; omega
  · -- frontier fields
    have hi' : i < (FL input.positions).length := by rw [← hcnt]; exact hi
    have hfl : (ctxOf input).fl i = (FL input.positions)[i]'hi' := by
      rw [ctx_fl input hK, List.getD_eq_getElem _ _ hi']
    rw [hKc, hfl, frOff_FL input hK i (by omega), hfr_top input heap salts hi', frW_cap]
    have hr := FL_range input hK (List.getElem_mem hi')
    refine sib3_of _ _ _ _ (by unfold C8.capWidth; split <;> omega) (by unfold C8.capWidth; split <;> omega) ?_
      fun k hk => hfr_word input heap salts hpf hK0 hi' hk
    have := hlt ((FL input.positions)[i]'hi') (by omega) (by omega)
    rwa [nW_cap hr.1 hr.2] at this
  · show PRFw + 52 * input.positions.card + 3 * C6.cntP (grpSet input) 510 ≤ bwOf _ _
    unfold bwOf; omega
  · show bwOf _ _ + (610 * input.positions.card + frOff (ctxOf input) (C6.cntP (grpSet input) 510)) / 64 + 1 < 2 ^ 33
    unfold bwOf PRFw; rw [hcnt] at hfo ⊢; omega

theorem hlen_of (input : CheckInput) (heap : Nat → Digest) (salts : OpenedSalts input.positions)
    (hpf : input.proof = C8.c4Proof heap input.positions salts) (hK : 1 ≤ input.positions.card) :
    input.proof.length =
      splitLen input.positions.card (C6.cntP (grpSet input) 510) (cnt16 (grpSet input) 510) := by
  rw [hpf, c4Proof_hF heap _ salts (by omega), List.length_append, bitsToBytes_length, bitsToBytes_length,
    aBits_hF_len, bBits_hF_len, ctx_cnt input hK, cnt16_FL input hK]
  have := frW_sum (FL input.positions)
  unfold splitLen
  omega

theorem hSB_of (input : CheckInput) (heap : Nat → Digest) (salts : OpenedSalts input.positions)
    (hK : 1 ≤ input.positions.card) :
    bval (bBits (hF heap input.positions salts)) <
      2 ^ (610 * input.positions.card + frOff (ctxOf input) (C6.cntP (grpSet input) 510)) := by
  have h := bval_lt (bBits (hF heap input.positions salts))
  rwa [bBits_hF_len, ← frOff_all input hK] at h

/-! ### The honest view -/

/-- The honest leaf-digest tape. -/
abbrev hTape (oracle : Oracle) (message : Message) (tape : CompleteSaltTape) : DigestTape :=
  c3pFullLeafDigests oracle.compression (BiPermutation.equiv Block oracle.permutation) message tape

theorem hleaf_honest (oracle : Oracle) (message : Message) (P : Positions) (tape : CompleteSaltTape)
    (x : {i // i ∈ (C8.honestCheckInput oracle message P tape).positions}) :
    c3pLeafDigest oracle.compression oracle.permutation x.val (saltWords (tape x.val))
      (entryWords ((C8.honestCheckInput oracle message P tape).values x)) =
    C8.gradedHeap oracle.compression (hTape oracle message tape) (LENGTH + x.val.val) := by
  rw [C8.gradedHeap_leaf]
  rfl

theorem honest_proof (oracle : Oracle) (message : Message) (P : Positions) (tape : CompleteSaltTape) :
    (C8.honestCheckInput oracle message P tape).proof =
      C8.c4Proof (C8.gradedHeap oracle.compression (hTape oracle message tape))
        (C8.honestCheckInput oracle message P tape).positions (fun x => tape x.val) := rfl

/-- **The frozen checker accepts the honest view, forward.** -/
theorem honest_go (oracle : Oracle) (message : Message) (P : Positions) (tape : CompleteSaltTape) :
    Go oracle (st0 (C8.honestCheckInput oracle message P tape), []) (Acc img) := by
  by_cases hK : P.card = 0
  · refine gcheck_zero oracle _ hK ?_
    rw [honest_proof, c4Proof_zero _ _ _ (show (C8.honestCheckInput oracle message P tape).positions.card = 0 from hK)]
    rfl
  · have hK1 : 1 ≤ (C8.honestCheckInput oracle message P tape).positions.card := by
      show 1 ≤ P.card; omega
    exact gcheck oracle (hTape oracle message tape) (C8.honestCheckInput oracle message P tape) hK1
      (hrec_of oracle (C8.honestCheckInput oracle message P tape)
        (C8.gradedHeap oracle.compression (hTape oracle message tape)) (fun x => tape x.val)
        (honest_proof oracle message P tape) hK1 (fun _ h1 h2 => gH_lt _ _ h1 h2)
        (fun x => hleaf_honest oracle message P tape x))
      (hlen_of (C8.honestCheckInput oracle message P tape)
        (C8.gradedHeap oracle.compression (hTape oracle message tape)) (fun x => tape x.val)
        (honest_proof oracle message P tape) hK1)
      (hSB_of (C8.honestCheckInput oracle message P tape)
        (C8.gradedHeap oracle.compression (hTape oracle message tape)) (fun x => tape x.val) hK1) rfl

/-- The honest proof fits the official proof buffer. -/
theorem honest_len (oracle : Oracle) (message : Message) (P : Positions) (tape : CompleteSaltTape) :
    (C8.honestCheckInput oracle message P tape).proof.length ≤ 8388615680 := by
  by_cases hK : P.card = 0
  · rw [honest_proof, c4Proof_zero _ _ _ (show (C8.honestCheckInput oracle message P tape).positions.card = 0 from hK)]
    simp
  · have hK1 : 1 ≤ (C8.honestCheckInput oracle message P tape).positions.card := by
      show 1 ≤ P.card; omega
    rw [hlen_of (C8.honestCheckInput oracle message P tape)
      (C8.gradedHeap oracle.compression (hTape oracle message tape)) (fun x => tape x.val)
      (honest_proof oracle message P tape) hK1, ctx_cnt _ hK1]
    have hb := card_le (C8.honestCheckInput oracle message P tape)
    have hf := FL_le (C8.honestCheckInput oracle message P tape).positions
    unfold splitLen
    omega

/-- **Premise 4, `HonestAccepted`, for the frozen check image**: on the corrected builder's honest
view, for every oracle, message, position set and salt tape, the official check observation exits
with `success`. -/
theorem honestAccepted : C8.HonestAccepted Artifact.submission := by
  intro oracle message P tape
  have hv : (C8.honestCheckInput oracle message P tape).proof.length ≤ Artifact.submission.sizes.proof := by
    rw [C8.osizes]
    exact honest_len oracle message P tape
  have hT := checkTerminates oracle (C8.honestCheckInput oracle message P tape)
  rw [observation_eq oracle _ hv] at hT ⊢
  exact success_of_go oracle _ _ (honest_go oracle message P tape) hT

end CommitGolfCandidate.C9
