import CommitGolfCandidate.Check.DecodeStages

/-! Complete Phases 1–3 parser specification (`check_parse_spec`, words `0..206` → `207`)
for Design Beta-Clean (`3`-radix proof format with 4-ary cap). -/

namespace CommitGolfCandidate
open CommitGolf CommitGolf.Riscv CommitGolf.ArtifactEncoding RiscvZkvm.Rv64 OracleComp

/-! ### Initial State Input Buffer Lemmas -/

theorem ck_attach_sort_map_val (positions : Positions) :
    (positions.attach.sort (fun i j => i.1 ≤ j.1)).map Subtype.val = positions.sort (· ≤ ·) := by
  have hnd1 : ((positions.attach.sort (fun i j => i.1 ≤ j.1)).map Subtype.val).Nodup :=
    (Finset.sort_nodup positions.attach _).map Subtype.val_injective
  have hnd2 : (positions.sort (· ≤ ·)).Nodup := Finset.sort_nodup positions _
  have hperm : ((positions.attach.sort (fun i j => i.1 ≤ j.1)).map Subtype.val).Perm (positions.sort (· ≤ ·)) := by
    rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
    intro x
    simp only [List.mem_map, Finset.mem_sort, Finset.mem_attach, true_and, Subtype.exists, exists_prop, exists_eq_right]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (List.pairwise_map.mpr (Finset.pairwise_sort positions.attach _))
    (Finset.pairwise_sort positions _)

theorem ck_sorted_active_pairwise_lt (positions : Positions) :
    ((positions.attach.sort (fun i j => i.1 ≤ j.1)).map fun i => i.1.val).Pairwise (· < ·) := by
  have hle : ((positions.attach.sort (fun i j => i.1 ≤ j.1)).map fun i => i.1.val).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr (Finset.pairwise_sort positions.attach _)
  have hnd : ((positions.attach.sort (fun i j => i.1 ≤ j.1)).map fun i => i.1.val).Nodup :=
    (Finset.sort_nodup positions.attach _).map (fun a b h => Subtype.ext (Fin.ext h))
  exact List.Pairwise.imp (fun h => lt_of_le_of_ne h.1 h.2) (hle.and hnd)

theorem ck_initial_root (input : CheckInput) (_hplen : input.proof.length ≤ submission.sizes.proof) :
    readBuffer (submission.initialState .check input) CHECK_ROOT_BASE 32 = input.commitment := by
  have hM := ck_mem_eq
  have hbytes : ∀ j < 32, (submission.initialState .check input).getByte (BitVec.ofNat 64 (CHECK_ROOT_BASE + j)) =
      input.commitment.extractLsb' (8 * (0 + j)) 8 := by
    intro j hj
    rw [initial_input_byte submission .check input _ (by unfold CHECK_ROOT_BASE; omega)]
    unfold inputByte Submission.inputBuffers fixedBuffer
    have hcl : submission.layout.commitment = CHECK_ROOT_BASE := rfl
    have hdb : (DIGEST_BITS + 7) / 8 = 32 := rfl
    simp only [hcl, hdb, List.find?_cons, show (CHECK_ROOT_BASE ≤ CHECK_ROOT_BASE + j ∧ CHECK_ROOT_BASE + j < CHECK_ROOT_BASE + 32) by omega,
      and_self, decide_true, Nat.add_sub_cancel_left, Nat.zero_add]
  have hrb := read_serialized_slice (submission.initialState .check input) input.commitment CHECK_ROOT_BASE 0 32 hbytes
  rw [hrb]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', Nat.mul_zero, Nat.shiftRight_zero, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt input.commitment.isLt

theorem ck_initial_index (input : CheckInput) (i : Nat)
    (hi : i < (input.positions.attach.sort (fun a b => a.1 ≤ b.1)).length) :
    (submission.initialState .check input).getMem (BitVec.ofNat 64 (CHECK_IDX_BASE + 8 * i)) =
      BitVec.ofNat 64 ((input.positions.attach.sort (fun a b => a.1 ≤ b.1))[i].1.val) := by
  have hM := ck_mem_eq; have hL := ck_len_eq
  have hlen : (input.positions.sort (· ≤ ·)).length = input.positions.card := Finset.length_sort _
  have hcard : input.positions.card ≤ LENGTH := by simpa [Index] using Finset.card_le_univ input.positions
  have hi_card : i < input.positions.card := by simpa using hi
  have hlen_a : (input.positions.attach.sort (fun a b => a.1 ≤ b.1)).length = input.positions.card := by simp
  have hmap := ck_attach_sort_map_val input.positions
  have hidx_eq : (input.positions.sort (· ≤ ·))[i]'(by omega) = (input.positions.attach.sort (fun a b => a.1 ≤ b.1))[i].1 := by
    have h1 := congrArg (fun l => l[i]?) hmap
    rw [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, List.getElem?_eq_getElem (by omega)] at h1
    exact (Option.some.inj h1).symm
  rw [initial_input_word submission .check input _ (by unfold CHECK_IDX_BASE; omega)]
  have hbytes : ∀ j < 8, inputByte submission .check input (CHECK_IDX_BASE + 8 * i + j) =
      BitVec.ofNat 8 (((input.positions.attach.sort (fun a b => a.1 ≤ b.1))[i].1.val) / 2 ^ (8 * j)) := by
    intro j hj
    unfold inputByte Submission.inputBuffers fixedBuffer positionsBuffer
    have hcl : submission.layout.commitment = CHECK_ROOT_BASE := rfl
    have hil : submission.layout.indices = CHECK_IDX_BASE := rfl
    have hdb : (DIGEST_BITS + 7) / 8 = 32 := rfl
    have hnot_c : ¬ (CHECK_ROOT_BASE ≤ CHECK_IDX_BASE + 8 * i + j ∧ CHECK_IDX_BASE + 8 * i + j < CHECK_ROOT_BASE + 32) := by
      unfold CHECK_ROOT_BASE CHECK_IDX_BASE; omega
    have hin_i : CHECK_IDX_BASE ≤ CHECK_IDX_BASE + 8 * i + j ∧ CHECK_IDX_BASE + 8 * i + j < CHECK_IDX_BASE + 8 * (input.positions.sort (· ≤ ·)).length := by
      unfold CHECK_IDX_BASE; omega
    simp only [hcl, hil, hdb, List.find?_cons, decide_eq_false hnot_c, decide_eq_true hin_i,
      show CHECK_IDX_BASE + 8 * i + j - CHECK_IDX_BASE = 8 * i + j by omega,
      show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega,
      List.getElem?_eq_getElem (by omega : i < (input.positions.sort (· ≤ ·)).length), hidx_eq]
  have hsum_eq : ∑ j ∈ Finset.range 8, (inputByte submission .check input (CHECK_IDX_BASE + 8 * i + j)).toNat * 2 ^ (8 * j) =
      (input.positions.attach.sort (fun a b => a.1 ≤ b.1))[i].1.val := by
    have hv_lt : ((input.positions.attach.sort (fun a b => a.1 ≤ b.1))[i].1.val) < 2 ^ 64 :=
      lt_trans (input.positions.attach.sort (fun a b => a.1 ≤ b.1))[i].1.isLt (by omega)
    have h1 : ∑ j ∈ Finset.range 8, (inputByte submission .check input (CHECK_IDX_BASE + 8 * i + j)).toNat * 2 ^ (8 * j) =
        ∑ j ∈ Finset.range 8, (((input.positions.attach.sort (fun a b => a.1 ≤ b.1))[i].1.val) / 2 ^ (8 * j) % 256) * 2 ^ (8 * j) := by
      apply Finset.sum_congr rfl; intro j hj
      rw [hbytes j (Finset.mem_range.mp hj), BitVec.toNat_ofNat]
    rw [h1]
    have hbase : ∀ (v n : Nat), (∑ j ∈ Finset.range n, (v / 2 ^ (8 * j) % 256) * 2 ^ (8 * j)) = v % 2 ^ (8 * n) := by
      intro v n
      induction n with
      | zero => simp [Nat.mod_one]
      | succ n ihn =>
        rw [Finset.sum_range_succ, ihn, Nat.mul_succ, Nat.pow_add, Nat.mod_mul]
        have h258 : 2 ^ 8 = 256 := rfl
        rw [h258]; ring
    rw [hbase, Nat.mod_eq_of_lt hv_lt]
  rw [hsum_eq]

theorem ck_initial_value_word (input : CheckInput) (i : Nat)
    (hi : i < (input.positions.attach.sort (fun a b => a.1 ≤ b.1)).length)
    (w : Nat) (hw : w < 32) :
    (submission.initialState .check input).getMem (BitVec.ofNat 64 (CHECK_VAL_BASE + 256 * i + 8 * w)) =
      wordOfEntry (input.values ((input.positions.attach.sort (fun a b => a.1 ≤ b.1))[i])) w := by
  have hM := ck_mem_eq; have hL := ck_len_eq
  have hcard : input.positions.card ≤ LENGTH := by simpa [Index] using Finset.card_le_univ input.positions
  have hi_card : i < input.positions.card := by simpa using hi
  have hlen_i : (input.positions.sort (· ≤ ·)).length = input.positions.card := Finset.length_sort _
  have hlen_a : (input.positions.attach.sort (fun a b => a.1 ≤ b.1)).length = input.positions.card := by simp
  have hbytes : ∀ j < 8, (submission.initialState .check input).getByte (BitVec.ofNat 64 (CHECK_VAL_BASE + 256 * i + 8 * w + j)) =
      (input.values ((input.positions.attach.sort (fun a b => a.1 ≤ b.1))[i])).extractLsb' (8 * (8 * w + j)) 8 := by
    intro j hj
    rw [initial_input_byte submission .check input _ (by unfold CHECK_VAL_BASE; omega)]
    unfold inputByte Submission.inputBuffers fixedBuffer positionsBuffer valuesBuffer
    have hcl : submission.layout.commitment = CHECK_ROOT_BASE := rfl
    have hil : submission.layout.indices = CHECK_IDX_BASE := rfl
    have hvl : submission.layout.values = CHECK_VAL_BASE := rfl
    have hdb : (DIGEST_BITS + 7) / 8 = 32 := rfl
    have hls : LEAF_SIZE / 8 = 256 := rfl
    have hnot_c : ¬ (CHECK_ROOT_BASE ≤ CHECK_VAL_BASE + 256 * i + 8 * w + j ∧ CHECK_VAL_BASE + 256 * i + 8 * w + j < CHECK_ROOT_BASE + 32) := by
      unfold CHECK_ROOT_BASE CHECK_VAL_BASE; omega
    have hnot_i : ¬ (CHECK_IDX_BASE ≤ CHECK_VAL_BASE + 256 * i + 8 * w + j ∧ CHECK_VAL_BASE + 256 * i + 8 * w + j < CHECK_IDX_BASE + 8 * (input.positions.sort (· ≤ ·)).length) := by
      unfold CHECK_IDX_BASE CHECK_VAL_BASE; omega
    have hin_v : CHECK_VAL_BASE ≤ CHECK_VAL_BASE + 256 * i + 8 * w + j ∧ CHECK_VAL_BASE + 256 * i + 8 * w + j < CHECK_VAL_BASE + 256 * (input.positions.attach.sort (fun a b => a.1 ≤ b.1)).length := by
      unfold CHECK_VAL_BASE; omega
    simp only [hcl, hil, hvl, hdb, hls, List.find?_cons, decide_eq_false hnot_c, decide_eq_false hnot_i, decide_eq_true hin_v,
      show CHECK_VAL_BASE + 256 * i + 8 * w + j - CHECK_VAL_BASE = 256 * i + (8 * w + j) by omega,
      show (256 * i + (8 * w + j)) / 256 = i by omega,
      show (256 * i + (8 * w + j)) % 256 = 8 * w + j by omega,
      List.getElem?_eq_getElem hi]
  have hrb := read_serialized_slice (submission.initialState .check input)
    (input.values ((input.positions.attach.sort (fun a b => a.1 ≤ b.1))[i])) (CHECK_VAL_BASE + 256 * i + 8 * w) (8 * w) 8 hbytes
  have hword_rb : readBuffer (submission.initialState .check input) (CHECK_VAL_BASE + 256 * i + 8 * w) 8 =
      (submission.initialState .check input).getMem (BitVec.ofNat 64 (CHECK_VAL_BASE + 256 * i + 8 * w)) := by
    unfold readBuffer
    rw [initial_input_word submission .check input _ (by unfold CHECK_VAL_BASE; omega)]
    congr 1; apply Finset.sum_congr rfl; intro j hj
    rw [initial_input_byte submission .check input _ (by have := Finset.mem_range.mp hj; unfold CHECK_VAL_BASE; omega)]
  rw [← hword_rb, hrb]
  unfold wordOfEntry
  rw [show 8 * (8 * w) = 64 * w by omega]

theorem ck_initial_proof_byte (input : CheckInput) (hplen : input.proof.length ≤ submission.sizes.proof)
    (j : Nat) (hj : j < input.proof.length) :
    (submission.initialState .check input).getByte (BitVec.ofNat 64 (CHECK_PROOF_BASE + j)) = input.proof[j] := by
  have hM := ck_mem_eq; have hL := ck_len_eq
  have hps : submission.sizes.proof = 48 * LENGTH := rfl
  have hcard : input.positions.card ≤ LENGTH := by simpa [Index] using Finset.card_le_univ input.positions
  have hlen_i : (input.positions.sort (· ≤ ·)).length = input.positions.card := Finset.length_sort _
  have hlen_a : (input.positions.attach.sort (fun a b => a.1 ≤ b.1)).length = input.positions.card := by simp
  rw [initial_input_byte submission .check input _ (by unfold CHECK_PROOF_BASE; omega)]
  unfold inputByte Submission.inputBuffers fixedBuffer positionsBuffer valuesBuffer
  have hcl : submission.layout.commitment = CHECK_ROOT_BASE := rfl
  have hil : submission.layout.indices = CHECK_IDX_BASE := rfl
  have hvl : submission.layout.values = CHECK_VAL_BASE := rfl
  have hpl : submission.layout.proof = CHECK_PROOF_BASE := rfl
  have hdb : (DIGEST_BITS + 7) / 8 = 32 := rfl
  have hls : LEAF_SIZE / 8 = 256 := rfl
  have hnot_c : ¬ (CHECK_ROOT_BASE ≤ CHECK_PROOF_BASE + j ∧ CHECK_PROOF_BASE + j < CHECK_ROOT_BASE + 32) := by
    unfold CHECK_ROOT_BASE CHECK_PROOF_BASE; omega
  have hnot_i : ¬ (CHECK_IDX_BASE ≤ CHECK_PROOF_BASE + j ∧ CHECK_PROOF_BASE + j < CHECK_IDX_BASE + 8 * (input.positions.sort (· ≤ ·)).length) := by
    unfold CHECK_IDX_BASE CHECK_PROOF_BASE; omega
  have hnot_v : ¬ (CHECK_VAL_BASE ≤ CHECK_PROOF_BASE + j ∧ CHECK_PROOF_BASE + j < CHECK_VAL_BASE + 256 * (input.positions.attach.sort (fun a b => a.1 ≤ b.1)).length) := by
    unfold CHECK_VAL_BASE CHECK_PROOF_BASE; omega
  have hin_p : CHECK_PROOF_BASE ≤ CHECK_PROOF_BASE + j ∧ CHECK_PROOF_BASE + j < CHECK_PROOF_BASE + input.proof.length := by
    unfold CHECK_PROOF_BASE; omega
  simp only [hcl, hil, hvl, hpl, hdb, hls, List.find?_cons, decide_eq_false hnot_c, decide_eq_false hnot_i, decide_eq_false hnot_v, decide_eq_true hin_p,
    Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj, Option.getD_some]

private theorem ck_disj_not_mem (xs ys : List Reg) (h : xs.all (fun r => !ys.contains r) = true)
    (r : Reg) (hr : r ∈ xs) : r ∉ ys := by
  intro hy
  have h1 := List.all_eq_true.mp h r hr
  have h2 : ys.contains r = true := List.elem_eq_true_of_mem hy
  rw [h2] at h1; cases h1

theorem ck_reach_congr {B c : Nat} {s : MachineState} {comp comp' : OracleComp World Bool}
    (h : comp' = comp) (hh : CheckReach B s comp c) : CheckReach B s comp' c := h ▸ hh

theorem ck_d1_proof_byte (input : CheckInput) (hplen : input.proof.length ≤ submission.sizes.proof)
    (s : MachineState)
    (hin : ∀ a, a < 2 ^ 64 → a < SCRATCH_IO →
      s.getMem (BitVec.ofNat 64 a) = (submission.initialState .check input).getMem (BitVec.ofNat 64 a))
    (j : Nat) (hj : j < input.proof.length) :
    s.getByte (BitVec.ofNat 64 (CHECK_PROOF_BASE + j)) = input.proof[j] := by
  have hps : submission.sizes.proof = 48 * LENGTH := rfl
  have hL := ck_len_eq
  exact (ck_getByte_of_getMem_eq s _ _ (hin _ (by unfold CHECK_PROOF_BASE; omega)
    (by unfold CHECK_PROOF_BASE SCRATCH_IO; omega))).trans (ck_initial_proof_byte input hplen j hj)

theorem ck_d1_getElem_app_right {α : Type} (l1 l2 : List α) (k s : Nat) (hk : l1.length = k)
    (h1 : k + s < (l1 ++ l2).length) (h2 : s < l2.length) : (l1 ++ l2)[k + s] = l2[s] := by
  subst hk; rw [List.getElem_append_right (by omega)]; simp only [Nat.add_sub_cancel_left]

private theorem ck_parse_step_budget (k ml0 ml5 ml6 mh S b : Nat)
    (hk : k ≤ 16777216) (hml : ml0 + ml5 + ml6 < 16777216) (hmh : mh < 64) (hS : S ≤ 33554432) :
    6 + (1 + (6 + (7 * k + (4 + (23 * S + 14 * 16 + 5137 +
      (49 + (12 + (6 + (14 * k + 5 + (5 + (14 * ((ml0 + ml5 + ml6) + ml5 / 15) + 5 +
        (7 + (181 * (ml0 + ml5 + ml6) + 1 +
          (144 * (ml0 / 9) + 12 * (ml0 % 9) + 19 +
            (277 * (ml5 / 15) + 12 * (ml5 % 15) + 23 +
              (170 * (ml6 / 10) + 12 * (ml6 % 10) + 21 + (6 + (200 * mh + 1 + b))))))))))))))))))
      ≤ 5000000000 + b := by
  have h1 : 144 * (ml0 / 9) + 12 * (ml0 % 9) ≤ 16 * ml0 + 108 := by
    have := Nat.div_add_mod ml0 9; have := Nat.mod_lt ml0 (by decide : 0 < 9); omega
  have h2 : 277 * (ml5 / 15) + 12 * (ml5 % 15) ≤ 19 * ml5 + 180 := by
    have := Nat.div_add_mod ml5 15; have := Nat.mod_lt ml5 (by decide : 0 < 15); omega
  have h3 : 170 * (ml6 / 10) + 12 * (ml6 % 10) ≤ 17 * ml6 + 120 := by
    have := Nat.div_add_mod ml6 10; have := Nat.mod_lt ml6 (by decide : 0 < 10); omega
  have h4 : ml5 / 15 ≤ ml5 := Nat.div_le_self ml5 15
  linarith

private theorem ck_getD_six_parts (a1 a2 b1 b2 c1 c2 : List Nat) (n0 n5 s : Nat)
    (h0 : (a1 ++ a2).length = n0) (h5 : (b1 ++ b2).length = n5) :
    (a1 ++ a2 ++ b1 ++ b2 ++ c1 ++ c2).getD s 0 =
      if s < n0 then (a1 ++ a2).getD s 0
      else if s < n0 + n5 then (b1 ++ b2).getD (s - n0) 0
      else (c1 ++ c2).getD (s - (n0 + n5)) 0 := by
  have hassoc : a1 ++ a2 ++ b1 ++ b2 ++ c1 ++ c2 = (a1 ++ a2) ++ ((b1 ++ b2) ++ (c1 ++ c2)) := by
    simp [List.append_assoc]
  rw [hassoc]
  by_cases hs0 : s < n0
  · simp only [hs0, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : s < (a1 ++ a2).length)]
  · simp only [hs0, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : (a1 ++ a2).length ≤ s), h0]
    by_cases hs5 : s < n0 + n5
    · simp only [hs5, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : s - n0 < (b1 ++ b2).length)]
    · simp only [hs5, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega : (b1 ++ b2).length ≤ s - n0), h5,
        show s - n0 - n5 = s - (n0 + n5) by omega]

/-- Helper slice accessor: `(p.drop off).take len` at index `j < len`. -/
private theorem ck_slice_get {α : Type} (p : List α) (off len j : Nat) (h : off + len ≤ p.length) (hj : j < len) :
    ((p.drop off).take len)[j]'(by simp; omega) = p[off + j]'(by omega) := by
  simp only [List.getElem_take, List.getElem_drop]

private theorem ck_drop_drop {α : Type} (p : List α) (a b : Nat) :
    (p.drop a).drop b = p.drop (a + b) := by
  rw [List.drop_drop, Nat.add_comm]

private theorem ck_take_drop_len {α : Type} (l : List α) (off len : Nat) (h : off + len ≤ l.length) :
    ((l.drop off).take len).length = len := by
  simp only [List.length_take, List.length_drop]; omega

private theorem ck_getByte_eq_of_lt (s1 s2 : MachineState) (bound a : Nat)
    (hmem : ∀ x, x < 2 ^ 64 → x < bound → s1.getMem (BitVec.ofNat 64 x) = s2.getMem (BitVec.ofNat 64 x))
    (hbd : bound < 2 ^ 64) (ha : a < bound) :
    s1.getByte (BitVec.ofNat 64 a) = s2.getByte (BitVec.ofNat 64 a) :=
  ck_getByte_of_getMem_eq s1 s2 a (hmem _ (by have := Nat.div_mul_le_self a 8; omega)
    (by have := Nat.div_mul_le_self a 8; omega))

private theorem ck_getByte_eq_of_ge (s1 s2 : MachineState) (lo hi a : Nat)
    (hmem : ∀ x, x < 2 ^ 64 → lo ≤ x → x < hi → s1.getMem (BitVec.ofNat 64 x) = s2.getMem (BitVec.ofNat 64 x))
    (hlo8 : lo % 8 = 0) (hhi64 : hi < 2 ^ 64) (h1 : lo ≤ a) (h2 : a < hi) :
    s1.getByte (BitVec.ofNat 64 a) = s2.getByte (BitVec.ofNat 64 a) :=
  ck_getByte_of_getMem_eq s1 s2 a (hmem _ (by have := Nat.div_mul_le_self a 8; omega)
    (by omega) (by have := Nat.div_mul_le_self a 8; omega))

private theorem ck_le_add6 (a b c d e f g : Nat) : a ≤ a + b + c + d + e + f + g := by omega

private theorem ck_sib_low_al (s : Nat) : (SCRATCH_SIB_LOW + 32 * s) % 8 = 0 := by
  unfold SCRATCH_SIB_LOW; omega

private def ckDecode3bComp (k ml0 ml5 ml6 : Nat) (proof : Proof) (bits3 : List Nat)
    (f : List Nat → OracleComp World Bool) : OracleComp World Bool :=
  let ml := ml0 + ml5 + ml6
  let q0 := ml0 / 9; let r0 := ml0 % 9
  let q5 := ml5 / 15; let r5 := ml5 % 15
  let q6 := ml6 / 10; let r6 := ml6 % 10
  let offC21 := 14 * k + 28 * ml
  let offT21 := offC21 + 5 * q0
  let offC67 := offT21 + r0
  let offT67 := offC67 + 11 * q5
  let offC47 := offT67 + r5
  let offT47 := offC47 + 7 * q6
  match (List.range q0).mapM fun ch => decodeBase21 9 (bytesToNatLE ((((proof.drop offC21).take (5 * q0)).drop (5 * ch)).take 5)) with
  | none => pure false
  | some d21 =>
    match ((proof.drop offT21).take r0).mapM (decodeTailDigit 21) with
    | none => pure false
    | some tl21 =>
      match (List.range q5).mapM fun ch => decodeBase67 15 (bytesToNatLE ((((proof.drop offC67).take (11 * q5)).drop (11 * ch)).take 11) + (bits3.drop ml).getD ch 0 * 2 ^ 88) with
      | none => pure false
      | some d67 =>
        match ((proof.drop offT67).take r5).mapM (decodeTailDigit 67) with
        | none => pure false
        | some tl67 =>
          match (List.range q6).mapM fun ch => decodeBase47 10 (bytesToNatLE ((((proof.drop offC47).take (7 * q6)).drop (7 * ch)).take 7)) with
          | none => pure false
          | some d47 =>
            match ((proof.drop offT47).take r6).mapM (decodeTailDigit 47) with
            | none => pure false
            | some tl47 => f (d21.flatten ++ tl21 ++ d67.flatten ++ tl67 ++ d47.flatten ++ tl47)

private def ckDecode3aComp (k ml0 ml5 ml6 mh : Nat) (proof : Proof)
    (f : List Nat → List Nat → OracleComp World Bool) : OracleComp World Bool :=
  let ml := ml0 + ml5 + ml6
  let q0 := ml0 / 9; let r0 := ml0 % 9
  let q5 := ml5 / 15; let r5 := ml5 % 15
  let q6 := ml6 / 10; let r6 := ml6 % 10
  let offB5 := 14 * k + 28 * ml + 5 * q0 + r0 + 11 * q5 + r5 + 7 * q6 + r6
  let offB3 := offB5 + (5 * k + 7) / 8
  if proof.length ≠ expectedProofLen k ml0 ml5 ml6 mh then pure false
  else match unpack5 ((proof.drop offB5).take ((5 * k + 7) / 8)) k with
       | none => pure false
       | some salt5 =>
         match unpack3 ((proof.drop offB3).take ((3 * (ml + q5) + 7) / 8)) (ml + q5) with
         | none => pure false
         | some bits3 => f salt5 bits3

/-! ### Phase 3 Part A: Length Check + `u5` + `u3` + `low28` (`613..737` → `738`) -/

set_option maxHeartbeats 800000 in
private theorem ck_parse_phase3a {b c : Nat}
    (k ml0 ml5 ml6 mh : Nat) (proof : Proof)
    (hk_pos : 1 ≤ k) (hk_le : k ≤ LENGTH)
    (hml_lt : ml0 + ml5 + ml6 < LENGTH) (hmh_lt : mh < 64)
    (hplen_le : proof.length ≤ submission.sizes.proof)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 613))
    (hx8 : state.getReg .x8 = BitVec.ofNat 64 ml0)
    (hx23 : state.getReg .x23 = BitVec.ofNat 64 proof.length)
    (hx25 : state.getReg .x25 = BitVec.ofNat 64 CHECK_PROOF_BASE)
    (hx27 : state.getReg .x27 = BitVec.ofNat 64 k)
    (hx28 : state.getReg .x28 = BitVec.ofNat 64 (ml0 + ml5))
    (hx29 : state.getReg .x29 = BitVec.ofNat 64 (ml0 + ml5 + ml6))
    (hx31 : state.getReg .x31 = BitVec.ofNat 64 mh)
    (hproof : ∀ j (hj : j < proof.length), state.getByte (BitVec.ofNat 64 (CHECK_PROOF_BASE + j)) = proof[j])
    {f : List Nat → List Nat → OracleComp World Bool}
    (hcont :
      let ml := ml0 + ml5 + ml6
      let q0 := ml0 / 9; let r0 := ml0 % 9
      let q5 := ml5 / 15; let r5 := ml5 % 15
      let q6 := ml6 / 10; let r6 := ml6 % 10
      let offLow28 := 14 * k
      let offC21 := offLow28 + 28 * ml
      let offB5 := offC21 + 5 * q0 + r0 + 11 * q5 + r5 + 7 * q6 + r6
      let offB3 := offB5 + (5 * k + 7) / 8
      let offCap := offB3 + (3 * (ml + q5) + 7) / 8
      proof.length = expectedProofLen k ml0 ml5 ml6 mh →
      ∀ salt5 bits3,
      unpack5 ((proof.drop offB5).take ((5 * k + 7) / 8)) k = some salt5 →
      unpack3 ((proof.drop offB3).take ((3 * (ml + q5) + 7) / 8)) (ml + q5) = some bits3 →
      (hs5_len : salt5.length = k) → (∀ v ∈ salt5, v < 32) →
      (hb3_len : bits3.length = ml + q5) → (∀ v ∈ bits3, v < 8) →
      ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 738) →
      s'.getReg .x1 = BitVec.ofNat 64 SCRATCH_IO →
      s'.getReg .x21 = BitVec.ofNat 64 (CHECK_PROOF_BASE + offC21) →
      s'.getReg .x22 = BitVec.ofNat 64 (CHECK_PROOF_BASE + offCap) →
      s'.getReg .x23 = BitVec.ofNat 64 (SCRATCH_5BIT + k) →
      s'.getReg .x28 = BitVec.ofNat 64 SCRATCH_SIB_LOW →
      s'.getReg .x29 = BitVec.ofNat 64 ml →
      s'.getReg .x30 = BitVec.ofNat 64 q5 →
      s'.getReg .x31 = BitVec.ofNat 64 mh →
      (∀ r, r ∈ [.x18, .x19, .x24, .x25, .x26, .x27] → s'.getReg r = state.getReg r) →
      s'.getMem (BitVec.ofNat 64 SCRATCH_IO) = BitVec.ofNat 64 ml0 →
      s'.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8)) = BitVec.ofNat 64 (ml0 + ml5) →
      (∀ i (hi : i < k), s'.getByte (BitVec.ofNat 64 (SCRATCH_5BIT + i)) = BitVec.ofNat 8 (salt5[i]'(by omega))) →
      (∀ c' (hc' : c' < q5), s'.getByte (BitVec.ofNat 64 (SCRATCH_5BIT + k + ml + c')) = BitVec.ofNat 8 ((bits3.drop ml)[c']'(by simp [hb3_len]; omega))) →
      (∀ s (hs : s < ml),
        readBuffer s' (SCRATCH_SIB_LOW + 32 * s) 32 =
          BitVec.ofNat 256 (bytesToNatLE ((((proof.drop offLow28).take (28 * ml)).drop (28 * s)).take 28) +
            (bits3.take ml)[s]'(by simp [hb3_len]; omega) * 2 ^ 224)) →
      (∀ a, a < 2 ^ 64 → a < SCRATCH_IO → s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      CheckReach b s' (f salt5 bits3) c) :
    let ml := ml0 + ml5 + ml6
    let q5 := ml5 / 15
    CheckReach (49 + (12 + (6 + (14 * k + 5 + (5 + (14 * (ml + q5) + 5 + (7 + (181 * ml + 1 + b)))))))) state
      (ckDecode3aComp k ml0 ml5 ml6 mh proof f) c := by
  have hM := ck_mem_eq; have hL := ck_len_eq
  have hps : submission.sizes.proof = 48 * LENGTH := rfl
  have hIO : SCRATCH_IO = 0x400000000 := rfl
  have hSL : SCRATCH_SIB_LOW = 0x440000000 := rfl
  have hS5 : SCRATCH_5BIT = 0x460000000 := rfl
  have hPB : CHECK_PROOF_BASE = 10066333728 := rfl
  unfold ckDecode3aComp; dsimp only
  set ml := ml0 + ml5 + ml6
  set q0 := ml0 / 9; set r0 := ml0 % 9
  set q5 := ml5 / 15; set r5 := ml5 % 15
  set q6 := ml6 / 10; set r6 := ml6 % 10
  set offLow28 := 14 * k
  set offC21 := offLow28 + 28 * ml
  set offB5 := offC21 + 5 * q0 + r0 + 11 * q5 + r5 + 7 * q6 + r6
  set offB3 := offB5 + (5 * k + 7) / 8
  set offCap := offB3 + (3 * (ml + q5) + 7) / 8
  apply ck_parse_len_check k ml0 ml5 ml6 mh proof.length hk_pos hk_le hml_lt hmh_lt hplen_le
    state hpc hx8 hx23 hx27 hx28 hx29 hx31
  intro hlen_eq s659 h659_pc h659_x1 h659_x7 h659_x14 h659_x15 h659_x30 h659_reg h659_io0 h659_io8 h659_mem
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk_pos
  have hml_def : ml = ml0 + ml5 + ml6 := rfl
  have hq5_le : q5 ≤ ml5 := Nat.div_le_self ml5 15
  have hlen_exact : proof.length = offCap + 32 * mh := by
    rw [hlen_eq]; unfold expectedProofLen; simp only [hk0, ↓reduceIte]
    dsimp only [offCap, offB3, offB5, offC21, offLow28, q0, r0, q5, r5, q6, r6, ml]; ring
  have hle_cap_len : offCap ≤ proof.length := by rw [hlen_exact]; exact Nat.le_add_right _ _
  have hb3_le : offB3 + (3 * (ml + q5) + 7) / 8 ≤ proof.length := hle_cap_len
  have hb5_le : offB5 + (5 * k + 7) / 8 ≤ proof.length := le_trans (Nat.le_add_right _ _) hle_cap_len
  have hle_c21_b5 : offC21 ≤ offB5 := ck_le_add6 offC21 (5 * q0) r0 (11 * q5) r5 (7 * q6) r6
  have hl28_le : offLow28 + 28 * ml ≤ proof.length :=
    le_trans hle_c21_b5 (le_trans (Nat.le_add_right _ _) hb5_le)
  have hpb_io : CHECK_PROOF_BASE + proof.length < SCRATCH_IO := by linarith only [hplen_le, hps, hL, hPB, hIO]
  have hpb_mem : CHECK_PROOF_BASE + proof.length ≤ MEMORY_BYTES := by linarith only [hpb_io, hIO, hM]
  set low28Raw := (proof.drop offLow28).take (28 * ml)
  set bits5Raw := (proof.drop offB5).take ((5 * k + 7) / 8)
  set bits3Raw := (proof.drop offB3).take ((3 * (ml + q5) + 7) / 8)
  have hl28_len : low28Raw.length = 28 * ml := ck_take_drop_len proof offLow28 (28 * ml) hl28_le
  have hb5_len : bits5Raw.length = (5 * k + 7) / 8 := ck_take_drop_len proof offB5 ((5 * k + 7) / 8) hb5_le
  have hb3_len : bits3Raw.length = (3 * (ml + q5) + 7) / 8 := ck_take_drop_len proof offB3 ((3 * (ml + q5) + 7) / 8) hb3_le
  have h659_x25 : s659.getReg .x25 = BitVec.ofNat 64 CHECK_PROOF_BASE := (h659_reg .x25 (by decide)).trans hx25
  have h659_x27 : s659.getReg .x27 = BitVec.ofNat 64 k := (h659_reg .x27 (by decide)).trans hx27
  have h659_x29 : s659.getReg .x29 = BitVec.ofNat 64 ml := (h659_reg .x29 (by decide)).trans hx29
  have h659_x31 : s659.getReg .x31 = BitVec.ofNat 64 mh := (h659_reg .x31 (by decide)).trans hx31
  -- 659..670 then 671..676
  let s671 := ckb_659_670.foldl execInstrBr s659
  let s677 := ckb_671_676.foldl execInstrBr s671
  have h671_pc : s671.pc = BitVec.ofNat 64 (0x1000 + 4 * 671) := by
    rw [pc_foldl_linear ckb_659_670 s659 (by decide), h659_pc, ← BitVec.ofNat_add]; rfl
  have h677_pc : s677.pc = BitVec.ofNat 64 (0x1000 + 4 * 677) := by
    rw [pc_foldl_linear ckb_671_676 s671 (by decide), h671_pc, ← BitVec.ofNat_add]; rfl
  have h677_mem : ∀ a, s677.getMem a = s659.getMem a := fun a =>
    (foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_671_676 s671 a (by decide) (by simp)).trans
      (foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_659_670 s659 a (by decide) (by simp))
  have h671_reg : ∀ r, r ∉ [.x6, .x9, .x21, .x22, .x23] → s671.getReg r = s659.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved ckb_659_670 s659 r
      (reg_not_in_block ckb_659_670 [.x6, .x9, .x21, .x22, .x23] (by decide) r hr)
  have h677_reg : ∀ r, r ∉ [.x6, .x9, .x10, .x11, .x13, .x20, .x21, .x22, .x23] → s677.getReg r = s659.getReg r := fun r hr =>
    (foldl_execInstrBr_getReg_preserved ckb_671_676 s671 r
      (reg_not_in_block ckb_671_676 [.x10, .x11, .x13, .x20, .x23] (by decide) r (fun hm => hr (ck_mem_subset _ _ (by decide) hm)))).trans
      (h671_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm)))
  have h671_x9 : s671.getReg .x9 = BitVec.ofNat 64 (CHECK_PROOF_BASE + offLow28) := by
    simp only [s671, ckb_659_670, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, h659_x25, h659_x27,
      show signExtend12 0xe#12 = BitVec.ofNat 64 14 by decide, BitVec.zero_add, ck_ofNat_mul, ck_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by dsimp only [offLow28]; ring)
  have h671_x21 : s671.getReg .x21 = BitVec.ofNat 64 (CHECK_PROOF_BASE + offC21) := by
    simp only [s671, ckb_659_670, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, h659_x25, h659_x27, h659_x29,
      show signExtend12 0xe#12 = BitVec.ofNat 64 14 by decide, show signExtend12 0x1c#12 = BitVec.ofNat 64 28 by decide,
      BitVec.zero_add, ck_ofNat_mul, ck_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by dsimp only [offC21, offLow28]; ring)
  have h671_x22 : s671.getReg .x22 = BitVec.ofNat 64 (CHECK_PROOF_BASE + offB5) := by
    simp only [s671, ckb_659_670, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, h659_x25, h659_x27, h659_x29, h659_x7, h659_x14, h659_x15,
      show signExtend12 0xe#12 = BitVec.ofNat 64 14 by decide, show signExtend12 0x1c#12 = BitVec.ofNat 64 28 by decide,
      BitVec.zero_add, ck_ofNat_mul, ck_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by dsimp only [offB5, offC21, offLow28, q0, r0, q5, r5, q6, r6]; ring)
  have h671_x23 : s671.getReg .x23 = BitVec.ofNat 64 0x1180 := by
    simp only [s671, ckb_659_670, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
  have h677_x9 : s677.getReg .x9 = BitVec.ofNat 64 (CHECK_PROOF_BASE + offLow28) :=
    (foldl_execInstrBr_getReg_preserved ckb_671_676 s671 .x9 (reg_not_in_block ckb_671_676 [.x10, .x11, .x13, .x20, .x23] (by decide) .x9 (by decide))).trans h671_x9
  have h677_x21 : s677.getReg .x21 = BitVec.ofNat 64 (CHECK_PROOF_BASE + offC21) :=
    (foldl_execInstrBr_getReg_preserved ckb_671_676 s671 .x21 (reg_not_in_block ckb_671_676 [.x10, .x11, .x13, .x20, .x23] (by decide) .x21 (by decide))).trans h671_x21
  have h677_x22 : s677.getReg .x22 = BitVec.ofNat 64 (CHECK_PROOF_BASE + offB5) :=
    (foldl_execInstrBr_getReg_preserved ckb_671_676 s671 .x22 (reg_not_in_block ckb_671_676 [.x10, .x11, .x13, .x20, .x23] (by decide) .x22 (by decide))).trans h671_x22
  have h677_x23 : s677.getReg .x23 = BitVec.ofNat 64 SCRATCH_5BIT := by
    simp only [s677, ckb_671_676, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, h671_x23]; decide
  have h677_x10 : s677.getReg .x10 = BitVec.ofNat 64 0 := by
    simp only [s677, ckb_671_676, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, show signExtend12 0x0#12 = 0 by decide]; rfl
  have h677_x11 : s677.getReg .x11 = BitVec.ofNat 64 0 := by
    simp only [s677, ckb_671_676, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, show signExtend12 0x0#12 = 0 by decide]; rfl
  have h677_x20 : s677.getReg .x20 = BitVec.ofNat 64 0 := by
    simp only [s677, ckb_671_676, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, show signExtend12 0x0#12 = 0 by decide]; rfl
  have h677_x13 : s677.getReg .x13 = 5#64 := by
    simp only [s677, ckb_671_676, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, show signExtend12 0x5#12 = 5#64 by decide, BitVec.zero_add]
  have h677_in : ∀ a, a < 2 ^ 64 → a < SCRATCH_IO → s677.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a) :=
    fun a ha hlt => (h677_mem _).trans (h659_mem a ha hlt)
  apply checkReach_linear ckb_659_670 ckbm_659_670 (by decide) (by decide) s659 h659_pc
    (fun i hi => by simp only [ckb_659_670, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
  apply checkReach_linear ckb_671_676 ckbm_671_676 (by decide) (by decide) s671 h671_pc
    (fun i hi => by simp only [ckb_671_676, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
  let fU5 : List Nat → OracleComp World Bool := fun salt5 =>
    match unpack3 bits3Raw (ml + q5) with | none => pure false | some bits3 => f salt5 bits3
  refine ck_reach_congr (by unfold unpack5; simp only [List.drop_zero, List.nil_append, fU5]; rfl)
    (ck_u5_loop (f := fU5) (CHECK_PROOF_BASE + offB5) bits5Raw k
      (by linarith only [hk_le, hL])
      (by linarith only [hb5_len, hb5_le, hpb_mem])
      (by linarith only [hb5_len, hb5_le, hpb_io, hIO, hS5])
      0 k (Nat.zero_add _) [] rfl (fun _ h => by simp at h) 0 0 0 (by decide) (by decide) (Nat.zero_le _)
      (by simp [hb5_len]) s677 h677_pc h677_x10 h677_x11 ((h677_reg .x27 (by decide)).trans h659_x27)
      h677_x13 h677_x20 (by simpa using h677_x22) h677_x23
      (fun j hj => by
        rw [ck_getByte_eq_of_lt s677 state SCRATCH_IO _ h677_in (by decide) (by linarith only [hj, hb5_len, hb5_le, hpb_io]),
          Nat.add_assoc, hproof _ (by linarith only [hj, hb5_len, hb5_le])]
        exact (ck_slice_get proof offB5 _ j hb5_le (hb5_len ▸ hj)).symm)
      (fun _ hj => absurd hj (Nat.not_lt_zero _)) ?_)
  intro salt5 hunp5 hs5_lt hs5_len s692 h692_pc h692_x22 h692_x23 h692_x20 h692_reg h692_5b h692_mem
  simp only [List.nil_append] at hs5_lt hs5_len h692_5b ⊢
  dsimp only [fU5]
  -- 692..696
  let s697 := ckb_692_696.foldl execInstrBr s692
  have h697_pc : s697.pc = BitVec.ofNat 64 (0x1000 + 4 * 697) := by
    rw [pc_foldl_linear ckb_692_696 s692 (by decide), h692_pc, ← BitVec.ofNat_add]; rfl
  have h697_mem : ∀ a, s697.getMem a = s692.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_692_696 s692 a (by decide) (by simp)
  have h697_reg : ∀ r, r ∉ [.x10, .x11, .x12, .x13] → s697.getReg r = s692.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved ckb_692_696 s692 r
      (reg_not_in_block ckb_692_696 [.x10, .x11, .x12, .x13] (by decide) r hr)
  have h692_x27 : s692.getReg .x27 = BitVec.ofNat 64 k := (h692_reg .x27 (by decide)).trans ((h677_reg .x27 (by decide)).trans h659_x27)
  have h692_x29 : s692.getReg .x29 = BitVec.ofNat 64 ml := (h692_reg .x29 (by decide)).trans ((h677_reg .x29 (by decide)).trans h659_x29)
  have h692_x30 : s692.getReg .x30 = BitVec.ofNat 64 q5 := (h692_reg .x30 (by decide)).trans ((h677_reg .x30 (by decide)).trans h659_x30)
  have h697_x12 : s697.getReg .x12 = BitVec.ofNat 64 (k + (ml + q5)) := by
    simp only [s697, ckb_692_696, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, h692_x27, h692_x29, h692_x30, ck_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by ring)
  have h697_x10 : s697.getReg .x10 = BitVec.ofNat 64 0 := by
    simp only [s697, ckb_692_696, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, show signExtend12 0x0#12 = 0 by decide]; rfl
  have h697_x11 : s697.getReg .x11 = BitVec.ofNat 64 0 := by
    simp only [s697, ckb_692_696, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, show signExtend12 0x0#12 = 0 by decide]; rfl
  have h697_x13 : s697.getReg .x13 = 3#64 := by
    simp only [s697, ckb_692_696, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, show signExtend12 0x3#12 = 3#64 by decide, BitVec.zero_add]
  have h697_x22 : s697.getReg .x22 = BitVec.ofNat 64 (CHECK_PROOF_BASE + offB3 + 0) := by
    rw [h697_reg .x22 (by decide), h692_x22, hb5_len]
    exact congrArg (BitVec.ofNat 64) (by dsimp only [offB3]; ring)
  have h697_in : ∀ a, a < 2 ^ 64 → a < SCRATCH_IO → s697.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a) :=
    fun a ha hlt => (h697_mem _).trans ((h692_mem a ha (Or.inl (lt_trans hlt (by decide)))).trans (h677_in a ha hlt))
  apply checkReach_linear ckb_692_696 ckbm_692_696 (by decide) (by decide) s692 h692_pc
    (fun i hi => by simp only [ckb_692_696, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
  -- `unpack3` (`697..711` → `712`)
  have hconv3 : (match unpack3 bits3Raw (ml + q5) with | none => pure false | some bits3 => f salt5 bits3) =
      (match unpack3Loop (ml + q5) (bits3Raw.drop 0) 0 0 with
       | none => pure false | some ys => (fun all : List Nat => f salt5 (all.drop k)) (salt5 ++ ys)) := by
    simp only [unpack3, List.drop_zero]
    cases unpack3Loop (ml + q5) bits3Raw 0 0 with
    | none => rfl
    | some ys => simp only [List.drop_left' hs5_len]
  refine ck_reach_congr hconv3
    (ck_u3_loop (f := fun all : List Nat => f salt5 (all.drop k))
      (CHECK_PROOF_BASE + offB3) bits3Raw (k + (ml + q5))
      (by linarith only [hk_le, hml_lt, hml_def, hq5_le])
      (by linarith only [hb3_len, hb3_le, hpb_mem])
      (by linarith only [hb3_len, hb3_le, hpb_io, hIO, hS5])
      k (ml + q5) rfl salt5 hs5_len hs5_lt 0 0 0 (by decide) (by decide) (Nat.zero_le _)
      (by simp [hb3_len]) s697 h697_pc h697_x10 h697_x11 h697_x12 h697_x13
      ((h697_reg .x20 (by decide)).trans h692_x20) h697_x22 ((h697_reg .x23 (by decide)).trans h692_x23)
      (fun j hj => by
        rw [ck_getByte_eq_of_lt s697 state SCRATCH_IO _ h697_in (by decide) (by linarith only [hj, hb3_len, hb3_le, hpb_io]),
          Nat.add_assoc, hproof _ (by linarith only [hj, hb3_len, hb3_le])]
        exact (ck_slice_get proof offB3 _ j hb3_le (hb3_len ▸ hj)).symm)
      (fun j hj => (ck_getByte_of_getMem_eq s697 s692 _ (h697_mem _)).trans (h692_5b j hj)) ?_)
  intro bits3 hunp3 _hall_lt hall_len s712 h712_pc h712_x22 h712_x23 _h712_x20 h712_reg h712_5b h712_mem
  have hdropK : (salt5 ++ bits3).drop k = bits3 := List.drop_left' hs5_len
  simp only [hdropK]
  have hb3l : bits3.length = ml + q5 := by
    have h := hall_len; simp only [List.length_append, hs5_len] at h; linarith only [h]
  have hbits3_lt : ∀ v ∈ bits3, v < 8 := ck_unpack3Loop_vals_lt _ _ _ _ bits3 hunp3
  -- 712..718
  let s719 := ckb_712_718.foldl execInstrBr s712
  have h719_pc : s719.pc = BitVec.ofNat 64 (0x1000 + 4 * 719) := by
    rw [pc_foldl_linear ckb_712_718 s712 (by decide), h712_pc, ← BitVec.ofNat_add]; rfl
  have h719_mem : ∀ a, s719.getMem a = s712.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x0 [] ckb_712_718 s712 a (by decide) (by simp)
  have h719_reg : ∀ r, r ∉ [.x20, .x23, .x28] → s719.getReg r = s712.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved ckb_712_718 s712 r
      (reg_not_in_block ckb_712_718 [.x20, .x23, .x28] (by decide) r hr)
  have h712_x27 : s712.getReg .x27 = BitVec.ofNat 64 k := (h712_reg .x27 (by decide)).trans ((h697_reg .x27 (by decide)).trans h692_x27)
  have h719_x23 : s719.getReg .x23 = BitVec.ofNat 64 (SCRATCH_5BIT + k) := by
    simp only [s719, ckb_712_718, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, h712_x23, h712_x27, ck_ofNat_add]
  have h719_x28 : s719.getReg .x28 = BitVec.ofNat 64 SCRATCH_SIB_LOW := by
    simp only [s719, ckb_712_718, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
  have h719_x20 : s719.getReg .x20 = BitVec.ofNat 64 0 := by
    simp only [s719, ckb_712_718, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, show signExtend12 0x0#12 = 0 by decide]; rfl
  have h719_in : ∀ a, a < 2 ^ 64 → a < SCRATCH_IO → s719.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a) :=
    fun a ha hlt => (h719_mem _).trans ((h712_mem a ha (Or.inl (lt_trans hlt (by decide)))).trans (h697_in a ha hlt))
  apply checkReach_linear ckb_712_718 ckbm_712_718 (by decide) (by decide) s712 h712_pc
    (fun i hi => by simp only [ckb_712_718, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
  -- `low28` (`719..737` → `738`)
  apply ck_low28_loop (CHECK_PROOF_BASE + offLow28) low28Raw (bits3.take ml) ml (SCRATCH_5BIT + k) hml_lt
    (Nat.le_add_right _ _) (by linarith only [hk_le, hml_lt]) hl28_len (by simp [hb3l])
    (fun v hv => lt_trans (hbits3_lt v (List.mem_of_mem_take hv)) (by decide))
    (by linarith only [hl28_le, hpb_io, hIO, hSL]) 0 ml (Nat.zero_add _) s719 h719_pc
    (by rw [Nat.mul_zero, Nat.add_zero, h719_reg .x9 (by decide), h712_reg .x9 (by decide), h697_reg .x9 (by decide), h692_reg .x9 (by decide), h677_x9])
    h719_x20 h719_x23 h719_x28
    (by rw [h719_reg .x29 (by decide), h712_reg .x29 (by decide), h697_reg .x29 (by decide), h692_x29])
    (fun j hj => by
      rw [ck_getByte_eq_of_lt s719 state SCRATCH_IO _ h719_in (by decide) (by linarith only [hj, hl28_len, hl28_le, hpb_io]),
        Nat.add_assoc, hproof _ (by linarith only [hj, hl28_len, hl28_le])]
      exact (ck_slice_get proof offLow28 _ j hl28_le (hl28_len ▸ hj)).symm)
    (fun s hs => by
      rw [ck_getByte_of_getMem_eq s719 s712 _ (h719_mem _), Nat.add_assoc, h712_5b (k + s) (by linarith only [hs]),
        ck_d1_getElem_app_right salt5 bits3 _ s hs5_len _ (by linarith only [hs, hb3l])]
      simp only [List.getElem_take])
    (fun _ hs => absurd hs (Nat.not_lt_zero _))
  intro s738 h738_pc h738_reg h738_low h738_mem
  have h738_s659 : ∀ r, r ∈ [.x1, .x18, .x19, .x24, .x25, .x26, .x27, .x29, .x30, .x31] → s738.getReg r = s659.getReg r := fun r hr =>
    (h738_reg r (ck_disj_not_mem _ _ (by decide) r hr)).trans
    ((h719_reg r (ck_disj_not_mem _ _ (by decide) r hr)).trans
    ((h712_reg r (ck_disj_not_mem _ _ (by decide) r hr)).trans
    ((h697_reg r (ck_disj_not_mem _ _ (by decide) r hr)).trans
    ((h692_reg r (ck_disj_not_mem _ _ (by decide) r hr)).trans
    (h677_reg r (ck_disj_not_mem _ _ (by decide) r hr))))))
  have h738_s659_io : ∀ a, a < 2 ^ 64 → a < SCRATCH_SIB_LOW → s738.getMem (BitVec.ofNat 64 a) = s659.getMem (BitVec.ofNat 64 a) := fun a ha hlt =>
    (h738_mem a ha (Or.inl hlt)).trans ((h719_mem _).trans ((h712_mem a ha (Or.inl (lt_trans hlt (by decide)))).trans
      ((h697_mem _).trans ((h692_mem a ha (Or.inl (lt_trans hlt (by decide)))).trans (h677_mem _)))))
  have h738_s712_5b : ∀ a, a < 2 ^ 64 → SCRATCH_5BIT ≤ a → a < SCRATCH_5BIT + 3 * LENGTH →
      s738.getMem (BitVec.ofNat 64 a) = s712.getMem (BitVec.ofNat 64 a) := fun a ha h1 _ =>
    (h738_mem a ha (Or.inr (le_trans (by decide : SCRATCH_SIB_LOW + 32 * LENGTH ≤ SCRATCH_5BIT) h1))).trans (h719_mem _)
  exact hcont hlen_eq salt5 bits3 (by simpa [unpack5] using hunp5) (by simpa [unpack3] using hunp3)
    hs5_len hs5_lt hb3l hbits3_lt s738 h738_pc
    ((h738_s659 .x1 (by decide)).trans h659_x1)
    ((h738_reg .x21 (by decide)).trans ((h719_reg .x21 (by decide)).trans ((h712_reg .x21 (by decide)).trans ((h697_reg .x21 (by decide)).trans ((h692_reg .x21 (by decide)).trans h677_x21)))))
    (by rw [h738_reg .x22 (by decide), h719_reg .x22 (by decide), h712_x22, hb3_len]; exact congrArg (BitVec.ofNat 64) (Nat.add_assoc _ _ _))
    ((h738_reg .x23 (by decide)).trans h719_x23)
    ((h738_reg .x28 (by decide)).trans h719_x28)
    ((h738_s659 .x29 (by decide)).trans h659_x29)
    ((h738_s659 .x30 (by decide)).trans h659_x30)
    ((h738_s659 .x31 (by decide)).trans h659_x31)
    (fun r hr => (h738_s659 r (ck_mem_subset _ _ (by decide) hr)).trans
      (h659_reg r (ck_disj_not_mem _ _ (by decide) r hr)))
    ((h738_s659_io _ (by decide) (by decide)).trans h659_io0)
    ((h738_s659_io _ (by decide) (by decide)).trans h659_io8)
    (fun i hi => by
      rw [ck_getByte_eq_of_ge s738 s712 SCRATCH_5BIT (SCRATCH_5BIT + 3 * LENGTH) _ h738_s712_5b (by decide) (by decide)
          (Nat.le_add_right _ _) (by linarith only [hi, hk_le, hL]),
        h712_5b i (by linarith only [hi]), List.getElem_append_left (hs5_len.symm ▸ hi)])
    (fun c' hc' => by
      rw [ck_getByte_eq_of_ge s738 s712 SCRATCH_5BIT (SCRATCH_5BIT + 3 * LENGTH) _ h738_s712_5b (by decide) (by decide)
          (by linarith only []) (by linarith only [hc', hk_le, hml_lt, hml_def, hq5_le, hL]),
        show SCRATCH_5BIT + k + ml + c' = SCRATCH_5BIT + (k + (ml + c')) by ring,
        h712_5b (k + (ml + c')) (by linarith only [hc']), ck_d1_getElem_app_right salt5 bits3 _ (ml + c') hs5_len _ (by linarith only [hc', hb3l])]
      simp only [List.getElem_drop])
    h738_low
    (fun a ha hlt => (h738_mem a ha (Or.inl (lt_trans hlt (by decide)))).trans (h719_in a ha hlt))

/-! ### Phase 3 Part B: Three Radix Stages + Cap32 Copy (`738..206` → `207`) -/

set_option maxHeartbeats 800000 in
private theorem ck_parse_phase3b {b c : Nat}
    (k ml0 ml5 ml6 mh : Nat) (proof : Proof) (bits3 : List Nat)
    (hk_pos : 1 ≤ k) (hk_le : k ≤ LENGTH)
    (hml_lt : ml0 + ml5 + ml6 < LENGTH) (hmh_lt : mh < 64)
    (hplen_le : proof.length ≤ submission.sizes.proof)
    (hlen_eq : proof.length = expectedProofLen k ml0 ml5 ml6 mh)
    (hb3_len : bits3.length = (ml0 + ml5 + ml6) + ml5 / 15) (hb3_lt : ∀ v ∈ bits3, v < 8)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 738))
    (hx1 : state.getReg .x1 = BitVec.ofNat 64 SCRATCH_IO)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 (CHECK_PROOF_BASE + 14 * k + 28 * (ml0 + ml5 + ml6)))
    (hx22 : state.getReg .x22 = BitVec.ofNat 64 (CHECK_PROOF_BASE + 14 * k + 28 * (ml0 + ml5 + ml6) +
      (5 * (ml0 / 9) + ml0 % 9) + (11 * (ml5 / 15) + ml5 % 15) + (7 * (ml6 / 10) + ml6 % 10) +
      (5 * k + 7) / 8 + (3 * ((ml0 + ml5 + ml6) + ml5 / 15) + 7) / 8))
    (hx23 : state.getReg .x23 = BitVec.ofNat 64 (SCRATCH_5BIT + k))
    (hx28 : state.getReg .x28 = BitVec.ofNat 64 SCRATCH_SIB_LOW)
    (hx29 : state.getReg .x29 = BitVec.ofNat 64 (ml0 + ml5 + ml6))
    (hx30 : state.getReg .x30 = BitVec.ofNat 64 (ml5 / 15))
    (hx31 : state.getReg .x31 = BitVec.ofNat 64 mh)
    (hio0 : state.getMem (BitVec.ofNat 64 SCRATCH_IO) = BitVec.ofNat 64 ml0)
    (hio8 : state.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8)) = BitVec.ofNat 64 (ml0 + ml5))
    (hproof : ∀ j (hj : j < proof.length), state.getByte (BitVec.ofNat 64 (CHECK_PROOF_BASE + j)) = proof[j])
    (htop3 : ∀ c' (hc' : c' < ml5 / 15),
      state.getByte (BitVec.ofNat 64 (SCRATCH_5BIT + k + (ml0 + ml5 + ml6) + c')) =
        BitVec.ofNat 8 ((bits3.drop (ml0 + ml5 + ml6))[c']'(by simp [hb3_len]; omega)))
    (hlow_init : ∀ s (hs : s < ml0 + ml5 + ml6),
      readBuffer state (SCRATCH_SIB_LOW + 32 * s) 32 =
        BitVec.ofNat 256 (bytesToNatLE ((((proof.drop (14 * k)).take (28 * (ml0 + ml5 + ml6))).drop (28 * s)).take 28) +
          (bits3.take (ml0 + ml5 + ml6))[s]'(by simp [hb3_len]; omega) * 2 ^ 224))
    {f : List Nat → OracleComp World Bool}
    (hcont :
      let ml := ml0 + ml5 + ml6
      let q0 := ml0 / 9; let r0 := ml0 % 9
      let q5 := ml5 / 15; let r5 := ml5 % 15
      let q6 := ml6 / 10; let r6 := ml6 % 10
      let offC21 := 14 * k + 28 * ml
      let offT21 := offC21 + 5 * q0
      let offC67 := offT21 + r0
      let offT67 := offC67 + 11 * q5
      let offC47 := offT67 + r5
      let offT47 := offC47 + 7 * q6
      let offCap := offT47 + r6 + (5 * k + 7) / 8 + (3 * (ml + q5) + 7) / 8
      ∀ d21 tl21 d67 tl67 d47 tl47,
      ((List.range q0).mapM fun ch => decodeBase21 9 (bytesToNatLE ((((proof.drop offC21).take (5 * q0)).drop (5 * ch)).take 5))) = some d21 →
      ((proof.drop offT21).take r0).mapM (decodeTailDigit 21) = some tl21 →
      ((List.range q5).mapM fun ch => decodeBase67 15 (bytesToNatLE ((((proof.drop offC67).take (11 * q5)).drop (11 * ch)).take 11) + (bits3.drop ml).getD ch 0 * 2 ^ 88)) = some d67 →
      ((proof.drop offT67).take r5).mapM (decodeTailDigit 67) = some tl67 →
      ((List.range q6).mapM fun ch => decodeBase47 10 (bytesToNatLE ((((proof.drop offC47).take (7 * q6)).drop (7 * ch)).take 7))) = some d47 →
      ((proof.drop offT47).take r6).mapM (decodeTailDigit 47) = some tl47 →
      ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 207) →
      s'.getReg .x28 = BitVec.ofNat 64 SCRATCH_SIB_LOW →
      s'.getReg .x29 = BitVec.ofNat 64 ml →
      s'.getReg .x30 = BitVec.ofNat 64 SCRATCH_SIB_CAP →
      s'.getReg .x31 = BitVec.ofNat 64 mh →
      (∀ r, r ∈ [.x18, .x19, .x24, .x25, .x26, .x27] → s'.getReg r = state.getReg r) →
      (∀ s (hs : s < ml),
        readBuffer s' (SCRATCH_SIB_LOW + 32 * s) 32 =
          BitVec.ofNat 256 (bytesToNatLE ((((proof.drop (14 * k)).take (28 * ml)).drop (28 * s)).take 28) +
            (bits3.take ml).getD s 0 * 2 ^ 224 +
            (d21.flatten ++ tl21 ++ d67.flatten ++ tl67 ++ d47.flatten ++ tl47).getD s 0 * 2 ^ 227)) →
      (∀ s (hs : s < mh),
        readBuffer s' (SCRATCH_SIB_CAP + 32 * s) 32 =
          BitVec.ofNat 256 (bytesToNatLE (((proof.drop offCap).drop (32 * s)).take 32))) →
      (∀ a, a < 2 ^ 64 → (a < SCRATCH_SIB_LOW ∨ (SCRATCH_5BIT ≤ a ∧ a < SCRATCH_SIB_CAP)) →
        s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      CheckReach b s' (f (d21.flatten ++ tl21 ++ d67.flatten ++ tl67 ++ d47.flatten ++ tl47)) c) :
    let q0 := ml0 / 9; let r0 := ml0 % 9
    let q5 := ml5 / 15; let r5 := ml5 % 15
    let q6 := ml6 / 10; let r6 := ml6 % 10
    CheckReach (144 * q0 + 12 * r0 + 19 + (277 * q5 + 12 * r5 + 23 + (170 * q6 + 12 * r6 + 21 + (6 + (200 * mh + 1 + b))))) state
      (ckDecode3bComp k ml0 ml5 ml6 proof bits3 f) c := by
  have hM := ck_mem_eq; have hL := ck_len_eq
  have hIO : SCRATCH_IO = 0x400000000 := rfl
  have hSL : SCRATCH_SIB_LOW = 0x440000000 := rfl
  have hS5 : SCRATCH_5BIT = 0x460000000 := rfl
  have hSC : SCRATCH_SIB_CAP = 0x470000000 := rfl
  have hPB : CHECK_PROOF_BASE = 10066333728 := rfl
  unfold ckDecode3bComp; dsimp only
  set ml := ml0 + ml5 + ml6
  set q0 := ml0 / 9; set r0 := ml0 % 9
  set q5 := ml5 / 15; set r5 := ml5 % 15
  set q6 := ml6 / 10; set r6 := ml6 % 10
  set offC21 := 14 * k + 28 * ml
  set offT21 := offC21 + 5 * q0
  set offC67 := offT21 + r0
  set offT67 := offC67 + 11 * q5
  set offC47 := offT67 + r5
  set offT47 := offC47 + 7 * q6
  set offCap := offT47 + r6 + (5 * k + 7) / 8 + (3 * (ml + q5) + 7) / 8
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk_pos
  have hml_def : ml = ml0 + ml5 + ml6 := rfl
  have hq5_le : ml5 / 15 ≤ ml5 := Nat.div_le_self ml5 15
  have hoff_t21 : offT21 = offC21 + 5 * (ml0 / 9) := rfl
  have hoff_t67 : offT67 = offC67 + 11 * (ml5 / 15) := rfl
  have hoff_t47 : offT47 = offC47 + 7 * (ml6 / 10) := rfl
  have hlen_exact : proof.length = offCap + 32 * mh := by
    rw [hlen_eq]; unfold expectedProofLen; simp only [hk0, ↓reduceIte]
    dsimp only [offCap, offT47, offC47, offT67, offC67, offT21, offC21, q0, r0, q5, r5, q6, r6, ml]; ring
  have hle_cap_len : offCap ≤ proof.length := by rw [hlen_exact]; exact Nat.le_add_right _ _
  have hle_t47_len : offT47 + ml6 % 10 ≤ proof.length :=
    le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hle_cap_len
  have hle_c47_len : offC47 + 7 * (ml6 / 10) ≤ proof.length := le_trans (Nat.le_add_right _ _) hle_t47_len
  have hle_t67_len : offT67 + ml5 % 15 ≤ proof.length := le_trans (Nat.le_add_right _ _) hle_c47_len
  have hle_c67_len : offC67 + 11 * (ml5 / 15) ≤ proof.length := le_trans (Nat.le_add_right _ _) hle_t67_len
  have hle_t21_len : offT21 + ml0 % 9 ≤ proof.length := le_trans (Nat.le_add_right _ _) hle_c67_len
  have hle_c21_len : offC21 + 5 * (ml0 / 9) ≤ proof.length := le_trans (Nat.le_add_right _ _) hle_t21_len
  have hle_l28_len : 14 * k + 28 * ml ≤ proof.length := le_trans (Nat.le_add_right _ _) hle_c21_len
  set low28Raw := (proof.drop (14 * k)).take (28 * ml)
  set c21Raw := (proof.drop offC21).take (5 * q0)
  set t21Raw := (proof.drop offT21).take r0
  set c67Raw := (proof.drop offC67).take (11 * q5)
  set t67Raw := (proof.drop offT67).take r5
  set c47Raw := (proof.drop offC47).take (7 * q6)
  set t47Raw := (proof.drop offT47).take r6
  set cap32Raw := proof.drop offCap
  set low3 := bits3.take ml
  set top3 := bits3.drop ml
  have hl28_len : low28Raw.length = 28 * ml := ck_take_drop_len proof (14 * k) (28 * ml) hle_l28_len
  have hc21_len : c21Raw.length = 5 * (ml0 / 9) := ck_take_drop_len proof offC21 (5 * (ml0 / 9)) hle_c21_len
  have ht21_len : t21Raw.length = ml0 % 9 := ck_take_drop_len proof offT21 (ml0 % 9) hle_t21_len
  have hc67_len : c67Raw.length = 11 * (ml5 / 15) := ck_take_drop_len proof offC67 (11 * (ml5 / 15)) hle_c67_len
  have ht67_len : t67Raw.length = ml5 % 15 := ck_take_drop_len proof offT67 (ml5 % 15) hle_t67_len
  have hc47_len : c47Raw.length = 7 * (ml6 / 10) := ck_take_drop_len proof offC47 (7 * (ml6 / 10)) hle_c47_len
  have ht47_len : t47Raw.length = ml6 % 10 := ck_take_drop_len proof offT47 (ml6 % 10) hle_t47_len
  have hc32_len : cap32Raw.length = 32 * mh := by
    simp only [cap32Raw, List.length_drop, hlen_exact]; exact Nat.add_sub_cancel_left _ _
  have hlow3_len : low3.length = ml := by simp [low3, hb3_len]
  have htop3_len : top3.length = q5 := by simp [top3, hb3_len]
  have hlow3_lt : ∀ v ∈ low3, v < 8 := fun v hv => hb3_lt v (List.mem_of_mem_take hv)
  have htop3_lt : ∀ v ∈ top3, v < 8 := fun v hv => hb3_lt v (List.mem_of_mem_drop hv)
  have hpb_bd : CHECK_PROOF_BASE + proof.length ≤ SCRATCH_SIB_LOW := by
    have hps : submission.sizes.proof = 48 * LENGTH := rfl
    linarith only [hplen_le, hps, hL, hPB, hSL]
  have hpb_read : ∀ (st : MachineState),
      (∀ a, a < 2 ^ 64 → a < SCRATCH_SIB_LOW → st.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      ∀ j (hj : j < proof.length), st.getByte (BitVec.ofNat 64 (CHECK_PROOF_BASE + j)) = proof[j] := by
    intro st hst j hj
    rw [ck_getByte_eq_of_lt st state SCRATCH_SIB_LOW _ hst (by decide) (by linarith only [hj, hpb_bd])]
    exact hproof j hj
  -- Stage 1: top21 (`738..784` → `785`)
  let f2 : List Nat → OracleComp World Bool := fun t21 =>
    match (List.range q5).mapM fun ch => decodeBase67 15 (bytesToNatLE ((c67Raw.drop (11 * ch)).take 11) + top3.getD ch 0 * 2 ^ 88) with
    | none => pure false
    | some d67 =>
      match t67Raw.mapM (decodeTailDigit 67) with
      | none => pure false
      | some tl67 =>
        match (List.range q6).mapM fun ch => decodeBase47 10 (bytesToNatLE ((c47Raw.drop (7 * ch)).take 7)) with
        | none => pure false
        | some d47 =>
          match t47Raw.mapM (decodeTailDigit 47) with
          | none => pure false
          | some tl47 => f (t21 ++ (d67.flatten ++ tl67) ++ (d47.flatten ++ tl47))
  have hconv1 : (match (List.range q0).mapM fun ch => decodeBase21 9 (bytesToNatLE ((c21Raw.drop (5 * ch)).take 5)) with
    | none => pure false
    | some d21 =>
      match t21Raw.mapM (decodeTailDigit 21) with
      | none => pure false
      | some tl21 =>
        match (List.range q5).mapM fun ch => decodeBase67 15 (bytesToNatLE ((c67Raw.drop (11 * ch)).take 11) + top3.getD ch 0 * 2 ^ 88) with
        | none => pure false
        | some d67 =>
          match t67Raw.mapM (decodeTailDigit 67) with
          | none => pure false
          | some tl67 =>
            match (List.range q6).mapM fun ch => decodeBase47 10 (bytesToNatLE ((c47Raw.drop (7 * ch)).take 7)) with
            | none => pure false
            | some d47 =>
              match t47Raw.mapM (decodeTailDigit 47) with
              | none => pure false
              | some tl47 => f (d21.flatten ++ tl21 ++ d67.flatten ++ tl67 ++ d47.flatten ++ tl47)) =
      (match (List.range q0).mapM fun ch => decodeBase21 9 (bytesToNatLE ((c21Raw.drop (5 * ch)).take 5)) with
      | none => pure false
      | some d21 =>
        match t21Raw.mapM (decodeTailDigit 21) with
        | none => pure false
        | some tl21 => f2 (d21.flatten ++ tl21)) := by
    dsimp only [f2]
    cases (List.range q0).mapM (m := Option) _ <;> try rfl
    cases t21Raw.mapM (m := Option) (decodeTailDigit 21) <;> try rfl
    cases (List.range q5).mapM (m := Option) _ <;> try rfl
    cases t67Raw.mapM (m := Option) (decodeTailDigit 67) <;> try rfl
    cases (List.range q6).mapM (m := Option) _ <;> try rfl
    cases t47Raw.mapM (m := Option) (decodeTailDigit 47) <;> try rfl
    simp only [List.append_assoc]
  rw [hconv1]
  clear hconv1
  apply ck_stage_top21 (f := f2) (CHECK_PROOF_BASE + offC21) c21Raw t21Raw low28Raw low3 ml0 ml (by linarith only [hml_def]) hml_lt
    hc21_len ht21_len hl28_len hlow3_len hlow3_lt
    (by linarith only [hoff_t21, hle_t21_len, hpb_bd])
    state hpc hx1 (by rw [hx21]; exact congrArg (BitVec.ofNat 64) (Nat.add_assoc _ _ _)) hx28 hio0
    (fun j hj => by
      rw [Nat.add_assoc, hproof _ (by linarith only [hj, hc21_len, hle_c21_len])]
      exact (ck_slice_get proof offC21 _ j hle_c21_len (hc21_len ▸ hj)).symm)
    (fun j hj => by
      rw [show CHECK_PROOF_BASE + offC21 + 5 * q0 + j = CHECK_PROOF_BASE + (offT21 + j) by dsimp only [offT21]; ring,
        hproof _ (by linarith only [hj, ht21_len, hle_t21_len])]
      exact (ck_slice_get proof offT21 _ j hle_t21_len (ht21_len ▸ hj)).symm)
    hlow_init
  intro d21 tl21 hd21 htl21 hlen21 s785 h785_pc h785_x8 h785_x21 h785_reg h785_dig h785_rem h785_out
  have h785_pb : ∀ a, a < 2 ^ 64 → a < SCRATCH_SIB_LOW → s785.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a) :=
    fun a ha hlt => h785_out a ha (Or.inl hlt)
  dsimp only [f2]
  -- Stage 2: top67 (`785..878` → `879`)
  let f3 : List Nat → OracleComp World Bool := fun t67 =>
    match (List.range q6).mapM fun ch => decodeBase47 10 (bytesToNatLE ((c47Raw.drop (7 * ch)).take 7)) with
    | none => pure false
    | some d47 =>
      match t47Raw.mapM (decodeTailDigit 47) with
      | none => pure false
      | some tl47 => f ((d21.flatten ++ tl21) ++ t67 ++ (d47.flatten ++ tl47))
  apply ck_stage_top67 (f := f3) (CHECK_PROOF_BASE + offC67) c67Raw t67Raw low28Raw low3 top3
    ml0 ml5 ml (SCRATCH_5BIT + k) (by linarith only [hml_def]) hml_lt (Nat.le_add_right _ _)
    (by linarith only [hk_le, hml_lt, hml_def, hq5_le])
    hc67_len ht67_len hl28_len hlow3_len hlow3_lt htop3_len htop3_lt
    (by linarith only [hoff_t67, hle_t67_len, hpb_bd])
    s785 h785_pc ((h785_reg .x1 (by decide)).trans hx1) h785_x8
    (by rw [h785_x21]; exact congrArg (BitVec.ofNat 64) (by dsimp only [offC67, offT21]; ring))
    ((h785_reg .x23 (by decide)).trans hx23) ((h785_reg .x28 (by decide)).trans hx28)
    ((h785_reg .x29 (by decide)).trans hx29) ((h785_reg .x30 (by decide)).trans hx30)
    ((h785_pb _ (by decide) (by decide)).trans hio8)
    (fun j hj => by
      rw [Nat.add_assoc, hpb_read s785 h785_pb _ (by linarith only [hj, hc67_len, hle_c67_len])]
      exact (ck_slice_get proof offC67 _ j hle_c67_len (hc67_len ▸ hj)).symm)
    (fun j hj => by
      rw [show CHECK_PROOF_BASE + offC67 + 11 * q5 + j = CHECK_PROOF_BASE + (offT67 + j) by dsimp only [offT67]; ring,
        hpb_read s785 h785_pb _ (by linarith only [hj, ht67_len, hle_t67_len])]
      exact (ck_slice_get proof offT67 _ j hle_t67_len (ht67_len ▸ hj)).symm)
    (fun c' hc' => by
      rw [ck_getByte_eq_of_ge s785 state SCRATCH_5BIT (SCRATCH_5BIT + 3 * LENGTH) _
          (fun x hx h1 _ => h785_out x hx (Or.inr (by linarith only [h1, hml_lt, hml_def, hSL, hS5, hL])))
          (by decide) (by decide) (by linarith only []) (by linarith only [hc', hk_le, hml_lt, hml_def, hq5_le, hL])]
      exact htop3 c' hc')
    h785_rem
  intro d67 tl67 hd67 htl67 hlen67 s879 h879_pc h879_x21 h879_reg h879_dig h879_rem h879_out
  have h879_pb : ∀ a, a < 2 ^ 64 → a < SCRATCH_SIB_LOW → s879.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a) :=
    fun a ha hlt => (h879_out a ha (Or.inl (lt_of_lt_of_le hlt (Nat.le_add_right _ _)))).trans (h785_pb a ha hlt)
  dsimp only [f3]
  -- Stage 3: top47 (`879..928` → `187`)
  apply ck_stage_top47 (f := fun t47 => f ((d21.flatten ++ tl21) ++ (d67.flatten ++ tl67) ++ t47))
    (CHECK_PROOF_BASE + offC47) c47Raw t47Raw low28Raw low3 (ml0 + ml5) ml6 ml rfl hml_lt
    hc47_len ht47_len hl28_len hlow3_len hlow3_lt
    (by linarith only [hoff_t47, hle_t47_len, hpb_bd])
    s879 h879_pc ((h879_reg .x1 (by decide)).trans ((h785_reg .x1 (by decide)).trans hx1))
    (by rw [h879_x21]; exact congrArg (BitVec.ofNat 64) (by dsimp only [offC47, offT67]; ring))
    ((h879_reg .x28 (by decide)).trans ((h785_reg .x28 (by decide)).trans hx28))
    ((h879_reg .x29 (by decide)).trans ((h785_reg .x29 (by decide)).trans hx29))
    ((h879_pb _ (by decide) (by decide)).trans hio8)
    (fun j hj => by
      rw [Nat.add_assoc, hpb_read s879 h879_pb _ (by linarith only [hj, hc47_len, hle_c47_len])]
      exact (ck_slice_get proof offC47 _ j hle_c47_len (hc47_len ▸ hj)).symm)
    (fun j hj => by
      rw [show CHECK_PROOF_BASE + offC47 + 7 * q6 + j = CHECK_PROOF_BASE + (offT47 + j) by dsimp only [offT47]; ring,
        hpb_read s879 h879_pb _ (by linarith only [hj, ht47_len, hle_t47_len])]
      exact (ck_slice_get proof offT47 _ j hle_t47_len (ht47_len ▸ hj)).symm)
    h879_rem
  intro d47 tl47 hd47 htl47 _hlen47 s187 h187_pc h187_reg h187_dig h187_out
  have h187_pb : ∀ a, a < 2 ^ 64 → a < SCRATCH_SIB_LOW → s187.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a) :=
    fun a ha hlt => (h187_out a ha (Or.inl (lt_of_lt_of_le hlt (Nat.le_add_right _ _)))).trans (h879_pb a ha hlt)
  -- 187..192
  let s193 := checkBlk_184_189.foldl execInstrBr s187
  have h193_pc : s193.pc = BitVec.ofNat 64 (0x1000 + 4 * 193) := by
    rw [pc_foldl_linear checkBlk_184_189 s187 (by decide), h187_pc, ← BitVec.ofNat_add]; rfl
  have h193_mem : ∀ a, s193.getMem a = s187.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_184_189 s187 a (by decide) (by simp)
  have h193_reg : ∀ r, r ∉ [.x20, .x30] → s193.getReg r = s187.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved checkBlk_184_189 s187 r
      (reg_not_in_block checkBlk_184_189 [.x20, .x30] (by decide) r hr)
  have h193_x30 : s193.getReg .x30 = BitVec.ofNat 64 SCRATCH_SIB_CAP := by
    simp only [s193, checkBlk_184_189, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
  have h193_x20 : s193.getReg .x20 = BitVec.ofNat 64 0 := by
    simp only [s193, checkBlk_184_189, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, show signExtend12 0x000#12 = 0 by decide]; rfl
  have h187_st : ∀ r, r ∈ [.x18, .x19, .x22, .x24, .x25, .x26, .x27, .x28, .x29, .x31] → s187.getReg r = state.getReg r := fun r hr =>
    (h187_reg r (ck_disj_not_mem _ _ (by decide) r hr)).trans
    ((h879_reg r (ck_disj_not_mem _ _ (by decide) r hr)).trans
    (h785_reg r (ck_disj_not_mem _ _ (by decide) r hr)))
  apply checkReach_linear checkBlk_184_189 cbm_184_189 (by decide) (by decide) s187 h187_pc
    (fun i hi => by simp only [checkBlk_184_189, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
  -- `cap32` (`193..206` → `207`)
  apply ck_cap32_loop (CHECK_PROOF_BASE + offCap) cap32Raw mh hmh_lt hc32_len
    (by linarith only [hlen_exact, hpb_bd, hSL, hSC])
    0 mh (Nat.zero_add _) s193 h193_pc h193_x20
    (by rw [h193_reg .x22 (by decide), h187_st .x22 (by decide), hx22]
        exact congrArg (BitVec.ofNat 64) (by dsimp only [offCap, offT47, offC47, offT67, offC67, offT21, offC21, q0, r0, q5, r5, q6, r6, ml]; ring))
    h193_x30 ((h193_reg .x31 (by decide)).trans ((h187_st .x31 (by decide)).trans hx31))
    (fun j hj => by
      rw [Nat.add_assoc, hpb_read s193 (fun a ha hlt => (h193_mem _).trans (h187_pb a ha hlt)) _ (by linarith only [hj, hc32_len, hlen_exact])]
      simp only [cap32Raw, List.getElem_drop])
    (fun _ hs => absurd hs (Nat.not_lt_zero _))
  intro s207 h207_pc h207_reg h207_cap h207_mem
  have h207_st : ∀ r, r ∈ [.x18, .x19, .x24, .x25, .x26, .x27, .x28, .x29, .x31] → s207.getReg r = state.getReg r := fun r hr =>
    (h207_reg r (ck_disj_not_mem _ _ (by decide) r hr)).trans
    ((h193_reg r (ck_disj_not_mem _ _ (by decide) r hr)).trans
    (h187_st r (ck_mem_subset _ _ (by decide) hr)))
  refine ck_reach_congr (by simp only [List.append_assoc])
    (hcont d21 tl21 d67 tl67 d47 tl47 hd21 htl21 hd67 htl67 hd47 htl47 s207 h207_pc
      ((h207_st .x28 (by decide)).trans hx28)
      ((h207_st .x29 (by decide)).trans hx29)
      ((h207_reg .x30 (by decide)).trans h193_x30)
      ((h207_st .x31 (by decide)).trans hx31)
      (fun r hr => h207_st r (ck_mem_subset _ _ (by decide) hr))
      (fun s hs => by
        rw [List.getD_eq_getElem low3 0 (hlow3_len.symm ▸ hs),
          ck_getD_six_parts d21.flatten tl21 d67.flatten tl67 d47.flatten tl47 ml0 ml5 s hlen21 hlen67]
        by_cases hs0 : s < ml0
        · simp only [hs0, ↓reduceIte]
          rw [read_digest_congr s207 s785 _ (ck_sib_low_al s) (fun w hw =>
            (h207_mem _ (by linarith only [hs, hw, hml_lt, hSL, hL]) (Or.inl (by linarith only [hs, hw, hml_lt, hSL, hSC, hL]))).trans ((h193_mem _).trans
              ((h187_out _ (by linarith only [hs, hw, hml_lt, hSL, hL]) (Or.inl (by linarith only [hs0, hw]))).trans
                (h879_out _ (by linarith only [hs, hw, hml_lt, hSL, hL]) (Or.inl (by linarith only [hs0, hw]))))))]
          exact h785_dig s hs0
        · simp only [hs0, ↓reduceIte]
          by_cases hs5 : s < ml0 + ml5
          · simp only [hs5, ↓reduceIte]
            rw [read_digest_congr s207 s879 _ (ck_sib_low_al s) (fun w hw =>
              (h207_mem _ (by linarith only [hs, hw, hml_lt, hSL, hL]) (Or.inl (by linarith only [hs, hw, hml_lt, hSL, hSC, hL]))).trans ((h193_mem _).trans
                (h187_out _ (by linarith only [hs, hw, hml_lt, hSL, hL]) (Or.inl (by linarith only [hs5, hw])))))]
            have h1 := h879_dig (s - ml0) (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hs0) (by linarith only [hs5]))
            have heq : ml0 + (s - ml0) = s := Nat.add_sub_of_le (Nat.le_of_not_lt hs0)
            simpa only [heq] using h1
          · simp only [hs5, ↓reduceIte]
            rw [read_digest_congr s207 s187 _ (ck_sib_low_al s) (fun w hw =>
              (h207_mem _ (by linarith only [hs, hw, hml_lt, hSL, hL]) (Or.inl (by linarith only [hs, hw, hml_lt, hSL, hSC, hL]))).trans (h193_mem _))]
            have h1 := h187_dig (s - (ml0 + ml5)) (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hs5) (by linarith only [hs, hml_def]))
            have heq : ml0 + ml5 + (s - (ml0 + ml5)) = s := Nat.add_sub_of_le (Nat.le_of_not_lt hs5)
            simpa only [heq] using h1)
      h207_cap
      (fun a ha hout =>
        (h207_mem a ha (Or.inl (by rcases hout with h | ⟨_, h⟩; exact lt_trans h (by decide); exact h))).trans
          ((h193_mem _).trans ((h187_out a ha (by rcases hout with h | ⟨h, _⟩; exact Or.inl (by linarith only [h]); exact Or.inr (by linarith only [h, hml_lt, hSL, hS5, hL]))).trans
            ((h879_out a ha (by rcases hout with h | ⟨h, _⟩; exact Or.inl (by linarith only [h]); exact Or.inr (by linarith only [h, hml_lt, hml_def, hSL, hS5, hL]))).trans
              (h785_out a ha (by rcases hout with h | ⟨h, _⟩; exact Or.inl (by linarith only [h]); exact Or.inr (by linarith only [h, hml_lt, hml_def, hSL, hS5, hL]))))))))

/-! ### Equivalence of `specDecodeProof` with flat-offset slices -/

private theorem ck_specDecodeProof_flat {k ml0 ml5 ml6 mh : Nat} (hk0 : k ≠ 0) (proof : Proof)
    (contComp : List Salt → List Digest → List Digest → OracleComp World Bool) :
    let ml := ml0 + ml5 + ml6
    let offCap := 14 * k + 28 * ml + 5 * (ml0 / 9) + ml0 % 9 + 11 * (ml5 / 15) + ml5 % 15 +
      7 * (ml6 / 10) + ml6 % 10 + (5 * k + 7) / 8 + (3 * (ml + ml5 / 15) + 7) / 8
    (match specDecodeProof k ml0 ml5 ml6 mh proof with
     | none => pure false
     | some (salts, lowSibs, capSibs) => contComp salts lowSibs capSibs) =
    ckDecode3aComp k ml0 ml5 ml6 mh proof (fun salt5 bits3 =>
      ckDecode3bComp k ml0 ml5 ml6 proof bits3 (fun tops =>
        let salts : List Salt := (List.range k).map fun j =>
          BitVec.ofNat 117 (bytesToNatLE (((proof.take (14 * k)).drop (14 * j)).take 14) + salt5.getD j 0 * 2 ^ 112)
        let lowSibs : List Digest := (List.range ml).map fun t =>
          BitVec.ofNat 256 (bytesToNatLE ((((proof.drop (14 * k)).take (28 * ml)).drop (28 * t)).take 28) +
            (bits3.take ml).getD t 0 * 2 ^ 224 + tops.getD t 0 * 2 ^ 227)
        let capSibs : List Digest := (List.range mh).map fun t =>
          BitVec.ofNat 256 (bytesToNatLE (((proof.drop offCap).drop (32 * t)).take 32))
        contComp salts lowSibs capSibs)) := by
  unfold specDecodeProof ckDecode3aComp ckDecode3bComp
  simp only [hk0, ↓reduceIte, ck_drop_drop, Nat.add_assoc]
  split_ifs with hne
  · rfl
  · cases unpack5 _ _ <;> [rfl; dsimp only]
    cases unpack3 _ _ <;> [rfl; dsimp only]
    cases (List.range _).mapM (m := Option) _ <;> [rfl; dsimp only]
    cases List.mapM (m := Option) (decodeTailDigit 21) _ <;> [rfl; dsimp only]
    cases (List.range _).mapM (m := Option) _ <;> [rfl; dsimp only]
    cases List.mapM (m := Option) (decodeTailDigit 67) _ <;> [rfl; dsimp only]
    cases (List.range _).mapM (m := Option) _ <;> [rfl; dsimp only]
    cases List.mapM (m := Option) (decodeTailDigit 47) _ <;> [rfl; rfl]

private theorem ck_specDecodeProof_eq_some {k ml0 ml5 ml6 mh : Nat} (hk0 : k ≠ 0) (proof : Proof)
    (hlen_eq : proof.length = expectedProofLen k ml0 ml5 ml6 mh)
    (salt5 bits3 : List Nat) (d21 : List (List Nat)) (tl21 : List Nat)
    (d67 : List (List Nat)) (tl67 : List Nat) (d47 : List (List Nat)) (tl47 : List Nat) :
    let ml := ml0 + ml5 + ml6
    let q0 := ml0 / 9; let r0 := ml0 % 9
    let q5 := ml5 / 15; let r5 := ml5 % 15
    let q6 := ml6 / 10; let r6 := ml6 % 10
    let offC21 := 14 * k + 28 * ml
    let offT21 := offC21 + 5 * q0
    let offC67 := offT21 + r0
    let offT67 := offC67 + 11 * q5
    let offC47 := offT67 + r5
    let offT47 := offC47 + 7 * q6
    let offB5 := offT47 + r6
    let offB3 := offB5 + (5 * k + 7) / 8
    let offCap := offB3 + (3 * (ml + q5) + 7) / 8
    unpack5 ((proof.drop offB5).take ((5 * k + 7) / 8)) k = some salt5 →
    unpack3 ((proof.drop offB3).take ((3 * (ml + q5) + 7) / 8)) (ml + q5) = some bits3 →
    ((List.range q0).mapM fun ch => decodeBase21 9 (bytesToNatLE ((((proof.drop offC21).take (5 * q0)).drop (5 * ch)).take 5))) = some d21 →
    ((proof.drop offT21).take r0).mapM (decodeTailDigit 21) = some tl21 →
    ((List.range q5).mapM fun ch => decodeBase67 15 (bytesToNatLE ((((proof.drop offC67).take (11 * q5)).drop (11 * ch)).take 11) + (bits3.drop ml).getD ch 0 * 2 ^ 88)) = some d67 →
    ((proof.drop offT67).take r5).mapM (decodeTailDigit 67) = some tl67 →
    ((List.range q6).mapM fun ch => decodeBase47 10 (bytesToNatLE ((((proof.drop offC47).take (7 * q6)).drop (7 * ch)).take 7))) = some d47 →
    ((proof.drop offT47).take r6).mapM (decodeTailDigit 47) = some tl47 →
    let tops := d21.flatten ++ tl21 ++ d67.flatten ++ tl67 ++ d47.flatten ++ tl47
    let salts : List Salt := (List.range k).map fun j =>
      BitVec.ofNat 117 (bytesToNatLE (((proof.take (14 * k)).drop (14 * j)).take 14) + salt5.getD j 0 * 2 ^ 112)
    let lowSibs : List Digest := (List.range ml).map fun t =>
      BitVec.ofNat 256 (bytesToNatLE ((((proof.drop (14 * k)).take (28 * ml)).drop (28 * t)).take 28) +
        (bits3.take ml).getD t 0 * 2 ^ 224 + tops.getD t 0 * 2 ^ 227)
    let capSibs : List Digest := (List.range mh).map fun t =>
      BitVec.ofNat 256 (bytesToNatLE (((proof.drop offCap).drop (32 * t)).take 32))
    specDecodeProof k ml0 ml5 ml6 mh proof = some (salts, lowSibs, capSibs) := by
  intro ml q0 r0 q5 r5 q6 r6 offC21 offT21 offC67 offT67 offC47 offT47 offB5 offB3 offCap
    h5 h3 hd21 htl21 hd67 htl67 hd47 htl47
  have hnot_ne : ¬ proof.length ≠ expectedProofLen k ml0 ml5 ml6 mh := not_not.mpr hlen_eq
  unfold specDecodeProof
  dsimp only [ml, q0, r0, q5, r5, q6, r6, offC21, offT21, offC67, offT67, offC47, offT47, offB5, offB3, offCap] at h5 h3 hd21 htl21 hd67 htl67 hd47 htl47 ⊢
  simp only [hk0, ↓reduceIte, hnot_ne, ck_drop_drop, Nat.add_assoc] at h5 h3 hd21 htl21 hd67 htl67 hd47 htl47 ⊢
  simp only [h5, h3, hd21, htl21, hd67, htl67, hd47, htl47]

/-! ### Top-Level `check_parse_spec` (`0..206` → `207`) -/

set_option maxHeartbeats 800000 in
theorem check_parse_spec {b c : Nat} (input : CheckInput)
    (hplen : input.proof.length ≤ submission.sizes.proof)
    {contComp : List Salt → List Digest → List Digest → OracleComp World Bool}
    (hcont : ∀ salts lowSibs capSibs,
      let sorted := input.positions.attach.sort (fun i j => i.1 ≤ j.1)
      let active0 := sorted.map fun i => i.1.val
      input.positions.card ≠ 0 →
      specDecodeProof input.positions.card (mLow0 active0) (mLow5 active0) (mLow6 active0) (mHigh active0) input.proof =
        some (salts, lowSibs, capSibs) →
      ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 207) →
      s'.getReg .x18 = BitVec.ofNat 64 CHECK_VAL_BASE →
      s'.getReg .x19 = BitVec.ofNat 64 SCRATCH_IDX →
      s'.getReg .x24 = BitVec.ofNat 64 CHECK_IDX_BASE →
      s'.getReg .x25 = BitVec.ofNat 64 CHECK_PROOF_BASE →
      s'.getReg .x26 = BitVec.ofNat 64 CHECK_ROOT_BASE →
      s'.getReg .x27 = BitVec.ofNat 64 input.positions.card →
      s'.getReg .x28 = BitVec.ofNat 64 SCRATCH_SIB_LOW →
      s'.getReg .x29 = BitVec.ofNat 64 (mLow active0) →
      s'.getReg .x30 = BitVec.ofNat 64 SCRATCH_SIB_CAP →
      s'.getReg .x31 = BitVec.ofNat 64 (mHigh active0) →
      (readBuffer s' CHECK_ROOT_BASE 32 = input.commitment) →
      (∀ i (hi : i < sorted.length), s'.getMem (BitVec.ofNat 64 (CHECK_IDX_BASE + 8 * i)) = BitVec.ofNat 64 sorted[i].1.val) →
      (∀ i (hi : i < sorted.length), ∀ w < 32,
        s'.getMem (BitVec.ofNat 64 (CHECK_VAL_BASE + 256 * i + 8 * w)) = wordOfEntry (input.values sorted[i]) w) →
      (∀ j (hj : j < input.proof.length), s'.getByte (BitVec.ofNat 64 (CHECK_PROOF_BASE + j)) = input.proof[j]) →
      (∀ i (hi : i < salts.length), s'.getByte (BitVec.ofNat 64 (SCRATCH_5BIT + i)) = BitVec.ofNat 8 (salts[i].toNat / 2 ^ 112)) →
      (∀ s (hs : s < lowSibs.length), readBuffer s' (SCRATCH_SIB_LOW + 32 * s) 32 = lowSibs[s]) →
      (∀ s (hs : s < capSibs.length), readBuffer s' (SCRATCH_SIB_CAP + 32 * s) 32 = capSibs[s]) →
      CheckReach b s' (contComp salts lowSibs capSibs) c) :
    let sorted := input.positions.attach.sort (fun i j => i.1 ≤ j.1)
    let active0 := sorted.map fun i => i.1.val
    CheckReach (5000000000 + b) (submission.initialState .check input)
      (if input.positions.card = 0 then pure input.proof.isEmpty
       else match specDecodeProof input.positions.card (mLow0 active0) (mLow5 active0) (mLow6 active0) (mHigh active0) input.proof with
            | none => pure false
            | some (salts, lowSibs, capSibs) => contComp salts lowSibs capSibs) c := by
  have hM := ck_mem_eq; have hL := ck_len_eq; have hD := ck_depth_eq; have hC := ck_cap_eq
  have hps : submission.sizes.proof = 48 * LENGTH := rfl
  have hIO : SCRATCH_IO = 0x400000000 := rfl
  have hSI : SCRATCH_IDX = 0x400001000 := rfl
  have hSL : SCRATCH_SIB_LOW = 0x440000000 := rfl
  have hS5 : SCRATCH_5BIT = 0x460000000 := rfl
  have hSC : SCRATCH_SIB_CAP = 0x470000000 := rfl
  dsimp only
  let sorted := input.positions.attach.sort (fun i j => i.1 ≤ j.1)
  let active0 := sorted.map fun i => i.1.val
  let s0 := submission.initialState .check input
  have hsort : active0.Pairwise (· < ·) := ck_sorted_active_pairwise_lt input.positions
  have hact_lt : ∀ u ∈ active0, u < 2 ^ DEPTH := by
    intro u hu; simp only [active0, List.mem_map] at hu; obtain ⟨i, _, rfl⟩ := hu
    have hp : 2 ^ DEPTH = LENGTH := rfl; rw [hp]; exact i.1.isLt
  have hlen_s : sorted.length = input.positions.card := by simp [sorted]
  have hlen_a : active0.length = input.positions.card := by simp [active0, hlen_s]
  have hcard_le : input.positions.card ≤ LENGTH := by simpa [Index] using Finset.card_le_univ input.positions
  have hbounds := octopus_universal_bounds hsort hact_lt
  have hpc0 : s0.pc = BitVec.ofNat 64 (0x1000 + 4 * 0) := rfl
  have hinit_regs :
      s0.getReg .x11 = BitVec.ofNat 64 CHECK_ROOT_BASE ∧
      s0.getReg .x13 = BitVec.ofNat 64 CHECK_IDX_BASE ∧
      s0.getReg .x14 = BitVec.ofNat 64 CHECK_VAL_BASE ∧
      s0.getReg .x15 = BitVec.ofNat 64 CHECK_PROOF_BASE ∧
      s0.getReg .x16 = BitVec.ofNat 64 input.positions.card ∧
      s0.getReg .x17 = BitVec.ofNat 64 input.proof.length := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      simp only [s0, Submission.initialState, getReg_setReg_if, reduceCtorEq, ↓reduceIte, inputCount, inputProofLength]
      try rfl
  let s6 := checkBlk_0_5.foldl execInstrBr s0
  have h6_pc : s6.pc = BitVec.ofNat 64 (0x1000 + 4 * 6) := by
    rw [pc_foldl_linear checkBlk_0_5 s0 (by decide), hpc0, ← BitVec.ofNat_add]; rfl
  have h6_mem : ∀ a, s6.getMem a = s0.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_0_5 s0 a (by decide) (by simp)
  have h6_regs :
      s6.getReg .x26 = BitVec.ofNat 64 CHECK_ROOT_BASE ∧
      s6.getReg .x24 = BitVec.ofNat 64 CHECK_IDX_BASE ∧
      s6.getReg .x18 = BitVec.ofNat 64 CHECK_VAL_BASE ∧
      s6.getReg .x25 = BitVec.ofNat 64 CHECK_PROOF_BASE ∧
      s6.getReg .x27 = BitVec.ofNat 64 input.positions.card ∧
      s6.getReg .x23 = BitVec.ofNat 64 input.proof.length := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      simp only [s6, checkBlk_0_5, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hinit_regs, show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
  let sBr6 := execInstrBr s6 (.BNE .x27 .x0 0x0014#13)
  have hBr6_reg : ∀ r, sBr6.getReg r = s6.getReg r := fun r => getReg_execInstrBr_of_ne s6 _ r (by simp [instrDestReg])
  have hBr6_mem : ∀ a, sBr6.getMem a = s0.getMem a := fun a => (getMem_execInstrBr_of_no_write s6 _ a rfl).trans (h6_mem a)
  by_cases hk0 : input.positions.card = 0
  · simp only [hk0, ↓reduceIte]
    have hBr6_pc : sBr6.pc = BitVec.ofNat 64 (0x1000 + 4 * 7) := by
      have h27 : s6.getReg .x27 = 0#64 := by rw [h6_regs.2.2.2.2.1, hk0]
      simp only [sBr6, execInstrBr, h27, getReg_x0, h6_pc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
    let sBr7 := execInstrBr sBr6 (.BNE .x23 .x0 0x05ac#13)
    refine checkReach_mono (b1 := checkBlk_0_5.length + (1 + (1 + 3))) ?_ (by change 6 + (1 + (1 + 3)) ≤ _; omega) (Nat.zero_le _)
    apply checkReach_linear checkBlk_0_5 cbm_0_5 (by decide) (by decide) s0 hpc0
      (fun i hi => by simp only [checkBlk_0_5, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply checkReach_single (.BNE .x27 .x0 0x0014#13) (by decide) cdm_6 (by simp) s6 h6_pc rfl
    apply checkReach_single (.BNE .x23 .x0 0x05ac#13) (by decide) cdm_7 (by simp) sBr6 hBr6_pc rfl
    cases hp : input.proof with
    | nil =>
      simp only [List.isEmpty_nil]
      have hBr7_pc : sBr7.pc = BitVec.ofNat 64 (0x1000 + 4 * 8) := by
        have h23 : sBr6.getReg .x23 = 0#64 := by rw [hBr6_reg, h6_regs.2.2.2.2.2, hp]; rfl
        simp only [sBr7, execInstrBr, h23, getReg_x0, hBr6_pc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
      exact checkReach_accept_empty sBr7 hBr7_pc
    | cons b0 rest =>
      simp only [List.isEmpty_cons]
      have hBr7_pc : sBr7.pc = BitVec.ofNat 64 (0x1000 + 4 * 370) := by
        have h23 : sBr6.getReg .x23 = BitVec.ofNat 64 input.proof.length := (hBr6_reg .x23).trans h6_regs.2.2.2.2.2
        have hneq : (BitVec.ofNat 64 input.proof.length != 0#64) = true := by
          simp only [bne_iff_ne]; exact ck_bv64_ne (by omega) (by decide) (by rw [hp]; simp)
        simp only [sBr7, execInstrBr, h23, getReg_x0, hBr6_pc, hneq, ↓reduceIte, setPC_pc]
        rw [show signExtend13 0x05ac#13 = BitVec.ofNat 64 1452 by decide, ck_ofNat_add]
      exact checkReach_reject sBr7 hBr7_pc
  · simp only [hk0, ↓reduceIte]
    have hk_pos : 1 ≤ input.positions.card := by omega
    have hBr6_pc : sBr6.pc = BitVec.ofNat 64 (0x1000 + 4 * 11) := by
      have hneq : (BitVec.ofNat 64 input.positions.card != 0#64) = true := by
        simp only [bne_iff_ne]; exact ck_bv64_ne (by omega) (by decide) hk0
      simp only [sBr6, execInstrBr, h6_regs.2.2.2.2.1, getReg_x0, h6_pc, hneq, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0x0014#13 = BitVec.ofNat 64 20 by decide, ck_ofNat_add]
    let s17 := checkBlk_11_16.foldl execInstrBr sBr6
    have h17_pc : s17.pc = BitVec.ofNat 64 (0x1000 + 4 * 17) := by
      rw [pc_foldl_linear checkBlk_11_16 sBr6 (by decide), hBr6_pc, ← BitVec.ofNat_add]; rfl
    have h17_mem : ∀ a, s17.getMem a = s0.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_11_16 sBr6 a (by decide) (by simp)).trans (hBr6_mem a)
    have h17_reg : ∀ r, r ∉ [.x19, .x20] → s17.getReg r = s6.getReg r := fun r hr =>
      (foldl_execInstrBr_getReg_preserved checkBlk_11_16 sBr6 r
        (reg_not_in_block checkBlk_11_16 [.x19, .x20] (by decide) r hr)).trans (hBr6_reg r)
    have h17_x19 : s17.getReg .x19 = BitVec.ofNat 64 SCRATCH_IDX := by
      simp only [s17, checkBlk_11_16, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
    have h17_x20 : s17.getReg .x20 = BitVec.ofNat 64 0 := by
      simp only [s17, checkBlk_11_16, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0x000#12 = 0 by decide]; rfl
    set ml0 := mLow0 active0
    set ml5 := mLow5 active0
    set ml6 := mLow6 active0
    let ml := ml0 + ml5 + ml6
    set mh := mHigh active0
    have hml_sum : mLow active0 = ml := rfl
    have hml_lt : ml < LENGTH := hbounds.1
    have hmh_lt : mh < 64 := hbounds.2.1
    have hsum_pow : ∑ d ∈ Finset.range CAP_START, 2 ^ (DEPTH - (0 + d)) ≤ 2 * LENGTH := by
      have h16 : ∑ d ∈ Finset.range 16, 2 ^ (24 - (0 + d)) ≤ 2 * 16777216 := by decide
      simpa only [hC, hD, hL] using h16
    have hstep_bd : checkBlk_0_5.length + (1 + (checkBlk_11_16.length + (7 * active0.length +
        (checkBlk_24_27.length + (23 * (∑ d ∈ Finset.range CAP_START, 2 ^ (DEPTH - (0 + d))) + 14 * CAP_START + 5137 +
          (49 + (12 + (6 + (14 * input.positions.card + 5 + (5 + (14 * ((ml0 + ml5 + ml6) + ml5 / 15) + 5 +
            (7 + (181 * (ml0 + ml5 + ml6) + 1 +
              (144 * (ml0 / 9) + 12 * (ml0 % 9) + 19 +
                (277 * (ml5 / 15) + 12 * (ml5 % 15) + 23 +
                  (170 * (ml6 / 10) + 12 * (ml6 % 10) + 21 + (6 + (200 * mh + 1 + b))))))))))))))))))
        ≤ 5000000000 + b := by
      have hl1 : checkBlk_0_5.length = 6 := rfl
      have hl2 : checkBlk_11_16.length = 6 := rfl
      have hl3 : checkBlk_24_27.length = 4 := rfl
      rw [hC] at hsum_pow
      rw [hl1, hl2, hl3, hlen_a, hC]
      exact ck_parse_step_budget input.positions.card ml0 ml5 ml6 mh _ b hcard_le hml_lt hmh_lt hsum_pow
    refine checkReach_mono ?_ hstep_bd le_rfl
    apply checkReach_linear checkBlk_0_5 cbm_0_5 (by decide) (by decide) s0 hpc0
      (fun i hi => by simp only [checkBlk_0_5, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply checkReach_single (.BNE .x27 .x0 0x0014#13) (by decide) cdm_6 (by simp) s6 h6_pc rfl
    apply checkReach_linear checkBlk_11_16 cbm_11_16 (by decide) (by decide) sBr6 hBr6_pc
      (fun i hi => by simp only [checkBlk_11_16, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply ck_phase1_copy_loop active0 (hlen_a.symm ▸ hcard_le) 0 active0.length (hlen_a.symm ▸ hk_pos) (Nat.zero_add _)
      s17 h17_pc h17_x19 h17_x20 ((h17_reg .x24 (by decide)).trans h6_regs.2.1)
      (by rw [h17_reg .x27 (by decide), h6_regs.2.2.2.2.1, hlen_a])
      (fun i hi => by
        rw [h17_mem]
        simp only [active0, List.getElem_map]
        exact ck_initial_index input i (by simpa only [active0, List.length_map] using hi))
      (fun _ hi => absurd hi (Nat.not_lt_zero _))
    intro s24 h24_pc h24_reg h24_idx h24_mem
    let s28 := checkBlk_24_27.foldl execInstrBr s24
    have h28_pc : s28.pc = BitVec.ofNat 64 (0x1000 + 4 * 28) := by
      rw [pc_foldl_linear checkBlk_24_27 s24 (by decide), h24_pc, ← BitVec.ofNat_add]; rfl
    have h28_mem : ∀ a, s28.getMem a = s24.getMem a := fun a =>
      foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_24_27 s24 a (by decide) (by simp)
    have h28_reg : ∀ r, r ∉ [.x20, .x22, .x29, .x31] → s28.getReg r = s24.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved checkBlk_24_27 s24 r
        (reg_not_in_block checkBlk_24_27 [.x20, .x22, .x29, .x31] (by decide) r hr)
    have h28_x20 : s28.getReg .x20 = BitVec.ofNat 64 0 := by
      simp only [s28, checkBlk_24_27, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0x000#12 = 0 by decide]; rfl
    have h28_x22 : s28.getReg .x22 = BitVec.ofNat 64 (activeAt active0 0).length := by
      simp only [s28, checkBlk_24_27, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        h24_reg .x27 (by decide), h17_reg .x27 (by decide), h6_regs.2.2.2.2.1,
        show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero, activeAt, hlen_a]
    have h28_x29 : s28.getReg .x29 = BitVec.ofNat 64 (∑ d ∈ Finset.range 0, (sibsAt active0 d).length) := by
      simp only [s28, checkBlk_24_27, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0x000#12 = 0 by decide, Finset.range_zero, Finset.sum_empty]; rfl
    have h28_x31 : s28.getReg .x31 = BitVec.ofNat 64 0 := by
      simp only [s28, checkBlk_24_27, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0x000#12 = 0 by decide]; rfl
    apply checkReach_linear checkBlk_24_27 cbm_24_27 (by decide) (by decide) s24 h24_pc
      (fun i hi => by simp only [checkBlk_24_27, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply ck_phase2_outer_count active0 hsort hact_lt CAP_START 0 (Nat.zero_add _) s28 h28_pc
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
      ((h28_reg .x19 (by decide)).trans ((h24_reg .x19 (by decide)).trans h17_x19))
      h28_x20 h28_x22 h28_x29 h28_x31
      (fun i hi => (h28_mem _).trans (h24_idx i hi))
    intro s613 h613_pc h613_x8 h613_x19 h613_x28 h613_x29 h613_x31 h613_reg h613_mem
    have h613_in : ∀ a, a < 2 ^ 64 → a < SCRATCH_IO → s613.getMem (BitVec.ofNat 64 a) = s0.getMem (BitVec.ofNat 64 a) :=
      fun a ha hlt => (h613_mem a ha (by omega)).trans ((h28_mem _).trans ((h24_mem a ha (by omega)).trans (h17_mem _)))
    have h613_live :
        s613.getReg .x18 = BitVec.ofNat 64 CHECK_VAL_BASE ∧
        s613.getReg .x23 = BitVec.ofNat 64 input.proof.length ∧
        s613.getReg .x24 = BitVec.ofNat 64 CHECK_IDX_BASE ∧
        s613.getReg .x25 = BitVec.ofNat 64 CHECK_PROOF_BASE ∧
        s613.getReg .x26 = BitVec.ofNat 64 CHECK_ROOT_BASE ∧
        s613.getReg .x27 = BitVec.ofNat 64 input.positions.card :=
      ⟨(h613_reg .x18 (by decide)).trans ((h28_reg .x18 (by decide)).trans ((h24_reg .x18 (by decide)).trans ((h17_reg .x18 (by decide)).trans h6_regs.2.2.1))),
       (h613_reg .x23 (by decide)).trans ((h28_reg .x23 (by decide)).trans ((h24_reg .x23 (by decide)).trans ((h17_reg .x23 (by decide)).trans h6_regs.2.2.2.2.2))),
       (h613_reg .x24 (by decide)).trans ((h28_reg .x24 (by decide)).trans ((h24_reg .x24 (by decide)).trans ((h17_reg .x24 (by decide)).trans h6_regs.2.1))),
       (h613_reg .x25 (by decide)).trans ((h28_reg .x25 (by decide)).trans ((h24_reg .x25 (by decide)).trans ((h17_reg .x25 (by decide)).trans h6_regs.2.2.2.1))),
       (h613_reg .x26 (by decide)).trans ((h28_reg .x26 (by decide)).trans ((h24_reg .x26 (by decide)).trans ((h17_reg .x26 (by decide)).trans h6_regs.1))),
       (h613_reg .x27 (by decide)).trans ((h28_reg .x27 (by decide)).trans ((h24_reg .x27 (by decide)).trans ((h17_reg .x27 (by decide)).trans h6_regs.2.2.2.2.1)))⟩
    rw [ck_specDecodeProof_flat hk0 input.proof contComp]
    dsimp only
    apply ck_parse_phase3a input.positions.card ml0 ml5 ml6 mh input.proof hk_pos hcard_le hml_lt hmh_lt hplen
      s613 h613_pc h613_x8 h613_live.2.1 h613_live.2.2.2.1 h613_live.2.2.2.2.2 h613_x28
      (h613_x29.trans (congrArg (BitVec.ofNat 64) hml_sum)) h613_x31
      (fun j hj => ck_d1_proof_byte input hplen s613 h613_in j hj)
    dsimp only
    intro hlen_eq salt5 bits3 hunp5 hunp3 hs5_len hs5_lt hb3_len hb3_lt s738 h738_pc
      h738_x1 h738_x21 h738_x22 h738_x23 h738_x28 h738_x29 h738_x30 h738_x31 h738_reg
      h738_io0 h738_io8 h738_s5 h738_t3 h738_low h738_mem
    have h738_in : ∀ a, a < 2 ^ 64 → a < SCRATCH_IO → s738.getMem (BitVec.ofNat 64 a) = s0.getMem (BitVec.ofNat 64 a) :=
      fun a ha hlt => (h738_mem a ha hlt).trans (h613_in a ha hlt)
    apply ck_parse_phase3b input.positions.card ml0 ml5 ml6 mh input.proof bits3 hk_pos hcard_le hml_lt hmh_lt
      hplen hlen_eq hb3_len hb3_lt s738 h738_pc h738_x1
      (by rw [h738_x21]; exact congrArg (BitVec.ofNat 64) (by ring))
      (by rw [h738_x22]; exact congrArg (BitVec.ofNat 64) (by ring))
      h738_x23 h738_x28 h738_x29 h738_x30 h738_x31 h738_io0 h738_io8
      (fun j hj => ck_d1_proof_byte input hplen s738 h738_in j hj)
      h738_t3 h738_low
    dsimp only
    intro d21 tl21 d67 tl67 d47 tl47 hd21 htl21 hd67 htl67 hd47 htl47 s207 h207_pc
      h207_x28 h207_x29 h207_x30 h207_x31 h207_reg h207_low h207_cap h207_mem
    have h207_in : ∀ a, a < 2 ^ 64 → a < SCRATCH_IO → s207.getMem (BitVec.ofNat 64 a) = s0.getMem (BitVec.ofNat 64 a) :=
      fun a ha hlt => (h207_mem a ha (Or.inl (lt_trans hlt (by decide)))).trans (h738_in a ha hlt)
    let tops := d21.flatten ++ tl21 ++ d67.flatten ++ tl67 ++ d47.flatten ++ tl47
    let salts : List Salt := (List.range input.positions.card).map fun j =>
      BitVec.ofNat 117 (bytesToNatLE (((input.proof.take (14 * input.positions.card)).drop (14 * j)).take 14) + salt5.getD j 0 * 2 ^ 112)
    let lowSibs : List Digest := (List.range ml).map fun t =>
      BitVec.ofNat 256 (bytesToNatLE ((((input.proof.drop (14 * input.positions.card)).take (28 * ml)).drop (28 * t)).take 28) +
        (bits3.take ml).getD t 0 * 2 ^ 224 + tops.getD t 0 * 2 ^ 227)
    let capSibs : List Digest := (List.range mh).map fun t =>
      BitVec.ofNat 256 (bytesToNatLE (((input.proof.drop (14 * input.positions.card + 28 * ml +
        5 * (ml0 / 9) + ml0 % 9 + 11 * (ml5 / 15) + ml5 % 15 + 7 * (ml6 / 10) + ml6 % 10 +
        (5 * input.positions.card + 7) / 8 + (3 * (ml + ml5 / 15) + 7) / 8)).drop (32 * t)).take 32))
    have hdec_some : specDecodeProof input.positions.card ml0 ml5 ml6 mh input.proof = some (salts, lowSibs, capSibs) :=
      ck_specDecodeProof_eq_some hk0 input.proof hlen_eq salt5 bits3 d21 tl21 d67 tl67 d47 tl47
        hunp5 hunp3 hd21 htl21 hd67 htl67 hd47 htl47
    exact hcont salts lowSibs capSibs hk0 hdec_some s207 h207_pc
      ((h207_reg .x18 (by decide)).trans ((h738_reg .x18 (by decide)).trans h613_live.1))
      ((h207_reg .x19 (by decide)).trans ((h738_reg .x19 (by decide)).trans h613_x19))
      ((h207_reg .x24 (by decide)).trans ((h738_reg .x24 (by decide)).trans h613_live.2.2.1))
      ((h207_reg .x25 (by decide)).trans ((h738_reg .x25 (by decide)).trans h613_live.2.2.2.1))
      ((h207_reg .x26 (by decide)).trans ((h738_reg .x26 (by decide)).trans h613_live.2.2.2.2.1))
      ((h207_reg .x27 (by decide)).trans ((h738_reg .x27 (by decide)).trans h613_live.2.2.2.2.2))
      h207_x28 h207_x29 h207_x30 h207_x31
      ((read_digest_congr s207 s0 _ (by decide)
        (fun w hw => h207_in _ (by unfold CHECK_ROOT_BASE; linarith only [hw]) (by unfold CHECK_ROOT_BASE; linarith only [hw, hIO]))).trans (ck_initial_root input hplen))
      (fun i hi => by
        have hiL : i < LENGTH := by rw [Finset.length_sort, Finset.card_attach] at hi; linarith only [hi, hcard_le]
        exact (h207_in _ (by unfold CHECK_IDX_BASE; linarith only [hiL, hL]) (by unfold CHECK_IDX_BASE; linarith only [hiL, hL, hIO])).trans (ck_initial_index input i hi))
      (fun i hi w hw => by
        have hiL : i < LENGTH := by rw [Finset.length_sort, Finset.card_attach] at hi; linarith only [hi, hcard_le]
        exact (h207_in _ (by unfold CHECK_VAL_BASE; linarith only [hiL, hw, hL]) (by unfold CHECK_VAL_BASE; linarith only [hiL, hw, hL, hIO])).trans (ck_initial_value_word input i hi w hw))
      (fun j hj => ck_d1_proof_byte input hplen s207 h207_in j hj)
      (fun i hi => by
        have hi_lt : i < input.positions.card := by simpa [salts] using hi
        rw [ck_getByte_eq_of_ge s207 s738 SCRATCH_5BIT SCRATCH_SIB_CAP _
            (fun x hx h1 h2 => h207_mem x hx (Or.inr ⟨h1, h2⟩)) (by decide) (by decide)
            (Nat.le_add_right _ _) (by linarith only [hi_lt, hcard_le, hS5, hSC, hL]), h738_s5 i hi_lt]
        have hs5_eq : salt5.getD i 0 = salt5[i]'(hs5_len.symm ▸ hi_lt) := List.getD_eq_getElem _ _ _
        have hs5_lt' : salt5[i]'(hs5_len.symm ▸ hi_lt) < 32 := hs5_lt _ (List.getElem_mem _)
        have hlen_ge : 14 * input.positions.card ≤ input.proof.length := by
          rw [hlen_eq]; unfold expectedProofLen; simp only [hk0, ↓reduceIte]
          exact le_trans (ck_le_add6 _ _ _ _ _ _ _) (Nat.le_add_right _ _)
        have h14_lt : bytesToNatLE (((input.proof.take (14 * input.positions.card)).drop (14 * i)).take 14) < 2 ^ 112 := by
          have h1 := ck_bytesToNatLE_lt (((input.proof.take (14 * input.positions.card)).drop (14 * i)).take 14)
          have h2 : (((input.proof.take (14 * input.positions.card)).drop (14 * i)).take 14).length = 14 :=
            ck_take_drop_len _ (14 * i) 14 (by simp only [List.length_take]; rw [Nat.min_eq_left hlen_ge]; linarith only [hi_lt])
          rw [h2] at h1; exact h1
        have htot_lt : bytesToNatLE (((input.proof.take (14 * input.positions.card)).drop (14 * i)).take 14) + salt5[i]'(hs5_len.symm ▸ hi_lt) * 2 ^ 112 < 2 ^ 117 := by
          have : (salt5[i]'(hs5_len.symm ▸ hi_lt) + 1) * 2 ^ 112 ≤ 32 * 2 ^ 112 := Nat.mul_le_mul_right _ hs5_lt'
          have hp : 32 * 2 ^ 112 = 2 ^ 117 := (Nat.pow_add 2 5 112).symm
          linarith only [h14_lt, this, hp]
        simp only [salts, List.getElem_map, List.getElem_range, BitVec.toNat_ofNat, hs5_eq, Nat.mod_eq_of_lt htot_lt]
        rw [Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ 112), Nat.div_eq_of_lt h14_lt, Nat.zero_add])
      (fun s hs => by
        have hs_lt : s < ml := by simpa [lowSibs] using hs
        rw [h207_low s hs_lt]
        simp only [lowSibs, List.getElem_map, List.getElem_range]; rfl)
      (fun s hs => by
        have hs_lt : s < mh := by simpa [capSibs] using hs
        rw [h207_cap s hs_lt]
        simp only [capSibs, List.getElem_map, List.getElem_range]; rfl)

end CommitGolfCandidate
