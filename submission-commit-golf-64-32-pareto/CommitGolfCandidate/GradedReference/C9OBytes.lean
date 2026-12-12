import CommitGolfCandidate.GradedReference.C9OAll
import CommitGolfCandidate.GradedReference.C9GAcc

/-! # C9 (H4): the opener's bytes are the trapdoor encoder's

`opening_tdProof`: against a fixed oracle, with at least one position and a canonical trapdoor, the
frozen opening image returns exactly `tdProof` of the trapdoor's stored nodes and replies, with salts
recovered by the inverse permutation. The proof reads the final memory (`C8.opening_memory`) as section
A then section B (`read_regions`) and matches it against the split codec field by field, reusing the
`c4Proof` layout lemmas of premise 4 (`field_a`, `field_b`, `pf_aoff…`). -/

namespace GradedParent.C9
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec GradedParent
open GradedTwoPermutation GradedTwoPermutation.RV64 GradedTwoPermutation.Sampling
open GradedParent.C7 GradedParent.ShortTree GradedParent.C2.T GradedParent.C2.T.Rows
open GradedParent.C9O (bitsOf bitsOf_length read_regions catC catC_lt flatMap_bitsOf catC_append restPart_eq)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! ### The trapdoor as the encoder reads it -/

/-- Node `n` of a trapdoor memory (four words at `TDw + 4n`). -/
def mNode (M : Memory) (n : Nat) : Digest := packDigestWords (window M (C8.TDw + 4 * n))

/-- The stored permutation reply of leaf `i`. -/
def mReply (M : Memory) (i : Index) : Block := packBuffer (window M (C8.TDw + 67108885 + 25 * i.val))

/-- The heap `c4Proof` reads when given the trapdoor: stored nodes below `LENGTH`, leaf digests as the
digest windows of the stored replies. -/
def mHeap (M : Memory) (n : Nat) : Digest :=
  if h : LENGTH ≤ n ∧ n < 2 * LENGTH then
    c3pDigestWindow ⟨n - LENGTH, by omega⟩ (mReply M ⟨n - LENGTH, by omega⟩)
  else mNode M n

/-- The salts recovered by inverting the stored replies. -/
def mSalts (M : Memory) (inv : Block → Block) (P : Positions) : OpenedSalts P :=
  fun x => c3pSaltField (c3pSide x.val) (inv (mReply M x.val))

theorem mHeap_node (M : Memory) {n : Nat} (h : n < LENGTH) : mHeap M n = mNode M n := by
  unfold mHeap
  rw [dite_eq_right (by omega)]

theorem tdProof_c4 (M : Memory) (inv : Block → Block) (P : Positions) :
    C8.tdProof (mNode M) (mReply M) inv P = C8.c4Proof (mHeap M) P (mSalts M inv P) := by
  rw [C8.c4Proof_eq]
  unfold C8.tdProof
  split_ifs with hc
  · rfl
  · congr 2
    · congr 1
      funext x
      unfold C8.tdPositionFields C8.positionFields
      congr 1
      refine List.map_congr_left fun level hl => ?_
      have hl' := List.mem_range.mp hl
      by_cases l0 : level = 0
      · subst l0
        have hm : x.val.val ^^^ 1 < LENGTH := (C8.mate x.val).isLt
        rw [ite_eq_left rfl, pow_zero, Nat.div_one, C8.leaf_mate_node _ x.val.isLt]
        unfold mHeap
        rw [dite_eq_left ⟨by omega, by omega⟩]
        have e : ∀ h : LENGTH + (x.val.val ^^^ 1) - LENGTH < LENGTH,
            (⟨LENGTH + (x.val.val ^^^ 1) - LENGTH, h⟩ : Index) = C8.mate x.val :=
          fun h => Fin.ext (by simp [C8.mate])
        rw [e]
      · rw [ite_eq_right l0]
        obtain ⟨-, b⟩ := C8.level_node_pos x.val.val x.val.isLt level (by omega) hl'
        rw [mHeap_node M b]
    · refine List.map_congr_left fun node hn => ?_
      obtain ⟨-, b⟩ := C8.frontier_range (C8.sortedGroups P) 8 1 le_rfl (by norm_num) node hn
      rw [mHeap_node M (by have : LENGTH = 16777216 := rfl; omega)]

/-! ### Bits and words -/

theorem bitsOf_bval : ∀ bs : List Bool, bitsOf bs.length (bval bs) = bs
  | [] => rfl
  | b :: bs => by
    rw [List.length_cons, C9O.bitsOf.eq_2, bval_mod2, bval_div2, bitsOf_bval bs]
    cases b <;> rfl

theorem bval_bitsOf : ∀ (n v : Nat), bval (bitsOf n v) = v % 2 ^ n
  | 0, v => by simp [bitsOf, bval, Nat.mod_one]
  | n + 1, v => by
    rw [C9O.bitsOf.eq_2, bval, bval_bitsOf n (v / 2)]
    have e : v % 2 ^ (n + 1) = v % 2 + 2 * (v / 2 % 2 ^ n) := by
      rw [pow_succ, Nat.mul_comm (2 ^ n) 2, Nat.mod_mul]
    rw [e]
    rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h]

theorem ofNat_mod64 (x : Nat) : BitVec.ofNat 64 (x % 2 ^ 64) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem ext_word {w : Nat} (v : BitVec w) (s : Nat) :
    BitVec.ofNat 64 (v.toNat / 2 ^ s % 2 ^ 64) = v.extractLsb' s 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_mod]

theorem ext_ext {w : Nat} (v : BitVec w) (a b : Nat) (h : b + 64 ≤ 256) :
    (v.extractLsb' a 256).extractLsb' b 64 = v.extractLsb' (a + b) 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    show b + i < 256 by omega, Nat.add_assoc]

theorem node_word (M : Memory) (n k : Nat) (hk : k < 4) :
    (mNode M n).extractLsb' (64 * k) 64 = M (C8.TDw + 4 * n + k) := by
  have e := congrFun (digest_words_pack (window M (C8.TDw + 4 * n) : Words 4)) ⟨k, hk⟩
  exact e

theorem reply_word (M : Memory) (q : Index) (i : Nat) (hi : i < 25) :
    (mReply M q).extractLsb' (64 * i) 64 = M (C8.TDw + 67108885 + 25 * q.val + i) := by
  have e := packed_word (window M (C8.TDw + 67108885 + 25 * q.val) : Words 25) ⟨i, hi⟩
  exact e

theorem node_top (M : Memory) (n : Nat) : (mNode M n).toNat / 2 ^ 192 = (M (C8.TDw + 4 * n + 3)).toNat := by
  rw [← node_word M n 3 (by norm_num), BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by have := (mNode M n).isLt; omega)]

theorem app_lo (x y : BitVec 64) : (x ++ y).extractLsb' 0 64 = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi]

theorem app_hi (x y : BitVec 64) : (x ++ y).extractLsb' 64 64 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi]

/-! ### Section A, word by word -/

theorem ord_pos (P : Positions) {j : Nat} (hj : j < (ordP P).length) : ((ordP P)[j]'hj).val = C8.posO P j := by
  have h1 : (P.sort (· ≤ ·))[j]? = some ((ordP P)[j]'hj).val := by
    rw [← ordP_map P, List.getElem?_map, List.getElem?_eq_getElem hj]
    rfl
  unfold C8.posO C8.sortedO
  rw [List.getD_eq_getElem?_getD, h1, Option.getD_some]

section SecA
variable (heap : Nat → Digest) (P : Positions) (salts : OpenedSalts P)

theorem xaP_len : ((ordP P).flatMap (fun x => aBits (pfF heap P salts x))).length = 3328 * P.card := by
  rw [length_flatMap_const (fun x => aBits (pfF heap P salts x)) 3328 _ (fun x _ => pf_alen _ _ _), ordP_length]

theorem aw_rec {j i : Nat} (hj : j < (ordP P).length) (hi : i < 52) :
    bval (aBits (hF heap P salts)) / 2 ^ (64 * (52 * j + i)) % 2 ^ 64 =
      bval (aBits (pfF heap P salts ((ordP P)[j]'hj))) / 2 ^ (64 * i) % 2 ^ 64 := by
  have hj' : j < P.card := by rwa [ordP_length] at hj
  rw [aBits_hF, bval_append, xaP_len, div_mod_low _ _ _ _ _ (by omega),
    show 64 * (52 * j + i) = 3328 * j + 64 * i by ring]
  exact block_off (bval_block (fun x => aBits (pfF heap P salts x)) 3328 _ (fun x _ => pf_alen _ _ _) j hj) (by omega)

theorem aw_field {j : Nat} (hj : j < (ordP P).length) {t o k : Nat} {f : Nat × Digest}
    (hf : (pfF heap P salts ((ordP P)[j]'hj))[t]? = some f)
    (ho : (((pfF heap P salts ((ordP P)[j]'hj)).take t).map aw).sum = 64 * o)
    (hk : k < f.1 / 64) (hok : o + k < 52) :
    bval (aBits (hF heap P salts)) / 2 ^ (64 * (52 * j + (o + k))) % 2 ^ 64 = f.2.toNat / 2 ^ (64 * k) % 2 ^ 64 := by
  rw [aw_rec heap P salts hj hok, show 64 * (o + k) = 64 * o + 64 * k by ring, ← ho, field_a _ t f hf k hk]

theorem aw_fr {i k : Nat} (hi : i < (FL P).length) (hk : k < 3) :
    bval (aBits (hF heap P salts)) / 2 ^ (64 * (52 * P.card + 3 * i + k)) % 2 ^ 64 =
      (heap ((FL P)[i]'hi)).toNat / 2 ^ (64 * k) % 2 ^ 64 := by
  have hx := bval_lt ((ordP P).flatMap (fun x => aBits (pfF heap P salts x)))
  rw [xaP_len] at hx
  rw [aBits_hF, bval_append, xaP_len,
    show 64 * (52 * P.card + 3 * i + k) = 3328 * P.card + (192 * i + 64 * k) by ring, div_high _ _ _ hx]
  have ho : (((frF heap P).take i).map aw).sum = 192 * i := by
    rw [List.map_take]
    exact sum_take_const 192 _ (frF_aw heap _) i (by unfold frF; simp; omega)
  rw [← ho]
  exact field_a _ i _ (frF_get heap _ hi) k (by rw [cap_div]; exact hk)

end SecA

theorem ext_setWidth (s : BitVec 128) (a : Nat) (h : a + 64 ≤ 128) :
    (s.setWidth 256).extractLsb' a 64 = s.extractLsb' a 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, show a + i < 128 by omega,
    show a + i < 256 by omega]

theorem ofNat_toNat1600 (b : BitVec 1600) : BitVec.ofNat 1600 b.toNat = b := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem lw0 : C8.levelWidth 0 = 256 := rfl
theorem lw1 : C8.levelWidth 1 = 256 := rfl

/-- The salt words: both layouts. -/
theorem salt_words (B : Block) (p : Index) (k : Nat) (hk : k < 2) :
    (c3pSaltField (c3pSide p) B).extractLsb' (64 * k) 64 = B.extractLsb' (64 * (23 * (1 - p.val % 2) + k)) 64 := by
  unfold c3pSaltField c3pSide c3pEven
  rcases Nat.mod_two_eq_zero_or_one p.val with h | h
  · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases (show k = 0 ∨ k = 1 by omega) with e | e <;> subst e
    · rw [Nat.mul_zero, app_lo]
    · rw [Nat.mul_one, app_hi]
  · simp only [h, show ¬ (1 = 0) by decide, decide_false, Bool.not_false, ↓reduceIte]
    rcases (show k = 0 ∨ k = 1 by omega) with e | e <;> subst e
    · rw [Nat.mul_zero, app_lo]
    · rw [Nat.mul_one, app_hi]

set_option maxHeartbeats 1600000 in
/-- **A record word of section A** is the opener's record word. -/
theorem rec_word (oracle : Oracle) (M : Memory) (P : Positions) {j k : Nat} (hj : j < P.card) (hk : k < 52) :
    BitVec.ofNat 64 (bval (aBits (hF (mHeap M) P (mSalts M oracle.permutation.symm P))) /
        2 ^ (64 * (52 * j + k)) % 2 ^ 64) =
      C8.recWord M (C8.posO P j).val (C8.yInv oracle M (C8.posO P j).val) k := by
  have hL : LENGTH = 16777216 := rfl
  have hj' : j < (ordP P).length := by rwa [ordP_length]
  have hx := ord_pos P hj'
  generalize hxd : (ordP P)[j]'hj' = x at hx
  have hp : (C8.posO P j).val < 16777216 := C8.posO_lt P j
  have hpf : ∀ t : Nat, (pfF (mHeap M) P (mSalts M oracle.permutation.symm P) x)[t]? =
      (C8.positionFields (mHeap M) x.val (mSalts M oracle.permutation.symm P x))[t]? := fun _ => rfl
  unfold C8.recWord
  by_cases k2 : k < 2
  · rw [dite_eq_left k2]
    have e := aw_field (mHeap M) P (mSalts M oracle.permutation.symm P) hj' (t := 0) (o := 0) (k := k)
      (by rw [hxd, hpf]; exact pf_get0 _ _ _) (by simp) (by show k < 128 / 64; omega) (by omega)
    rw [Nat.zero_add] at e
    dsimp only at e
    have hy : BitVec.ofNat 1600 (C8.yInv oracle M (C8.posO P j).val) =
        oracle.permutation.symm (mReply M (C8.posO P j)) := by
      unfold C8.yInv
      exact ofNat_toNat1600 _
    rw [e, ext_word, ext_setWidth _ _ (by omega)]
    unfold mSalts
    rw [salt_words _ _ k k2, hx]
    unfold replyWords
    rw [hy]
    rfl
  rw [dite_eq_right k2]
  by_cases k6 : k < 6
  · rw [ite_eq_left k6]
    have e := aw_field (mHeap M) P (mSalts M oracle.permutation.symm P) hj' (t := 1) (o := 2) (k := k - 2)
      (by rw [hxd, hpf]; exact pf_get _ _ _ (l := 0) (by norm_num)) (by rw [hxd]; exact pf_aoff1 _ _ _)
      (by rw [lw0]; omega) (by omega)
    rw [show 2 + (k - 2) = k by omega] at e
    dsimp only at e
    rw [e, ext_word, pow_zero, Nat.div_one, hx, C8.leaf_mate_node _ (C8.posO P j).isLt]
    have hq : (C8.posO P j).val ^^^ 1 < LENGTH := (C8.mate (C8.posO P j)).isLt
    unfold mHeap
    rw [dite_eq_left ⟨by omega, by omega⟩]
    unfold c3pDigestWindow c3pEven c3pEvenDigest outputDigest
    rcases Nat.mod_two_eq_zero_or_one (C8.posO P j).val with h | h
    · have hx1 := xor1_even h
      simp only [hx1, Nat.add_sub_cancel_left, show ¬ ((C8.posO P j).val + 1) % 2 = 0 by omega, ↓reduceIte]
      rw [ext_ext _ _ _ (by omega), Nat.zero_add, reply_word M _ _ (by omega)]
      congr 1
      simp only [hx1]
      omega
    · have hx1 := xor1_odd h
      simp only [hx1, Nat.add_sub_cancel_left, show ((C8.posO P j).val - 1) % 2 = 0 by omega, ↓reduceIte]
      rw [ext_ext _ _ _ (by omega), show 1344 + 64 * (k - 2) = 64 * (21 + (k - 2)) by ring,
        reply_word M _ _ (by omega)]
      congr 1
      simp only [hx1]
      omega
  rw [ite_eq_right k6]
  by_cases k10 : k < 10
  · rw [ite_eq_left k10]
    have e := aw_field (mHeap M) P (mSalts M oracle.permutation.symm P) hj' (t := 2) (o := 6) (k := k - 6)
      (by rw [hxd, hpf]; exact pf_get _ _ _ (l := 1) (by norm_num)) (by rw [hxd]; exact pf_aoff2 _ _ _)
      (by rw [lw1]; omega) (by omega)
    rw [show 6 + (k - 6) = k by omega] at e
    dsimp only at e
    obtain ⟨-, b⟩ := C8.level_node_pos x.val.val x.val.isLt 1 le_rfl (by norm_num)
    rw [e, ext_word, mHeap_node M b, node_word M _ _ (by omega), hx]
    unfold C8.sib
    simp only [hL]
  rw [ite_eq_right k10]
  have hl2 : 2 ≤ (k - 10) / 3 + 2 := by omega
  have hl3 : (k - 10) / 3 + 2 < 16 := by omega
  have e := aw_field (mHeap M) P (mSalts M oracle.permutation.symm P) hj' (t := (k - 10) / 3 + 2 + 1)
    (o := 10 + 3 * ((k - 10) / 3 + 2 - 2)) (k := (k - 10) % 3)
    (by rw [hxd, hpf]; exact pf_get _ _ _ hl3) (by rw [hxd]; exact pf_aoff _ _ _ hl2 hl3)
    (by rw [lw_div hl2 hl3]; omega) (by omega)
  rw [show 10 + 3 * ((k - 10) / 3 + 2 - 2) + (k - 10) % 3 = k by omega] at e
  dsimp only at e
  obtain ⟨-, b⟩ := C8.level_node_pos x.val.val x.val.isLt _ (by omega) hl3
  rw [e, ext_word, mHeap_node M b, node_word M _ _ (by omega), hx]
  unfold C8.sib
  simp only [hL]

/-- The frontier list of the opener is the codec's. -/
theorem flL_FL (P : Positions) (hK : 1 ≤ P.card) : C8.flL P = FL P :=
  C8.flL_eq P hK _ (sortedGroups_mem P)

/-- **A frontier word of section A.** -/
theorem fr_word (M : Memory) (P : Positions) (salts : OpenedSalts P) (hK : 1 ≤ P.card) {i k : Nat}
    (hi : i < C8.FC P) (hk : k < 3) :
    BitVec.ofNat 64 (bval (aBits (hF (mHeap M) P salts)) / 2 ^ (64 * (52 * P.card + 3 * i + k)) % 2 ^ 64) =
      M (C8.TDw + 4 * (C8.flL P).getD i 0 + k) := by
  have hFL := flL_FL P hK
  have hi' : i < (FL P).length := by rw [← hFL, C8.flL_length]; exact hi
  rw [aw_fr (mHeap M) P salts hi' hk, ext_word]
  have hmem : (FL P)[i]'hi' ∈ capFrontierNodes (C8.sortedGroups P) 1 8 := List.getElem_mem hi'
  obtain ⟨-, b⟩ := C8.frontier_range (C8.sortedGroups P) 8 1 le_rfl (by norm_num) _ hmem
  rw [mHeap_node M (by have : LENGTH = 16777216 := rfl; omega), node_word M _ _ (by omega), hFL,
    List.getD_eq_getElem _ _ hi']

theorem layout_proof : GradedReferenceImage.submission.layout.proof = 8 * C8.PRw := rfl

/-! ### Section B as one list -/

/-- A position's section-B bits do not depend on its salt (the salt field is word-aligned). -/
def pB (heap : Nat → Digest) (i : Index) : List Bool :=
  (List.range 16).flatMap fun l => C8.restPart (C8.levelWidth l) (heap (((LENGTH + i.val) / 2 ^ l) ^^^ 1))

theorem bBits_pf (heap : Nat → Digest) (i : Index) (s : BitVec 128) :
    bBits (C8.positionFields heap i s) = pB heap i := by
  unfold C8.positionFields pB
  rw [bBits_cons, restPart_eq, show (128 : Nat) % 64 = 0 from rfl, C9O.bitsOf.eq_1, List.nil_append]
  unfold bBits
  rw [List.flatMap_map]

theorem sort_range (P : Positions) : P.sort (· ≤ ·) = (List.range P.card).map (C8.posO P) := by
  apply List.ext_getElem
  · rw [Finset.length_sort, List.length_map, List.length_range]
  · intro j h1 h2
    rw [List.getElem_map, List.getElem_range]
    unfold C8.posO C8.sortedO
    rw [List.getD_eq_getElem _ _ h1]

theorem lvTab_range : C8.lvTab =
    (List.range 14).map (fun u => (2 + u, 80 + 24 * u, C8.levelWidth (2 + u) - 192)) := by decide

theorem rec_bits (M : Memory) (p : Index) :
    (C8.recChunks M p.val).flatMap (fun c => bitsOf c.1 c.2) = pB (mHeap M) p := by
  have hL : LENGTH = 16777216 := rfl
  unfold C8.recChunks pB
  rw [List.flatMap_map, lvTab_range, List.flatMap_map, show (16 : Nat) = 2 + 14 from rfl, List.range_add,
    List.flatMap_append, List.flatMap_map]
  have z : (List.range 2).flatMap (fun l => C8.restPart (C8.levelWidth l)
      (mHeap M (((LENGTH + p.val) / 2 ^ l) ^^^ 1))) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro l hl
    have hl' := List.mem_range.mp hl
    rw [restPart_eq]
    rcases (show l = 0 ∨ l = 1 by omega) with e | e <;> subst e <;> rfl
  rw [z, List.nil_append]
  apply List.flatMap_congr
  intro u hu
  have hu' := List.mem_range.mp hu
  have h2 : 2 ≤ 2 + u := by omega
  have h3 : 2 + u < 16 := by omega
  obtain ⟨-, b⟩ := C8.level_node_pos p.val p.isLt (2 + u) (by omega) h3
  rw [restPart_eq, lw_div h2 h3, mHeap_node M b, node_top]
  unfold C8.uChunk C8.sib
  have hw := lw_div h2 h3
  dsimp only
  rw [show C8.levelWidth (2 + u) % 64 = C8.levelWidth (2 + u) - 192 by omega]
  simp only [hL]

theorem fr_bits (M : Memory) (P : Positions) (hK : 1 ≤ P.card) :
    (C8.frPre M P (C8.FC P)).flatMap (fun c => bitsOf c.1 c.2) = bBits (frF (mHeap M) P) := by
  have hFL := flL_FL P hK
  unfold C8.frPre bBits frF
  rw [List.take_of_length_le (by rw [C8.flL_length]), List.flatMap_map, List.flatMap_map, hFL]
  apply List.flatMap_congr
  intro n hn
  obtain ⟨-, b⟩ := C8.frontier_range (C8.sortedGroups P) 8 1 le_rfl (by norm_num) n hn
  rw [restPart_eq, cap_div, mHeap_node M (by have : LENGTH = 16777216 := rfl; omega), node_top]
  unfold C8.frChunk
  dsimp only
  congr 1
  unfold C4.nodeWidth C8.capWidth
  split <;> rfl

/-- **Section B**: the opener's stream chunks are the codec's section-B bits. -/
theorem secB_bits (M : Memory) (P : Positions) (salts : OpenedSalts P) (hK : 1 ≤ P.card) :
    (C8.recPre M P P.card ++ C8.frPre M P (C8.FC P)).flatMap (fun c => bitsOf c.1 c.2) =
      bBits (hF (mHeap M) P salts) := by
  rw [List.flatMap_append, bBits_hF, fr_bits M P hK]
  congr 1
  unfold C8.recPre
  rw [List.flatMap_assoc]
  have e1 : (ordP P).flatMap (fun x => bBits (pfF (mHeap M) P salts x)) =
      (ordP P).flatMap (fun x => pB (mHeap M) x.val) :=
    List.flatMap_congr fun x _ => bBits_pf _ _ _
  rw [e1, ← List.flatMap_map Subtype.val (pB (mHeap M)), ordP_map, sort_range, List.flatMap_map]
  exact List.flatMap_congr fun j _ => rec_bits M (C8.posO P j)

/-! ### The opening bytes -/

/-- **H4 (executable)**: against a fixed oracle, with a nonempty position set and a canonical trapdoor,
the frozen opening image returns exactly the trapdoor encoder's proof `tdProof`. -/
theorem opening_tdProof (oracle : Oracle) (td : C8.TD) (P : Positions) (hK : 1 ≤ P.card) (hc : C8.Canon td P) :
    fixedOracleRun oracle (GradedReferenceImage.submission.readProof <$> GradedReferenceImage.submission.run .opening (td, P)) =
      pure (C8.tdProof (mNode (C8.oM0 td P)) (mReply (C8.oM0 td P)) oracle.permutation.symm P) := by
  obtain ⟨st, cy, k, hrun, h11, M, hM, hFF⟩ := C8.opening_memory oracle td P hK hc
  rw [fixed_oracle_run_map, hrun, map_pure, tdProof_c4, c4Proof_hF _ _ _ (by omega)]
  congr 1
  generalize hM0 : C8.oM0 td P = M0 at hFF ⊢
  have hchB : C8.chB td P = C8.recPre M0 P P.card ++ C8.frPre M0 P (C8.FC P) := by rw [← hM0]; rfl
  generalize hS : mSalts M0 oracle.permutation.symm P = S
  have hK' := C8.cardO_le P
  have hFCle := C8.FC_le P
  have hT := C8.fT_full_le P
  have hFL := flL_FL P hK
  have hFC : (FL P).length = C8.FC P := by rw [← hFL, C8.flL_length]
  have hA := aBits_hF_len (mHeap M0) P S
  rw [hFC] at hA
  have hBb := secB_bits M0 P S hK
  rw [flatMap_bitsOf] at hBb
  have hfst : (catC (C8.recPre M0 P P.card ++ C8.frPre M0 P (C8.FC P))).1 = C8.oT P := by
    rw [catC_append, C8.recPre_fst, C8.frPre_fst]; rfl
  have hBlen : (bBits (hF (mHeap M0) P S)).length = C8.oT P := by
    rw [← hBb, bitsOf_length, hfst]
  have hBval : (catC (C8.chB td P)).2 = bval (bBits (hF (mHeap M0) P S)) := by
    have e := congrArg bval hBb
    rw [bval_bitsOf, Nat.mod_eq_of_lt (catC_lt _), ← hchB] at e
    exact e
  have hL := C8.oLen_le P
  have h11n : (st.getReg .x11).toNat = C8.oLen P := by
    rw [h11]; exact C7.ofNat_toNat_lt _ (by omega)
  have hs : GradedReferenceImage.submission.openingSucceeded ⟨.success, st, cy, k⟩ = true := by
    unfold Submission.openingSucceeded
    simp only [h11n, C8.osizes]
    simp [hL]
  have hlen : C8.oLen P = (aBits (hF (mHeap M0) P S)).length / 8 + ((bBits (hF (mHeap M0) P S)).length + 7) / 8 := by
    rw [hA, hBlen]
    unfold C8.oLen
    rw [ite_eq_right (by omega)]
    omega
  have hPR : C8.PRw = 1577059340 := rfl
  have hoT : C8.oT P ≤ 610 * 2 ^ 24 + 46 * 255 := by unfold C8.oT; omega
  have memA : ∀ t, 64 * t < (aBits (hF (mHeap M0) P S)).length →
      memoryView st (C8.PRw + t) = BitVec.ofNat 64 (bval (aBits (hF (mHeap M0) P S)) / 2 ^ (64 * t)) := by
    intro t ht
    rw [hA] at ht
    rw [hM _ (by omega), hFF.1 t (by omega), ← ofNat_mod64, hM0]
    unfold C8.wA
    by_cases h : t < 52 * P.card
    · rw [ite_eq_left h]
      have e := rec_word oracle M0 P (j := t / 52) (k := t % 52) (by omega) (by omega)
      rw [show 52 * (t / 52) + t % 52 = t by omega, hS] at e
      rw [← e]
    · rw [ite_eq_right h]
      have e := fr_word M0 P S hK (i := (t - 52 * P.card) / 3) (k := (t - 52 * P.card) % 3) (by omega) (by omega)
      rw [show 52 * P.card + 3 * ((t - 52 * P.card) / 3) + (t - 52 * P.card) % 3 = t by omega] at e
      rw [← e]
  have memB : ∀ t, 64 * t < (bBits (hF (mHeap M0) P S)).length →
      memoryView st (C8.PRw + (aBits (hF (mHeap M0) P S)).length / 64 + t) =
        BitVec.ofNat 64 (bval (bBits (hF (mHeap M0) P S)) / 2 ^ (64 * t)) := by
    intro t ht
    rw [hBlen] at ht
    have hSB : C8.SB P / 8 = C8.PRw + 52 * P.card + 3 * C8.FC P := by unfold C8.SB; omega
    rw [hA, show C8.PRw + 64 * (52 * P.card + 3 * C8.FC P) / 64 + t = C8.SB P / 8 + t by omega,
      hM _ (by omega), hFF.2 t ht, hBval]
  unfold Submission.readProof
  rw [ite_eq_left hs]
  dsimp only
  rw [h11n, layout_proof, hlen]
  have rr := read_regions st C8.PRw _ _ _ _ (by rw [hA]; omega) (bval_lt _) (bval_lt _) memA memB
  rw [bitsOf_bval, bitsOf_bval] at rr
  exact rr

end GradedParent.C9
