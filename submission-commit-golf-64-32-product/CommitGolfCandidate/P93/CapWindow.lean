import CommitGolfCandidate.P93.Spec

/-! # P93 — field extraction from cap windows (for binding, hiding and the image bridges)

* `capWindow_c0` … `capWindow_c4`, `capWindow_const`, `capWindow_c5w0` … `capWindow_c5w3`: every
  field of the window can be read back;
* `capWindow_inj`: equal windows of levels `1 … 3` have equal levels and equal children `0 … 5`;
* `capWindow_byte174` / `capWindow_byte198`: the two 5-bit fields that `C18.CapHiding.CapShaped`
  inspects (bits `1392` and `1584`, window bytes 174 and 198) are `2^(level-1)` and bits `176 … 181`
  of child 5. -/

namespace GradedParent.P93
open CommitGolf GradedParent GradedParent.C2.T GradedParent.C2.T.Rows GradedParent.C8 GradedParent.C4
open GradedTwoPermutation.Sampling

set_option autoImplicit false

theorem w64_getLsbD (d : Digest) (n i : Nat) :
    (w64 d n).getLsbD i = if i < 64 then d.getLsbD (64 * n + i) else false := by
  unfold w64; rw [BitVec.getLsbD_extractLsb']; by_cases h : i < 64 <;> simp [h]

macro "win_tac" : tactic => `(tactic| (
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [capWindow, w64_getLsbD, BitVec.getLsbD_cast, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hj,
    decide_true, Bool.true_and, ↓reduceIte]
  split_ifs <;> first | (exfalso; omega) | exact congrArg (BitVec.getLsbD _) (by omega)))

variable (level : Nat) (cs : List Digest)

theorem capWindow_c0 : (capWindow level cs).extractLsb' 0 256 = capChild cs 0 := by win_tac
theorem capWindow_c1 : (capWindow level cs).extractLsb' 256 256 = capChild cs 1 := by win_tac
theorem capWindow_c2 : (capWindow level cs).extractLsb' 512 256 = capChild cs 2 := by win_tac
theorem capWindow_c3 : (capWindow level cs).extractLsb' 768 256 = capChild cs 3 := by win_tac
theorem capWindow_c4 : (capWindow level cs).extractLsb' 1024 256 = capChild cs 4 := by win_tac
theorem capWindow_c5w0 : (capWindow level cs).extractLsb' 1280 64 = w64 (capChild cs 5) 0 := by win_tac
theorem capWindow_const : (capWindow level cs).extractLsb' 1344 64 = capConst level := by win_tac
theorem capWindow_c5w1 : (capWindow level cs).extractLsb' 1408 64 = w64 (capChild cs 5) 1 := by win_tac
theorem capWindow_c5w3 : (capWindow level cs).extractLsb' 1472 64 = w64 (capChild cs 5) 3 := by win_tac
theorem capWindow_c5w2 : (capWindow level cs).extractLsb' 1536 64 = w64 (capChild cs 5) 2 := by win_tac

/-! ### Shape fields (`C18.CapHiding.CapShaped` reads bits 1392 and 1584) -/

theorem capWindow_bits1392 : (capWindow level cs).extractLsb' 1392 5 = (capConst level).extractLsb' 48 5 := by
  win_tac
theorem capWindow_bits1584 : (capWindow level cs).extractLsb' 1584 5 = (capChild cs 5).extractLsb' 176 5 := by
  win_tac

theorem capConst_low5_ne (h1 : 1 ≤ level) (h3 : level ≤ 3) : (capConst level).extractLsb' 48 5 ≠ 0 := by
  interval_cases level <;> decide

/-- Bits `1392 … 1397` of every cap window are non-zero (window byte 174 is the level constant). -/
theorem capWindow_shape1392 (h1 : 1 ≤ level) (h3 : level ≤ 3) : (capWindow level cs).extractLsb' 1392 5 ≠ 0 := by
  rw [capWindow_bits1392]; exact capConst_low5_ne level h1 h3

/-! ### Injectivity -/

theorem digest_ext_w64 (d d' : Digest) (h : ∀ n < 4, w64 d n = w64 d' n) : d = d' := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have := congrArg (fun v => v.getLsbD (j % 64)) (h (j / 64) (by omega))
  simp only [w64_getLsbD, show j % 64 < 64 from Nat.mod_lt _ (by decide), ↓reduceIte] at this
  rwa [Nat.div_add_mod] at this

theorem capConst_inj {l l' : Nat} (h1 : 1 ≤ l) (h3 : l ≤ 3) (h1' : 1 ≤ l') (h3' : l' ≤ 3)
    (e : capConst l = capConst l') : l = l' := by
  interval_cases l <;> interval_cases l' <;> first | rfl | (exfalso; revert e; decide)

/-- **Equal cap windows have equal levels and equal children.** -/
theorem capWindow_inj {l l' : Nat} (h1 : 1 ≤ l) (h3 : l ≤ 3) (h1' : 1 ≤ l') (h3' : l' ≤ 3)
    {cs cs' : List Digest} (e : capWindow l cs = capWindow l' cs') :
    l = l' ∧ ∀ i < 6, capChild cs i = capChild cs' i := by
  refine ⟨capConst_inj h1 h3 h1' h3' (by rw [← capWindow_const l cs, ← capWindow_const l' cs', e]), ?_⟩
  intro i hi
  have c5 : capChild cs 5 = capChild cs' 5 := by
    apply digest_ext_w64
    intro n hn
    interval_cases n
    · rw [← capWindow_c5w0 l cs, ← capWindow_c5w0 l' cs', e]
    · rw [← capWindow_c5w1 l cs, ← capWindow_c5w1 l' cs', e]
    · rw [← capWindow_c5w2 l cs, ← capWindow_c5w2 l' cs', e]
    · rw [← capWindow_c5w3 l cs, ← capWindow_c5w3 l' cs', e]
  interval_cases i
  · rw [← capWindow_c0 l cs, ← capWindow_c0 l' cs', e]
  · rw [← capWindow_c1 l cs, ← capWindow_c1 l' cs', e]
  · rw [← capWindow_c2 l cs, ← capWindow_c2 l' cs', e]
  · rw [← capWindow_c3 l cs, ← capWindow_c3 l' cs', e]
  · rw [← capWindow_c4 l cs, ← capWindow_c4 l' cs', e]
  · exact c5

/-! ### Children of the honest cap windows -/

theorem narrowStore_bits176 (r : State) : (narrowStore r).extractLsb' 176 5 = 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_extractLsb', narrowStore, swapW23_getLsbD _ _ (by omega)]
  simp only [show ¬ 176 + j < 128 by omega, show 176 + j < 192 by omega, ↓reduceIte,
    BitVec.getLsbD_append, show ¬ 176 + j + 64 < 238 by omega, BitVec.getLsbD_zero, Bool.and_false]
  simp

theorem canonical_zero : Canonical (0 : State) := canonical_of_lt (by decide)

/-- Height-17 nodes are `narrowStore` values. -/
theorem gradedHeap93_h17 (compress : Compression) (leaves : DigestTape) (c : Nat) (hc : c < 128) :
    ∃ r, gradedHeap93 compress leaves (128 + c) = narrowStore r := by
  have hL : LENGTH = 16777216 := rfl
  rw [gradedHeap93, dif_pos (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
  exact ⟨_, rfl⟩

theorem getD_map_cases {α : Type} (l : List α) (f : α → Digest) (i : Nat) :
    (l.map f).getD i 0 = 0 ∨ ∃ a ∈ l, (l.map f).getD i 0 = f a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : l[i]? with
  | none => left; rfl
  | some a => right; exact ⟨a, List.mem_of_getElem? h, rfl⟩

/-- The children list of `T_j`. -/
def tList (compress : Compression) (leaves : DigestTape) (j : Nat) : List Digest :=
  (tChildren j).map fun c => gradedHeap93 compress leaves (128 + c)

theorem tNode_eq (compress : Compression) (perm : Block → Block) (leaves : DigestTape) (j : Nat) :
    tNode compress perm leaves j = capNode perm 1 (tList compress leaves j) := rfl

/-- Every child of a `T_j` window is canonical (238-bit), as BIND's `CapWF 1` needs. -/
theorem tList_canonical (compress : Compression) (leaves : DigestTape) (j i : Nat) :
    Canonical (capChild (tList compress leaves j) i) := by
  unfold capChild tList
  rcases getD_map_cases (tChildren j) (fun c => gradedHeap93 compress leaves (128 + c)) i with h | ⟨c, hc, h⟩
  · rw [h]; exact canonical_zero
  · rw [h]
    have : c < 128 := by have := (List.mem_filter.mp hc).2; simpa using this
    obtain ⟨r, e⟩ := gradedHeap93_h17 compress leaves c this
    rw [e]; exact narrowStore_canonical r

theorem tList_bits176 (compress : Compression) (leaves : DigestTape) (j : Nat) :
    (capChild (tList compress leaves j) 5).extractLsb' 176 5 = 0 := by
  unfold capChild tList
  rcases getD_map_cases (tChildren j) (fun c => gradedHeap93 compress leaves (128 + c)) 5 with h | ⟨c, hc, h⟩
  · rw [h]; rfl
  · rw [h]
    have : c < 128 := by have := (List.mem_filter.mp hc).2; simpa using this
    obtain ⟨r, e⟩ := gradedHeap93_h17 compress leaves c this
    rw [e]; exact narrowStore_bits176 r

theorem capChild_five_of_length {cs : List Digest} (h : cs.length ≤ 5) : capChild cs 5 = 0 := by
  unfold capChild; rw [List.getD_eq_default _ _ h]

theorem uChildren_length (k : Nat) : (uChildren k).length ≤ 5 := by
  unfold uChildren
  exact (List.length_filter_le _ _).trans (by simp)

theorem uList_five (compress : Compression) (perm : Block → Block) (leaves : DigestTape) (k : Nat) :
    capChild ((uChildren k).map (tNode compress perm leaves)) 5 = 0 :=
  capChild_five_of_length (by rw [List.length_map]; exact uChildren_length k)

theorem rootList_five (compress : Compression) (perm : Block → Block) (leaves : DigestTape) :
    capChild ((List.range 5).map (uNode compress perm leaves)) 5 = 0 :=
  capChild_five_of_length (by simp)

/-- Bits `1584 … 1588` (window byte 198) of each honest cap window are zero. -/
theorem tWindow_bits1584 (compress : Compression) (leaves : DigestTape) (j : Nat) :
    (capWindow 1 (tList compress leaves j)).extractLsb' 1584 5 = 0 := by
  rw [capWindow_bits1584]; exact tList_bits176 compress leaves j

theorem uWindow_bits1584 (compress : Compression) (perm : Block → Block) (leaves : DigestTape) (k : Nat) :
    (capWindow 2 ((uChildren k).map (tNode compress perm leaves))).extractLsb' 1584 5 = 0 := by
  rw [capWindow_bits1584, uList_five]; rfl

theorem rootWindow_bits1584 (compress : Compression) (perm : Block → Block) (leaves : DigestTape) :
    (capWindow 3 ((List.range 5).map (uNode compress perm leaves))).extractLsb' 1584 5 = 0 := by
  rw [capWindow_bits1584, rootList_five]; rfl

/-! ### The honest cap path of a height-17 node `128 + c` -/

theorem tChildren_at : ∀ c < 128, (tChildren (c / 6))[c % 6]? = some c := by decide
theorem uChildren_at : ∀ j < 22, (uChildren (j / 5))[j % 5]? = some j := by decide
theorem range5_at : ∀ k < 5, (List.range 5)[k]? = some k := by decide

theorem capChild_map_of {α : Type} {l : List α} {i : Nat} {a : α} (f : α → Digest) (h : l[i]? = some a) :
    capChild (l.map f) i = f a := by
  unfold capChild; rw [List.getD_eq_getElem?_getD, List.getElem?_map, h]; rfl

/-- Child `c % 6` of the window of `T_{c/6}` is the height-17 node `128 + c`. -/
theorem tList_child (compress : Compression) (leaves : DigestTape) (c : Nat) (hc : c < 128) :
    capChild (tList compress leaves (c / 6)) (c % 6) = gradedHeap93 compress leaves (128 + c) :=
  capChild_map_of _ (tChildren_at c hc)

/-- Child `j % 5` of the window of `U_{j/5}` is `T_j`. -/
theorem uList_child (compress : Compression) (perm : Block → Block) (leaves : DigestTape) (j : Nat) (hj : j < 22) :
    capChild ((uChildren (j / 5)).map (tNode compress perm leaves)) (j % 5) = tNode compress perm leaves j :=
  capChild_map_of _ (uChildren_at j hj)

/-- Child `k` of the root window is `U_k`. -/
theorem rootList_child (compress : Compression) (perm : Block → Block) (leaves : DigestTape) (k : Nat) (hk : k < 5) :
    capChild ((List.range 5).map (uNode compress perm leaves)) k = uNode compress perm leaves k :=
  capChild_map_of _ (range5_at k hk)

theorem tNode_slot (c : Nat) (hc : c < 128) : c / 6 < 22 := by omega
theorem uNode_slot (c : Nat) (hc : c < 128) : c / 6 / 5 < 5 := by omega

end GradedParent.P93
