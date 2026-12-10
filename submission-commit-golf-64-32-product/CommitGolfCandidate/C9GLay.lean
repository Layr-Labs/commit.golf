import CommitGolfCandidate.C9GHon

/-! # C9 Phase C: the field layout of `c4Proof`

The honest split-codec proof is section A then section B of one field list: per sorted position
its seventeen fields (salt, siblings at levels 0–15), then the cap frontier. Here: the list, its
offsets, and every checker word or stream field it determines in the initial check memory. -/

namespace CommitGolfCandidate.C9
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec CommitGolfCandidate
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open CommitGolfCandidate.C7 CommitGolfCandidate.ShortTree CommitGolfCandidate.C2.T CommitGolfCandidate.C2.T.Rows

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! ### The field list -/

/-- The positions in order, with membership. -/
abbrev ordP (P : Positions) : List {i // i ∈ P} := P.attach.sort (fun i j => i.val ≤ j.val)

theorem ordP_map (P : Positions) : (ordP P).map Subtype.val = P.sort (· ≤ ·) := by
  have h := Finset.map_sort (Function.Embedding.subtype (· ∈ P)) P.attach
    (fun i j : {i // i ∈ P} => i.val ≤ j.val) (fun a b : Index => a ≤ b) (fun _ _ _ _ => Iff.rfl)
  rw [Finset.attach_map_val, Function.Embedding.coe_subtype] at h
  exact h

theorem ordP_length (P : Positions) : (ordP P).length = P.card := by
  rw [Finset.length_sort, Finset.card_attach]

/-- The cap frontier of the honest proof. -/
def FL (P : Positions) : List Nat := capFrontierNodes (C8.sortedGroups P) 1 8

theorem FL_le (P : Positions) : (FL P).length ≤ 128 := C4.frontier_count_le _

def frF (heap : Nat → Digest) (P : Positions) : List (Nat × Digest) :=
  (FL P).map fun n => (C8.capWidth n, heap n)

def pfF (heap : Nat → Digest) (P : Positions) (salts : OpenedSalts P) (x : {i // i ∈ P}) : List (Nat × Digest) :=
  C8.positionFields heap x.val (salts x)

def hF (heap : Nat → Digest) (P : Positions) (salts : OpenedSalts P) : List (Nat × Digest) :=
  (ordP P).flatMap (pfF heap P salts) ++ frF heap P

theorem c4Proof_hF (heap : Nat → Digest) (P : Positions) (salts : OpenedSalts P) (hK : P.card ≠ 0) :
    C8.c4Proof heap P salts =
      C8.bitsToBytes (aBits (hF heap P salts)) ++ C8.bitsToBytes (bBits (hF heap P salts)) := by
  unfold C8.c4Proof
  rw [ite_eq_right hK]
  rfl

theorem c4Proof_zero (heap : Nat → Digest) (P : Positions) (salts : OpenedSalts P) (hK : P.card = 0) :
    C8.c4Proof heap P salts = [] := by
  unfold C8.c4Proof
  rw [ite_eq_left hK]

/-! ### One position's seventeen fields -/

theorem pf_aw (heap : Nat → Digest) (idx : Index) (salt : BitVec 128) :
    (C8.positionFields heap idx salt).map aw = 128 :: (List.range 16).map (fun l => 64 * (C8.levelWidth l / 64)) := by
  simp [C8.positionFields, aw, Function.comp_def]

theorem pf_bw (heap : Nat → Digest) (idx : Index) (salt : BitVec 128) :
    (C8.positionFields heap idx salt).map bw =
      0 :: (List.range 16).map (fun l => C8.levelWidth l - 64 * (C8.levelWidth l / 64)) := by
  simp [C8.positionFields, bw, Function.comp_def]

theorem pf_alen (heap : Nat → Digest) (idx : Index) (salt : BitVec 128) :
    (aBits (C8.positionFields heap idx salt)).length = 3328 := by
  rw [aBits_length, pf_aw]; decide

theorem pf_blen (heap : Nat → Digest) (idx : Index) (salt : BitVec 128) :
    (bBits (C8.positionFields heap idx salt)).length = 610 := by
  rw [bBits_length, pf_bw]; decide

theorem pf_aoff1 (heap : Nat → Digest) (idx : Index) (salt : BitVec 128) :
    (((C8.positionFields heap idx salt).take 1).map aw).sum = 64 * 2 := by
  rw [List.map_take, pf_aw]; decide

theorem pf_aoff2 (heap : Nat → Digest) (idx : Index) (salt : BitVec 128) :
    (((C8.positionFields heap idx salt).take 2).map aw).sum = 64 * 6 := by
  rw [List.map_take, pf_aw]; decide

theorem pf_aoff (heap : Nat → Digest) (idx : Index) (salt : BitVec 128) {l : Nat} (h2 : 2 ≤ l) (h3 : l < 16) :
    (((C8.positionFields heap idx salt).take (l + 1)).map aw).sum = 64 * (10 + 3 * (l - 2)) := by
  rw [List.map_take, pf_aw]
  interval_cases l <;> decide

theorem pf_boff (heap : Nat → Digest) (idx : Index) (salt : BitVec 128) {l : Nat} (h2 : 2 ≤ l) (h3 : l < 16) :
    (((C8.positionFields heap idx salt).take (l + 1)).map bw).sum = bo l := by
  rw [List.map_take, pf_bw]
  interval_cases l <;> decide

theorem lw_div {l : Nat} (h2 : 2 ≤ l) (h3 : l < 16) : C8.levelWidth l / 64 = 3 := by
  interval_cases l <;> decide

theorem bo_lw {l : Nat} (h2 : 2 ≤ l) (h3 : l < 16) : bo l + (C8.levelWidth l - 192) ≤ 610 := by
  interval_cases l <;> decide

theorem lw_ge {l : Nat} (h2 : 2 ≤ l) (h3 : l < 16) : 192 ≤ C8.levelWidth l ∧ C8.levelWidth l ≤ 256 := by
  interval_cases l <;> decide

theorem pf_get0 (heap : Nat → Digest) (idx : Index) (salt : BitVec 128) :
    (C8.positionFields heap idx salt)[0]? = some (128, salt.setWidth 256) := rfl

theorem pf_get (heap : Nat → Digest) (idx : Index) (salt : BitVec 128) {l : Nat} (hl : l < 16) :
    (C8.positionFields heap idx salt)[l + 1]? =
      some (C8.levelWidth l, heap (((LENGTH + idx.val) / 2 ^ l) ^^^ 1)) := by
  unfold C8.positionFields
  rw [List.getElem?_cons_succ, List.getElem?_map, List.getElem?_range hl]
  rfl

/-! ### The whole list -/

theorem aBits_hF (heap : Nat → Digest) (P : Positions) (salts : OpenedSalts P) :
    aBits (hF heap P salts) = (ordP P).flatMap (fun x => aBits (pfF heap P salts x)) ++ aBits (frF heap P) := by
  unfold hF aBits
  rw [List.flatMap_append, List.flatMap_assoc]

theorem bBits_hF (heap : Nat → Digest) (P : Positions) (salts : OpenedSalts P) :
    bBits (hF heap P salts) = (ordP P).flatMap (fun x => bBits (pfF heap P salts x)) ++ bBits (frF heap P) := by
  unfold hF bBits
  rw [List.flatMap_append, List.flatMap_assoc]

theorem sum_const (c : Nat) : ∀ l : List Nat, (∀ x ∈ l, x = c) → l.sum = c * l.length
  | [], _ => by simp
  | x :: xs, h => by
    rw [List.sum_cons, h x (by simp), sum_const c xs (fun y hy => h y (by simp [hy])), List.length_cons]
    ring

theorem frF_aw (heap : Nat → Digest) (P : Positions) : ∀ x ∈ (frF heap P).map aw, x = 192 := by
  intro x hx
  unfold frF at hx
  rw [List.map_map, List.mem_map] at hx
  obtain ⟨n, -, rfl⟩ := hx
  show 64 * (C8.capWidth n / 64) = 192
  unfold C8.capWidth
  split <;> rfl

theorem bw_cap (heap : Nat → Digest) (n : Nat) : bw (C8.capWidth n, heap n) = frW n := by
  show C8.capWidth n - 64 * (C8.capWidth n / 64) = frW n
  unfold C8.capWidth frW
  split <;> rfl

theorem frF_bw (heap : Nat → Digest) (P : Positions) : (frF heap P).map bw = (FL P).map frW := by
  unfold frF
  rw [List.map_map]
  exact List.map_congr_left fun n _ => bw_cap heap n

theorem frF_get (heap : Nat → Digest) (P : Positions) {i : Nat} (hi : i < (FL P).length) :
    (frF heap P)[i]? = some (C8.capWidth ((FL P)[i]'hi), heap ((FL P)[i]'hi)) := by
  unfold frF
  rw [List.getElem?_map, List.getElem?_eq_getElem hi]
  rfl

theorem cap_div (n : Nat) : C8.capWidth n / 64 = 3 := by
  unfold C8.capWidth; split <;> rfl

theorem aBits_hF_len (heap : Nat → Digest) (P : Positions) (salts : OpenedSalts P) :
    (aBits (hF heap P salts)).length = 64 * (52 * P.card + 3 * (FL P).length) := by
  rw [aBits_hF, List.length_append,
    length_flatMap_const (fun x => aBits (pfF heap P salts x)) 3328 _ (fun x _ => pf_alen _ _ _), ordP_length,
    aBits_length, sum_const 192 _ (frF_aw heap P), List.length_map]
  unfold frF
  rw [List.length_map]
  ring

theorem bBits_hF_len (heap : Nat → Digest) (P : Positions) (salts : OpenedSalts P) :
    (bBits (hF heap P salts)).length = 610 * P.card + ((FL P).map frW).sum := by
  rw [bBits_hF, List.length_append,
    length_flatMap_const (fun x => bBits (pfF heap P salts x)) 610 _ (fun x _ => pf_blen _ _ _), ordP_length,
    bBits_length, frF_bw]

theorem frW_sum : ∀ l : List Nat,
    (l.map frW).sum + 7 * (l.filter (fun n => decide (256 ≤ n))).length = 46 * l.length
  | [] => by simp
  | n :: l => by
    have ih := frW_sum l
    by_cases h : 256 ≤ n
    · simp [frW, h, List.filter_cons]; omega
    · simp [frW, h, List.filter_cons]; omega

/-! ### Memory of an input carrying the honest proof -/

section Layout
variable (input : CheckInput) (heap : Nat → Digest) (salts : OpenedSalts input.positions)

theorem hmem (hpf : input.proof = C8.c4Proof heap input.positions salts) (hK : input.positions.card ≠ 0)
    {w : Nat} (h1 : PRFw ≤ w) (h2 : w < 2 ^ 33) :
    memoryView (st0 input) w = BitVec.ofNat 64
      (if w - PRFw < 52 * input.positions.card + 3 * (FL input.positions).length
       then bval (aBits (hF heap input.positions salts)) / 2 ^ (64 * (w - PRFw)) % 2 ^ 64
       else bval (bBits (hF heap input.positions salts)) /
         2 ^ (64 * (w - PRFw - (52 * input.positions.card + 3 * (FL input.positions).length))) % 2 ^ 64) := by
  rw [view_prf input h1 h2, hpf, c4Proof_hF heap _ salts hK, ab_word _ _ _ (aBits_hF_len heap _ salts)]

theorem xa_len :
    ((ordP input.positions).flatMap (fun x => aBits (pfF heap input.positions salts x))).length =
      3328 * input.positions.card := by
  rw [length_flatMap_const (fun x => aBits (pfF heap input.positions salts x)) 3328 _ (fun x _ => pf_alen _ _ _),
    ordP_length]

theorem xb_len :
    ((ordP input.positions).flatMap (fun x => bBits (pfF heap input.positions salts x))).length =
      610 * input.positions.card := by
  rw [length_flatMap_const (fun x => bBits (pfF heap input.positions salts x)) 610 _ (fun x _ => pf_blen _ _ _),
    ordP_length]

/-- A record word: word `i` of position `j`'s section-A bits. -/
theorem hrec_word (hpf : input.proof = C8.c4Proof heap input.positions salts) (hK : input.positions.card ≠ 0)
    {j i : Nat} (hj : j < (ordP input.positions).length) (hi : i < 52) :
    memoryView (st0 input) (PRFw + 52 * j + i) = BitVec.ofNat 64
      (bval (aBits (pfF heap input.positions salts ((ordP input.positions)[j]'hj))) / 2 ^ (64 * i) % 2 ^ 64) := by
  have hj' : j < input.positions.card := by rwa [ordP_length] at hj
  have hb := card_le input
  rw [hmem input heap salts hpf hK (by omega) (by unfold PRFw; omega),
    ite_eq_left (show PRFw + 52 * j + i - PRFw < 52 * input.positions.card + 3 * (FL input.positions).length by omega)]
  congr 1
  rw [aBits_hF, bval_append, xa_len, show PRFw + 52 * j + i - PRFw = 52 * j + i by omega,
    div_mod_low _ _ _ _ _ (by omega), show 64 * (52 * j + i) = 3328 * j + 64 * i by ring]
  exact block_off (bval_block (fun x => aBits (pfF heap input.positions salts x)) 3328 _
    (fun x _ => pf_alen _ _ _) j hj) (by omega)

/-- A record field word: word `k` of field `t` (at A-word offset `o`) of position `j`. -/
theorem hrec_field (hpf : input.proof = C8.c4Proof heap input.positions salts) (hK : input.positions.card ≠ 0)
    {j : Nat} (hj : j < (ordP input.positions).length) {t o k : Nat} {f : Nat × Digest}
    (hf : (pfF heap input.positions salts ((ordP input.positions)[j]'hj))[t]? = some f)
    (ho : (((pfF heap input.positions salts ((ordP input.positions)[j]'hj)).take t).map aw).sum = 64 * o)
    (hk : k < f.1 / 64) (hok : o + k < 52) :
    memoryView (st0 input) (PRFw + 52 * j + (o + k)) = BitVec.ofNat 64 (f.2.toNat / 2 ^ (64 * k) % 2 ^ 64) := by
  rw [hrec_word input heap salts hpf hK hj hok, show 64 * (o + k) = 64 * o + 64 * k by ring, ← ho,
    field_a _ t f hf k hk]

/-- A frontier word: word `k` of frontier entry `i`. -/
theorem hfr_word (hpf : input.proof = C8.c4Proof heap input.positions salts) (hK : input.positions.card ≠ 0)
    {i k : Nat} (hi : i < (FL input.positions).length) (hk : k < 3) :
    memoryView (st0 input) (PRFw + 52 * input.positions.card + 3 * i + k) =
      BitVec.ofNat 64 ((heap ((FL input.positions)[i]'hi)).toNat / 2 ^ (64 * k) % 2 ^ 64) := by
  have hb := card_le input
  have hF := FL_le input.positions
  rw [hmem input heap salts hpf hK (by omega) (by unfold PRFw; omega),
    ite_eq_left (show PRFw + 52 * input.positions.card + 3 * i + k - PRFw <
      52 * input.positions.card + 3 * (FL input.positions).length by omega)]
  congr 1
  have hx := bval_lt ((ordP input.positions).flatMap (fun x => aBits (pfF heap input.positions salts x)))
  rw [xa_len] at hx
  rw [aBits_hF, bval_append, xa_len,
    show 64 * (PRFw + 52 * input.positions.card + 3 * i + k - PRFw) =
      3328 * input.positions.card + (192 * i + 64 * k) by omega,
    div_high _ _ _ hx]
  have ho : (((frF heap input.positions).take i).map aw).sum = 192 * i := by
    rw [List.map_take]
    exact sum_take_const 192 _ (frF_aw heap _) i (by unfold frF; simp; omega)
  rw [← ho]
  exact field_a _ i _ (frF_get heap _ hi) k (by rw [cap_div]; exact hk)

/-- Section B as the stream: words from `PRFw + 52K + 3F`. -/
theorem hsm (hpf : input.proof = C8.c4Proof heap input.positions salts) (hK : input.positions.card ≠ 0) :
    SM (bval (bBits (hF heap input.positions salts)))
      (PRFw + 52 * input.positions.card + 3 * (FL input.positions).length) (memoryView (st0 input)) := by
  intro u hu
  rw [hmem input heap salts hpf hK (by omega) hu, ite_eq_right (by omega),
    show PRFw + 52 * input.positions.card + 3 * (FL input.positions).length + u - PRFw -
      (52 * input.positions.card + 3 * (FL input.positions).length) = u by omega]

/-- A record stream field: the top bits of the level-`l` sibling of position `j`. -/
theorem hrec_top {j l : Nat} (hj : j < (ordP input.positions).length) (h2 : 2 ≤ l) (h3 : l < 16) :
    bval (bBits (hF heap input.positions salts)) / 2 ^ (610 * j + bo l) % 2 ^ (C8.levelWidth l - 192) =
      (heap (((LENGTH + ((ordP input.positions)[j]'hj).val.val) / 2 ^ l) ^^^ 1)).toNat / 2 ^ 192 %
        2 ^ (C8.levelWidth l - 192) := by
  have hj' : j < input.positions.card := by rwa [ordP_length] at hj
  have hbl := bo_lw h2 h3
  rw [bBits_hF, bval_append, xb_len, div_mod_low _ _ _ _ _ (by omega)]
  rw [block_off (bval_block (fun x => bBits (pfF heap input.positions salts x)) 610 _
    (fun x _ => pf_blen _ _ _) j hj) hbl]
  have hf := field_b _ (l + 1) _ (pf_get heap ((ordP input.positions)[j]'hj).val
    (salts ((ordP input.positions)[j]'hj)) h3)
  rw [pf_boff heap _ _ h2 h3] at hf
  simp only [bw, lw_div h2 h3, Nat.reduceMul] at hf
  exact hf

/-- A frontier stream field. -/
theorem hfr_top {i : Nat} (hi : i < (FL input.positions).length) :
    bval (bBits (hF heap input.positions salts)) /
        2 ^ (610 * input.positions.card + (((FL input.positions).map frW).take i).sum) %
        2 ^ frW ((FL input.positions)[i]'hi) =
      (heap ((FL input.positions)[i]'hi)).toNat / 2 ^ 192 % 2 ^ frW ((FL input.positions)[i]'hi) := by
  have hx := bval_lt ((ordP input.positions).flatMap (fun x => bBits (pfF heap input.positions salts x)))
  rw [xb_len] at hx
  rw [bBits_hF, bval_append, xb_len, div_high _ _ _ hx]
  have hf := field_b _ i _ (frF_get heap _ hi)
  rw [List.map_take, frF_bw] at hf
  simp only [bw_cap, cap_div, Nat.reduceMul] at hf
  exact hf

end Layout

end CommitGolfCandidate.C9
