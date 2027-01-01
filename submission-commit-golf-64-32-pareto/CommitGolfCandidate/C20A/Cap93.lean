import CommitGolfCandidate.C20A.Root

/-! # P93: what the permutation-cap code computes (memory level)

`capOps` (C20A/Blocks.lean) is the op list certified for the cap code by `check_cap` (HighCode).
This file shows what playing it does to memory: every 200-byte window at address 0 is assembled
from the 64-bit words of its children (missing children zero, the level constant at byte 168),
and the low 256 bits of the forward permutation of the window land in the destination slot.

The window is described word by word (`capInv`, `winWord`), and `capWindowW` is the canonical
1600-bit vector with given words; `eq_of_words` identifies any vector with the same 25 words. -/

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

attribute [local irreducible] rd put

/-! ### Window slots -/

/-- Inverse of `capDst`: the child word stored at window byte `p` (`none` at the constant, byte 168). -/
def capInv (p : Nat) : Option Nat :=
  if p ≤ 160 then some (p/8) else if p = 176 then some 21 else if p = 192 then some 22
  else if p = 184 then some 23 else none

theorem capDst_le (w : Nat) : capDst w ≤ 192 := by
  unfold capDst; split_ifs <;> omega

theorem capDst_inv : ∀ k, k < 24 → ∀ i, i < 25 → (capDst k = 8*i ↔ capInv (8*i) = some k) := by
  decide

theorem capInv_lt : ∀ i, i < 25 → ∀ w, capInv (8*i) = some w → w < 24 := by
  decide

/-- Window word `i` (bytes `8i .. 8i+8`) given the child words `f` and the constant `c`. -/
def winWord (f : Nat → BitVec 64) (c : BitVec 64) (i : Nat) : BitVec 64 :=
  match capInv (8*i) with
  | some w => f w
  | none => c

/-! ### Memory after the word moves of one window -/

/-- Memory after the first `k` word moves of a window whose sources are read from `m`. -/
def winMem (m : Mem) (src n : Nat) : Nat → Mem
  | 0 => m
  | k+1 => put (winMem m src n k) (capDst k) (if k < 4*n then rd m (src+8*k) 64 else (0 : BitVec 64))

theorem winMem_frame (m : Mem) (src n k : Nat) : Frame m (winMem m src n k) 0 200 := by
  induction k with
  | zero => intro _ _; rfl
  | succ k ih => exact ih.more (Nat.zero_le _) (by have := capDst_le k; omega)

theorem rd64_put64 (m : Mem) (a p : Nat) (v : BitVec 64) (ha : a % 8 = 0) (hp : p % 8 = 0) :
    rd (put m a v) p 64 = if a = p then v else rd m p 64 := by
  split
  · rename_i e; subst e; exact selfRead _ _ _
  · exact far _ _ (by omega)

theorem capDst_al (w : Nat) : capDst w % 8 = 0 := by
  unfold capDst; split_ifs <;> omega

theorem winMem_slot (m : Mem) (src n : Nat) :
    ∀ k, k ≤ 24 → ∀ i, i < 25 → rd (winMem m src n k) (8*i) 64 =
      match capInv (8*i) with
      | some w => if w < k then (if w < 4*n then rd m (src+8*w) 64 else 0) else rd m (8*i) 64
      | none => rd m (8*i) 64 := by
  intro k
  induction k with
  | zero =>
    intro _ i _
    cases capInv (8*i) <;> simp [winMem]
  | succ k ih =>
    intro hk i hi
    rw [winMem, rd64_put64 _ _ _ _ (capDst_al k) (by omega), ih (by omega) i hi]
    have inv := capDst_inv k (by omega) i hi
    cases hc : capInv (8*i) with
    | none =>
      have : capDst k ≠ 8*i := fun e => by rw [inv.mp e] at hc; cases hc
      simp [this]
    | some w =>
      by_cases e : capDst k = 8*i
      · have hw : w = k := by rw [inv.mp e] at hc; cases hc; rfl
        subst hw; simp [e]
      · have hw : w ≠ k := fun h => e (inv.mpr (by rw [hc, h]))
        simp only [e, if_false]
        by_cases lt : w < k
        · simp [lt, show w < k+1 by omega]
        · simp [lt, show ¬ w < k+1 by omega]

/-! ### Playing one window -/

theorem play_capWin_prefix (b : Ctx) (src n : Nat) (hs : 200 ≤ src) (hb : src + 192 < modulus) :
    ∀ k, k ≤ 24 → ∀ d : Data, d.u = 0 →
      (play b 0 0 d ((List.range k).flatMap (capWord src n))).m = winMem d.m src n k ∧
      (play b 0 0 d ((List.range k).flatMap (capWord src n))).u = 0 ∧
      (play b 0 0 d ((List.range k).flatMap (capWord src n))).q = d.q := by
  intro k
  induction k with
  | zero => intro _ d hu; exact ⟨rfl, hu, rfl⟩
  | succ k ih =>
    intro hk d hu
    obtain ⟨hm, hu', hq⟩ := ih (by omega) d hu
    rw [List.range_succ, List.flatMap_append, play_add, List.flatMap_singleton]
    generalize play b 0 0 d ((List.range k).flatMap (capWord src n)) = e at hm hu' hq
    have dk : capDst k < modulus := by have := capDst_le k; unfold modulus; omega
    unfold capWord
    split
    · rename_i lt
      have sk : src + 8*k < modulus := by omega
      simp only [play, List.foldl_cons, List.foldl_nil, tick, val_con sk, val_con dk]
      refine ⟨?_, hu', hq⟩
      rw [hm, winMem, if_pos lt, (winMem_frame d.m src n k).read (by omega)]
    · rename_i lt
      simp only [play, List.foldl_cons, List.foldl_nil, tick, val_con dk]
      refine ⟨?_, hu', hq⟩
      rw [hm, winMem, if_neg lt, hu']

theorem play_capWin (b : Ctx) (src n : Nat) (hs : 200 ≤ src) (hb : src + 192 < modulus)
    (d : Data) (hu : d.u = 0) :
    (play b 0 0 d (capWin src n)).m = winMem d.m src n 24 ∧
    (play b 0 0 d (capWin src n)).u = 0 ∧ (play b 0 0 d (capWin src n)).q = d.q :=
  play_capWin_prefix b src n hs hb 24 le_rfl d hu

/-- The words of the assembled window. -/
theorem capWin_words (b : Ctx) (src n : Nat) (hs : 200 ≤ src) (hb : src + 192 < modulus)
    (d : Data) (hu : d.u = 0) (i : Nat) (hi : i < 25) :
    rd (play b 0 0 d (capWin src n)).m (8*i) 64 =
      winWord (fun w => if w < 4*n then rd d.m (src+8*w) 64 else 0) (rd d.m 168 64) i := by
  rw [(play_capWin b src n hs hb d hu).1, winMem_slot d.m src n 24 le_rfl i hi, winWord]
  cases hc : capInv (8*i) with
  | none =>
    have key : ∀ i, i < 25 → capInv (8*i) = none → 8*i = 168 := by decide
    simp [key i hi hc]
  | some w => simp [capInv_lt i hi w hc]

/-! ### Canonical window vectors -/

/-- The 1600-bit vector whose 64-bit word `i` is `F i`. -/
def capWindowW (F : Nat → BitVec 64) : BitVec 1600 :=
  rd (fun k => (F (k/64)).getLsbD (k%64)) 0 1600

theorem capWindowW_word (F : Nat → BitVec 64) (i : Nat) (hi : i < 25) :
    (capWindowW F).extractLsb' (64*i) 64 = F i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_extractLsb', decide_eq_true hj, Bool.true_and, capWindowW,
    bit_rd _ _ (by omega)]
  simp only [Nat.mul_zero, Nat.zero_add]
  rw [show (64*i+j)/64 = i by omega, show (64*i+j)%64 = j by omega]

theorem eq_of_words {v v' : BitVec 1600}
    (h : ∀ i, i < 25 → v.extractLsb' (64*i) 64 = v'.extractLsb' (64*i) 64) : v = v' := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have e := congrArg (fun u : BitVec 64 => u.getLsbD (j%64)) (h (j/64) (by omega))
  simp only [BitVec.getLsbD_extractLsb', show j%64 < 64 by omega, decide_true, Bool.true_and,
    show 64*(j/64)+j%64 = j by omega] at e
  exact e

theorem window_eq (m : Mem) (F : Nat → BitVec 64) (h : ∀ i, i < 25 → rd m (8*i) 64 = F i) :
    rd m 0 1600 = capWindowW F := by
  apply eq_of_words
  intro i hi
  rw [capWindowW_word F i hi, show 64*i = 8*(8*i) by omega, slice _ _ _ (by omega), Nat.zero_add,
    h i hi]

/-! ### One window followed by its permutation call -/

/-- Child words of a window: word `w` is word `w % 4` of child `w / 4`, zero past `n` children. -/
def childWords (ch : Nat → Dg) (n w : Nat) : BitVec 64 :=
  if w < 4*n then (ch (w/4)).extractLsb' (64*(w%4)) 64 else 0

/-- A cap node from its children `ch 0 .. ch (n-1)` and the level constant `c`. -/
def capNodeW (perm : BitVec 1600 → BitVec 1600) (c : BitVec 64) (ch : Nat → Dg) (n : Nat) : Dg :=
  (perm (capWindowW (winWord (childWords ch n) c))).extractLsb' 0 256

theorem play_capWinOps (b : Ctx) (src n dst : Nat) (ch : Nat → Dg)
    (hs : 200 ≤ src) (hb : src + 192 < modulus) (hd : 200 ≤ dst) (hdb : dst < modulus)
    (d : Data) (hu : d.u = 0)
    (hch : ∀ c, c < n → rd d.m (src+32*c) 256 = ch c) :
    let e := play b 0 0 d (capWinOps src n dst)
    rd e.m dst 256 = capNodeW b.o.permutation (rd d.m 168 64) ch n ∧
    Frame d.m (play b 0 0 d (capWin src n)).m 0 200 ∧
    Frame (play b 0 0 d (capWin src n)).m e.m dst (dst+200) ∧
    rd e.m 168 64 = rd d.m 168 64 ∧ e.u = 0 ∧ e.q = d.q := by
  intro e
  obtain ⟨wm, wu, wq⟩ := play_capWin b src n hs hb d hu
  have win : rd (play b 0 0 d (capWin src n)).m 0 1600 =
      capWindowW (winWord (childWords ch n) (rd d.m 168 64)) := by
    apply window_eq
    intro i hi
    rw [capWin_words b src n hs hb d hu i hi]
    unfold winWord
    cases capInv (8*i) with
    | none => rfl
    | some w =>
      simp only [childWords]
      split
      · rename_i lt
        have p := part (hch (w/4) (by omega)) (8*(w%4)) (l := 64) (by omega)
        rw [show src+32*(w/4)+8*(w%4) = src+8*w by omega,
          show 8*(8*(w%4)) = 64*(w%4) by omega] at p
        exact p
      · rfl
  have ee : e = tick b 0 0 (play b 0 0 d (capWin src n)) (.perm (con 0) (con dst)) := by
    show play b 0 0 d (capWin src n ++ _) = _
    rw [play_add]; rfl
  have pw : PERMUTATION_WIDTH = 1600 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ee]
    simp only [tick, val_con hdb, val_con (n := 0) (by decide)]
    rw [inside _ _ le_rfl (by omega), Nat.sub_self, Nat.mul_zero, win]
    rfl
  · rw [wm]; exact winMem_frame d.m src n 24
  · rw [ee]
    simp only [tick, val_con hdb]
    exact Frame.write le_rfl (by omega)
  · rw [ee]
    simp only [tick, val_con hdb]
    rw [far _ _ (by omega), wm]
    have := winMem_slot d.m src n 24 le_rfl 21 (by decide)
    simpa [capInv] using this
  · rw [ee]; simpa [tick] using wu
  · rw [ee]; simpa [tick] using wq

/-! ### The whole cap -/

theorem rangePlay (b : Ctx) (f : Nat → List Act) (I : Nat → Data → Prop) (n : Nat)
    (step : ∀ k, k < n → ∀ d, I k d → I (k+1) (play b 0 0 d (f k))) :
    ∀ d, I 0 d → I n (play b 0 0 d ((List.range n).flatMap f)) := by
  induction n with
  | zero => intro d h; exact h
  | succ n ih =>
    intro d h
    rw [List.range_succ, List.flatMap_append, play_add, List.flatMap_singleton]
    exact step n (Nat.lt_succ_self n) _ (ih (fun k hk => step k (Nat.lt_succ_of_lt hk)) d h)

theorem play_capHead (b : Ctx) (c : Nat) (d : Data) (hc : c < modulus) :
    (play b 0 0 d (capHead c)).m = put d.m 168 (BitVec.ofNat 64 c) ∧
    (play b 0 0 d (capHead c)).u = 0 ∧ (play b 0 0 d (capHead c)).q = d.q := by
  simp only [capHead, play, List.foldl_cons, List.foldl_nil, tick, val_con (n := 168) (by decide),
    val_con (n := 0) (by decide), val_con hc]
  refine ⟨?_, ?_, ?_⟩ <;> first | trivial | rfl | simp

abbrev capC1 : BitVec 64 := BitVec.ofNat 64 281474976710656
abbrev capC2 : BitVec 64 := BitVec.ofNat 64 562949953421312
abbrev capC3 : BitVec 64 := BitVec.ofNat 64 1125899906842624

/-- `T_j`: level 1 over the height-17 nodes `128 + 6j + c`. -/
def capT (perm : BitVec 1600 → BitVec 1600) (tree : Tree) (j : Nat) : Dg :=
  capNodeW perm capC1 (fun c => tree (128+6*j+c)) (if j < 21 then 6 else 2)
/-- `U_k`: level 2 over `T_{5k+c}`. -/
def capU (perm : BitVec 1600 → BitVec 1600) (tree : Tree) (k : Nat) : Dg :=
  capNodeW perm capC2 (fun c => capT perm tree (5*k+c)) (if k < 4 then 5 else 2)
/-- The root: level 3 over `U_0 .. U_4`. -/
def capR (perm : BitVec 1600 → BitVec 1600) (tree : Tree) : Dg :=
  capNodeW perm capC3 (fun c => capU perm tree c) 5

abbrev heapBase : Nat := 4311744512
abbrev heapTop : Nat := 4311748608   -- nodeAt 128

theorem nodeAt_ge {j : Nat} (h : 128 ≤ j) : heapTop ≤ nodeAt j := by
  unfold nodeAt heapTop; omega

/-- State after the cap: the band above height 17 and the saved replies are untouched,
the 22 + 5 cap nodes and the root sit in their trapdoor slots. -/
structure CapDone (b : Ctx) (msg : MessageAt) (tree : Tree) (m : Mem) (q : Nat) : Prop where
  endTape : q = 16777216
  saved : ∀ i, i < 16777216 → Saved b msg m i
  heap : ∀ j, 128 ≤ j → j < 524288 → Known tree m j
  tnodes : ∀ j, j < 22 → rd m (heapBase + 32*(32+j)) 256 = capT b.o.permutation tree j
  unodes : ∀ k, k < 5 → rd m (heapBase + 32*(16+k)) 256 = capU b.o.permutation tree k
  root : rd m (heapBase + 32) 256 = capR b.o.permutation tree

/-- Children of the height-17 layer read back from a band. -/
theorem band_child {b : Ctx} {msg : MessageAt} {tree : Tree} {m0 m : Mem} {q : Nat}
    (band : Band b msg tree 128 m0 q) (fr : Frame m0 m 0 heapTop) (x : Nat)
    (lo : 128 ≤ x) (hi : x < 256) : rd m (heapBase + 32*x) 256 = tree x := by
  have k := (band.heap x lo (by omega)).1
  have nt : ¬ TagC x := by unfold TagC; omega
  simp only [nt, if_false, Node] at k
  rw [nodeLow (by omega)] at k
  rw [fr.read (by right; unfold heapTop heapBase; omega)]
  exact k

/-- Level 1, after `j` windows. -/
def L1 (b : Ctx) (msg : MessageAt) (tree : Tree) (d0 : Data) (j : Nat) (d : Data) : Prop :=
  d.u = 0 ∧ d.q = d0.q ∧ rd d.m 168 64 = capC1 ∧ Frame d0.m d.m 0 heapTop ∧
  ∀ j', j' < j → rd d.m (heapBase + 1024 + 32*j') 256 = capT b.o.permutation tree j'

theorem level1 (b : Ctx) (msg : MessageAt) (tree : Tree) (d0 : Data) (q0 : Nat)
    (band : Band b msg tree 128 d0.m q0) :
    ∀ d, L1 b msg tree d0 0 d → L1 b msg tree d0 22 (play b 0 0 d capL1) := by
  apply rangePlay b capW1 (L1 b msg tree d0) 22
  intro j hj d ⟨hu, hq, hc, fr, ht⟩
  simp only [capW1]
  have src_eq : 4311748608 + 192*j = heapBase + 32*(128+6*j) := by unfold heapBase; omega
  obtain ⟨node, f1, f2, c168, eu, eq⟩ := play_capWinOps b (4311748608+192*j) (if j < 21 then 6 else 2)
    (4311745536+32*j) (fun c => tree (128+6*j+c)) (by omega) (by unfold modulus; omega)
    (by omega) (by unfold modulus; omega) d hu (by
      intro c hc'
      rw [show 4311748608 + 192*j + 32*c = heapBase + 32*(128+6*j+c) by unfold heapBase; omega]
      exact band_child band fr _ (by omega) (by split at hc' <;> omega))
  refine ⟨eu, eq.trans hq, c168.trans hc, ?_, ?_⟩
  · exact (fr.chain (f1.grow le_rfl (by unfold heapTop; omega))).chain
      (f2.grow (Nat.zero_le _) (by unfold heapTop; omega))
  · intro j' hj'
    by_cases e : j' = j
    · subst e
      rw [show heapBase + 1024 + 32*j' = 4311745536 + 32*j' by unfold heapBase; omega]
      rw [node, hc]; rfl
    · have lt : j' < j := by omega
      rw [f2.read (by left; omega), f1.read (by right; unfold heapBase; omega)]
      exact ht j' lt

/-- Level 2, after `k` windows. -/
def L2 (b : Ctx) (tree : Tree) (d0 : Data) (k : Nat) (d : Data) : Prop :=
  d.u = 0 ∧ d.q = d0.q ∧ rd d.m 168 64 = capC2 ∧ Frame d0.m d.m 0 heapTop ∧
  (∀ j, j < 22 → rd d.m (heapBase + 1024 + 32*j) 256 = capT b.o.permutation tree j) ∧
  ∀ k', k' < k → rd d.m (heapBase + 512 + 32*k') 256 = capU b.o.permutation tree k'

theorem level2 (b : Ctx) (tree : Tree) (d0 : Data) :
    ∀ d, L2 b tree d0 0 d → L2 b tree d0 5 (play b 0 0 d capL2) := by
  apply rangePlay b capW2 (L2 b tree d0) 5
  intro k hk d ⟨hu, hq, hc, fr, ht, hU⟩
  simp only [capW2]
  obtain ⟨node, f1, f2, c168, eu, eq⟩ := play_capWinOps b (4311745536+160*k) (if k < 4 then 5 else 2)
    (4311745024+32*k) (fun c => capT b.o.permutation tree (5*k+c)) (by omega)
    (by unfold modulus; omega) (by omega) (by unfold modulus; omega) d hu (by
      intro c hc'
      rw [show 4311745536 + 160*k + 32*c = heapBase + 1024 + 32*(5*k+c) by unfold heapBase; omega]
      exact ht _ (by split at hc' <;> omega))
  refine ⟨eu, eq.trans hq, c168.trans hc, ?_, ?_, ?_⟩
  · exact (fr.chain (f1.grow le_rfl (by unfold heapTop; omega))).chain
      (f2.grow (Nat.zero_le _) (by unfold heapTop; omega))
  · intro j hj
    rw [f2.read (by right; unfold heapBase; omega), f1.read (by right; unfold heapBase; omega)]
    exact ht j hj
  · intro k' hk'
    by_cases e : k' = k
    · subst e
      rw [show heapBase + 512 + 32*k' = 4311745024 + 32*k' by unfold heapBase; omega]
      rw [node, hc]; rfl
    · have lt : k' < k := by omega
      rw [f2.read (by left; unfold heapBase; omega), f1.read (by right; unfold heapBase; omega)]
      exact hU k' lt

theorem capMap (b : Ctx) (msg : MessageAt) (tree : Tree) :
    Maps b 0 0 capOps (Band b msg tree 128) (CapDone b msg tree) := by
  intro d0 band
  -- level 1
  obtain ⟨h1m, h1u, h1q⟩ := play_capHead b 281474976710656 d0 (by decide)
  set e1 := play b 0 0 d0 (capHead 281474976710656) with he1
  have fr1 : Frame d0.m e1.m 0 heapTop := by
    rw [h1m]; exact Frame.write (Nat.zero_le _) (by unfold heapTop; omega)
  have l1 := level1 b msg tree d0 d0.q band e1 ⟨h1u, h1q, by rw [h1m]; exact selfRead _ _ _, fr1,
    fun _ h => absurd h (Nat.not_lt_zero _)⟩
  set e2 := play b 0 0 e1 capL1 with he2
  obtain ⟨u2, q2, _, fr2, t2⟩ := l1
  -- level 2
  obtain ⟨h3m, h3u, h3q⟩ := play_capHead b 562949953421312 e2 (by decide)
  set e3 := play b 0 0 e2 (capHead 562949953421312) with he3
  have w3 : Frame e2.m e3.m 168 176 := by rw [h3m]; exact Frame.write le_rfl (by omega)
  have l2 := level2 b tree d0 e3 ⟨h3u, h3q.trans q2, by rw [h3m]; exact selfRead _ _ _,
    fr2.chain (w3.grow (Nat.zero_le _) (by unfold heapTop; omega)),
    fun j hj => by rw [w3.read (by right; unfold heapBase; omega)]; exact t2 j hj,
    fun _ h => absurd h (Nat.not_lt_zero _)⟩
  set e4 := play b 0 0 e3 capL2 with he4
  obtain ⟨u4, q4, _, fr4, t4, U4⟩ := l2
  -- level 3
  obtain ⟨h5m, h5u, h5q⟩ := play_capHead b 1125899906842624 e4 (by decide)
  set e5 := play b 0 0 e4 (capHead 1125899906842624) with he5
  have w5 : Frame e4.m e5.m 168 176 := by rw [h5m]; exact Frame.write le_rfl (by omega)
  obtain ⟨node, f1, f2, _, _, eq6⟩ := play_capWinOps b 4311745024 5 4311744544
    (fun c => capU b.o.permutation tree c) (by omega) (by unfold modulus; omega) (by omega)
    (by unfold modulus; omega) e5 h5u (by
      intro c hc
      rw [show 4311745024 + 32*c = heapBase + 512 + 32*c by unfold heapBase; omega,
        w5.read (by right; unfold heapBase; omega)]
      exact U4 c hc)
  have fin : play b 0 0 d0 capOps = play b 0 0 e5 (capWinOps 4311745024 5 4311744544) := by
    simp only [capOps, play_add, he1, he2, he3, he4, he5] <;> rfl
  have fr6 : Frame d0.m (play b 0 0 e5 (capWinOps 4311745024 5 4311744544)).m 0 heapTop :=
    (((fr4.chain (w5.grow (Nat.zero_le _) (by unfold heapTop; omega))).chain
      (f1.grow le_rfl (by unfold heapTop; omega))).chain
      (f2.grow (Nat.zero_le _) (by unfold heapTop; omega)))
  rw [fin]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eq6, h5q, q4, band.endTape]
  · intro i hi
    exact fr6.saved (band.saved i hi) (by right; unfold spanAt heapTop; omega)
  · intro j lo hi
    exact (band.heap j lo hi).frame fr6 (by right; exact nodeAt_ge lo)
  · intro j hj
    rw [f2.read (by right; unfold heapBase; omega), f1.read (by right; unfold heapBase; omega),
      w5.read (by right; unfold heapBase; omega),
      show heapBase + 32*(32+j) = heapBase + 1024 + 32*j by omega]
    exact t4 j hj
  · intro k hk
    rw [f2.read (by right; unfold heapBase; omega), f1.read (by right; unfold heapBase; omega),
      w5.read (by right; unfold heapBase; omega),
      show heapBase + 32*(16+k) = heapBase + 512 + 32*k by omega]
    exact U4 k hk
  · rw [show heapBase + 32 = 4311744544 by rfl, node, h5m, selfRead]; rfl

/-! ### Root copy -/

def Final93 (b : Ctx) (msg : MessageAt) (tree : Tree) : Inv :=
  fun m q => CapDone b msg tree m q ∧ rd m rootAddr 256 = rd m heapRoot 256

theorem rootMap93 (b : Ctx) (msg : MessageAt) (tree : Tree) :
    Maps b 0 0 rootOps (CapDone b msg tree) (Final93 b msg tree) := by
  intro d p
  obtain ⟨r,e⟩ := copyWhole b d
  refine ⟨⟨p.endTape, ?_, ?_, ?_, ?_, ?_⟩, r.trans (e.read (by decide)).symm⟩
  · intro i hi
    exact e.saved (p.saved i hi) (by unfold spanAt rootAddr;omega)
  · intro j lo hi
    exact (p.heap j lo hi).frame e (by unfold nodeAt rootAddr;omega)
  · intro j hj
    rw [e.read (by right; unfold rootAddr heapBase; omega)]; exact p.tnodes j hj
  · intro k hk
    rw [e.read (by right; unfold rootAddr heapBase; omega)]; exact p.unodes k hk
  · rw [e.read (by right; unfold rootAddr heapBase; omega)]; exact p.root

/-! ### Bridge to the appended window of the specification -/

theorem capWindowW_congr {F G : Nat → BitVec 64} (h : ∀ i, i < 25 → F i = G i) :
    capWindowW F = capWindowW G := by
  apply eq_of_words
  intro i hi
  rw [capWindowW_word F i hi, capWindowW_word G i hi, h i hi]

theorem ext64_getLsbD {w : Nat} (d : BitVec w) (s i : Nat) :
    (d.extractLsb' s 64).getLsbD i = if i < 64 then d.getLsbD (s + i) else false := by
  rw [BitVec.getLsbD_extractLsb']; by_cases h : i < 64 <;> simp [h]

/-- The specification's window expression (`P93.capWindow` unfolded) is the canonical window. -/
theorem winWord_lo (c : BitVec 64) (ch : Nat → Dg) (i : Nat) (hi : i ≤ 20) :
    winWord (childWords ch 6) c i = (ch (i/4)).extractLsb' (64*(i%4)) 64 := by
  unfold winWord capInv
  rewrite [if_pos (by omega), show 8*i/8 = i by omega]
  unfold childWords
  exact if_pos (show i < 4*6 by omega)

set_option maxHeartbeats 1000000 in
theorem appendWindow (c : BitVec 64) (ch : Nat → Dg)
    (h : 64 + 64 + 64 + 64 + 64 + 256 + 256 + 256 + 256 + 256 = 1600) :
    BitVec.cast h ((ch 5).extractLsb' (64*2) 64 ++ (ch 5).extractLsb' (64*3) 64 ++ (ch 5).extractLsb' (64*1) 64 ++ c ++
      (ch 5).extractLsb' (64*0) 64 ++ ch 4 ++ ch 3 ++ ch 2 ++ ch 1 ++ ch 0) =
    capWindowW (winWord (childWords ch 6) c) := by
  apply eq_of_words; intro i hi; rewrite [capWindowW_word _ i hi]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rewrite [ext64_getLsbD, if_pos hj, BitVec.getLsbD_cast]
  repeat rewrite [BitVec.getLsbD_append]
  repeat rewrite [ext64_getLsbD]
  by_cases hlo : i ≤ 20
  · rewrite [winWord_lo c ch i hlo, ext64_getLsbD, if_pos hj]
    have : i/4 = 0 ∨ i/4 = 1 ∨ i/4 = 2 ∨ i/4 = 3 ∨ i/4 = 4 ∨ i/4 = 5 := by omega
    rcases this with e|e|e|e|e|e <;> rewrite [e] <;> (repeat (first | rewrite [if_pos (by omega)] | rewrite [if_neg (by omega)])) <;>
      exact congrArg (BitVec.getLsbD _) (by omega)
  · have : i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
    rcases this with rfl|rfl|rfl|rfl
    · rewrite [show winWord (childWords ch 6) c 21 = c from rfl]
      repeat (first | rewrite [if_pos (by omega)] | rewrite [if_neg (by omega)])
      exact congrArg (BitVec.getLsbD _) (by omega)
    · rewrite [show winWord (childWords ch 6) c 22 = (ch 5).extractLsb' 64 64 from rfl, ext64_getLsbD, if_pos hj]
      repeat (first | rewrite [if_pos (by omega)] | rewrite [if_neg (by omega)])
      exact congrArg (BitVec.getLsbD _) (by omega)
    · rewrite [show winWord (childWords ch 6) c 23 = (ch 5).extractLsb' 192 64 from rfl, ext64_getLsbD, if_pos hj]
      repeat (first | rewrite [if_pos (by omega)] | rewrite [if_neg (by omega)])
      exact congrArg (BitVec.getLsbD _) (by omega)
    · rewrite [show winWord (childWords ch 6) c 24 = (ch 5).extractLsb' 128 64 from rfl, ext64_getLsbD, if_pos hj]
      repeat (first | rewrite [if_pos (by omega)] | rewrite [if_neg (by omega)])
      exact congrArg (BitVec.getLsbD _) (by omega)

/-- Children given by a list of length `n ≤ 6` (missing ones zero) give the same window. -/
theorem winWord_list (c : BitVec 64) (ch : Nat → Dg) (n : Nat) (i : Nat) (hi : i < 25) :
    winWord (childWords ch n) c i =
      winWord (childWords (fun k => ((List.range n).map ch).getD k 0) 6) c i := by
  unfold winWord
  cases hc : capInv (8*i) with
  | none => rfl
  | some w =>
    have hw := capInv_lt i hi w hc
    simp only [childWords]
    by_cases lt : w < 4*n
    · rw [if_pos lt, if_pos (by omega)]
      congr 1
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
      rfl
    · rw [if_neg lt, if_pos (by omega)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_none (by simp; omega)]
      simp

theorem capNodeW_list (perm : BitVec 1600 → BitVec 1600) (c : BitVec 64) (ch : Nat → Dg) (n : Nat) :
    capNodeW perm c ch n =
      (perm (capWindowW (winWord (childWords (fun k => ((List.range n).map ch).getD k 0) 6) c))).extractLsb' 0 256 := by
  unfold capNodeW
  rw [capWindowW_congr (fun i hi => winWord_list c ch n i hi)]

end C20A
