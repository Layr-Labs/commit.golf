import CommitGolfCandidate.C9HNode
import CommitGolfCandidate.C9CHard

/-! # C9 premise 5 (H1): the hardened phase of the commit, with its content

Under a fixed oracle the hardened phase (heights 9 … 16, parents `65535` down to `256`) stores, for
each parent `n`, `hardStore h` of the last state of the tagged chain of its two (canonical) children,
at word `T0 + 4 n`; it changes no other word at or above word 8.

* `HInv heap m0 m n`: the parents above `n` hold their `heap` values, every other word at or above 8
  is as in `m0`;
* `nodes_det`, `loop_det`, `heightA_det`, `heightC_det`, `hard_det`. -/

namespace CommitGolfCandidate.C9
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.RV64
open TwoPermutationPrototype.Sampling
open CommitGolfCandidate.C7 (AS Sim avalid astep ea AValid arun W4 W4_toNat W4_congr W4_of W4_word pack8 ww_same
  ww_ne wwin_in wwin_out rhw3_toNat)
open CommitGolfCandidate.C2.T CommitGolfCandidate.C2.T.Rows
open R1bParents (ip)

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192

/-! ### The invariant -/

/-- The first parent of hardened height `hh` (its parents are `lo hh … 2 lo hh - 1`). -/
def lo (hh : H) : Nat := 2 ^ (15 - hh.val)

theorem lo_ge (hh : H) : 256 ≤ lo hh := by
  unfold lo; have := hh.isLt
  calc 256 = 2 ^ 8 := by norm_num
    _ ≤ 2 ^ (15 - hh.val) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem lo_le (hh : H) : lo hh ≤ 32768 := by
  unfold lo
  calc 2 ^ (15 - hh.val) ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 32768 := by norm_num

/-- The parents of height `hh` in `heap`. -/
def ParH (C : Compression) (heap : Nat → BitVec 256) (hh : H) : Prop :=
  ∀ n, lo hh ≤ n → n < 2 * lo hh → heap n = hardStore hh (C (keyAt C hh
    (first hh (c238 (heap (2 * n))) (c238 (heap (2 * n + 1)))) (k hh - 1)))

/-- The children of every hardened parent are canonical. -/
def Canon (heap : Nat → BitVec 256) : Prop := ∀ j, 512 ≤ j → j < 131072 → (heap j).toNat < 2 ^ 238

/-- The height-8 nodes are in memory. -/
def LowH (heap : Nat → BitVec 256) (m0 : Memory) : Prop :=
  ∀ j, 65536 ≤ j → j < 131072 → W4 m0 (T0 + 4 * j) = heap j

structure HInv (heap : Nat → BitVec 256) (m0 m : Memory) (n : Nat) : Prop where
  done : ∀ j, n < j → j < 65536 → W4 m (T0 + 4 * j) = heap j
  frame : ∀ X, 8 ≤ X → X < T0 + 4 * (n + 1) ∨ T0 + 4 * 65536 ≤ X → m X = m0 X

theorem hinv_start (heap : Nat → BitVec 256) (m0 : Memory) : HInv heap m0 m0 65535 :=
  ⟨fun _ h1 h2 => absurd h2 (by omega), fun _ _ _ => rfl⟩

theorem hinv_congr {heap : Nat → BitVec 256} {m0 m m' : Memory} {n : Nat} (h : HInv heap m0 m n)
    (e : ∀ X, 8 ≤ X → m' X = m X) : HInv heap m0 m' n :=
  have t0 : T0 = 536871428 := rfl
  ⟨fun j h1 h2 => (W4_congr (fun i _ => e _ (by omega))).trans (h.done j h1 h2),
   fun X h1 h2 => (e X h1).trans (h.frame X h1 h2)⟩

theorem hinv_child {heap : Nat → BitVec 256} {m0 m : Memory} {n : Nat} (h : HInv heap m0 m n)
    (low : LowH heap m0) (i : Nat) (h1 : n < i) (h2 : i < 131072) : W4 m (T0 + 4 * i) = heap i := by
  have t0 : T0 = 536871428 := rfl
  by_cases hi : i < 65536
  · exact h.done i h1 hi
  · rw [← low i (by omega) h2]
    exact W4_congr (fun q _ => h.frame _ (by omega) (Or.inr (by omega)))

theorem hinv_step {heap : Nat → BitVec 256} {m0 m m' : Memory} {n : Nat} (h : HInv heap m0 m n)
    (hn : 0 < n) (hn' : n < 65536) (hv : W4 m' (T0 + 4 * n) = heap n)
    (fr : ∀ X, 4 ≤ X → (X < T0 + 4 * n ∨ T0 + 4 * n + 4 ≤ X) → m' X = m X) : HInv heap m0 m' (n - 1) := by
  have t0 : T0 = 536871428 := rfl
  refine ⟨fun j h1 h2 => ?_, fun X h1 h2 => ?_⟩
  · by_cases jn : j = n
    · subst jn; exact hv
    · rw [W4_congr (fun q _ => fr _ (by omega) (Or.inr (by omega)))]
      exact h.done j (by omega) h2
  · rw [fr X (by omega) (by omega)]
    exact h.frame X h1 (by omega)

/-! ### One parent with the full frame -/

theorem rhw3_zero (m : Memory) (A : Nat) (h : (W4 m A).toNat < 2 ^ 238) :
    replaceHalfword (m (A + 3)) 3 0 = m (A + 3) := by
  apply BitVec.eq_of_toNat_eq
  rw [rhw3_toNat]
  have e := W4_toNat m A
  have h46 : (m (A + 3)).toNat < 2 ^ 48 := by
    have : 2 ^ 192 * (m (A + 3)).toNat < 2 ^ 238 := by omega
    have e2 : (2 : Nat) ^ 238 = 2 ^ 192 * 2 ^ 46 := by norm_num
    rw [e2] at this
    exact lt_trans (Nat.lt_of_mul_lt_mul_left this) (by norm_num)
  have z : (0 : BitVec 16).toNat = 0 := rfl
  rw [z, Nat.mod_eq_of_lt h46]
  omega

theorem nodes_det (oracle : Oracle) (heap : Nat → BitVec 256) (m0 : Memory) (hh : H) (L : Nat)
    (msk : BitVec 12) (ok : ∀ j < 32, NodeOK L (k hh) msk j) (Lb : L + (k hh + 9) * 32 ≤ 262071)
    (hM : signExtend12 msk = BitVec.ofNat 64 (2 ^ (b hh - 224) - 1))
    (par : ParH oracle.compression heap hh) (can : Canon heap) (low : LowH heap m0)
    (n0 : Nat) (hn0 : lo hh + 31 ≤ n0) (hn1 : n0 < 2 * lo hh) :
    ∀ (c j : Nat) (st : MachineState) (a : AS), j + c ≤ 32 → Sim st a → st.pc = ip (L + (k hh + 9) * j) →
      a.get .x25 = wordAddress (T0 + 8 * n0) → a.get .x26 = wordAddress (T0 + 4 * n0) → a.get .x5 = 0 →
      a.get .x11 = 64 → a.get .x13 = 0 → a.get .x28 = BitVec.ofNat 64 (hh.val + 10) →
      ChainPadA a.m 0 hh → HInv heap m0 a.m (n0 - j) →
      Det oracle (hnodes (k hh) msk j c st) (fun u => ∃ a', Sim u a' ∧ Keeps a a' ∧
        u.pc = ip (L + (k hh + 9) * (j + c)) ∧ ChainPadA a'.m 0 hh ∧ HInv heap m0 a'.m (n0 - j - c)) := by
  have l1 := lo_ge hh
  have l2 := lo_le hh
  have t0 : T0 = 536871428 := rfl
  intro c
  induction c with
  | zero =>
    intro j st a _ hs pc _ _ _ _ _ _ cp hi
    exact Det.pure oracle ⟨a, hs, Keeps.refl a, by simpa using pc, cp, by simpa using hi⟩
  | succ c ih =>
    intro j st a hjc hs pc h25 h26 h5 h11 h13 h28 cp hi
    show Det oracle (hnode (k hh) msk j st >>= hnodes (k hh) msk (j + 1) c) _
    obtain ⟨n, hn⟩ : ∃ n, n = n0 - j := ⟨_, rfl⟩
    rw [← hn] at hi
    have cl := hinv_child hi low (2 * n) (by omega) (by omega)
    have ch := hinv_child hi low (2 * n + 1) (by omega) (by omega)
    have e1 : T0 + 8 * n0 - 8 * j = T0 + 4 * (2 * n) := by omega
    have e2 : T0 + 8 * n0 - 8 * j + 4 = T0 + 4 * (2 * n + 1) := by omega
    have e3 : T0 + 4 * n0 - 4 * j = T0 + 4 * n := by omega
    have can1 := can (2 * n) (by omega) (by omega)
    have can2 := can (2 * n + 1) (by omega) (by omega)
    have node := node_det oracle hh L msk j (ok j (by omega))
      (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (k hh + 9) (show j + 1 ≤ 32 by omega)) L) Lb)
      st a (T0 + 8 * n0) (T0 + 4 * n0) hs pc h25 h26 h5 h11 h13 h28 hM (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) cp (by rw [e1, cl]; exact can1) (by rw [e2, ch]; exact can2)
    refine Det.bind (Det.mono node (fun u hu => ?_))
    obtain ⟨a1, hs1, kp1, pc1, cp1, hv1, tag1, fr1⟩ := hu
    have hv : W4 a1.m (T0 + 4 * n) = heap n := by
      rw [← e3, hv1, e2, e1, cl, ch]; exact (par n (by omega) (by omega)).symm
    have fr : ∀ X, 4 ≤ X → (X < T0 + 4 * n ∨ T0 + 4 * n + 4 ≤ X) → a1.m X = a.m X := by
      intro X h1 h2
      by_cases x7 : X = T0 + 8 * n0 - 8 * j + 7
      · subst x7
        rw [tag1, show T0 + 8 * n0 - 8 * j + 7 = (T0 + 4 * (2 * n + 1)) + 3 by omega]
        exact rhw3_zero a.m _ (by rw [ch]; exact can2)
      · exact fr1 X h1 x7 (by omega)
    have hi1 := hinv_step hi (by omega) (by omega) hv fr
    have r (g : Reg) (n7 : g ≠ .x7) (n10 : g ≠ .x10) (n12 : g ≠ .x12) : a1.get g = a.get g := kp1 g n7 n10 n12
    refine Det.mono (ih (j + 1) u a1 (by omega) hs1 pc1 ((r _ (by decide) (by decide) (by decide)).trans h25)
      ((r _ (by decide) (by decide) (by decide)).trans h26) ((r _ (by decide) (by decide) (by decide)).trans h5)
      ((r _ (by decide) (by decide) (by decide)).trans h11) ((r _ (by decide) (by decide) (by decide)).trans h13)
      ((r _ (by decide) (by decide) (by decide)).trans h28) cp1 (by rw [show n0 - (j + 1) = n - 1 by omega]; exact hi1))
      (fun x ⟨a', hx, kp, px, cpx, hix⟩ => ⟨a', hx, kp1.trans kp, by rw [px, show j + 1 + c = j + (c + 1) by omega],
        cpx, by rw [show n0 - j - (c + 1) = n0 - (j + 1) - c by omega]; exact hix⟩)

/-! ### The block loop of one height -/

theorem tail_m (a : AS) : (arun a blockTail).m = a.m := by
  simp only [arun, blockTail, List.foldl_cons, List.foldl_nil, astep, AS.m_set]

theorem loop_det (oracle : Oracle) (heap : Nat → BitVec 256) (m0 : Memory) (hh : H) (L : Nat) (msk : BitVec 12)
    (o : BitVec 13) (lc : LoopCode L (k hh) msk o) (hM : signExtend12 msk = BitVec.ofNat 64 (2 ^ (b hh - 224) - 1))
    (par : ParH oracle.compression heap hh) (can : Canon heap) (low : LowH heap m0) :
    ∀ (c : Nat) (st : MachineState) (a : AS) (n0 : Nat), 0 < c → n0 = lo hh - 1 + 32 * c → 32 * c ≤ lo hh →
      Sim st a → st.pc = ip L →
      a.get .x25 = wordAddress (T0 + 8 * n0) → a.get .x26 = wordAddress (T0 + 4 * n0) →
      a.get .x27 = wordAddress (T0 + 4 * (lo hh - 1)) →
      a.get .x5 = 0 → a.get .x11 = 64 → a.get .x13 = 0 → a.get .x28 = BitVec.ofNat 64 (hh.val + 10) →
      ChainPadA a.m 0 hh → HInv heap m0 a.m n0 →
      Det oracle (hloop (k hh) msk (.BNE .x26 .x27 o) c st) (fun u => ∃ a', Sim u a' ∧ KeepsL a a' ∧
        a'.get .x25 = wordAddress (T0 + 8 * (lo hh - 1)) ∧ a'.get .x26 = wordAddress (T0 + 4 * (lo hh - 1)) ∧
        u.pc = ip (L + 32 * (k hh + 9) + 3) ∧ ChainPadA a'.m 0 hh ∧ HInv heap m0 a'.m (lo hh - 1)) := by
  have l1 := lo_ge hh
  have l2 := lo_le hh
  have t0 : T0 = 536871428 := rfl
  intro c
  induction c with
  | zero => intro _ _ _ h; omega
  | succ c ih =>
    intro st a n0 _ hn0 hc hs pc h25 h26 h27 h5 h11 h13 h28 cp hi
    have nodes := nodes_det oracle heap m0 hh L msk lc.nodes (by have := lc.bound; omega) hM par can low n0
      (by omega) (by omega) 32 0 st a (by omega) hs (by simpa using pc) h25 h26 h5 h11 h13 h28 cp
      (by simpa using hi)
    show Det oracle (hblock (k hh) msk (.BNE .x26 .x27 o) st >>= hloop (k hh) msk (.BNE .x26 .x27 o) c) _
    refine Det.bind ?_
    unfold hblock
    refine Det.bind (Det.mono nodes (fun u hu => ?_))
    obtain ⟨a1, hs1, kp1, pc1, cp1, hi1⟩ := hu
    have r1 (g : Reg) (n7 : g ≠ .x7) (n10 : g ≠ .x10) (n12 : g ≠ .x12) : a1.get g = a.get g := kp1 g n7 n10 n12
    have t25 : a1.get .x25 = wordAddress (T0 + 8 * n0) := (r1 _ (by decide) (by decide) (by decide)).trans h25
    have t26 : a1.get .x26 = wordAddress (T0 + 4 * n0) := (r1 _ (by decide) (by decide) (by decide)).trans h26
    refine Det.bind (Det.mono (Det.of_step oracle (step_ops blockTail u a1 (L + 32 * (k hh + 9)) hs1
      ⟨trivial, trivial, trivial⟩ rfl lc.tail
      (by have := lc.bound; show L + 32 * (k hh + 9) + 2 ≤ 262071; omega)
      (by rw [pc1]; congr 1; ring))) (fun v hv => ?_))
    obtain ⟨hs2, pc2⟩ := hv
    have e25 : a1.get .x25 + signExtend12 (off (-2048)) = wordAddress (T0 + 8 * (n0 - 32)) := by
      rw [t25, se_2048, wa_sub _ 256 (by omega) (by omega), show T0 + 8 * n0 - 256 = T0 + 8 * (n0 - 32) by omega]
    have e26 : a1.get .x26 + signExtend12 (off (-1024)) = wordAddress (T0 + 4 * (n0 - 32)) := by
      rw [t26, se_1024, wa_sub _ 128 (by omega) (by omega), show T0 + 4 * n0 - 128 = T0 + 4 * (n0 - 32) by omega]
    have g2 : ∀ r : Reg, (arun a1 blockTail).get r = if r = .x26 then wordAddress (T0 + 4 * (n0 - 32)) else
        if r = .x25 then wordAddress (T0 + 8 * (n0 - 32)) else a1.get r := by
      intro r
      simp only [arun, blockTail, List.foldl_cons, List.foldl_nil, astep, AS.get_set, e25]
      simp only [reduceCtorEq, ↓reduceIte, e26, ne_eq, not_false_eq_true, and_true]
    have kl : KeepsL a (arun a1 blockTail) := fun r x7 x10 x12 x25 x26 => by
      rw [g2]; simp only [x25, x26, ↓reduceIte]; exact kp1 r x7 x10 x12
    have y26 : (arun a1 blockTail).get .x26 = wordAddress (T0 + 4 * (n0 - 32)) := by rw [g2]; simp
    have y25 : (arun a1 blockTail).get .x25 = wordAddress (T0 + 8 * (n0 - 32)) := by rw [g2]; simp
    have y27 : (arun a1 blockTail).get .x27 = wordAddress (T0 + 4 * (lo hh - 1)) := by
      rw [g2]; simp only [reduceCtorEq, ↓reduceIte]
      exact (r1 _ (by decide) (by decide) (by decide)).trans h27
    have keep (g : Reg) (n7 : g ≠ .x7) (n10 : g ≠ .x10) (n12 : g ≠ .x12) (n25 : g ≠ .x25) (n26 : g ≠ .x26) :
        (arun a1 blockTail).get g = a.get g := kl g n7 n10 n12 n25 n26
    have mt : (arun a1 blockTail).m = a1.m := tail_m a1
    refine Det.mono (Det.of_step oracle (step_bne v (arun a1 blockTail) (L + 32 * (k hh + 9) + 2) .x26 .x27 o hs2
      lc.loop (by have := lc.bound; omega) (by rw [pc2]; rfl))) (fun x ⟨hsx, pcx⟩ => ?_)
    rw [y26, y27] at pcx
    have hi2 : HInv heap m0 (arun a1 blockTail).m (n0 - 32) := by rw [mt]; simpa using hi1
    have cp2 : ChainPadA (arun a1 blockTail).m 0 hh := by rw [mt]; exact cp1
    by_cases c0 : c = 0
    · subst c0
      have en : n0 - 32 = lo hh - 1 := by omega
      rw [en] at hi2 y25 y26 pcx
      rw [ite_eq_left rfl] at pcx
      exact Det.pure oracle ⟨_, hsx, kl, y25, y26, pcx.trans (congrArg ip (by omega)), cp2, hi2⟩
    · rw [ite_eq_right (wa_ne (by omega) (by omega) (by omega)), lc.back] at pcx
      refine Det.mono (ih x (arun a1 blockTail) (n0 - 32) (by omega) (by omega) (by omega) hsx pcx y25 y26 y27
        ((keep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h5)
        ((keep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h11)
        ((keep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h13)
        ((keep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h28) cp2 hi2)
        (fun z ⟨a', hz, kz, z25, z26, pz, cz, iz⟩ => ⟨a', hz, kl.trans kz, z25, z26, pz, cz, iz⟩)

/-! ### Glue -/

theorem a62 : ((0 : Word) + signExtend12 (62 : BitVec 12)).toNat = 62 := by decide +kernel

theorem glue_tag : ∀ hh : H,
    ((0 : Word) + signExtend12 (BitVec.ofNat 12 (hh.val + 9 + 257))).truncate 16 = contTag hh := by
  decide +kernel

theorem glue_ft : ∀ hh : H,
    (0 : Word) + signExtend12 (BitVec.ofNat 12 (hh.val + 9 + 1)) = BitVec.ofNat 64 (hh.val + 10) := by
  decide +kernel

theorem glue_m (h : Nat) (a : AS) (t : BitVec 16)
    (ht : ((0 : Word) + signExtend12 (BitVec.ofNat 12 (h + 257))).truncate 16 = t) :
    (arun a (glue h)).m = writeWord a.m 7 (replaceHalfword (a.m 7) 3 t) := by
  simp only [arun, glue, List.foldl_cons, List.foldl_nil, astep, ea, AS.get_set, AS.m_set, AS.m_st8, AS.get_st8]
  simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_self, ↓reduceIte, and_true, false_and, AS.get_x0]
  rw [a62, ht]

theorem glue_x28 (h : Nat) (a : AS) (v : Word) (hv : (0 : Word) + signExtend12 (BitVec.ofNat 12 (h + 1)) = v) :
    (arun a (glue h)).get .x28 = v := by
  simp only [arun, glue, List.foldl_cons, List.foldl_nil, astep, AS.get_set, AS.get_st8]
  simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_self, ↓reduceIte, and_true, false_and, AS.get_x0]
  exact hv

/-! ### One height -/

theorem heightA_det (oracle : Oracle) (heap : Nat → BitVec 256) (m0 : Memory) (hh : H) (G : Nat) (o : BitVec 13)
    (B : Nat) (msk : BitVec 12) (gc : CodeAt G (glue (hh.val + 9))) (lc : LoopCode (G + 6) (k hh) msk o)
    (hk : kOf (hh.val + 9) = k hh) (hm : mOf (hh.val + 9) = msk)
    (hM : signExtend12 msk = BitVec.ofNat 64 (2 ^ (b hh - 224) - 1)) (hB : 32 * B = lo hh)
    (hx27 : luiv (hh.val + 9) + signExtend12 (off (-32)) + wordAddress T0 = wordAddress (T0 + 4 * (lo hh - 1)))
    (par : ParH oracle.compression heap hh) (can : Canon heap) (low : LowH heap m0)
    (st : MachineState) (a : AS) (n1 : Nat) (hn1 : n1 = 2 * lo hh - 1) (hs : Sim st a) (pc : st.pc = ip G)
    (h25 : a.get .x25 = wordAddress (T0 + 8 * n1)) (h26 : a.get .x26 = wordAddress (T0 + 4 * n1))
    (h5 : a.get .x5 = 0) (h11 : a.get .x11 = 64) (h13 : a.get .x13 = 0) (h9 : a.get .x9 = wordAddress T0)
    (pd : PadA a.m 0) (hi : HInv heap m0 a.m n1) :
    Det oracle (heightA (hh.val + 9) o B st) (fun u => ∃ a', Sim u a' ∧ KeepsH a a' ∧
      a'.get .x25 = wordAddress (T0 + 8 * (lo hh - 1)) ∧ a'.get .x26 = wordAddress (T0 + 4 * (lo hh - 1)) ∧
      u.pc = ip (G + 6 + 32 * (k hh + 9) + 3) ∧ ChainPadA a'.m 0 hh ∧ HInv heap m0 a'.m (lo hh - 1)) := by
  have l1 := lo_ge hh
  subst hn1
  unfold heightA
  rw [hk, hm]
  refine Det.bind (Det.mono (Det.of_step oracle (step_ops (glue (hh.val + 9)) st a G hs (glue_valid _ a) rfl gc
    (by have := lc.bound; show G + 6 ≤ 262071; omega) pc)) (fun u hu => ?_))
  obtain ⟨hsu, pcu⟩ := hu
  obtain ⟨gk, g27⟩ := glue_regs (hh.val + 9) a
  have kg : ∀ r : Reg, r ∉ hardRegs → (arun a (glue (hh.val + 9))).get r = a.get r := fun r hr =>
    gk r (ne_of_not_mem hr (by decide)) (ne_of_not_mem hr (by decide)) (ne_of_not_mem hr (by decide))
  have keep (r : Reg) (hr : r ∉ hardRegs) (v : Word) (e : a.get r = v) :
      (arun a (glue (hh.val + 9))).get r = v := (kg r hr).trans e
  have gm := glue_m (hh.val + 9) a (contTag hh) (glue_tag hh)
  refine Det.mono (loop_det oracle heap m0 hh (G + 6) msk o lc hM par can low B u (arun a (glue (hh.val + 9)))
    (2 * lo hh - 1) (by omega) (by omega) (by omega) hsu pcu
    ((gk _ (by decide) (by decide) (by decide)).trans h25) ((gk _ (by decide) (by decide) (by decide)).trans h26)
    (by rw [g27, h9, hx27]) (keep _ (by decide) _ h5) (keep _ (by decide) _ h11) (keep _ (by decide) _ h13)
    (glue_x28 (hh.val + 9) a _ (glue_ft hh))
    (by rw [gm]; exact chainPadA_of pd hh _ rfl)
    (hinv_congr hi (fun X hX => by rw [gm, ww_ne _ _ (by omega)])))
    (fun x ⟨a', hx, kp, x25, x26, px, cx, ix⟩ => ⟨a', hx, fun r hr => ((KeepsL.toH kp) r hr).trans (kg r hr),
      x25, x26, px, cx, ix⟩)

theorem heightC_det (oracle : Oracle) (heap : Nat → BitVec 256) (m0 : Memory) (hh : H) (G : Nat) (jo : BitVec 21)
    (o : BitVec 13) (B : Nat) (gc : CodeAt G (glue (hh.val + 9))) (jc : At (G + 6) (.JAL .x1 jo))
    (jt : ip (G + 6) + signExtend21 jo = ip 260095) (lc : LoopCode 260095 (k hh) 127 o)
    (rc : At 260770 (.JALR .x0 .x1 0)) (rt : (ip (G + 7) + signExtend12 0) &&& ~~~1#64 = ip (G + 7))
    (Gb : G + 7 ≤ 262071) (hk : k hh = 12)
    (hM : signExtend12 (127 : BitVec 12) = BitVec.ofNat 64 (2 ^ (b hh - 224) - 1)) (hB : 32 * B = lo hh)
    (hx27 : luiv (hh.val + 9) + signExtend12 (off (-32)) + wordAddress T0 = wordAddress (T0 + 4 * (lo hh - 1)))
    (par : ParH oracle.compression heap hh) (can : Canon heap) (low : LowH heap m0)
    (st : MachineState) (a : AS) (n1 : Nat) (hn1 : n1 = 2 * lo hh - 1) (hs : Sim st a) (pc : st.pc = ip G)
    (h25 : a.get .x25 = wordAddress (T0 + 8 * n1)) (h26 : a.get .x26 = wordAddress (T0 + 4 * n1))
    (h5 : a.get .x5 = 0) (h11 : a.get .x11 = 64) (h13 : a.get .x13 = 0) (h9 : a.get .x9 = wordAddress T0)
    (pd : PadA a.m 0) (hi : HInv heap m0 a.m n1) :
    Det oracle (heightC (hh.val + 9) jo o B st) (fun u => ∃ a', Sim u a' ∧ KeepsH a a' ∧
      a'.get .x25 = wordAddress (T0 + 8 * (lo hh - 1)) ∧ a'.get .x26 = wordAddress (T0 + 4 * (lo hh - 1)) ∧
      u.pc = ip (G + 7) ∧ ChainPadA a'.m 0 hh ∧ HInv heap m0 a'.m (lo hh - 1)) := by
  have l1 := lo_ge hh
  subst hn1
  unfold heightC
  refine Det.bind (Det.mono (Det.of_step oracle (step_ops (glue (hh.val + 9)) st a G hs (glue_valid _ a) rfl gc
    (by show G + 6 ≤ 262071; omega) pc)) (fun u hu => ?_))
  obtain ⟨hsu, pcu⟩ := hu
  obtain ⟨gk, g27⟩ := glue_regs (hh.val + 9) a
  have gm := glue_m (hh.val + 9) a (contTag hh) (glue_tag hh)
  have g28 := glue_x28 (hh.val + 9) a _ (glue_ft hh)
  refine Det.bind (Det.mono (Det.of_step oracle (step_jal u (arun a (glue (hh.val + 9))) (G + 6) .x1 jo hsu jc
    (by omega) pcu)) (fun u2 hu2 => ?_))
  obtain ⟨hs2, pc2⟩ := hu2
  set a2 := (arun a (glue (hh.val + 9))).set .x1 (ip (G + 6 + 1)) with ha2
  have k2' : ∀ r : Reg, r ≠ .x1 → r ≠ .x27 → r ≠ .x28 → r ≠ .x29 → a2.get r = a.get r := by
    intro r n1 n27 n28 n29
    rw [ha2, AS.get_set, ite_eq_right (fun ⟨e, _⟩ => n1 e)]
    exact gk r n27 n28 n29
  have k2 : ∀ r : Reg, r ∉ hardRegs → a2.get r = a.get r := fun r hr =>
    k2' r (ne_of_not_mem hr (by decide)) (ne_of_not_mem hr (by decide)) (ne_of_not_mem hr (by decide))
      (ne_of_not_mem hr (by decide))
  have keep (r : Reg) (hr : r ∉ hardRegs) (v : Word) (e : a.get r = v) : a2.get r = v := (k2 r hr).trans e
  have a2x1 : a2.get .x1 = ip (G + 7) := by rw [ha2, AS.get_set]; simp
  have a2x27 : a2.get .x27 = wordAddress (T0 + 4 * (lo hh - 1)) := by
    rw [ha2, AS.get_set, ite_eq_right (by decide), g27, h9, hx27]
  have a2x28 : a2.get .x28 = BitVec.ofNat 64 (hh.val + 10) := by
    rw [ha2, AS.get_set, ite_eq_right (by decide), g28]
  have a2m : a2.m = (arun a (glue (hh.val + 9))).m := by rw [ha2, AS.m_set]
  have ld := loop_det oracle heap m0 hh 260095 127 o lc hM par can low B u2 a2 (2 * lo hh - 1) (by omega)
    (by omega) (by omega) hs2 (pc2.trans jt)
    ((k2' _ (by decide) (by decide) (by decide) (by decide)).trans h25)
    ((k2' _ (by decide) (by decide) (by decide) (by decide)).trans h26) a2x27
    (keep _ (by decide) _ h5) (keep _ (by decide) _ h11) (keep _ (by decide) _ h13) a2x28
    (by rw [a2m, gm]; exact chainPadA_of pd hh _ rfl)
    (hinv_congr hi (fun X hX => by rw [a2m, gm, ww_ne _ _ (by omega)]))
  rw [hk] at ld
  refine Det.bind (Det.mono ld (fun u3 hu3 => ?_))
  obtain ⟨a3, hs3, kp3, x25, x26, pc3, cp3, hi3⟩ := hu3
  refine Det.mono (Det.of_step oracle (step_jalr u3 a3 260770 .x0 .x1 0 hs3 rc (by decide)
    (pc3.trans (congrArg ip (by norm_num))))) (fun x ⟨hsx, pcx⟩ => ?_)
  have a3x1 : a3.get .x1 = ip (G + 7) :=
    (kp3 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans a2x1
  refine ⟨a3.set .x0 (ip (260770 + 1)), hsx, fun r hr => ?_, ?_, ?_, by rw [pcx, a3x1, rt], ?_, ?_⟩
  · rw [AS.get_set, ite_eq_right (fun ⟨_, h0⟩ => h0 rfl)]
    exact ((KeepsL.toH kp3) r hr).trans (k2 r hr)
  · rw [AS.get_set, ite_eq_right (fun ⟨_, h0⟩ => h0 rfl)]; exact x25
  · rw [AS.get_set, ite_eq_right (fun ⟨_, h0⟩ => h0 rfl)]; exact x26
  · rw [AS.m_set]; exact cp3
  · rw [AS.m_set]; exact hi3

/-! ### The eight heights -/

/-- **The hardened phase with its content**: under a fixed oracle, every hardened parent `256 … 65535`
is stored (`HInv … 255`). -/
theorem hard_det (oracle : Oracle) (heap : Nat → BitVec 256) (m0 : Memory)
    (par : ∀ hh : H, ParH oracle.compression heap hh) (can : Canon heap) (low : LowH heap m0)
    (st : MachineState) (a : AS) (hs : Sim st a) (pc : st.pc = ip 258589)
    (h25 : a.get .x25 = wordAddress (T0 + 8 * 65535)) (h26 : a.get .x26 = wordAddress (T0 + 4 * 65535))
    (h5 : a.get .x5 = 0) (h11 : a.get .x11 = 64) (h13 : a.get .x13 = 0) (h9 : a.get .x9 = wordAddress T0)
    (pd : PadA a.m 0) (hi : HInv heap m0 a.m 65535) :
    Det oracle (hard st) (fun u => ∃ a', Sim u a' ∧ HInv heap m0 a'.m 255) := by
  have carry : ∀ {b b' : AS}, KeepsH b b' → b.get .x5 = 0 → b.get .x11 = 64 → b.get .x13 = 0 →
      b.get .x9 = wordAddress T0 →
      b'.get .x5 = 0 ∧ b'.get .x11 = 64 ∧ b'.get .x13 = 0 ∧ b'.get .x9 = wordAddress T0 :=
    fun kp e5 e11 e13 e9 => ⟨(kp _ (by decide)).trans e5, (kp _ (by decide)).trans e11,
      (kp _ (by decide)).trans e13, (kp _ (by decide)).trans e9⟩
  unfold hard
  refine Det.bind (Det.mono (heightA_det oracle heap m0 0 258589 o9 1024 2047 glue9 lc9 (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (par 0) can low st a 65535 (by decide) hs pc h25 h26 h5 h11
    h13 h9 pd hi) (fun s1 p1 => ?_))
  obtain ⟨b1, hs1, k1, x25, x26, pc1, cp1, hi1⟩ := p1
  obtain ⟨e5, e11, e13, e9⟩ := carry k1 h5 h11 h13 h9
  refine Det.bind (Det.mono (heightA_det oracle heap m0 1 258982 o10 512 511 glue10 lc10 (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (par 1) can low s1 b1 _ (by decide) hs1 pc1 x25 x26 e5 e11
    e13 e9 (padA_of_chain cp1) hi1) (fun s2 p2 => ?_))
  obtain ⟨b2, hs2, k2, x25, x26, pc2, cp2, hi2⟩ := p2
  obtain ⟨e5, e11, e13, e9⟩ := carry k2 e5 e11 e13 e9
  refine Det.bind (Det.mono (heightA_det oracle heap m0 2 259471 o11 256 255 glue11 lc11 (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (par 2) can low s2 b2 _ (by decide) hs2 pc2 x25 x26 e5 e11
    e13 e9 (padA_of_chain cp2) hi2) (fun s3 p3 => ?_))
  obtain ⟨b3, hs3, k3, x25, x26, pc3, cp3, hi3⟩ := p3
  obtain ⟨e5, e11, e13, e9⟩ := carry k3 e5 e11 e13 e9
  refine Det.bind (Det.mono (heightC_det oracle heap m0 3 260056 (jOf 260056) o12 128 glue12 call12
    (by decide +kernel) lc12 ret12 (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide)
    (by decide +kernel) (par 3) can low s3 b3 _ (by decide) hs3 pc3 x25 x26 e5 e11 e13 e9 (padA_of_chain cp3) hi3)
    (fun s4 p4 => ?_))
  obtain ⟨b4, hs4, k4, x25, x26, pc4, cp4, hi4⟩ := p4
  obtain ⟨e5, e11, e13, e9⟩ := carry k4 e5 e11 e13 e9
  refine Det.bind (Det.mono (heightC_det oracle heap m0 4 260063 (jOf 260063) o12 64 glue13 call13
    (by decide +kernel) lc12 ret12 (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide)
    (by decide +kernel) (par 4) can low s4 b4 _ (by decide) hs4 pc4 x25 x26 e5 e11 e13 e9 (padA_of_chain cp4) hi4)
    (fun s5 p5 => ?_))
  obtain ⟨b5, hs5, k5, x25, x26, pc5, cp5, hi5⟩ := p5
  obtain ⟨e5, e11, e13, e9⟩ := carry k5 e5 e11 e13 e9
  refine Det.bind (Det.mono (heightC_det oracle heap m0 5 260070 (jOf 260070) o12 32 glue14 call14
    (by decide +kernel) lc12 ret12 (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide)
    (by decide +kernel) (par 5) can low s5 b5 _ (by decide) hs5 pc5 x25 x26 e5 e11 e13 e9 (padA_of_chain cp5) hi5)
    (fun s6 p6 => ?_))
  obtain ⟨b6, hs6, k6, x25, x26, pc6, cp6, hi6⟩ := p6
  obtain ⟨e5, e11, e13, e9⟩ := carry k6 e5 e11 e13 e9
  refine Det.bind (Det.mono (heightC_det oracle heap m0 6 260077 (jOf 260077) o12 16 glue15 call15
    (by decide +kernel) lc12 ret12 (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide)
    (by decide +kernel) (par 6) can low s6 b6 _ (by decide) hs6 pc6 x25 x26 e5 e11 e13 e9 (padA_of_chain cp6) hi6)
    (fun s7 p7 => ?_))
  obtain ⟨b7, hs7, k7, x25, x26, pc7, cp7, hi7⟩ := p7
  obtain ⟨e5, e11, e13, e9⟩ := carry k7 e5 e11 e13 e9
  refine Det.bind (Det.mono (heightC_det oracle heap m0 7 260084 (jOf 260084) o12 8 glue16 call16
    (by decide +kernel) lc12 ret12 (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide)
    (by decide +kernel) (par 7) can low s7 b7 _ (by decide) hs7 pc7 x25 x26 e5 e11 e13 e9 (padA_of_chain cp7) hi7)
    (fun s8 p8 => ?_))
  obtain ⟨b8, hs8, _, _, _, pc8, _, hi8⟩ := p8
  refine Det.bind (Det.mono (Det.of_step oracle (step_ops exitOps s8 b8 260091 hs8 ⟨trivial, trivial, trivial, trivial⟩
    rfl exit3 (by decide) pc8)) (fun s9 p9 => ?_))
  obtain ⟨hs9, pc9⟩ := p9
  refine Det.mono (Det.of_step oracle (step_jal s9 (arun b8 exitOps) 260094 .x0 _ hs9 exitj (by decide) pc9))
    (fun x ⟨hsx, _⟩ => ⟨_, hsx, ?_⟩)
  have em : ((arun b8 exitOps).set .x0 (ip (260094 + 1))).m = b8.m := by
    simp only [AS.m_set, arun, exitOps, List.foldl_cons, List.foldl_nil, astep]
  rw [em]
  exact hi8

end CommitGolfCandidate.C9
