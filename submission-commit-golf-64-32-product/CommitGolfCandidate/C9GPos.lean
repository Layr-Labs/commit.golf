import CommitGolfCandidate.C9GLeaf
import CommitGolfCandidate.C8Spec

/-! # C9 Phase C: one opened position, forward and exact

The heap recursion of `C8.gradedHeap` in the checker's `pathPair`/`hardKey` form, the exact level
invariant `GPI` (the `KB` halves hold the honest heap node and its sibling), and forward wrappers of
the checker's levels 1–16 that carry it, given record words and stream bits that encode the honest
siblings. -/

namespace CommitGolfCandidate.C9
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open CommitGolfCandidate.C7 CommitGolfCandidate.ShortTree CommitGolfCandidate.C2.T CommitGolfCandidate.C2.T.Rows

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! ### The heap recursion in the checker's form -/

theorem xor1_even {C : Nat} (h : C % 2 = 0) : C ^^^ 1 = C + 1 := by
  have := Nat.xor_one_of_even (Nat.even_iff.mpr h)
  omega

theorem xor1_odd {C : Nat} (h : C % 2 = 1) : C ^^^ 1 = C - 1 := by
  have := Nat.xor_one_of_odd (Nat.odd_iff.mpr h)
  omega

theorem combine_pathPair (compress : Compression) (f : Nat → Digest) (C : Nat) :
    combine compress (f (2 * (C / 2))) (f (2 * (C / 2) + 1)) = compress (pathPair C (f C) (f (C ^^^ 1))) := by
  unfold combine pathPair
  rcases Nat.mod_two_eq_zero_or_one C with h | h
  · rw [ite_eq_left h, xor1_even h, show 2 * (C / 2) = C by omega]
  · rw [ite_eq_right (by omega), xor1_odd h, show 2 * (C / 2) = C - 1 by omega, show C - 1 + 1 = C by omega]

theorem hardKey_par (h : H) (C : Nat) (f : Nat → Digest) :
    hardKey h C (c238 (f C)) (c238 (f (C ^^^ 1))) =
      hardKey h (2 * (C / 2)) (c238 (f (2 * (C / 2)))) (c238 (f (2 * (C / 2) + 1))) := by
  unfold hardKey
  rcases Nat.mod_two_eq_zero_or_one C with hc | hc
  · rw [ite_eq_left hc, ite_eq_left (Nat.mul_mod_right 2 _), xor1_even hc, show 2 * (C / 2) = C by omega]
  · rw [ite_eq_right (by omega), ite_eq_left (Nat.mul_mod_right 2 _), xor1_odd hc,
      show 2 * (C / 2) = C - 1 by omega, show C - 1 + 1 = C by omega]

theorem chain_keyAt (compress : Compression) (h : H) (K : Key) :
    ∀ n j, C8.chainFrom compress h n (compress (keyAt compress h K j)) = compress (keyAt compress h K (j + n))
  | 0, _ => rfl
  | n + 1, j => by
    show C8.chainFrom compress h n (compress (cont h (compress (keyAt compress h K j)))) = _
    rw [show cont h (compress (keyAt compress h K j)) = keyAt compress h K (j + 1) from rfl,
      chain_keyAt compress h K n (j + 1), show j + 1 + n = j + (n + 1) by omega]

theorem LENGTH_eq : LENGTH = 16777216 := rfl

theorem heap_nonhard (compress : Compression) (L : DigestTape) {N : Nat} (h0 : 0 < N) (h1 : N < LENGTH)
    (hh : ¬(256 ≤ N ∧ N < 65536)) :
    C8.gradedHeap compress L N = TwoPermutationPrototype.Hybrid.normalize N
      (combine compress (C8.gradedHeap compress L (2 * N)) (C8.gradedHeap compress L (2 * N + 1))) := by
  conv_lhs => rw [C8.gradedHeap]
  rw [dite_eq_left (show 0 < N ∧ N < LENGTH from ⟨h0, h1⟩), ite_eq_right hh]

theorem heap_hard (compress : Compression) (L : DigestTape) {N : Nat} (h0 : 256 ≤ N) (h1 : N < 65536) :
    C8.gradedHeap compress L N = C8.hardParent compress (C8.hardIndex N)
      (C8.gradedHeap compress L (2 * N)) (C8.gradedHeap compress L (2 * N + 1)) := by
  conv_lhs => rw [C8.gradedHeap]
  rw [dite_eq_left (show 0 < N ∧ N < LENGTH by rw [LENGTH_eq]; omega), ite_eq_left ⟨h0, h1⟩]

/-- Level 1 (parent in `[2^23, 2^24)`): the full reply. -/
theorem heap_step_full (compress : Compression) (L : DigestTape) (C : Nat) (h1 : 2 ^ 24 ≤ C) (h2 : C < 2 ^ 25) :
    C8.gradedHeap compress L (C / 2) =
      compress (pathPair C (C8.gradedHeap compress L C) (C8.gradedHeap compress L (C ^^^ 1))) := by
  have e1 : (2 : Nat) ^ 24 = 16777216 := by norm_num
  have e2 : (2 : Nat) ^ 25 = 33554432 := by norm_num
  rw [heap_nonhard compress L (by omega) (by rw [LENGTH_eq]; omega) (by omega)]
  have ha : ¬(C / 2 < LENGTH / 2) := by rw [LENGTH_eq]; omega
  unfold TwoPermutationPrototype.Hybrid.normalize
  rw [ite_eq_right ha, combine_pathPair]

/-- Levels 2–5 (parent in `[2^19, 2^23)`): the low 240 bits. -/
theorem heap_step_wide (compress : Compression) (L : DigestTape) (C : Nat) (h1 : 2 ^ 20 ≤ C) (h2 : C < 2 ^ 24) :
    C8.gradedHeap compress L (C / 2) =
      padLow (compress (pathPair C (C8.gradedHeap compress L C) (C8.gradedHeap compress L (C ^^^ 1)))) := by
  have e1 : (2 : Nat) ^ 20 = 1048576 := by norm_num
  have e2 : (2 : Nat) ^ 24 = 16777216 := by norm_num
  rw [heap_nonhard compress L (by omega) (by rw [LENGTH_eq]; omega) (by omega)]
  have ha : C / 2 < LENGTH / 2 := by rw [LENGTH_eq]; omega
  have hb : ¬(C / 2 < 524288) := by omega
  unfold TwoPermutationPrototype.Hybrid.normalize
  rw [ite_eq_left ha, ite_eq_right hb, combine_pathPair]

/-- Levels 6–8 (parent in `[2^16, 2^19)`): the low 238 bits. -/
theorem heap_step_narrow (compress : Compression) (L : DigestTape) (C : Nat) (h1 : 2 ^ 17 ≤ C) (h2 : C < 2 ^ 20) :
    C8.gradedHeap compress L (C / 2) =
      narrowStore (compress (pathPair C (C8.gradedHeap compress L C) (C8.gradedHeap compress L (C ^^^ 1)))) := by
  have e1 : (2 : Nat) ^ 17 = 131072 := by norm_num
  have e2 : (2 : Nat) ^ 20 = 1048576 := by norm_num
  rw [heap_nonhard compress L (by omega) (by rw [LENGTH_eq]; omega) (by omega)]
  have ha : C / 2 < LENGTH / 2 := by rw [LENGTH_eq]; omega
  have hb : C / 2 < 524288 := by omega
  unfold TwoPermutationPrototype.Hybrid.normalize
  rw [ite_eq_left ha, ite_eq_left hb, combine_pathPair]
  rfl

/-- Levels 9–16 (parent in `[256, 65536)`): the hardened chain from the checker's key. -/
theorem heap_step_hard (compress : Compression) (L : DigestTape) (C : Nat) (h1 : 512 ≤ C) (h2 : C < 2 ^ 17) :
    C8.gradedHeap compress L (C / 2) =
      hardStore (C8.hardIndex (C / 2)) (compress (keyAt compress (C8.hardIndex (C / 2))
        (hardKey (C8.hardIndex (C / 2)) C (c238 (C8.gradedHeap compress L C))
          (c238 (C8.gradedHeap compress L (C ^^^ 1)))) (k (C8.hardIndex (C / 2)) - 1))) := by
  have e2 : (2 : Nat) ^ 17 = 131072 := by norm_num
  rw [heap_hard compress L (by omega) (by omega), C8.hardParent_hardKey compress _ (C / 2),
    hardKey_par _ C (C8.gradedHeap compress L)]
  congr 1
  have := chain_keyAt compress (C8.hardIndex (C / 2))
    (hardKey (C8.hardIndex (C / 2)) (2 * (C / 2)) (c238 (C8.gradedHeap compress L (2 * (C / 2))))
      (c238 (C8.gradedHeap compress L (2 * (C / 2) + 1)))) (k (C8.hardIndex (C / 2)) - 1) 0
  rw [Nat.zero_add] at this
  exact this

theorem hardIndex_of (hh : H) {N : Nat} (h1 : 2 ^ (15 - hh.val) ≤ N) (h2 : N < 2 ^ (16 - hh.val)) :
    C8.hardIndex N = hh := by
  obtain ⟨v, hv⟩ := hh
  simp only at h1 h2
  unfold C8.hardIndex
  interval_cases v <;> norm_num at h1 h2 <;> split_ifs <;> first | rfl | (exfalso; omega)

/-- Every heap address below `2^19` stores at most 238 bits. -/
theorem heap_small (compress : Compression) (L : DigestTape) {N : Nat} (h0 : 0 < N) (h1 : N < 2 ^ 19) :
    (C8.gradedHeap compress L N).toNat < 2 ^ 238 := by
  have e1 : (2 : Nat) ^ 19 = 524288 := by norm_num
  by_cases hh : 256 ≤ N ∧ N < 65536
  · rw [heap_hard compress L hh.1 hh.2]
    unfold C8.hardParent
    exact lt_trans (hardStore_lt _ _) (by norm_num)
  · rw [heap_nonhard compress L h0 (by rw [LENGTH_eq]; omega) hh]
    have ha : N < LENGTH / 2 := by rw [LENGTH_eq]; omega
    have hb : N < 524288 := by omega
    unfold TwoPermutationPrototype.Hybrid.normalize
    rw [ite_eq_left ha, ite_eq_left hb]
    exact narrowStore_lt _

theorem div_succ (n h : Nat) : n / 2 ^ h / 2 = n / 2 ^ (h + 1) := by
  rw [Nat.div_div_eq_div_mul, Nat.pow_succ]

theorem node_lo (P h : Nat) (hh : h ≤ 24) : 2 ^ (24 - h) ≤ (LENGTH + P) / 2 ^ h := by
  rw [Nat.le_div_iff_mul_le (by positivity), ← Nat.pow_add, Nat.sub_add_cancel hh, LENGTH_eq]
  norm_num

theorem node_hi (P h : Nat) (hP : P < 2 ^ 24) (hh : h ≤ 24) : (LENGTH + P) / 2 ^ h < 2 ^ (25 - h) := by
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add, show 25 - h + h = 25 by omega, LENGTH_eq]
  have : (2 : Nat) ^ 24 = 16777216 := by norm_num
  norm_num
  omega

theorem xor1_bounds (C : Nat) : C - 1 ≤ C ^^^ 1 ∧ C ^^^ 1 ≤ C + 1 := by
  rcases Nat.mod_two_eq_zero_or_one C with e | e
  · rw [xor1_even e]; omega
  · rw [xor1_odd e]; omega

theorem pow_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) h

/-! ### The exact level invariant -/

/-- After level `h` of position `P`: the `KB` halves hold the honest heap node at height `h` and its
sibling; the bit buffer is at stream offset `c`. -/
structure GPI (a0 : AS) (hp : Nat → Digest) (P SB Bw h c : Nat) (a : AS) : Prop where
  lr : LR a
  x27 : a.get .x27 = BitVec.ofNat 64 P
  regs : ∀ g, g ∉ posRegs → a.get g = a0.get g
  mem : ∀ X, X < 320 ∨ 394 ≤ X → a.m X = a0.m X
  pad : Pad a.m
  bb : BB SB Bw c a
  kb : KB a.m (P / 2 ^ h % 2) (hp ((LENGTH + P) / 2 ^ h)) (hp (((LENGTH + P) / 2 ^ h) ^^^ 1))

theorem GPI.next {a0 : AS} {hp : Nat → Digest} {P SB Bw h c h' c' : Nat} {a a' : AS}
    (gi : GPI a0 hp P SB Bw h c a) (hg : ∀ g, g ∉ lvRegs → a'.get g = a.get g)
    (hm : ∀ X, X < 320 ∨ 336 ≤ X → a'.m X = a.m X) (pad : Pad a'.m) (bb : BB SB Bw c' a')
    (kb : KB a'.m (P / 2 ^ h' % 2) (hp ((LENGTH + P) / 2 ^ h')) (hp (((LENGTH + P) / 2 ^ h') ^^^ 1))) :
    GPI a0 hp P SB Bw h' c' a' :=
  ⟨LR.of_frame gi.lr hg, (hg _ (by decide)).trans gi.x27,
    fun g hg' => (hg g (fun h => hg' (lv_pos g h))).trans (gi.regs g hg'),
    fun X hX => (hm X (by omega)).trans (gi.mem X hX), pad, bb, kb⟩

theorem GPI.pad8 {a0 : AS} {hp : Nat → Digest} {P SB Bw h c : Nat} {a a' : AS}
    (gi : GPI a0 hp P SB Bw h c a) (hm : ∀ X, X < 320 ∨ 328 ≤ X → a'.m X = a.m X) : Pad a'.m :=
  pad_congr gi.pad (fun X h1 h2 => hm X (by omega)) (by rw [hm 335 (by omega)]; exact gi.pad.2.2.2)

/-- After level 16: the group root is in `GR` (words 394–397). -/
structure GPG (a0 : AS) (hp : Nat → Digest) (P SB Bw c : Nat) (a : AS) : Prop where
  lr : LR a
  x27 : a.get .x27 = BitVec.ofNat 64 P
  regs : ∀ g, g ∉ posRegs → a.get g = a0.get g
  mem : ∀ X, X < 320 ∨ 398 ≤ X → a.m X = a0.m X
  pad : Pad a.m
  bb : BB SB Bw c a
  root : W4 a.m 394 = hp ((LENGTH + P) / 2 ^ 16)

/-! ### The level wrappers -/

section wrappers
variable (oracle : Oracle) (L : DigestTape)

set_option maxHeartbeats 1000000 in
theorem gpos_full {w : Nat} (hc : CodeAt w lvFull) (hw : w + 17 ≤ 5830)
    {a0 : AS} {P SB Bw c Xw : Nat} (hP : P < 2 ^ 24) (h21 : a0.get .x21 = BitVec.ofNat 64 (8 * Xw))
    (hXw : 400 ≤ Xw) (hXw2 : Xw + 300 ≤ 2 ^ 33)
    (hrec : W4 a0.m (Xw + 6) = C8.gradedHeap oracle.compression L (((LENGTH + P) / 2 ^ (0 + 1)) ^^^ 1))
    {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * w)
    (gi : GPI a0 (C8.gradedHeap oracle.compression L) P SB Bw 0 c a) {R : Cfg → Prop}
    (hR : ∀ (st' : MachineState) (a' : AS) (rows' : List PublicRow), Sim st' a' →
      st'.pc.toNat = 4096 + 4 * (w + 17) → GPI a0 (C8.gradedHeap oracle.compression L) P SB Bw (0 + 1) c a' →
      Go oracle (st', rows') R) :
    Go oracle (st, rows) R := by
  have x21 : a.get .x21 = BitVec.ofNat 64 (8 * Xw) := (gi.regs .x21 (by decide)).trans h21
  refine glvl_full oracle hc hw hs hpc gi.lr hP gi.x27 x21 hXw hXw2 ?_
  intro st' a' hs1 hpc1 hg1 hm1 hb1 kb1
  refine hR st' a' _ hs1 hpc1 (gi.next hg1 (fun X hX => hm1 X (by omega)) (gi.pad8 hm1) (BB.congr gi.bb hb1) ?_)
  have key := pack_kb gi.kb (node_par P 0 (by omega))
  have hC1 := node_lo P 0 (by omega)
  have hC2 := node_hi P 0 hP (by omega)
  have e1 := heap_step_full oracle.compression L ((LENGTH + P) / 2 ^ 0) hC1 hC2
  rw [div_succ, ← key] at e1
  have e2 : W4 a.m (Xw + 6) = C8.gradedHeap oracle.compression L (((LENGTH + P) / 2 ^ (0 + 1)) ^^^ 1) :=
    (W4_congr (fun i hi => gi.mem _ (by omega))).trans hrec
  rw [e1, ← e2]
  exact kb1

set_option maxHeartbeats 1000000 in
theorem gpos_wide {w h o : Nat} (hc : CodeAt w (lvWide (h + 1) o ++ bitRead 48)) (hw : w + 34 ≤ 5830)
    (h1 : 1 ≤ h) (h2 : h ≤ 4) (ho : o + 16 < 2048) (ho8 : o % 8 = 0)
    {a0 : AS} {P SB Bw c Xw : Nat} (hP : P < 2 ^ 24) (h21 : a0.get .x21 = BitVec.ofNat 64 (8 * Xw))
    (hXw : 400 ≤ Xw) (hXw2 : Xw + 300 ≤ 2 ^ 33) (sm : SM SB Bw a0.m) (hBw : 400 ≤ Bw)
    (hcap : Bw + (c + 48) / 64 < 2 ^ 33)
    (hrec : sib3 a0.m (Xw + o / 8) (BitVec.ofNat 64 (SB / 2 ^ c % 2 ^ 48)) =
      C8.gradedHeap oracle.compression L (((LENGTH + P) / 2 ^ (h + 1)) ^^^ 1))
    {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * w)
    (gi : GPI a0 (C8.gradedHeap oracle.compression L) P SB Bw h c a) {R : Cfg → Prop}
    (hR : ∀ (st' : MachineState) (a' : AS) (rows' : List PublicRow), Sim st' a' →
      st'.pc.toNat = 4096 + 4 * (w + 34) → GPI a0 (C8.gradedHeap oracle.compression L) P SB Bw (h + 1) (c + 48) a' →
      Go oracle (st', rows') R) :
    Go oracle (st, rows) R := by
  have x21 : a.get .x21 = BitVec.ofNat 64 (8 * Xw) := (gi.regs .x21 (by decide)).trans h21
  have sm' : SM SB Bw a.m := fun u hu => (gi.mem _ (by omega)).trans (sm u hu)
  refine glvl_wide oracle hc hw (by omega) (by omega) ho ho8 hs hpc gi.lr hP gi.x27 x21 hXw hXw2 gi.bb sm' hBw
    hcap ?_
  intro st' a' hs1 hpc1 hg1 hm1 kb1 bb1
  refine hR st' a' _ hs1 hpc1 (gi.next hg1 (fun X hX => hm1 X (by omega)) (gi.pad8 hm1) bb1 ?_)
  have key := pack_kb gi.kb (node_par P h (by omega))
  have hC1 := node_lo P h (by omega)
  have hC2 := node_hi P h hP (by omega)
  have e1 := heap_step_wide oracle.compression L ((LENGTH + P) / 2 ^ h)
    (le_trans (pow_mono (by omega)) hC1) (lt_of_lt_of_le hC2 (pow_mono (by omega)))
  rw [div_succ, ← key] at e1
  have e2 : sib3 a.m (Xw + o / 8) (BitVec.ofNat 64 (SB / 2 ^ c % 2 ^ 48)) =
      C8.gradedHeap oracle.compression L (((LENGTH + P) / 2 ^ (h + 1)) ^^^ 1) :=
    (sib3_congr _ (fun i hi => gi.mem _ (by omega))).trans hrec
  rw [e1, ← e2]
  exact kb1

set_option maxHeartbeats 1000000 in
theorem gpos_narrow {w h o : Nat} (hc : CodeAt w (lvNarrow (h + 1) o ++ bitRead 46)) (hw : w + 36 ≤ 5830)
    (h1 : 5 ≤ h) (h2 : h ≤ 7) (ho : o + 16 < 2048) (ho8 : o % 8 = 0)
    {a0 : AS} {P SB Bw c Xw : Nat} (hP : P < 2 ^ 24) (h21 : a0.get .x21 = BitVec.ofNat 64 (8 * Xw))
    (hXw : 400 ≤ Xw) (hXw2 : Xw + 300 ≤ 2 ^ 33) (sm : SM SB Bw a0.m) (hBw : 400 ≤ Bw)
    (hcap : Bw + (c + 46) / 64 < 2 ^ 33)
    (hrec : sib3 a0.m (Xw + o / 8) (BitVec.ofNat 64 (SB / 2 ^ c % 2 ^ 46)) =
      C8.gradedHeap oracle.compression L (((LENGTH + P) / 2 ^ (h + 1)) ^^^ 1))
    {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * w)
    (gi : GPI a0 (C8.gradedHeap oracle.compression L) P SB Bw h c a) {R : Cfg → Prop}
    (hR : ∀ (st' : MachineState) (a' : AS) (rows' : List PublicRow), Sim st' a' →
      st'.pc.toNat = 4096 + 4 * (w + 36) → GPI a0 (C8.gradedHeap oracle.compression L) P SB Bw (h + 1) (c + 46) a' →
      Go oracle (st', rows') R) :
    Go oracle (st, rows) R := by
  have x21 : a.get .x21 = BitVec.ofNat 64 (8 * Xw) := (gi.regs .x21 (by decide)).trans h21
  have sm' : SM SB Bw a.m := fun u hu => (gi.mem _ (by omega)).trans (sm u hu)
  refine glvl_narrow oracle hc hw (by omega) (by omega) ho ho8 hs hpc gi.lr hP gi.x27 x21 hXw hXw2 gi.bb sm' hBw
    hcap ?_
  intro st' a' hs1 hpc1 hg1 hm1 kb1 bb1
  refine hR st' a' _ hs1 hpc1 (gi.next hg1 (fun X hX => hm1 X (by omega)) (gi.pad8 hm1) bb1 ?_)
  have key := pack_kb gi.kb (node_par P h (by omega))
  have hC1 := node_lo P h (by omega)
  have hC2 := node_hi P h hP (by omega)
  have e1 := heap_step_narrow oracle.compression L ((LENGTH + P) / 2 ^ h)
    (le_trans (pow_mono (by omega)) hC1) (lt_of_lt_of_le hC2 (pow_mono (by omega)))
  rw [div_succ, ← key] at e1
  have e2 : sib3 a.m (Xw + o / 8) (BitVec.ofNat 64 (SB / 2 ^ c % 2 ^ 46)) =
      C8.gradedHeap oracle.compression L (((LENGTH + P) / 2 ^ (h + 1)) ^^^ 1) :=
    (sib3_congr _ (fun i hi => gi.mem _ (by omega))).trans hrec
  rw [e1, ← e2]
  exact kb1

set_option maxHeartbeats 1000000 in
theorem gpos_hard (hh : H) {w o r : Nat}
    (hc : CodeAt w (lvHard (hh.val + 9) (k hh - 2) (2 ^ (b hh - 224) - 1) (8 * o) ++ bitRead r))
    (hw : w + k hh + 41 ≤ 5830) (hr1 : 1 ≤ r) (hr2 : r ≤ 63) (ho : 8 * o + 16 < 2048)
    (hsx : signExtend12 (BitVec.ofNat 12 (4096 - r)) = BitVec.ofNat 64 (2 ^ 64 - r))
    {a0 : AS} {P SB Bw c Xw : Nat} (hP : P < 2 ^ 24) (h21 : a0.get .x21 = BitVec.ofNat 64 (8 * Xw))
    (hXw : 400 ≤ Xw) (hXw2 : Xw + 300 ≤ 2 ^ 33) (sm : SM SB Bw a0.m) (hBw : 400 ≤ Bw)
    (hcap : Bw + (c + r) / 64 < 2 ^ 33)
    (hrec : sib3 a0.m (Xw + o) (BitVec.ofNat 64 (SB / 2 ^ c % 2 ^ r)) =
      C8.gradedHeap oracle.compression L (((LENGTH + P) / 2 ^ (hh.val + 8 + 1)) ^^^ 1))
    {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * w)
    (gi : GPI a0 (C8.gradedHeap oracle.compression L) P SB Bw (hh.val + 8) c a) {R : Cfg → Prop}
    (hR : ∀ (st' : MachineState) (a' : AS) (rows' : List PublicRow), Sim st' a' →
      st'.pc.toNat = 4096 + 4 * (w + k hh + 41) →
      GPI a0 (C8.gradedHeap oracle.compression L) P SB Bw (hh.val + 8 + 1) (c + r) a' → Go oracle (st', rows') R) :
    Go oracle (st, rows) R := by
  have hhv := hh.isLt
  have x21 : a.get .x21 = BitVec.ofNat 64 (8 * Xw) := (gi.regs .x21 (by decide)).trans h21
  have sm' : SM SB Bw a.m := fun u hu => (gi.mem _ (by omega)).trans (sm u hu)
  have hC1 := node_lo P (hh.val + 8) (by omega)
  have hC2 := node_hi P (hh.val + 8) hP (by omega)
  have hS1 := node_lo P (hh.val + 8 + 1) (by omega)
  have hS2 := node_hi P (hh.val + 8 + 1) hP (by omega)
  have lo1 : 2 ^ 9 ≤ (LENGTH + P) / 2 ^ (hh.val + 8) := le_trans (pow_mono (by omega)) hC1
  have hi1 : (LENGTH + P) / 2 ^ (hh.val + 8) < 2 ^ 17 := lt_of_lt_of_le hC2 (pow_mono (by omega))
  have xb := xor1_bounds ((LENGTH + P) / 2 ^ (hh.val + 8))
  have e9 : (2 : Nat) ^ 9 = 512 := by norm_num
  have e17 : (2 : Nat) ^ 17 = 131072 := by norm_num
  have e19 : (2 : Nat) ^ 19 = 524288 := by norm_num
  have hcl := heap_small oracle.compression L (N := (LENGTH + P) / 2 ^ (hh.val + 8)) (by omega) (by omega)
  have hsl := heap_small oracle.compression L (N := ((LENGTH + P) / 2 ^ (hh.val + 8)) ^^^ 1) (by omega) (by omega)
  refine glvl_hard oracle hh hc hw hr1 hr2 ho hsx hs hpc gi.lr hP gi.x27 x21 hXw hXw2 gi.bb sm' hBw hcap gi.kb
    (node_par P (hh.val + 8) (by omega)) hcl hsl gi.pad ?_
  intro st' a' rows' hs1 hpc1 hg1 hm1 pad1 kb1 bb1
  refine hR st' a' _ hs1 hpc1 (gi.next hg1 hm1 pad1 bb1 ?_)
  have e1 := heap_step_hard oracle.compression L ((LENGTH + P) / 2 ^ (hh.val + 8)) (by omega) hi1
  rw [div_succ, hardIndex_of hh (le_trans (pow_mono (by omega)) hS1) (lt_of_lt_of_le hS2 (pow_mono (by omega)))]
    at e1
  have e2 : sib3 a.m (Xw + o) (BitVec.ofNat 64 (SB / 2 ^ c % 2 ^ r)) =
      C8.gradedHeap oracle.compression L (((LENGTH + P) / 2 ^ (hh.val + 8 + 1)) ^^^ 1) :=
    (sib3_congr _ (fun i hi => gi.mem _ (by omega))).trans hrec
  rw [e1, ← e2]
  exact kb1

set_option maxHeartbeats 1000000 in
theorem gpos_16 {w : Nat} (hc : CodeAt w lv16) (hw : w + 24 ≤ 5830)
    {a0 : AS} {P SB Bw c : Nat} (hP : P < 2 ^ 24)
    {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * w)
    (gi : GPI a0 (C8.gradedHeap oracle.compression L) P SB Bw 15 c a) {R : Cfg → Prop}
    (hR : ∀ (st' : MachineState) (a' : AS) (rows' : List PublicRow), Sim st' a' →
      st'.pc.toNat = 4096 + 4 * (w + 24) → GPG a0 (C8.gradedHeap oracle.compression L) P SB Bw c a' →
      Go oracle (st', rows') R) :
    Go oracle (st, rows) R := by
  have hC1 := node_lo P 15 (by omega)
  have hC2 := node_hi P 15 hP (by omega)
  have hS1 := node_lo P (15 + 1) (by omega)
  have hS2 := node_hi P (15 + 1) hP (by omega)
  have e10 : (2 : Nat) ^ (24 - 15) = 512 := by norm_num
  have e11 : (2 : Nat) ^ (25 - 15) = 1024 := by norm_num
  have e17 : (2 : Nat) ^ 17 = 131072 := by norm_num
  have e19 : (2 : Nat) ^ 19 = 524288 := by norm_num
  have xb := xor1_bounds ((LENGTH + P) / 2 ^ 15)
  have hcl := heap_small oracle.compression L (N := (LENGTH + P) / 2 ^ 15) (by omega) (by omega)
  have hsl := heap_small oracle.compression L (N := ((LENGTH + P) / 2 ^ 15) ^^^ 1) (by omega) (by omega)
  refine glvl_16 oracle hc hw hs hpc gi.lr gi.kb (node_par P 15 (by omega)) hcl hsl gi.pad ?_
  intro st' a' rows' hs1 hpc1 hg1 hb1 hm1 pad1 hgr
  have e1 := heap_step_hard oracle.compression L ((LENGTH + P) / 2 ^ 15) (by omega) (by omega)
  rw [div_succ, hardIndex_of 7 hS1 hS2] at e1
  refine hR st' a' _ hs1 hpc1 ⟨LR.of_frame gi.lr hg1, (hg1 _ (by decide)).trans gi.x27,
    fun g hg' => (hg1 g (fun h => hg' (lv_pos g h))).trans (gi.regs g hg'),
    fun X hX => (hm1 X (by omega)).trans (gi.mem X (by omega)), pad1, BB.congr gi.bb hb1, ?_⟩
  rw [hgr]
  exact e1.symm

end wrappers

/-! ### Levels 1–16 of one position -/

/-- Stream offset (within the record) of the sibling bits read at height `l` (2–15). -/
def bo : Nat → Nat
  | 0 => 0
  | l + 1 => bo l + (if 2 ≤ l then C8.levelWidth l - 192 else 0)

theorem bo_16 : bo 16 = 610 := by decide

/-- A record whose words (from `Xw`) and stream bits (from `c0`) encode the honest siblings at
heights 1–15. -/
structure RecOK (m : Memory) (hp : Nat → Digest) (P Xw SB c0 : Nat) : Prop where
  l1 : W4 m (Xw + 6) = hp (((LENGTH + P) / 2 ^ 1) ^^^ 1)
  lv : ∀ l, 2 ≤ l → l < 16 → sib3 m (Xw + (10 + 3 * (l - 2)))
      (BitVec.ofNat 64 (SB / 2 ^ (c0 + bo l) % 2 ^ (C8.levelWidth l - 192))) = hp (((LENGTH + P) / 2 ^ l) ^^^ 1)

set_option maxHeartbeats 8000000 in
/-- **Levels 1–16 of one position, forward**: from the exact invariant at height 0 (word 5077) to the
honest group root in `GR` (word 5715), consuming 610 stream bits. -/
theorem gpos_levels (oracle : Oracle) (L : DigestTape) {a0 : AS} {P SB Bw c0 Xw : Nat} (hP : P < 2 ^ 24)
    (h21 : a0.get .x21 = BitVec.ofNat 64 (8 * Xw)) (hXw : 400 ≤ Xw) (hXw2 : Xw + 300 ≤ 2 ^ 33)
    (sm : SM SB Bw a0.m) (hBw : 400 ≤ Bw) (hcap : Bw + (c0 + 610) / 64 < 2 ^ 33)
    (rec : RecOK a0.m (C8.gradedHeap oracle.compression L) P Xw SB c0)
    {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * 5077)
    (gi : GPI a0 (C8.gradedHeap oracle.compression L) P SB Bw 0 c0 a) {R : Cfg → Prop}
    (hR : ∀ (st' : MachineState) (a' : AS) (rows' : List PublicRow), Sim st' a' →
      st'.pc.toNat = 4096 + 4 * 5715 → GPG a0 (C8.gradedHeap oracle.compression L) P SB Bw (c0 + 610) a' →
      Go oracle (st', rows') R) :
    Go oracle (st, rows) R := by
  have b2 : bo 2 = 0 := by decide
  have b3 : bo 3 = 48 := by decide
  have b4 : bo 4 = 96 := by decide
  have b5 : bo 5 = 144 := by decide
  have b6 : bo 6 = 192 := by decide
  have b7 : bo 7 = 238 := by decide
  have b8 : bo 8 = 284 := by decide
  have b9 : bo 9 = 330 := by decide
  have b10 : bo 10 = 373 := by decide
  have b11 : bo 11 = 414 := by decide
  have b12 : bo 12 = 454 := by decide
  have b13 : bo 13 = 493 := by decide
  have b14 : bo 14 = 532 := by decide
  have b15 : bo 15 = 571 := by decide
  refine gpos_full oracle L code_l1 (by norm_num) hP h21 hXw hXw2 rec.l1 hs hpc gi ?_
  intro st a rows hs hpc gi
  refine gpos_wide oracle L (h := 1) code_l2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hP h21 hXw hXw2 sm hBw (by omega) (rec.lv 2 (by norm_num) (by norm_num)) hs hpc gi ?_
  intro st a rows hs hpc gi
  refine gpos_wide oracle L (h := 2) code_l3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hP h21 hXw hXw2 sm hBw (by omega) (rec.lv 3 (by norm_num) (by norm_num)) hs hpc gi ?_
  intro st a rows hs hpc gi
  refine gpos_wide oracle L (h := 3) code_l4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hP h21 hXw hXw2 sm hBw (by omega) (rec.lv 4 (by norm_num) (by norm_num)) hs hpc gi ?_
  intro st a rows hs hpc gi
  refine gpos_wide oracle L (h := 4) code_l5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hP h21 hXw hXw2 sm hBw (by omega) (rec.lv 5 (by norm_num) (by norm_num)) hs hpc gi ?_
  intro st a rows hs hpc gi
  refine gpos_narrow oracle L (h := 5) code_l6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hP h21 hXw hXw2 sm hBw (by omega) (rec.lv 6 (by norm_num) (by norm_num)) hs hpc gi ?_
  intro st a rows hs hpc gi
  refine gpos_narrow oracle L (h := 6) code_l7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hP h21 hXw hXw2 sm hBw (by omega) (rec.lv 7 (by norm_num) (by norm_num)) hs hpc gi ?_
  intro st a rows hs hpc gi
  refine gpos_narrow oracle L (h := 7) code_l8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hP h21 hXw hXw2 sm hBw (by omega) (rec.lv 8 (by norm_num) (by norm_num)) hs hpc gi ?_
  intro st a rows hs hpc gi
  refine gpos_hard oracle L 0 (o := 31) code_l9 (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    hP h21 hXw hXw2 sm hBw (by omega) (rec.lv 9 (by norm_num) (by norm_num)) hs hpc gi ?_
  intro st a rows hs hpc gi
  refine gpos_hard oracle L 1 (o := 34) code_l10 (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    hP h21 hXw hXw2 sm hBw (by omega) (rec.lv 10 (by norm_num) (by norm_num)) hs hpc gi ?_
  intro st a rows hs hpc gi
  refine gpos_hard oracle L 2 (o := 37) code_l11 (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    hP h21 hXw hXw2 sm hBw (by omega) (rec.lv 11 (by norm_num) (by norm_num)) hs hpc gi ?_
  intro st a rows hs hpc gi
  refine gpos_hard oracle L 3 (o := 40) code_l12 (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    hP h21 hXw hXw2 sm hBw (by omega) (rec.lv 12 (by norm_num) (by norm_num)) hs hpc gi ?_
  intro st a rows hs hpc gi
  refine gpos_hard oracle L 4 (o := 43) code_l13 (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    hP h21 hXw hXw2 sm hBw (by omega) (rec.lv 13 (by norm_num) (by norm_num)) hs hpc gi ?_
  intro st a rows hs hpc gi
  refine gpos_hard oracle L 5 (o := 46) code_l14 (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    hP h21 hXw hXw2 sm hBw (by omega) (rec.lv 14 (by norm_num) (by norm_num)) hs hpc gi ?_
  intro st a rows hs hpc gi
  refine gpos_hard oracle L 6 (o := 49) code_l15 (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    hP h21 hXw hXw2 sm hBw (by omega) (rec.lv 15 (by norm_num) (by norm_num)) hs hpc gi ?_
  intro st a rows hs hpc gi
  exact gpos_16 oracle L code_l16 (by norm_num) hP hs hpc gi hR

end CommitGolfCandidate.C9
