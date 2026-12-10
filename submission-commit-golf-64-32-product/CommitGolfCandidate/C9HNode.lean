import CommitGolfCandidate.C9HDet

/-! # C9 premise 5 (H1): one hardened parent of the commit, with its content

`node_det`: under a fixed oracle, the hardened parent `j` of a block (child window at word `W - 8j`,
node slot at word `N - 4j`) stores `hardStore h` of the last state of the tagged chain started by
`first h (c238 left) (c238 right)` (`left`, `right` the two 256-bit children of the window), clears
the window's tag halfword, uses the scratch words `0 … 3`, and leaves every other word unchanged. The
continuation pad of the scratch (words `4 … 7`) is kept. -/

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
set_option maxHeartbeats 4000000

/-! ### The in-place chain on the scratch -/

theorem W4_wwin (m : Memory) (A : Nat) (y : BitVec 256) : W4 (writeWindow m A (digestWords y)) A = y :=
  W4_of (fun j => by
    rw [wwin_in _ _ _ _ (by omega) (by omega)]
    exact congrArg _ (Fin.ext (by simp)))

theorem det_cqs (oracle : Oracle) (hh : H) (r : Key) : ∀ (c i : Nat) (st : MachineState) (a : AS),
    Sim st a → a.get .x10 = wordAddress 0 → a.get .x12 = wordAddress 0 → ChainPadA a.m 0 hh →
    W4 a.m 0 = oracle.compression (keyAt oracle.compression hh r i) →
    Det oracle (cqs c st) (fun u => ∃ m, Sim u ⟨a.r, m⟩ ∧ ChainPadA m 0 hh ∧
      W4 m 0 = oracle.compression (keyAt oracle.compression hh r (i + c)) ∧ (∀ X, 4 ≤ X → m X = a.m X)) := by
  intro c
  induction c with
  | zero =>
    intro i st a hs _ _ hp hw
    exact Det.pure oracle ⟨a.m, hs, hp, hw, fun _ _ => rfl⟩
  | succ c ih =>
    intro i st a hs h10 h12 hp hw
    refine Det.bind (Det.mono (det_cq oracle st a 0 0 hs h10 h12 (by norm_num) (by norm_num)) (fun u hu => ?_))
    have key : packWords8 (window a.m 0) = keyAt oracle.compression hh r (i + 1) := by
      rw [pack_cont_at hp hw]; rfl
    rw [key] at hu
    have hp1 : ChainPadA (writeWindow a.m 0 (digestWords (oracle.compression (keyAt oracle.compression hh r (i + 1)))))
        0 hh := chainPadA_congr hp (fun X h1 _ => wwin_out _ _ _ _ (by omega))
    have g : ∀ g : Reg, (AS.mk a.r (writeWindow a.m 0 (digestWords (oracle.compression
        (keyAt oracle.compression hh r (i + 1)))))).get g = a.get g := fun g => get_mk' a _ g
    refine Det.mono (ih (i + 1) u _ hu ((g _).trans h10) ((g _).trans h12) hp1 (W4_wwin _ _ _))
      (fun v ⟨m, hv, hpm, hwm, hfm⟩ => ⟨m, hv, hpm, ?_, fun X hX => ?_⟩)
    · rw [hwm, Nat.add_assoc, Nat.add_comm 1 c]
    · rw [hfm X hX]; exact wwin_out _ _ _ _ (by omega)

/-! ### The straight parts of a hardened parent -/

theorem ea_wa (a : AS) (rb : Reg) (w c : Nat) (h : a.get rb = wordAddress w) (sx : signExtend12 (BitVec.ofNat 12 c) = BitVec.ofNat 64 c)
    (hw : 8 * w + c < 2 ^ 64) : (ea a rb (BitVec.ofNat 12 c)).toNat = 8 * w + c := by
  unfold ea
  rw [h, sx, toNat_wa, Nat.mod_eq_of_lt hw]

theorem seg1_m (a : AS) (W j : Nat) (hj : j < 32) (hW : 8 * j ≤ W) (hW' : W + 8 ≤ 2 ^ 33)
    (h25 : a.get .x25 = wordAddress W) :
    (arun a (seg1 j)).m = writeWord a.m (W - 8 * j + 7)
      (replaceHalfword (a.m (W - 8 * j + 7)) 3 ((a.get .x28).truncate 16)) := by
  have e64 := se_m64 ⟨j, hj⟩
  simp only at e64
  have win : wordAddress W + signExtend12 (off (-(64 * (j : Int)))) = wordAddress (W - 8 * j) := by
    rw [e64, show 64 * j = 8 * (8 * j) by omega]; exact wa_sub W (8 * j) hW (by omega)
  have t : ((wordAddress (W - 8 * j)) + signExtend12 (62 : BitVec 12)).toNat = 8 * (W - 8 * j) + 62 := by
    rw [se_c62, toNat_wa, Nat.mod_eq_of_lt (by omega)]
  simp only [arun, seg1, List.foldl_cons, List.foldl_nil, astep, ea, AS.get_set, AS.m_set, AS.m_st8, h25, win]
  simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_true, ↓reduceIte, and_self]
  rw [t, show (8 * (W - 8 * j) + 62) / 8 = W - 8 * j + 7 by omega,
    show (8 * (W - 8 * j) + 62) % 8 / 2 = 3 by omega]

theorem seg4_m (b : AS) (msk : BitVec 12) (W N j : Nat) (hj : j < 32) (hW : 8 * j ≤ W) (hW' : W + 8 ≤ 2 ^ 33)
    (hN : 4 * j ≤ N) (hN' : N + 4 ≤ 2 ^ 33)
    (h12 : b.get .x12 = wordAddress (N - 4 * j)) (h25 : b.get .x25 = wordAddress W) :
    (arun b (seg4 msk j)).m =
      let m1 := writeWord b.m (N - 4 * j + 3) (replaceWord32 (b.m (N - 4 * j + 3)) 1
        ((((extractWord32 (b.m (N - 4 * j + 3)) 1).zeroExtend 64) &&& signExtend12 msk).truncate 32))
      writeWord m1 (W - 8 * j + 7) (replaceHalfword (m1 (W - 8 * j + 7)) 3 0) := by
  have e62 := se_62 ⟨j, hj⟩
  simp only at e62
  have t28 : ((wordAddress (N - 4 * j)) + signExtend12 (28 : BitVec 12)).toNat = 8 * (N - 4 * j) + 28 := by
    rw [se_c28, toNat_wa, Nat.mod_eq_of_lt (by omega)]
  have t62 : (wordAddress W + signExtend12 (off (62 - 64 * (j : Int)))).toNat = 8 * (W - 8 * j) + 62 := by
    rw [e62, toNat_wa]; omega
  simp only [arun, seg4, List.foldl_cons, List.foldl_nil, astep, ea, AS.get_set, AS.m_set, AS.m_st8, AS.get_st8,
    h12, h25]
  simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_true, ↓reduceIte, and_self, AS.get_x0]
  rw [t28, t62, show (8 * (N - 4 * j) + 28) / 8 = N - 4 * j + 3 by omega,
    show (8 * (N - 4 * j) + 28) % 8 / 4 = 1 by omega, show (8 * (W - 8 * j) + 62) / 8 = W - 8 * j + 7 by omega,
    show (8 * (W - 8 * j) + 62) % 8 / 2 = 3 by omega]
  rfl

theorem rhw3_rhw3 (x : Word) (t : BitVec 16) : replaceHalfword (replaceHalfword x 3 t) 3 0 = replaceHalfword x 3 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [rhw3_toNat, rhw3_toNat, rhw3_toNat]
  have h0 : (0 : BitVec 16).toNat = 0 := rfl
  rw [h0]
  omega

theorem trunc16 (n : Nat) : (BitVec.ofNat 64 n).truncate 16 = BitVec.ofNat 16 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd _ (by norm_num)

/-- The stored node: the masked top word of the last chain state is `hardStore`. -/
theorem masked_store (hh : H) (v : BitVec 256) (msk : BitVec 12)
    (hM : signExtend12 msk = BitVec.ofNat 64 (2 ^ (b hh - 224) - 1)) :
    packDigestWords (fun i : Fin 4 => if i.val = 3 then replaceWord32 (digestWords v 3) 1
      ((((extractWord32 (digestWords v 3) 1).zeroExtend 64) &&& signExtend12 msk).truncate 32)
      else digestWords v i) = hardStore hh v := by
  rw [hM]
  have := CommitGolfCandidate.C7.store_hard v hh (BitVec.ofNat 64 (2 ^ (b hh - 224) - 1))
    (CommitGolfCandidate.C7.mask_toNat hh)
  rw [← this, ← CommitGolfCandidate.C7.mask_norm]
  rfl

set_option maxHeartbeats 8000000 in
/-- **A hardened parent with its content** (under a fixed oracle). -/
theorem node_det (oracle : Oracle) (hh : H) (L : Nat) (msk : BitVec 12) (j : Nat) (ok : NodeOK L (k hh) msk j)
    (Lb : L + (k hh + 9) * (j + 1) ≤ 262071) (st : MachineState) (a : AS) (W N : Nat) (hs : Sim st a)
    (pc : st.pc = ip (L + (k hh + 9) * j)) (h25 : a.get .x25 = wordAddress W)
    (h26 : a.get .x26 = wordAddress N) (h5 : a.get .x5 = 0) (h11 : a.get .x11 = 64)
    (h13 : a.get .x13 = 0) (h28 : a.get .x28 = BitVec.ofNat 64 (hh.val + 10))
    (hM : signExtend12 msk = BitVec.ofNat 64 (2 ^ (b hh - 224) - 1))
    (hj : j < 32) (hW : 8 * j + 8 ≤ W) (hW' : W + 8 ≤ 2 ^ 33) (hN : 4 * j + 8 ≤ N)
    (hN' : N + 4 ≤ 2 ^ 33) (hsep : N - 4 * j + 4 ≤ W - 8 * j)
    (hp : ChainPadA a.m 0 hh) (hlo : (W4 a.m (W - 8 * j)).toNat < 2 ^ 238)
    (hhi : (W4 a.m (W - 8 * j + 4)).toNat < 2 ^ 238) :
    Det oracle (hnode (k hh) msk j st) (fun u => ∃ a', Sim u a' ∧ Keeps a a' ∧
      u.pc = ip (L + (k hh + 9) * (j + 1)) ∧ ChainPadA a'.m 0 hh ∧
      W4 a'.m (N - 4 * j) = hardStore hh (oracle.compression (keyAt oracle.compression hh
        (first hh (c238 (W4 a.m (W - 8 * j))) (c238 (W4 a.m (W - 8 * j + 4)))) (k hh - 1))) ∧
      a'.m (W - 8 * j + 7) = replaceHalfword (a.m (W - 8 * j + 7)) 3 0 ∧
      (∀ X, 4 ≤ X → X ≠ W - 8 * j + 7 → (X < N - 4 * j ∨ N - 4 * j + 4 ≤ X) → a'.m X = a.m X)) := by
  have hk3 : 3 ≤ k hh := by unfold k; split_ifs <;> omega
  obtain ⟨o1, c1, o2, omid, o3, c3, o4⟩ := ok
  have e64 := se_m64 ⟨j, hj⟩
  have e32 := se_m32 ⟨j, hj⟩
  simp only at e64 e32
  have win : wordAddress W + signExtend12 (off (-(64 * (j : Int)))) = wordAddress (W - 8 * j) := by
    rw [e64, show 64 * j = 8 * (8 * j) by omega]; exact wa_sub W (8 * j) (by omega) (by omega)
  have nod : wordAddress N + signExtend12 (off (-(32 * (j : Int)))) = wordAddress (N - 4 * j) := by
    rw [e32, show 32 * j = 8 * (4 * j) by omega]; exact wa_sub N (4 * j) (by omega) (by omega)
  have eB : L + (k hh + 9) * (j + 1) = L + (k hh + 9) * j + (k hh + 9) := by ring
  rw [eB] at Lb ⊢
  generalize L + (k hh + 9) * j = B at pc o1 c1 o2 omid o3 c3 o4 Lb ⊢
  generalize hw : W - 8 * j = w at win hlo hhi hsep ⊢
  generalize hn : N - 4 * j = n at nod hsep ⊢
  set lo := W4 a.m w with hlo'
  set hi := W4 a.m (w + 4) with hhi'
  set r0 := first hh (c238 lo) (c238 hi) with hr0
  have hnd : hnode (k hh) msk j st = (pure ((seg1 j).foldl execInstrBr st) >>= fun s1 => cq s1 >>= fun t =>
      pure (seg2.foldl execInstrBr t) >>= fun t2 => cqs (k hh - 2) t2 >>= fun u =>
      pure ((seg3 j).foldl execInstrBr u) >>= fun u3 => cq u3 >>= fun w =>
      pure ((seg4 msk j).foldl execInstrBr w)) := by
    simp only [hnode, pure_bind]
  rw [hnd]
  -- part 1
  have v1 : AValid a (seg1 j) := by
    refine ⟨trivial, ?_, trivial, trivial⟩
    simp only [avalid, ea, astep, AS.get_set, h25, win, se_c62, true_and, ne_eq, reduceCtorEq,
      not_false_eq_true, ↓reduceIte, toNat_wa]
    constructor <;> omega
  refine Det.bind (Det.mono (Det.of_step oracle (step_ops (seg1 j) st a B hs v1 rfl o1
    (by show B + 3 ≤ 262071; omega) pc)) (fun s1 h1 => ?_))
  obtain ⟨hs1, ps1⟩ := h1
  have g1 : ∀ r : Reg, (arun a (seg1 j)).get r =
      if r = .x12 then 0 else if r = .x10 then wordAddress w else a.get r := by
    intro r
    simp only [arun, seg1, List.foldl_cons, List.foldl_nil, astep, AS.get_set, AS.get_st8, AS.get_x0, se_c0,
      h25, win]
    by_cases r12 : r = .x12
    · subst r12; simp
    · by_cases r10 : r = .x10
      · subst r10; simp
      · simp [r12, r10]
  have m1 : (arun a (seg1 j)).m = writeWord a.m (w + 7) (replaceHalfword (a.m (w + 7)) 3 (firstTag hh)) := by
    rw [seg1_m a W j hj (by omega) hW' h25, hw, h28, trunc16]
    rfl
  generalize arun a (seg1 j) = a1 at hs1 g1 m1
  -- call 1: the first key
  have key1 : packWords8 (window a1.m w) = keyAt oracle.compression hh r0 0 := by
    rw [m1]
    exact pack_first_at a.m w (firstTag hh) rfl rfl hlo hhi
  refine Det.bind (Det.mono (Det.and (det_cq oracle s1 a1 w 0 hs1 (by rw [g1]; simp) (by rw [g1]; simp [wa0])
    (by omega) (by norm_num)) (Det.of_step oracle (step_call s1 a1 (B + 3) w 0 hs1 c1 (by omega) ps1
      (by rw [g1]; simp [h5]) (by rw [g1]; simp) (by rw [g1]; simp [h11]) (by rw [g1]; simp [wa0])
      (by rw [g1]; simp [h13]) (by omega) (by norm_num)))) (fun t ht => ?_))
  obtain ⟨hst, ⟨_, _, pst⟩⟩ := ht
  rw [key1] at hst
  set b1 : AS := ⟨a1.r, writeWindow a1.m 0 (digestWords (oracle.compression (keyAt oracle.compression hh r0 0)))⟩
    with hb1
  have gb1 : ∀ r : Reg, b1.get r = if r = .x12 then 0 else if r = .x10 then wordAddress w else a.get r := by
    intro r; rw [hb1, get_mk', g1]
  -- part 2
  refine Det.bind (Det.mono (Det.of_step oracle (step_ops seg2 t b1 (B + 4) hst ⟨trivial, trivial⟩ rfl o2
    (by show B + 4 + 1 ≤ 262071; omega) pst)) (fun t2 h2 => ?_))
  obtain ⟨hs2, ps2⟩ := h2
  have g2 : ∀ r : Reg, (arun b1 seg2).get r = if r = .x12 then 0 else if r = .x10 then 0 else a.get r := by
    intro r
    simp only [arun, seg2, List.foldl_cons, List.foldl_nil, astep, AS.get_set, AS.get_x0, se_c0]
    rw [gb1]
    by_cases r12 : r = .x12
    · subst r12; simp
    · by_cases r10 : r = .x10
      · subst r10; simp
      · simp [r12, r10]
  have m2 : (arun b1 seg2).m = b1.m := by
    simp only [arun, seg2, List.foldl_cons, List.foldl_nil, astep, AS.m_set]
  have cp2 : ChainPadA (arun b1 seg2).m 0 hh := by
    rw [m2, hb1]
    refine chainPadA_congr hp (fun X h1 h2 => ?_)
    show writeWindow a1.m 0 _ X = a.m X
    rw [wwin_out _ _ _ _ (by omega), m1, ww_ne _ _ (by omega)]
  have w2 : W4 (arun b1 seg2).m 0 = oracle.compression (keyAt oracle.compression hh r0 0) := by
    rw [m2, hb1]; exact W4_wwin _ _ _
  generalize arun b1 seg2 = a2 at hs2 g2 m2 cp2 w2
  -- the middle compressions
  refine Det.bind (Det.mono (Det.and (det_cqs oracle hh r0 (k hh - 2) 0 t2 a2 hs2 (by rw [g2]; simp [wa0])
    (by rw [g2]; simp [wa0]) cp2 w2) (Det.of_step oracle (step_cqs (k hh - 2) t2 a2 (B + 5) hs2
      (fun i hi => omid ⟨i, hi⟩) (by omega) ps2 (by rw [g2]; simp [h5]) (by rw [g2]; simp [wa0])
      (by rw [g2]; simp [h11]) (by rw [g2]; simp [wa0]) (by rw [g2]; simp [h13])))) (fun u hu => ?_))
  obtain ⟨⟨mm, hsu, cpm, wm, fm⟩, ⟨_, _, psu⟩⟩ := hu
  have gb2 : ∀ r : Reg, (AS.mk a2.r mm).get r = if r = .x12 then 0 else if r = .x10 then 0 else a.get r := by
    intro r; rw [get_mk', g2]
  generalize hb2 : AS.mk a2.r mm = b2 at hsu gb2
  have mb2 : b2.m = mm := by rw [← hb2]
  -- part 3
  refine Det.bind (Det.mono (Det.of_step oracle (step_ops (seg3 j) u b2 (B + (k hh + 3)) hsu ⟨trivial, trivial⟩
    rfl o3 (by show B + (k hh + 3) + 1 ≤ 262071; omega) (by rw [psu]; congr 1; omega))) (fun u3 h3 => ?_))
  obtain ⟨hs3, ps3⟩ := h3
  have g3 : ∀ r : Reg, (arun b2 (seg3 j)).get r =
      if r = .x12 then wordAddress n else if r = .x10 then 0 else a.get r := by
    intro r
    simp only [arun, seg3, List.foldl_cons, List.foldl_nil, astep, AS.get_set]
    rw [gb2, gb2]
    simp only [reduceCtorEq, ↓reduceIte, h26, nod]
    by_cases r12 : r = .x12
    · subst r12; simp
    · by_cases r10 : r = .x10
      · subst r10; simp
      · simp [r12, r10]
  have m3 : (arun b2 (seg3 j)).m = mm := by
    simp only [arun, seg3, List.foldl_cons, List.foldl_nil, astep, AS.m_set, mb2]
  generalize arun b2 (seg3 j) = a3 at hs3 g3 m3
  -- call k: the last key into the node slot
  have keyk : packWords8 (window a3.m 0) = keyAt oracle.compression hh r0 (k hh - 1) := by
    rw [m3, pack_cont_at cpm wm, show k hh - 1 = 0 + (k hh - 2) + 1 by omega]
    rfl
  refine Det.bind (Det.mono (Det.and (det_cq oracle u3 a3 0 n hs3 (by rw [g3]; simp [wa0]) (by rw [g3]; simp)
    (by norm_num) (by omega)) (Det.of_step oracle (step_call u3 a3 (B + (k hh + 4)) 0 n hs3 c3 (by omega) ps3
      (by rw [g3]; simp [h5]) (by rw [g3]; simp [wa0]) (by rw [g3]; simp [h11]) (by rw [g3]; simp)
      (by rw [g3]; simp [h13]) (by norm_num) (by omega)))) (fun x hx => ?_))
  obtain ⟨hsx, ⟨_, _, psx⟩⟩ := hx
  rw [keyk] at hsx
  set y := oracle.compression (keyAt oracle.compression hh r0 (k hh - 1)) with hy
  set b3 : AS := ⟨a3.r, writeWindow a3.m n (digestWords y)⟩ with hb3
  have g4 : ∀ r : Reg, b3.get r = if r = .x12 then wordAddress n else if r = .x10 then 0 else a.get r := by
    intro r; rw [hb3, get_mk', g3]
  have x12 : b3.get .x12 = wordAddress n := by rw [g4]; simp
  have x25 : b3.get .x25 = wordAddress W := by rw [g4]; simp [h25]
  -- part 4: mask, clear the tag
  have v4 : AValid b3 (seg4 msk j) := by
    have e62 := se_62 ⟨j, hj⟩
    simp only at e62
    simp only [seg4, AValid, avalid, ea, astep, AS.get_set, AS.get_st8, x12, x25, e62, se_c28, reduceCtorEq,
      false_and, ↓reduceIte, and_true, toNat_wa]
    repeat' apply And.intro
    all_goals first | exact trivial | omega
  refine Det.mono (Det.of_step oracle (step_ops (seg4 msk j) x b3 (B + (k hh + 5)) hsx v4 rfl o4
    (by show B + (k hh + 5) + 4 ≤ 262071; omega) psx)) (fun z hz => ?_)
  obtain ⟨hsz, psz⟩ := hz
  have m4 := seg4_m b3 msk W N j hj (by omega) hW' (by omega) hN' (by rw [hn]; exact x12) x25
  rw [hw, hn] at m4
  refine ⟨_, hsz, fun r x7 x10 x12' => ?_, by rw [psz]; exact congrArg ip (by simp only [seg4, List.length_cons, List.length_nil]; omega), ?_, ?_, ?_, ?_⟩
  · simp only [arun, seg4, List.foldl_cons, List.foldl_nil, astep, AS.get_set, AS.get_st8, x7, false_and,
      ↓reduceIte]
    rw [g4]
    simp [x10, x12']
  · -- the pad
    rw [m4]
    refine chainPadA_congr cpm (fun X h1 h2 => ?_)
    rw [ww_ne _ _ (by omega), ww_ne _ _ (by omega), hb3]
    show writeWindow a3.m n _ X = mm X
    rw [wwin_out _ _ _ _ (by omega), m3]
  · -- the stored node
    rw [m4]
    try dsimp only
    refine Eq.trans ?_ (masked_store hh y msk hM)
    unfold W4
    congr 1
    funext i
    unfold window
    rw [ww_ne _ _ (by omega)]
    have b3n : ∀ q : Fin 4, b3.m (n + q.val) = digestWords y q := by
      intro q
      rw [hb3]
      show writeWindow a3.m n _ (n + q.val) = _
      rw [wwin_in _ _ _ _ (by omega) (by omega)]
      exact congrArg _ (Fin.ext (by simp))
    by_cases h3 : i.val = 3
    · have ei : i = 3 := Fin.ext h3
      subst ei
      have b33 : b3.m (n + 3) = digestWords y 3 := b3n 3
      simp only [show ((3 : Fin 4) : Nat) = 3 from rfl, eq_self_iff_true, ↓reduceIte]
      rw [ww_same, b33]
    · simp only [h3, ↓reduceIte]
      rw [ww_ne _ _ (by omega)]
      exact b3n i
  · -- the cleared tag
    rw [m4]
    try dsimp only
    rw [ww_same, ww_ne _ _ (by omega), hb3]
    show replaceHalfword (writeWindow a3.m n _ (w + 7)) 3 0 = _
    rw [wwin_out _ _ _ _ (by omega), m3, fm _ (by omega), m2, hb1]
    show replaceHalfword (writeWindow a1.m 0 _ (w + 7)) 3 0 = _
    rw [wwin_out _ _ _ _ (by omega), m1, ww_same]
    exact rhw3_rhw3 _ _
  · -- everything else
    intro X hX hX7 hXn
    rw [m4]
    try dsimp only
    rw [ww_ne _ _ hX7, ww_ne _ _ (by omega), hb3]
    show writeWindow a3.m n _ X = _
    rw [wwin_out _ _ _ _ (by omega), m3, fm _ hX, m2, hb1]
    show writeWindow a1.m 0 _ X = _
    rw [wwin_out _ _ _ _ (by omega), m1, ww_ne _ _ hX7]

end CommitGolfCandidate.C9
