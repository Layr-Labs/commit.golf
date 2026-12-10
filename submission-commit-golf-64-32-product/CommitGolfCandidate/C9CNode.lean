import CommitGolfCandidate.C9CExec

/-! # C9: one hardened parent of the commit image

`hnode k m j s` is the official execution of parent `j` of a 32-parent block (`NodeOK`): the tag
store and the first compression on the child window, `k - 2` compressions of the scratch, the last
compression into the node slot, and the masking stores. `node_runs`: from any state whose cursors
`s9`/`s10` point at the block's window and node slots (word indices `W`, `N`), it takes exactly
`k + 9` steps, `9 + 8k` cycles and `k` public calls, for every oracle answer, and keeps every
register but `t2`, `a0`, `a2`. -/

namespace CommitGolfCandidate.C9
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.RV64
open CommitGolfCandidate.C7 (AS Sim avalid astep ea AValid arun)
open R1bParents (ip)
open TwoPermutationPrototype.Sampling (digestWords)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Every register but the node's scratch registers `t2`, `a0`, `a2` is unchanged. -/
def Keeps (a a' : AS) : Prop := ∀ r : Reg, r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → a'.get r = a.get r

theorem Keeps.refl (a : AS) : Keeps a a := fun _ _ _ _ => rfl

theorem Keeps.trans {a b c : AS} (h1 : Keeps a b) (h2 : Keeps b c) : Keeps a c :=
  fun r x y z => (h2 r x y z).trans (h1 r x y z)

theorem get_mk (a : AS) (m : Memory) (r : Reg) : (⟨a.r, m⟩ : AS).get r = a.get r := by
  cases r <;> rfl

theorem Keeps.mk (a : AS) (m : Memory) : Keeps a ⟨a.r, m⟩ := fun r _ _ _ => get_mk a m r

/-! ### Offsets -/

theorem ofNat_mod (a b : Nat) (h : a % 2 ^ 64 = b % 2 ^ 64) : BitVec.ofNat 64 a = BitVec.ofNat 64 b := by
  apply BitVec.eq_of_toNat_eq
  simpa only [BitVec.toNat_ofNat] using h

theorem se_m64 : ∀ j : Fin 32, signExtend12 (off (-(64 * (j.val : Int)))) =
    BitVec.ofNat 64 (2 ^ 64 - 64 * j.val) := by decide +kernel
theorem se_m32 : ∀ j : Fin 32, signExtend12 (off (-(32 * (j.val : Int)))) =
    BitVec.ofNat 64 (2 ^ 64 - 32 * j.val) := by decide +kernel
theorem se_62 : ∀ j : Fin 32, signExtend12 (off (62 - 64 * (j.val : Int))) =
    BitVec.ofNat 64 (2 ^ 64 + 62 - 64 * j.val) := by decide +kernel
theorem se_c62 : signExtend12 (62 : BitVec 12) = BitVec.ofNat 64 62 := by decide +kernel
theorem se_c28 : signExtend12 (28 : BitVec 12) = BitVec.ofNat 64 28 := by decide +kernel
theorem se_c0 : signExtend12 (0 : BitVec 12) = 0 := by decide +kernel
theorem wa0 : wordAddress 0 = 0 := rfl

theorem wa_sub (W d : Nat) (hd : d ≤ W) (hW : W < 2 ^ 61) :
    wordAddress W + BitVec.ofNat 64 (2 ^ 64 - 8 * d) = wordAddress (W - d) := by
  unfold wordAddress
  rw [← BitVec.ofNat_add]
  apply ofNat_mod
  omega

theorem toNat_wa (w c : Nat) :
    (wordAddress w + BitVec.ofNat 64 c).toNat = (8 * w + c) % 2 ^ 64 := by
  unfold wordAddress
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat]

/-! ### One parent -/

def hnode (k : Nat) (m : BitVec 12) (j : Nat) (s : MachineState) : OracleComp World MachineState := do
  let t ← cq ((seg1 j).foldl execInstrBr s)
  let u ← cqs (k - 2) (seg2.foldl execInstrBr t)
  let w ← cq ((seg3 j).foldl execInstrBr u)
  pure ((seg4 m j).foldl execInstrBr w)

theorem get_mk' (a : AS) (m : Memory) (r : Reg) : (AS.mk a.r m).get r = a.get r := get_mk a m r

theorem node_runs (L k : Nat) (m : BitVec 12) (j : Nat) (hk : 2 ≤ k) (ok : NodeOK L k m j)
    (Lb : L + (k + 9) * (j + 1) ≤ 262071) (st : MachineState) (a : AS) (W N : Nat) (hs : Sim st a)
    (pc : st.pc = ip (L + (k + 9) * j)) (h25 : a.get .x25 = wordAddress W)
    (h26 : a.get .x26 = wordAddress N) (h5 : a.get .x5 = 0) (h11 : a.get .x11 = 64)
    (h13 : a.get .x13 = 0) (hj : j < 32) (hW : 8 * j ≤ W) (hW' : W + 8 ≤ 2 ^ 33) (hN : 4 * j ≤ N)
    (hN' : N + 4 ≤ 2 ^ 33) :
    Step st (k + 9) (9 + 8 * k) k (hnode k m j st)
      (fun u => ∃ a', Sim u a' ∧ Keeps a a' ∧ u.pc = ip (L + (k + 9) * (j + 1))) := by
  obtain ⟨o1, c1, o2, omid, o3, c3, o4⟩ := ok
  have e64 := se_m64 ⟨j, hj⟩
  have e32 := se_m32 ⟨j, hj⟩
  have e62 := se_62 ⟨j, hj⟩
  simp only at e64 e32 e62
  have win : wordAddress W + signExtend12 (off (-(64 * (j : Int)))) = wordAddress (W - 8 * j) := by
    rw [e64, show 64 * j = 8 * (8 * j) by omega]; exact wa_sub W (8 * j) hW (by omega)
  have nod : wordAddress N + signExtend12 (off (-(32 * (j : Int)))) = wordAddress (N - 4 * j) := by
    rw [e32, show 32 * j = 8 * (4 * j) by omega]; exact wa_sub N (4 * j) hN (by omega)
  have eB : L + (k + 9) * (j + 1) = L + (k + 9) * j + (k + 9) := by ring
  rw [eB] at Lb ⊢
  generalize L + (k + 9) * j = B at pc o1 c1 o2 omid o3 c3 o4 Lb ⊢
  have hn : hnode k m j st = (pure ((seg1 j).foldl execInstrBr st) >>= fun s1 => cq s1 >>= fun t =>
      pure (seg2.foldl execInstrBr t) >>= fun t2 => cqs (k - 2) t2 >>= fun u =>
      pure ((seg3 j).foldl execInstrBr u) >>= fun u3 => cq u3 >>= fun w =>
      pure ((seg4 m j).foldl execInstrBr w)) := by
    simp only [hnode, pure_bind]
  rw [hn]
  refine Step.congr (n := 3 + (1 + (1 + ((k - 2) + (1 + (1 + 4))))))
    (c := 3 + (8 + (1 + (8 * (k - 2) + (1 + (8 + 4)))))) (q := 0 + (1 + (0 + ((k - 2) + (0 + (1 + 0))))))
    ?_ (by omega) (by omega) (by omega)
  -- part 1: a0 := window, tag store, a2 := scratch
  have v1 : AValid a (seg1 j) := by
    refine ⟨trivial, ?_, trivial, trivial⟩
    simp only [avalid, ea, astep, AS.get_set, h25, win, se_c62, true_and, ne_eq, reduceCtorEq,
      not_false_eq_true, ↓reduceIte, toNat_wa]
    constructor <;> omega
  refine (step_ops (seg1 j) st a B hs v1 rfl o1 (by show B + 3 ≤ 262071; omega) pc).bind (fun s1 h1 => ?_)
  obtain ⟨hs1, ps1⟩ := h1
  have g1 : ∀ r : Reg, (arun a (seg1 j)).get r =
      if r = .x12 then 0 else if r = .x10 then wordAddress (W - 8 * j) else a.get r := by
    intro r
    simp only [arun, seg1, List.foldl_cons, List.foldl_nil, astep, AS.get_set, AS.get_st8, AS.get_x0, se_c0,
      h25, win]
    by_cases r12 : r = .x12
    · subst r12; simp
    · by_cases r10 : r = .x10
      · subst r10; simp
      · simp [r12, r10]
  generalize arun a (seg1 j) = a1 at hs1 g1
  -- call 1: window into the scratch
  refine (step_call s1 a1 (B + 3) (W - 8 * j) 0 hs1 c1 (by omega) ps1 (by rw [g1]; simp [h5])
    (by rw [g1]; simp) (by rw [g1]; simp [h11]) (by rw [g1]; simp [wa0]) (by rw [g1]; simp [h13])
    (by omega) (by norm_num)).bind (fun t ht => ?_)
  obtain ⟨v1, hst, pst⟩ := ht
  have gb1 : ∀ r : Reg, (AS.mk a1.r (writeWindow a1.m 0 (digestWords v1))).get r =
      if r = .x12 then 0 else if r = .x10 then wordAddress (W - 8 * j) else a.get r := by
    intro r; rw [get_mk', g1]
  generalize AS.mk a1.r (writeWindow a1.m 0 (digestWords v1)) = b1 at hst gb1
  -- part 2: a0 := scratch
  refine (step_ops seg2 t b1 (B + 4) hst ⟨trivial, trivial⟩ rfl o2 (by show B + 4 + 1 ≤ 262071; omega)
    pst).bind (fun t2 h2 => ?_)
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
  generalize arun b1 seg2 = a2 at hs2 g2
  -- the middle compressions of the scratch
  refine (step_cqs (k - 2) t2 a2 (B + 5) hs2 (fun i hi => omid ⟨i, hi⟩) (by omega) ps2
    (by rw [g2]; simp [h5]) (by rw [g2]; simp [wa0]) (by rw [g2]; simp [h11])
    (by rw [g2]; simp [wa0]) (by rw [g2]; simp [h13])).bind (fun u hu => ?_)
  obtain ⟨mm, hsu, psu⟩ := hu
  have gb2 : ∀ r : Reg, (AS.mk a2.r mm).get r = if r = .x12 then 0 else if r = .x10 then 0 else a.get r := by
    intro r; rw [get_mk', g2]
  generalize AS.mk a2.r mm = b2 at hsu gb2
  -- part 3: a2 := node slot
  refine (step_ops (seg3 j) u b2 (B + (k + 3)) hsu ⟨trivial, trivial⟩ rfl o3
    (by show B + (k + 3) + 1 ≤ 262071; omega) (by rw [psu]; congr 1; omega)).bind (fun u3 h3 => ?_)
  obtain ⟨hs3, ps3⟩ := h3
  have g3 : ∀ r : Reg, (arun b2 (seg3 j)).get r =
      if r = .x12 then wordAddress (N - 4 * j) else if r = .x10 then 0 else a.get r := by
    intro r
    simp only [arun, seg3, List.foldl_cons, List.foldl_nil, astep, AS.get_set]
    rw [gb2, gb2]
    simp only [reduceCtorEq, ↓reduceIte, h26, nod]
    by_cases r12 : r = .x12
    · subst r12; simp
    · by_cases r10 : r = .x10
      · subst r10; simp
      · simp [r12, r10]
  generalize arun b2 (seg3 j) = a3 at hs3 g3
  -- call k: scratch into the node slot
  refine (step_call u3 a3 (B + (k + 4)) 0 (N - 4 * j) hs3 c3 (by omega) ps3 (by rw [g3]; simp [h5])
    (by rw [g3]; simp [wa0]) (by rw [g3]; simp [h11]) (by rw [g3]; simp) (by rw [g3]; simp [h13])
    (by norm_num) (by omega)).bind (fun w hw => ?_)
  obtain ⟨v3, hsw, psw⟩ := hw
  have g4 : ∀ r : Reg, (AS.mk a3.r (writeWindow a3.m (N - 4 * j) (digestWords v3))).get r =
      if r = .x12 then wordAddress (N - 4 * j) else if r = .x10 then 0 else a.get r := by
    intro r; rw [get_mk', g3]
  generalize AS.mk a3.r (writeWindow a3.m (N - 4 * j) (digestWords v3)) = b3 at hsw g4
  -- part 4: mask the stored parent, clear the window tag
  have x12 : b3.get .x12 = wordAddress (N - 4 * j) := by rw [g4]; simp
  have x25 : b3.get .x25 = wordAddress W := by rw [g4]; simp [h25]
  have v4 : AValid b3 (seg4 m j) := by
    simp only [seg4, AValid, avalid, ea, astep, AS.get_set, AS.get_st8, x12, x25, e62, se_c28, reduceCtorEq,
      false_and, ↓reduceIte, and_true, toNat_wa]
    repeat' apply And.intro
    all_goals first | exact trivial | omega
  refine (step_ops (seg4 m j) w b3 (B + (k + 5)) hsw v4 rfl o4 (by show B + (k + 5) + 4 ≤ 262071; omega)
    psw).mono (fun x hx => ?_)
  obtain ⟨hsx, psx⟩ := hx
  refine ⟨_, hsx, fun r x7 x10 x12' => ?_, by rw [psx]; exact congrArg ip (by show B + (k + 5) + 4 = B + (k + 9); omega)⟩
  simp only [arun, seg4, List.foldl_cons, List.foldl_nil, astep, AS.get_set, AS.get_st8, x7, false_and,
    ↓reduceIte]
  rw [g4]
  simp [x10, x12']

end CommitGolfCandidate.C9
