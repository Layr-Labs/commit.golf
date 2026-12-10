import CommitGolfCandidate.C9OCont

/-! # C9 (H4): what one opening record writes

`rOut_content`: from the record-loop invariant `RI j` and a section-B stream state, the record of the
`j`-th sorted position `p` with inverse answer `y` writes exactly the 52 words `recWord M0 p y` (salt
words from the answer, the mate's four reply words, the level-1 node, three words of each of the
fourteen level-2…15 nodes) and appends `recChunks M0 p` (the fourth word of each level-2…15 node) to
the stream. `M0` is the initial opening memory. -/

namespace CommitGolfCandidate.C8
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec TwoPermutationPrototype TwoPermutationPrototype.RV64
open CommitGolfCandidate.C7 (AS Sim MEq arun AValid IDXw ww_same ww_ne arun_append arun_get_of_not_mem sim_setPC
  wwin_out wwin_in)
open CommitGolfCandidate.C9O (catC catC_lt catC_append)

set_option autoImplicit false

/-- `omega` with the large address constants abstracted to variables first (with two of them as
atoms `omega` exhausts its recursion budget; their values stay available through hypotheses). -/
macro "omg" : tactic =>
  `(tactic| ((try generalize TDw = T at *); (try generalize PRw = R at *); (try generalize IDXw = I at *); omega))

theorem wwin_at {n : Nat} (m : Memory) (start : Nat) (w : Words n) (k : Nat) (hk : k < n) :
    writeWindow m start w (start + k) = w ⟨k, hk⟩ := by
  rw [wwin_in _ _ _ _ (by omega) (by omega)]
  congr 1; ext; simp

/-- The 52 section-A words of the record of position `p` with inverse answer `y`, over memory `M`. -/
def recWord (M : Memory) (p y k : Nat) : Word :=
  if h : k < 2 then replyWords (BitVec.ofNat 1600 y) ⟨23 * (1 - p % 2) + k, by omega⟩
  else if k < 6 then M (TDw + 67108910 + 50 * (p / 2) - 4 * (p % 2) + (k - 2))
  else if k < 10 then M (TDw + 4 * sib 1 p + (k - 6))
  else M (TDw + 4 * sib ((k - 10) / 3 + 2) p + (k - 10) % 3)

/-- The section-B chunks of the record of position `p`. -/
def recChunks (M : Memory) (p : Nat) : List (Nat × Nat) := lvTab.map (uChunk M p)

theorem lvTab_full : ∀ u ∈ lvTab, u.1 < 64 ∧ u.2.1 + 16 < 2048 ∧ u.2.1 % 8 = 0 ∧ u.2.2 < 64 ∧
    80 ≤ u.2.1 ∧ u.2.1 ≤ 392 := by decide

theorem lvTab_pw : lvTab.Pairwise (fun u v => u.2.1 + 24 ≤ v.2.1) := by decide

theorem lvTab_sum : (lvTab.map fun u => u.2.2).sum = 610 := rfl

theorem lvTab_at : ∀ u, u < 14 → (u + 2, 80 + 24 * u, (lvTab.getD u (0, 0, 0)).2.2) ∈ lvTab := by decide

theorem recChunks_fst (M : Memory) (p : Nat) : (catC (recChunks M p)).1 = 610 := by
  unfold recChunks uChunk
  rw [catC_fst_map]; rfl

/-- The numeric layout facts one record needs (the buffers' word addresses), as one lemma so the
record proof never holds two large address definitions with their values at once. -/
theorem rec_bounds {j K : Nat} (jl : j < K) (hK : K ≤ 2 ^ 24) :
    TDw + 2 ^ 29 ≤ PRw + 52 * j ∧ TDw + 2 ^ 27 ≤ PRw + 52 * j ∧ 8 * (PRw + 52 * j) + 2048 ≤ 2 ^ 36 ∧
    8 * (IDXw + j) + 8 ≤ 2 ^ 36 ∧ 345 ≤ IDXw + j ∧ IDXw + j < PRw ∧ 345 ≤ TDw ∧ TDw + 2 ^ 29 ≤ PRw ∧
    8 * PRw + 416 * K + 24 * 255 + 8 * (610 * K / 64) + 8 ≤ 2 ^ 36 := by
  unfold TDw PRw IDXw
  have : 610 * K / 64 ≤ 610 * 2 ^ 24 / 64 := Nat.div_le_div_right (by omega)
  omega

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
/-- **One record, exactly.** -/
theorem rOut_content (td : TD) (P : Positions) (j : Nat) (a : AS) (ri : RI td P j a) (y V : Nat)
    (sc : SC (SB P) (610 * j) V a)
    (canon : ∀ u ∈ lvTab,
      (memoryView (ost0 td P) (TDw + 4 * sib u.1 (posO P j).val + 3)).toNat < 2 ^ u.2.2) :
    (∀ k, k < 52 → (rOut y a).m (PRw + 52 * j + k) = recWord (memoryView (ost0 td P)) (posO P j).val y k) ∧
    SC (SB P) (610 * (j + 1))
      (V + 2 ^ (610 * j) * (catC (recChunks (memoryView (ost0 td P)) (posO P j).val)).2) (rOut y a) ∧
    (∀ X, 345 ≤ X → X < PRw + 52 * j → (rOut y a).m X = a.m X) := by
  have hK := cardO_le P
  have jl := ri.jl
  have hF := FC_le P
  have hp : (posO P j).val < 16777216 := posO_lt P j
  obtain ⟨hJa, hJb, hJc, hJd, hJe1, hJe2, hT345, hTP, hBig⟩ := rec_bounds jl hK
  have hJe : 345 ≤ IDXw + j ∧ IDXw + j < PRw := ⟨hJe1, hJe2⟩
  generalize hpd : (posO P j).val = p at hp canon ⊢
  generalize hM0 : memoryView (ost0 td P) = M0 at canon ⊢
  have rmem : ∀ X, 345 ≤ X → X < PRw → a.m X = M0 X := fun X h1 h2 => by rw [← hM0]; exact ri.mem X h1 h2
  have hm : a.m (IDXw + j) = BitVec.ofNat 64 p := by
    rw [← hpd, rmem _ hJe.1 hJe.2, ← hM0]; exact oview_pos td P jl
  obtain ⟨-, s10, s16, s7, s6, s1m, s1o⟩ := s1_facts a (X := IDXw + j) hp ri.x14 hJd hm ri.x26 ri.x27
  have eR : rOut y a = arun (lOut lvTab (orun (orun ⟨(arun a s1R).r,
      writeWindow (arun a s1R).m 320 (replyWords (BitVec.ofNat 1600 y))⟩ s2) l1)) tlS := rfl
  generalize hA0 : (⟨(arun a s1R).r, writeWindow (arun a s1R).m 320 (replyWords (BitVec.ofNat 1600 y))⟩ : AS) = A0
    at eR
  have A0g : ∀ g, A0.get g = (arun a s1R).get g := by intro g; rw [← hA0]; rfl
  have A0m : A0.m = writeWindow a.m 320 (replyWords (BitVec.ofNat 1600 y)) := by rw [← hA0, s1m]
  have x21a : a.get .x21 = BitVec.ofNat 64 (8 * (PRw + 52 * j)) := ri.x21.trans (congrArg _ (by ring))
  generalize hJ : PRw + 52 * j = J at x21a hJa hJb hJc ⊢
  have hJ0 : PRw ≤ J := by omg
  have hJ5 : J + 52 ≤ PRw + 52 * P.card := by omg
  obtain ⟨m0, m1, m2, m3, m4, m5, mf⟩ := s2_content A0 (J := J) hp ((A0g _).trans s7) ((A0g _).trans s6)
    ((A0g _).trans ((s1o .x12 (by decide)).trans ri.x12)) ((A0g _).trans ((s1o .x21 (by decide)).trans x21a))
    hJa hJc
  obtain ⟨-, s2x17, s2o, -⟩ := s2_facts A0 (J := J) hp ((A0g _).trans s7) ((A0g _).trans s6)
    ((A0g _).trans ((s1o .x12 (by decide)).trans ri.x12)) ((A0g _).trans s16)
    ((A0g _).trans ((s1o .x1 (by decide)).trans ri.x1)) ((A0g _).trans ((s1o .x21 (by decide)).trans x21a))
    hJc
  generalize hb2 : orun A0 s2 = b2 at m0 m1 m2 m3 m4 m5 mf s2x17 s2o eR
  have f3 : ∀ g, g ∉ [Reg.x6, .x7, .x10, .x16, .x17, .x28, .x29] → b2.get g = a.get g := by
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
    rw [s2o g (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; tauto), A0g,
      s1o g (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; tauto)]
  obtain ⟨n6, n7, n8, n9, nf⟩ := l1_content b2 (J := J) hp ((f3 .x8 (by decide)).trans ri.x8) s2x17
    ((f3 .x21 (by decide)).trans x21a) hJb hJc
  obtain ⟨-, l1o, -⟩ := l1_facts b2 (J := J) hp ((f3 .x8 (by decide)).trans ri.x8) s2x17
    ((f3 .x21 (by decide)).trans x21a) hJc
  generalize hb3 : orun b2 l1 = b3 at n6 n7 n8 n9 nf l1o eR
  have f4 : ∀ g, g ∉ [Reg.x6, .x7, .x10, .x16, .x17, .x28, .x29] → b3.get g = a.get g := by
    intro g hg
    have hg' := hg
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg'
    rw [l1o g (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; tauto), f3 g hg]
  have b3x17 : b3.get .x17 = BitVec.ofNat 64 (16777216 + p) := (l1o .x17 (by decide)).trans s2x17
  -- memory of `b3` below the record and at the trapdoor
  have low3 : ∀ X, 345 ≤ X → X < J → b3.m X = a.m X := by
    intro X h1 h2
    rw [nf X (Or.inl (by omg)), mf X (Or.inl (by omg)), A0m, wwin_out _ _ _ _ (Or.inr (by omg))]
  have tdb3 : ∀ X, 345 ≤ X → X < PRw → b3.m X = M0 X := fun X h1 h2 =>
    (low3 X h1 (by omg)).trans (rmem X h1 h2)
  have hB8 : SB P % 8 = 0 := by unfold SB; omg
  have hSB : SB P / 8 = PRw + 52 * P.card + 3 * FC P := by unfold SB; omg
  have sc3 : SC (SB P) (610 * j) V b3 := by
    refine sc.transport (fun g hg => f4 g (by simp at hg ⊢; rcases hg with h | h | h | h <;> subst h <;> decide))
      (fun t ht => ?_)
    have : 610 * j / 64 ≤ 610 * P.card / 64 := Nat.div_le_div_right (by omg)
    rw [nf _ (Or.inr (by omg)), mf _ (Or.inr (by omg)), A0m, wwin_out _ _ _ _ (Or.inr (by omg))]
  -- the level units
  have tdu : ∀ u ∈ lvTab, ∀ i, i < 4 → b3.m (TDw + 4 * sib u.1 p + i) = M0 (TDw + 4 * sib u.1 p + i) :=
    fun u _ i hi => tdb3 _ (by omg) (by have := sib_lt u.1 p hp; omg)
  have hu : ∀ u ∈ lvTab, u.1 < 64 ∧ u.2.1 + 16 < 2048 ∧ u.2.1 % 8 = 0 ∧ u.2.2 < 64 ∧ 8 * J + u.2.1 + 24 ≤ SB P ∧
      (b3.m (TDw + 4 * sib u.1 p + 3)).toNat < 2 ^ u.2.2 := by
    intro u hu1
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := lvTab_full u hu1
    refine ⟨a1, a2, a3, a4, by unfold SB; omg, ?_⟩
    rw [tdu u hu1 3 (by norm_num)]; exact canon u hu1
  have hBs : SB P + 8 * ((610 * j + (lvTab.map fun u => u.2.2).sum) / 64) + 8 ≤ 2 ^ 36 := by
    rw [lvTab_sum]
    have : (610 * j + 610) / 64 ≤ 610 * P.card / 64 := Nat.div_le_div_right (by omg)
    unfold SB; omg
  have L := lOut_content p J (SB P) hp hB8 hJb hJc lvTab b3 (610 * j) V hu lvTab_pw
    ((f4 .x8 (by decide)).trans ri.x8) b3x17 ((f4 .x21 (by decide)).trans x21a) sc3 hBs
  obtain ⟨d1, d2, d3, d4⟩ := L
  have emap : lvTab.map (uChunk b3.m p) = recChunks M0 p := by
    unfold recChunks
    refine List.map_congr_left fun u hu1 => ?_
    simp only [uChunk]
    rw [tdu u hu1 3 (by norm_num)]
  rw [emap, lvTab_sum] at d1
  generalize hb4 : lOut lvTab b3 = b4 at d1 d2 d3 d4 eR
  have e5m : (arun b4 tlS).m = b4.m := by simp [tlS, C7.arun_cons, C7.arun_nil, C7.astep, AS.m_set]
  have e5g : ∀ g, g ∉ [Reg.x21, .x14] → (arun b4 tlS).get g = b4.get g := by
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
    exact get_of_not_mem (by clear * - hg; simp [tlS, C7.Dsts, C7.dst]; tauto)
  rw [eR]
  -- the words below the level units
  have lowB : ∀ X, X < J + 10 → b4.m X = b3.m X := by
    intro X hX
    refine d3 X (by have := hSB; omg) (fun u hu1 => Or.inl ?_)
    have := (lvTab_full u hu1).2.2.2.2.1
    omg
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rw [e5m]
    by_cases k2 : k < 2
    · rw [lowB _ (by omg), nf _ (Or.inl (by omg))]
      simp only [recWord, k2, ↓reduceDIte]
      rcases (show k = 0 ∨ k = 1 by omg) with h | h <;> subst h
      · rw [Nat.add_zero, m0, A0m, wwin_at _ _ _ _ (by omg)]
        exact congrArg _ (Fin.ext rfl)
      · rw [m1, A0m, show 321 + 23 * (1 - p % 2) = 320 + (23 * (1 - p % 2) + 1) by omg, wwin_at _ _ _ _ (by omg)]
    by_cases k6 : k < 6
    · rw [lowB _ (by omg), nf _ (Or.inl (by omg))]
      simp only [recWord, k2, k6, ↓reduceDIte, ↓reduceIte]
      have e : ∀ i, i < 4 → b2.m (J + 2 + i) = A0.m (TDw + 67108910 + 50 * (p / 2) - 4 * (p % 2) + i) := by
        intro i hi
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omg) with h | h | h | h <;> subst h
        exacts [m2, m3, m4, m5]
      rw [show J + k = J + 2 + (k - 2) by omg, e _ (by omg), A0m, wwin_out _ _ _ _ (Or.inr (by omg)),
        rmem _ (by omg) (by omg)]
    by_cases k10 : k < 10
    · rw [lowB _ (by omg)]
      simp only [recWord, k2, k6, k10, ↓reduceDIte, ↓reduceIte]
      have e : ∀ i, i < 4 → b3.m (J + 6 + i) = b2.m (TDw + 4 * sib 1 p + i) := by
        intro i hi
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omg) with h | h | h | h <;> subst h
        exacts [n6, n7, n8, n9]
      have h1 := sib_lt 1 p hp
      rw [show J + k = J + 6 + (k - 6) by omg, e _ (by omg), mf _ (Or.inl (by omg)), A0m,
        wwin_out _ _ _ _ (Or.inr (by omg)), rmem _ (by omg) (by omg)]
    · simp only [recWord, k2, k6, k10, ↓reduceDIte, ↓reduceIte]
      have hu1 := lvTab_at ((k - 10) / 3) (by omg)
      have h1 := d2 _ hu1 ((k - 10) % 3) (Nat.mod_lt _ (by norm_num))
      simp only at h1
      rw [show J + k = J + (80 + 24 * ((k - 10) / 3)) / 8 + (k - 10) % 3 by omg, h1]
      exact tdb3 _ (by omg) (by have := sib_lt ((k - 10) / 3 + 2) p hp; omg)
  · rw [show 610 * (j + 1) = 610 * j + 610 by ring]
    refine d1.transport (fun g hg => (e5g g (by simp at hg ⊢; rcases hg with h | h | h | h <;> subst h <;> decide)))
      (fun t _ => by rw [e5m])
  · intro X h1 h2
    rw [e5m, lowB X (by omg), low3 X h1 h2]

end CommitGolfCandidate.C8
