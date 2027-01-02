import CommitGolfCandidate.C20P.MarkAll
import CommitGolfCandidate.C20P.Tail

/-! # C20-P. Hole 3: the P93 pre-record obligation `C20C.PreRecordSpec`. -/
namespace C20P
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

theorem node16 (I : Nat) : nodeAt I 15 / 2 = nodeAt I 16 := by
  unfold nodeAt; rw [Nat.div_div_eq_div_mul]; norm_num

theorem node_lt (I h : Nat) (hI : I < 16777216) (hh : 15 ≤ h) : nodeAt I h < 1024 := by
  unfold nodeAt
  have : 2 ^ 15 ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hh
  have h2 : (2 ^ 24 + I) / 2 ^ h ≤ (2 ^ 24 + I) / 2 ^ 15 := Nat.div_le_div_left this (by positivity)
  have : (2 ^ 24 + I) / 2 ^ 15 < 1024 := by norm_num; omega
  omega

theorem mem_ordered (x : CheckInput) (i : Index) (hi : i ∈ x.positions) :
    ∃ k, ∃ hk : k < (ordered x.positions).length, ((ordered x.positions)[k]).val = i := by
  have mem : (⟨i, hi⟩ : {i // i ∈ x.positions}) ∈ ordered x.positions := by simp [ordered]
  obtain ⟨k, hk, eq⟩ := List.mem_iff_getElem.mp mem
  exact ⟨k, hk, by rw [eq]⟩

theorem listed_aux (M : MachineState) (x : CheckInput) (E : List Nat)
    (memE : ∀ n, n ∈ E → ∃ e ∈ edges, e.2.1 = n ∧ emit M e.1 e.2.1 = 1)
    (occ : ∀ k (hk : k < (ordered x.positions).length), Occ M ((ordered x.positions)[k]).val.val)
    (n : Nat) (nm : n ∈ E) :
    16 ≤ n ∧ n < 1024 ∧ ∀ i ∈ x.positions, n ≠ nodeAt i.val 15 := by
  obtain ⟨e, he, ec, ee⟩ := memE n nm
  obtain ⟨_, a16, a1024, apar, _⟩ := edges_ok e he
  subst ec
  refine ⟨a16, a1024, ?_⟩
  intro i hi heq
  obtain ⟨k, hk, eq⟩ := mem_ordered x i hi
  have oc := occ k hk
  rw [eq] at oc
  have iI : i.val < 16777216 := i.isLt
  have big : 512 ≤ e.2.1 := by
    rw [heq]; unfold nodeAt; norm_num; omega
  have pe : e.1 = nodeAt i.val 16 := by rw [apar big, heq, node16]
  have f1 : flagOf M e.1 = 1 := by rw [pe]; exact oc.2.1
  have f2 : flagOf M e.2.1 = 1 := by rw [heq]; exact oc.1
  have : emit M e.1 e.2.1 = 0 := by unfold emit; rw [f1, f2]; rfl
  omega

theorem pre_record : C20C.PreRecordSpec := by
  intro o x _valid pos
  have lim := card_bound x.positions
  obtain ⟨M, rM, hM⟩ := mark_entry o x pos
  obtain ⟨u, ru, au, hu⟩ := dfs_run (o := o) hM.pc hM.x21 hM.x26 hM.x6 hM.x27 hM.bits
  have lenE := emitted_length_le M edges
  have gE := gcount_eq M edges (fun e he => (edges_ok e he).2.2.2.2)
  have memE := emitted_mem M edges
  rw [edges_length] at lenE
  generalize emitted M edges = E at hu lenE gE memE
  generalize gcount M edges = G at hu gE
  have x16u : u.getReg .x16 = bv x.positions.card := by
    rw [hu.keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hM.x16
  have x15u : u.getReg .x15 = bv 34359738368 := by
    rw [hu.keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hM.x15
  rcases tail_run (o := o) au x16u hu.x26 hu.x6 x15u with ⟨t, rt, at'⟩ | ⟨t, rt, at', mt, t22, t23, t5, tk⟩
  · exact Or.inl ⟨t, rM.trans (ru.trans rt), at'⟩
  right
  have reg : ∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x3 → q ≠ .x22 → q ≠ .x23 → q ≠ .x24 → q ≠ .x25 → q ≠ .x5 →
      q ≠ .x6 → q ≠ .x21 → q ≠ .x26 → q ≠ .x27 → t.getReg q = M.getReg q :=
    fun q a1 a2 a3 a22 a23 a24 a25 a5 a6 a21 a26 a27 =>
      (tk q a1 a2 a3 a22 a23 a24 a25 a5).trans (hu.keep q a1 a2 a6 a21 a26 a27)
  have upT : Up (checkStart x) t := fun y lo hy =>
    (byte_congr mt _).trans ((hu.frame y hy (Or.inr (by omega))).trans (hM.up y lo hy))
  have lowT : ∀ y, y < 8192 → t.getByte (bv y) = M.getByte (bv y) := fun y hy =>
    (byte_congr mt _).trans (hu.frame y (by omega) (Or.inl hy))
  have hwT : ∀ a, t.getHalfword a = u.getHalfword a := fun a => halfword_congr mt a
  have lenL : ([] ++ E).length = 0 + E.length := hu.len
  refine ⟨t, 0 + E.length, 0 + G, rM.trans (ru.trans rt), ⟨at', t5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, t22, t23,
    by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hM.x8
  · rw [reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hM.x9
  · rw [reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hM.x14
  · rw [reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hM.x15
  · rw [reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hM.x16
  · rw [reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hM.x18
  · rw [reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hM.x20
  · rw [tk _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact hu.x21
  · -- gle
    rw [gE]; have := List.length_filter_le (fun n => decide (n < 128)) E; omega
  · -- full
    have e := filter_range_len ([] ++ E) (fun t' => (u.getHalfword (bv (8192 + 2 * t'))).toNat)
      (fun t' ht' => hu.ids t' (by rw [← lenL]; exact ht')) (fun n => decide (n < 128))
    rw [lenL, List.nil_append] at e
    simp only [hwT]
    rw [e, gE, Nat.zero_add]
  · -- record
    intro j hj
    have hj' : j < (ordered x.positions).length := by simpa [ordered] using hj
    refine ⟨((ordered x.positions)[j]).val, x.values ((ordered x.positions)[j]), ?_, ?_⟩
    · rw [upT.word (by unfold ixAddr; omega) (by unfold ixAddr; omega) (by unfold ixAddr; omega)]
      exact ix_word x j (List.getElem?_eq_getElem hj')
    · intro m hm
      rw [upT.word (by unfold valAddr; omega) (by unfold valAddr; omega) (by unfold valAddr; omega)]
      exact val_word x j (List.getElem?_eq_getElem hj') m hm
  · -- cover
    intro i
    have mem : i ∈ ordered x.positions := by simp [ordered]
    obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp mem
    have hj2 : j < x.positions.card := by simpa [ordered] using hj
    refine ⟨j, hj2, ?_, ?_⟩
    · rw [upT.word (by unfold ixAddr; omega) (by unfold ixAddr; omega) (by unfold ixAddr; omega)]
      rw [ix_word x j (List.getElem?_eq_getElem hj), eq]
    · intro m hm
      rw [upT.word (by unfold valAddr; omega) (by unfold valAddr; omega) (by unfold valAddr; omega)]
      rw [val_word x j (List.getElem?_eq_getElem hj) m hm, eq]
  · -- occupied
    intro i hi
    obtain ⟨k, hk, eq⟩ := mem_ordered x i hi
    have oc := hM.occ k hk
    rw [eq] at oc
    have iI : i.val < 16777216 := i.isLt
    refine ⟨?_, ?_, ?_⟩
    · intro h h1 h2
      have nl := node_lt i.val h iI h1
      rw [lowT _ (by omega)]
      interval_cases h
      · rw [oc.1]; decide
      · rw [oc.2.1]; decide
      · rw [oc.2.2.1]; decide
    · rw [lowT _ (by omega), oc.2.2.2.1]; decide
    · rw [lowT _ (by omega), oc.2.2.2.2]; decide
  · -- listed
    intro t' ht'
    have ids := hu.ids t' ht'
    rw [← hwT, List.nil_append] at ids
    exact listed_aux M x E memE hM.occ _ (List.mem_of_getElem? ids)
  · intro n hn
    rw [slots_zero upT n hn]
    exact ⟨by positivity, by decide⟩
  · exact (nw_congr (fun k hk => upT.word (by omega) (by omega) (by omega))).trans (commitment_word x)

end C20P
