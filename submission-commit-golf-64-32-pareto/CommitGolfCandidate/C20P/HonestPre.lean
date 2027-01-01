import CommitGolfCandidate.C20P.Pre
import CommitGolfCandidate.C20P.TailH
import CommitGolfCandidate.C20P.Front
import CommitGolfCandidate.A93.Marks

/-! # C20-P. The honest P93 check prefix, pc 0 → 4396.

For every nonempty honest P93 input the check run reaches the record loop (pc 4396) without
rejecting, with the mark bytes equal to the exact cap ancestry of `sortedGroups p` (`Marks93`),
the queue at 8192 equal to `capFrontier655 (sortedGroups p)`, the soundness interface `PreRecord`,
and the honest decoder. `prefixM_of_loop` reduces `A93.PrefixM` to the record loop 4396 → 5223. -/
namespace C20P
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C
open GradedParent GradedParent.C8 GradedParent.P93 GradedTwoPermutation.Sampling.C18
open OracleComp GradedTwoPermutation.Checker GradedTwoPermutation.Sampling
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/-! ### Pure facts -/

theorem emitted_eq (M : MachineState) (F : Nat → Bool)
    (hF : ∀ n, n < 1024 → flagOf M n = if F n then 1 else 0) :
    ∀ (es : List (Nat × Nat × Nat)), (∀ e ∈ es, e.1 < 1024 ∧ e.2.1 < 1024) → emitted M es = emB F es
  | [], _ => rfl
  | e :: es, h => by
    have he := h e (List.mem_cons_self ..)
    have ih := emitted_eq M F hF es (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    simp only [emitted, emB, ih]
    congr 1
    unfold emit
    rw [hF _ he.1, hF _ he.2]
    cases F e.1 <;> cases F e.2.1 <;> simp

theorem cw_words (L : List Nat) :
    (L.map (cw 3 3 4)).sum = 3 * L.length + (L.filter (fun n => decide (n < 128))).length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons]
    rw [show cw 3 3 4 a = (if 256 ≤ a then 3 else if 128 ≤ a then 3 else 4) from rfl]
    split_ifs <;> simp_all <;> omega

theorem cw_rem (L : List Nat) :
    (L.map (cw 38 46 0)).sum + 8 * lcnt L + 46 * (L.filter (fun n => decide (n < 128))).length =
      46 * L.length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    unfold lcnt at ih ⊢
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons]
    rw [show cw 38 46 0 a = (if 256 ≤ a then 38 else if 128 ≤ a then 46 else 0) from rfl]
    split_ifs <;> simp_all <;> omega

theorem queue_of_ids (s : MachineState) :
    ∀ (L : List Nat) (a : Nat), (∀ i, i < L.length → L[i]? = some (s.getHalfword (bv (a + 2 * i))).toNat) →
      C20B.Queue s a L
  | [], _, _ => trivial
  | n :: L, a, h => by
    refine ⟨?_, queue_of_ids s L (a + 2) fun i hi => ?_⟩
    · have := h 0 (by simp); simpa using this.symm
    · have := h (i + 1) (by simp; omega)
      rw [show a + 2 * (i + 1) = a + 2 + 2 * i by omega] at this
      simpa using this

theorem grp_sorted (x : CheckInput) : grp x x.positions.card = sortedGroups x.positions := by
  unfold grp sortedGroups
  rw [List.take_of_length_le (by simp [ordered])]
  rfl

theorem marks_of (s : MachineState) (g : List Nat)
    (hF : ∀ n, n < 1024 → flagOf s n = if mk g n then 1 else 0) : A93.Marks93 s g := by
  have e : ∀ n, n < 1024 → (G93.flag s n ≠ 0 ↔ mk g n = true) := by
    intro n hn
    have : G93.flag s n = flagOf s n := rfl
    rw [this, hF n hn]
    cases mk g n <;> decide
  refine ⟨fun k hk => ?_, fun j hj => ?_, fun k a b => ?_, fun k a b => ?_, fun k a b => ?_⟩
  · rw [e _ (by omega), mkU g k hk]
  · rw [e _ (by omega), mkT g j hj]
  · rw [e _ (by omega), mk2 g k a b]
  · rw [e _ (by omega), mk1 g k a b]
  · rw [e _ (by omega), mk0 g k a b]

/-! ### The PreRecord fields (shared with `pre_record`) -/

theorem build_pre (x : CheckInput) (M u t : MachineState) (E : List Nat) (G : Nat)
    (hM : Entry x M) (hu : DInv M (0 + E.length) (0 + G) ([] ++ E) u) (lenE : E.length ≤ 923)
    (gE : G = (E.filter (fun n => decide (n < 128))).length)
    (memE : ∀ n, n ∈ E → ∃ e ∈ edges, e.2.1 = n ∧ emit M e.1 e.2.1 = 1)
    (at' : At 4396 t) (mt : t.mem = u.mem)
    (t22 : t.getReg .x22 = bv (34359738368 + 392 * x.positions.card + 24 * (0 + E.length) + 8 * (0 + G)))
    (t23 : t.getReg .x23 = 0) (t5 : t.getReg .x5 = 0)
    (tk : ∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x3 → q ≠ .x22 → q ≠ .x23 → q ≠ .x24 → q ≠ .x25 → q ≠ .x5 →
        t.getReg q = u.getReg q) :
    PreRecord x (0 + E.length) (0 + G) t := by
  have lim := card_bound x.positions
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
  refine ⟨at', t5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, t22, t23,
    by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · rw [gE]; have := List.length_filter_le (fun n => decide (n < 128)) E; omega
  · have e := filter_range_len ([] ++ E) (fun t' => (u.getHalfword (bv (8192 + 2 * t'))).toNat)
      (fun t' ht' => hu.ids t' (by rw [← lenL]; exact ht')) (fun n => decide (n < 128))
    rw [lenL, List.nil_append] at e
    simp only [hwT]
    rw [e, gE, Nat.zero_add]
  · intro j hj
    have hj' : j < (ordered x.positions).length := by simpa [ordered] using hj
    refine ⟨((ordered x.positions)[j]).val, x.values ((ordered x.positions)[j]), ?_, ?_⟩
    · rw [upT.word (by unfold ixAddr; omega) (by unfold ixAddr; omega) (by unfold ixAddr; omega)]
      exact ix_word x j (List.getElem?_eq_getElem hj')
    · intro m hm
      rw [upT.word (by unfold valAddr; omega) (by unfold valAddr; omega) (by unfold valAddr; omega)]
      exact val_word x j (List.getElem?_eq_getElem hj') m hm
  · intro i
    have mem : i ∈ ordered x.positions := by simp [ordered]
    obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp mem
    have hj2 : j < x.positions.card := by simpa [ordered] using hj
    refine ⟨j, hj2, ?_, ?_⟩
    · rw [upT.word (by unfold ixAddr; omega) (by unfold ixAddr; omega) (by unfold ixAddr; omega)]
      rw [ix_word x j (List.getElem?_eq_getElem hj), eq]
    · intro m hm
      rw [upT.word (by unfold valAddr; omega) (by unfold valAddr; omega) (by unfold valAddr; omega)]
      rw [val_word x j (List.getElem?_eq_getElem hj) m hm, eq]
  · intro i hi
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
  · intro t' ht'
    have ids := hu.ids t' ht'
    rw [← hwT, List.nil_append] at ids
    exact listed_aux M x E memE hM.occ _ (List.mem_of_getElem? ids)
  · intro n hn
    rw [slots_zero upT n hn]
    exact ⟨by positivity, by decide⟩
  · exact (nw_congr (fun k hk => upT.word (by omega) (by omega) (by omega))).trans (commitment_word x)

/-! ### The honest prefix -/

/-- The honest digest tape of a P93 check input. -/
abbrev hD (o : Oracle) (m : Message) (salts : CompleteSaltTape120) : DigestTape :=
  GradedParent.P93.tape93 o.compression (BiPermutation.equiv Block o.permutation) m salts

/-- The honest state at pc 4396 (start of the record loop). -/
structure HonestPre (o : Oracle) (m : Message) (p : Positions) (salts : CompleteSaltTape120)
    (heap : Nat → Digest) (s : MachineState) : Prop where
  pre : PreRecord (P93.Machine.honestCheckInputV A93.View93 o m p salts) (capFrontier655 (sortedGroups p)).length
    ((capFrontier655 (sortedGroups p)).filter (fun n => decide (n < 128))).length s
  queue : C20B.Queue s 8192 (capFrontier655 (sortedGroups p))
  marks : A93.Marks93 s (sortedGroups p)
  up : Up (checkStart (P93.Machine.honestCheckInputV A93.View93 o m p salts)) s
  com : (P93.Machine.honestCheckInputV A93.View93 o m p salts).commitment = heap 1
  dec : C20E.Decoder s C20B.proofBase (8 * C20B.slowBase (A93.payload93 heap p (fun i => salts i.val)))
    (A93.payload93 heap p (fun i => salts i.val))
  seen0 : ∀ y, y < 1024 → s.getByte (bv y) = 0

theorem sorted_ne (p : Positions) (pos : 0 < p.card) : sortedGroups p ≠ [] := by
  have hl : (sortedGroups p).length = p.card := by simp [sortedGroups]
  intro h
  rw [h] at hl
  simp at hl
  omega

/-- `A93.honest_decoder93` with the heap named: `A93.hh o D` for the honest digest tape `D`. -/
theorem honest_decD (o : Oracle) (m : Message) (p : Positions) (salts : CompleteSaltTape120)
    (pos : 0 < p.card) :
      (P93.Machine.honestCheckInputV A93.View93 o m p salts).commitment = A93.hh o (hD o m salts) 1 ∧
      C20E.Decoder (Artifact.submission.initialState .check (P93.Machine.honestCheckInputV A93.View93 o m p salts))
        C20B.proofBase (8 * C20B.slowBase (A93.payload93 (A93.hh o (hD o m salts)) p (fun i => salts i.val)))
        (A93.payload93 (A93.hh o (hD o m salts)) p (fun i => salts i.val)) := by
  refine ⟨rfl, C20E.decoder_init _ _ ?_ (A93.honest_size93 o m p salts)⟩
  change GradedParent.P93.c4Proof93 _ p _ = _
  unfold GradedParent.P93.c4Proof93
  rw [if_neg (by omega)]
  rfl

/-- **The honest P93 prefix**: pc 0 → 4396 without rejecting. -/
theorem honest_pre (o : Oracle) (m : Message) (p : Positions) (salts : CompleteSaltTape120)
    (pos : 0 < p.card) :
    ∃ (s : MachineState), Reach o (Artifact.submission.initialState .check
      (P93.Machine.honestCheckInputV A93.View93 o m p salts)) s [] ∧
      HonestPre o m p salts (A93.hh o (hD o m salts)) s := by
  obtain ⟨hcom, hdec⟩ := honest_decD o m p salts pos
  have hlen0 : (P93.Machine.honestCheckInputV A93.View93 o m p salts).proof.length =
      splitLength93 p.card (sortedGroups p) := by
    change (GradedParent.P93.c4Proof93 _ p _).length = _
    exact exact_bytes93 _ _ _ (by omega)
  have lim := card_bound p
  obtain ⟨M, rM, hM⟩ := mark_entry o (P93.Machine.honestCheckInputV A93.View93 o m p salts) pos
  have hF : ∀ n, n < 1024 → flagOf M n = if mk (sortedGroups p) n then 1 else 0 := by
    intro n hn
    have e := hM.exact n hn
    rw [grp_sorted] at e
    exact e
  obtain ⟨u, ru, au, hu⟩ := dfs_run (o := o) hM.pc hM.x21 hM.x26 hM.x6 hM.x27 hM.bits
  have lenE := emitted_length_le M edges
  have gE := gcount_eq M edges (fun e he => (edges_ok e he).2.2.2.2)
  have memE := emitted_mem M edges
  rw [edges_length] at lenE
  have hed : ∀ e ∈ edges, e.1 < 1024 ∧ e.2.1 < 1024 := fun e he => ⟨(edges_ok e he).1, (edges_ok e he).2.2.1⟩
  have EF : emitted M edges = capFrontier655 (sortedGroups p) := by
    rw [emitted_eq M _ hF edges hed, emB_frontier _ (sorted_ne p pos)]
  generalize emitted M edges = E at hu lenE gE memE EF
  generalize gcount M edges = G at hu gE
  have keepU : ∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x6 → q ≠ .x21 → q ≠ .x26 → q ≠ .x27 → u.getReg q = M.getReg q :=
    hu.keep
  have x16u : u.getReg .x16 = bv p.card := by
    rw [keepU _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hM.x16
  have x15u : u.getReg .x15 = bv 34359738368 := by
    rw [keepU _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hM.x15
  have x17u : u.getReg .x17 = bv (P93.Machine.honestCheckInputV A93.View93 o m p salts).proof.length := by
    rw [keepU _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hM.x17
  have c1 := cw_words E
  have c2 := cw_rem E
  have fl := List.length_filter_le (fun n => decide (n < 128)) E
  have hlen : (P93.Machine.honestCheckInputV A93.View93 o m p salts).proof.length =
      392 * p.card + 24 * (0 + E.length) + 8 * (0 + G) +
        (572 * p.card + 46 * ((0 + E.length) - (0 + G)) - 8 * lcnt ([] ++ E) + 7) / 8 := by
    rw [hlen0]
    unfold splitLength93
    rw [← EF, c1, List.nil_append, gE]
    omega
  have hl : 8 * lcnt ([] ++ E) ≤ 572 * p.card + 46 * ((0 + E.length) - (0 + G)) := by
    rw [List.nil_append, gE]; omega
  obtain ⟨t, rt, at', mt, t22, t23, t5, tk⟩ := tail_pass (o := o) au x16u hu.x26 hu.x6 x15u hu.x27
    (by rw [x17u, hlen]) (by rw [gE]; omega) hl (by omega) (by omega)
  have P := build_pre (P93.Machine.honestCheckInputV A93.View93 o m p salts) M u t E G hM hu lenE gE memE
    at' mt t22 t23 t5 tk
  have hwT : ∀ a, t.getHalfword a = u.getHalfword a := fun a => halfword_congr mt a
  have upT : Up (checkStart (P93.Machine.honestCheckInputV A93.View93 o m p salts)) t := fun y lo hy =>
    (byte_congr mt _).trans ((hu.frame y hy (Or.inr (by omega))).trans (hM.up y lo hy))
  have Q : C20B.Queue t 8192 E := queue_of_ids t E 8192 fun i hi => by
    have e := hu.ids i (by omega)
    rw [List.nil_append] at e
    rw [hwT]; exact e
  have Mk : A93.Marks93 t (sortedGroups p) := marks_of t _ fun n hn => by
    have e : flagOf t n = flagOf M n :=
      (byte_congr mt _).trans (hu.frame (1024 + n) (by omega) (Or.inl (by omega)))
    rw [e]; exact hF n hn
  subst EF
  subst gE
  refine ⟨t, rM.trans (ru.trans rt), ?_, Q, Mk, upT, hcom, ?_, fun y hy => ?_⟩
  · simpa only [Nat.zero_add] using P
  · exact hdec.move fun a al hi lo => upT.word al (by unfold C20B.proofBase at lo; omega) hi
  · rw [(byte_congr mt _).trans (hu.frame y (by omega) (Or.inl (by omega))), hM.low y hy]
    exact start_byte_zero _ y (by omega)

/-- **The remaining honest obligation**: the record loop pc 4396 → 5223. -/
def RecordLoopHonest : Prop :=
  ∀ (o : Oracle) (m : Message) (p : Positions) (salts : CompleteSaltTape120)
    (s : MachineState), 0 < p.card → HonestPre o m p salts (A93.hh o (hD o m salts)) s →
    ∃ (t : MachineState) (L : List PublicRow) (a A Q : Nat),
      Reach o s t L ∧ A93.AtFrontM o (hD o m salts) (sortedGroups p) a A Q t

theorem prefixM_of_loop (h : RecordLoopHonest) : A93.PrefixM := by
  intro o m p salts pos
  obtain ⟨s, r, hs⟩ := honest_pre o m p salts pos
  obtain ⟨t, L, a, A, Q, r', ht⟩ := h o m p salts s pos hs
  exact ⟨t, _, hD o m salts, sortedGroups p, a, A, Q, r.trans r', ht⟩

end C20P
