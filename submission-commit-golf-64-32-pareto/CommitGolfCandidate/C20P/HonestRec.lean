import CommitGolfCandidate.C20P.HonestLoop
import CommitGolfCandidate.C20Q.Record
import CommitGolfCandidate.C20Q.Epi
import CommitGolfCandidate.A93.HeapPar

/-! # C20-P. The honest record loop 4396 → 5223 (`HonestRecords`), hence `A93.PrefixM`. -/
namespace C20P
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C
open GradedParent GradedParent.C8 GradedParent.P93 GradedTwoPermutation.Sampling.C18
open OracleComp GradedTwoPermutation.Checker GradedTwoPermutation.Sampling
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

abbrev ordP (p : Positions) := p.attach.sort (fun i j => i.val ≤ j.val)
abbrev hG (o : Oracle) (m : Message) (salts : CompleteSaltTape120) : Nat → Digest :=
  gradedHeap o.compression (C20E.honestTape o m salts)
abbrev posF (o : Oracle) (m : Message) (p : Positions) (salts : CompleteSaltTape120)
    (xs : List {i // i ∈ p}) : Fields :=
  xs.flatMap (fun idx => positionFields93 (A93.hh o (hD o m salts)) idx.val (salts idx.val))

theorem hh_hG (o : Oracle) (m : Message) (salts : CompleteSaltTape120) (n : Nat) (h : 128 ≤ n) :
    A93.hh o (hD o m salts) n = hG o m salts n := by
  rw [A93.hh, heap93_high _ _ _ _ h, ← A93.gradedHeap_eq_93]; rfl

theorem pf_eq (o : Oracle) (m : Message) (salts : CompleteSaltTape120) (i : Index) (z : BitVec 128) :
    positionFields93 (A93.hh o (hD o m salts)) i z = positionFields93 (hG o m salts) i z := by
  unfold positionFields93
  congr 1
  apply List.map_congr_left
  intro l hl
  have hl' := List.mem_range.mp hl
  have hi := i.isLt
  have hi' : i.val < 16777216 := i.isLt
  have big : 1024 ≤ (LENGTH + i.val) / 2 ^ l := by
    change 1024 ≤ (16777216 + i.val) / 2 ^ l
    interval_cases l <;> simp <;> omega
  have hx : 128 ≤ ((LENGTH + i.val) / 2 ^ l) ^^^ 1 := by
    rcases C20E.indices ((LENGTH + i.val) / 2 ^ l) with ⟨_, _, e⟩ | ⟨_, e, _⟩ <;> omega
  rw [hh_hG o m salts _ hx]

theorem cg_val (i : Index) : c4Group i = 512 + i.val / 32768 := by
  have hi := i.isLt
  have hi' : i.val < 16777216 := i.isLt
  unfold c4Group
  change (16777216 + i.val) / 2 ^ 15 = _
  omega

theorem hG_bound (o : Oracle) (m : Message) (salts : CompleteSaltTape120) (k : Nat) (h1 : 256 ≤ k)
    (h2 : k < 1024) : w2Bound (hG o m salts k).toNat 46 := by
  have e := sm_hh o (hD o m salts) k (by omega) h2
  rw [hh_hG o m salts k (by omega)] at e
  have r : C20C.remBits k = 38 := by unfold C20C.remBits; rw [if_neg (by omega), if_neg (by omega)]
  rw [r] at e
  exact w2Bound_mono e (by norm_num)

/-- The honest record-loop invariant after `j` records. -/
structure HI (o : Oracle) (m : Message) (p : Positions) (salts : CompleteSaltTape120)
    (s : MachineState) (j : Nat) (t : MachineState) : Prop where
  pc : At (if j = p.card then 5223 else 4396) t
  x18 : t.getReg .x18 = bv (ixAddr j)
  x14 : t.getReg .x14 = bv (valAddr j)
  x16 : t.getReg .x16 = bv (p.card - j)
  x15 : t.getReg .x15 = bv (34359738368 + 392 * j)
  x22 : t.getReg .x22 = bv (8 * ((Qb o m p salts + 572 * j) / 64))
  x23 : t.getReg .x23 = bv ((Qb o m p salts + 572 * j) % 64)
  x5 : t.getReg .x5 = 0
  regs : ∀ q, RK q → t.getReg q = s.getReg q
  mem : ∀ a, a % 8 = 0 → a + 8 ≤ W64 → 336 ≤ a → (a + 8 ≤ 512 ∨ 1024 ≤ a) → (a + 8 ≤ 4096 ∨ 4304 ≤ a) →
    (a + 8 ≤ 32768 ∨ 49152 ≤ a) → (a + 8 ≤ valAddr 0 ∨ valAddr j ≤ a) → t.getMem (bv a) = s.getMem (bv a)
  dec : C20E.Decoder t (34359738368 + 392 * j) (Qb o m p salts + 572 * j)
    (posF o m p salts ((ordP p).drop j) ++ frontierFields93 (A93.hh o (hD o m salts)) p)
  seen : ∀ y, 512 ≤ y → y < 1024 → t.getByte (bv y) ≠ 0 → nw t (16384 + 32 * y) 4 = (hG o m salts y).toNat
  slots : ∀ n, n < 1024 → w2Bound (nw t (16384 + 32 * n) 4) 46
  done : ∀ k (hk : k < (ordP p).length), k < j → t.getByte (bv (c4Group ((ordP p)[k]).val)) ≠ 0
  pad : 0 < j → PadOK t

theorem slow_eq (o : Oracle) (m : Message) (p : Positions) (salts : CompleteSaltTape120) :
    C20B.slowBase (A93.payload93 (A93.hh o (hD o m salts)) p (fun i => salts i.val)) =
      34359738368 + 392 * p.card + 24 * (capFrontier655 (sortedGroups p)).length +
        8 * ((capFrontier655 (sortedGroups p)).filter (fun n => decide (n < 128))).length := by
  have wp := widths_positions93 p (A93.hh o (hD o m salts)) (fun i => salts i.val) (ordP p)
  have wf := widths_frontier93 (A93.hh o (hD o m salts)) (capFrontier655 (sortedGroups p))
  dsimp only at wp wf
  have hlen : (ordP p).length = p.card := by simp [ordP]
  have c1 := cw_words (capFrontier655 (sortedGroups p))
  unfold C20B.slowBase A93.payload93 frontierFields93
  rw [widths_append, wp.1, wf.1, hlen, c1]
  unfold C20B.proofBase
  ring

theorem hi_start (o : Oracle) (m : Message) (p : Positions) (salts : CompleteSaltTape120)
    (s : MachineState) (pos : 0 < p.card) (hs : HonestPre o m p salts (A93.hh o (hD o m salts)) s) :
    HI o m p salts s 0 s := by
  have P := hs.pre
  have se := slow_eq o m p salts
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, P.x5, fun _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl, ?_, ?_, P.slots,
    fun k _ hk => absurd hk (Nat.not_lt_zero _), fun h => absurd h (Nat.lt_irrefl _)⟩
  · rw [if_neg (by omega)]; exact P.pc
  · rw [P.x18]; rfl
  · rw [P.x14]; rfl
  · rw [P.x16]; rfl
  · rw [P.x15]
  · have x22 : s.getReg .x22 = bv (34359738368 + 392 * p.card + 24 * (capFrontier655 (sortedGroups p)).length +
        8 * ((capFrontier655 (sortedGroups p)).filter (fun n => decide (n < 128))).length) := P.x22
    rw [x22]; unfold Qb; rw [se]; congr 1; omega
  · rw [P.x23]; unfold Qb; rw [se]
    rw [show 8 * (34359738368 + 392 * p.card + 24 * (capFrontier655 (sortedGroups p)).length +
        8 * ((capFrontier655 (sortedGroups p)).filter (fun n => decide (n < 128))).length) + 572 * 0 =
        64 * (4294967296 + 49 * p.card + 3 * (capFrontier655 (sortedGroups p)).length +
        ((capFrontier655 (sortedGroups p)).filter (fun n => decide (n < 128))).length) by ring,
      Nat.mul_mod_right]; rfl
  · have d := hs.dec
    unfold A93.payload93 at d
    rw [List.drop_zero]
    exact d
  · intro y lo hi hb
    exact absurd (hs.seen0 y hi) hb

theorem rk_unch {q : Reg} (h : RK q) : C20Q.Unchanged q :=
  ⟨h.kept, h.ne (by decide), h.ne (by decide), h.ne (by decide)⟩

theorem hi_step (o : Oracle) (m : Message) (p : Positions) (salts : CompleteSaltTape120)
    (s : MachineState) (hs : HonestPre o m p salts (A93.hh o (hD o m salts)) s) {j : Nat} {t : MachineState}
    (h : HI o m p salts s j t) (hj : j < p.card) :
    ∃ w L, Reach o t w L ∧ HI o m p salts s (j + 1) w := by
  have lim := card_bound p
  have hj' : j < (ordP p).length := by simp [ordP]; exact hj
  have hI : ((ordP p)[j]).val.val < 2 ^ 24 := ((ordP p)[j]).val.isLt
  have pc : At 4396 t := by have := h.pc; rwa [if_neg (by omega)] at this
  have mI : t.getMem (bv (ixAddr j)) = bv ((ordP p)[j]).val.val := by
    rw [h.mem _ (by unfold ixAddr; omega) (by unfold ixAddr; omega) (by unfold ixAddr; omega)
      (Or.inr (by unfold ixAddr; omega)) (Or.inr (by unfold ixAddr; omega)) (Or.inr (by unfold ixAddr; omega))
      (Or.inl (by unfold ixAddr valAddr; omega))]
    rw [hs.up.word (by unfold ixAddr; omega) (by unfold ixAddr; omega) (by unfold ixAddr; omega)]
    exact ix_word _ j (List.getElem?_eq_getElem hj')
  have Ev : ∀ k, k < 32 → (t.getMem (bv (valAddr j + 8 * k))).toNat =
      (m ((ordP p)[j]).val).toNat / 2 ^ (64 * k) % 2 ^ 64 := by
    intro k hk
    rw [h.mem _ (by unfold valAddr; omega) (by unfold valAddr; omega) (by unfold valAddr; omega)
      (Or.inr (by unfold valAddr; omega)) (Or.inr (by unfold valAddr; omega)) (Or.inr (by unfold valAddr; omega))
      (Or.inr (by unfold valAddr; omega))]
    rw [hs.up.word (by unfold valAddr; omega) (by unfold valAddr; omega) (by unfold valAddr; omega)]
    exact val_word _ j (List.getElem?_eq_getElem hj') k hk
  have dropj : (ordP p).drop j = (ordP p)[j] :: (ordP p).drop (j + 1) := List.drop_eq_getElem_cons hj'
  have dec := h.dec
  rw [dropj] at dec
  simp only [posF, List.flatMap_cons, List.append_assoc] at dec
  rw [pf_eq] at dec
  obtain ⟨u, L1, R1, RP⟩ := C20Q.record o m salts ((ordP p)[j]).val pc h.x18 h.x14 h.x15 h.x22 h.x23 h.x5 mI
    (by unfold ixAddr; omega) (by unfold ixAddr; omega) (by unfold valAddr; omega) (by unfold valAddr; omega)
    (by unfold valAddr C20B.proofBase; omega) Ev dec
  set I := ((ordP p)[j]).val.val with hIdef
  have cg := cg_val ((ordP p)[j]).val
  rw [← hIdef] at cg
  have I15 : I / 32768 < 512 := by omega
  have x9u : u.getReg .x9 = bv 16384 := by
    rw [RP.regs _ (rk_unch (by unfold RK rkList; decide)), h.regs _ (by unfold RK rkList; decide)]
    exact hs.pre.x9
  have ub : ∀ y, 512 ≤ y → y < 1024 → u.getByte (bv y) = t.getByte (bv y) := fun y lo hi =>
    byte_frame (by omega) (RP.mem _ (by omega) (by omega) (by omega) (Or.inl (by omega))
      (Or.inl (by unfold valAddr; omega)))
  have ubk : ∀ y, 336 ≤ y → y < W64 → (y < 4096 ∨ 4304 ≤ y) → (y < valAddr j ∨ valAddr j + 256 ≤ y) →
      u.getByte (bv y) = t.getByte (bv y) := fun y lo hy sc vb =>
    byte_frame hy (RP.mem _ (by omega) (by omega) (by omega) (by omega) (by unfold valAddr at vb ⊢; omega))
  have uw : ∀ a, a % 8 = 0 → 16384 ≤ a → a + 8 ≤ 49152 → u.getMem (bv a) = t.getMem (bv a) :=
    fun a al lo hi => RP.mem a al (by omega) (by omega) (Or.inr (by omega)) (Or.inl (by unfold valAddr; omega))
  have same : u.getByte (bv (512 + I / 32768)) ≠ 0 →
      nw u 128 4 = nw u (32768 + 32 * (I / 32768)) 4 := by
    intro hb
    rw [ub _ (by omega) (by omega)] at hb
    have e := h.seen _ (by omega) (by omega) hb
    have e2 : nw u (32768 + 32 * (I / 32768)) 4 = nw t (32768 + 32 * (I / 32768)) 4 :=
      nw_congr fun k hk => uw _ (by omega) (by omega) (by omega)
    rw [e2, show 32768 + 32 * (I / 32768) = 16384 + 32 * (512 + I / 32768) by omega, e, RP.group, cg]
  obtain ⟨v, R2, A2, N2, S2, G2, B2, U2⟩ := epi_honest (o := o) RP.pc hI RP.x19 RP.x26 x9u same
  have kv : ∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x27 → q ≠ .x28 → C20Q.Unchanged q → v.getReg q = t.getReg q :=
    fun q a b c d e => by rw [G2 q a b c d, RP.regs q e]
  have x14v : v.getReg .x14 = bv (valAddr j) := by
    rw [kv _ (by decide) (by decide) (by decide) (by decide) (by unfold C20Q.Unchanged Kept; decide)]; exact h.x14
  have x18v : v.getReg .x18 = bv (ixAddr j) := by
    rw [kv _ (by decide) (by decide) (by decide) (by decide) (by unfold C20Q.Unchanged Kept; decide)]; exact h.x18
  have x16v : v.getReg .x16 = bv (p.card - j) := by
    rw [kv _ (by decide) (by decide) (by decide) (by decide) (by unfold C20Q.Unchanged Kept; decide)]; exact h.x16
  obtain ⟨w, R3, A3, w14, w18, w16, G3, M3, B3⟩ := adv_run (o := o) A2 x14v x18v x16v (by omega) (by omega)
  -- frames
  have vb : ∀ y, y < W64 → y ≠ 512 + I / 32768 →
      (y < 32768 + 32 * (I / 32768) ∨ 32768 + 32 * (I / 32768) + 32 ≤ y) → w.getByte (bv y) = u.getByte (bv y) :=
    fun y hy n1 n2 => by rw [B3]; exact B2 y hy n1 n2
  have wm : ∀ a, a % 8 = 0 → a + 8 ≤ W64 → (a + 8 ≤ 512 ∨ 1024 ≤ a) →
      (a + 8 ≤ 32768 ∨ 49152 ≤ a) → w.getMem (bv a) = u.getMem (bv a) := fun a al hi c1 c2 =>
    word_of_bytes al hi fun y l r => vb y (by omega) (by omega) (by omega)
  have blk : ∀ n, n < 1024 → n ≠ 512 + I / 32768 → nw w (16384 + 32 * n) 4 = nw t (16384 + 32 * n) 4 := by
    intro n hn ne
    apply nw_of_bytes (by omega) (by omega)
    intro y l r
    rw [vb y (by omega) (by omega) (by omega)]
    exact ubk y (by omega) (by omega) (Or.inr (by omega)) (Or.inl (by unfold valAddr; omega))
  have gslot : nw w (16384 + 32 * (512 + I / 32768)) 4 = (hG o m salts (512 + I / 32768)).toNat := by
    rw [show 16384 + 32 * (512 + I / 32768) = 32768 + 32 * (I / 32768) by omega]
    rw [nw_congr (s := v) fun k hk => M3 _, N2, RP.group, cg]
  have sw : w.getByte (bv (512 + I / 32768)) ≠ 0 := by rw [B3]; exact S2
  have wlow : ∀ y, 512 ≤ y → y < 1024 → y ≠ 512 + I / 32768 → w.getByte (bv y) = t.getByte (bv y) :=
    fun y lo hi ne => by rw [vb y (by omega) ne (Or.inl (by omega)), ub y lo hi]
  refine ⟨w, _, R1.trans (R2.trans R3), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hh : j + 1 = p.card
    · rw [if_pos hh]; rwa [if_pos (by omega)] at A3
    · rw [if_neg hh]; rwa [if_neg (by omega)] at A3
  · rw [w18, show ixAddr j + 8 = ixAddr (j + 1) by unfold ixAddr; omega]
  · rw [w14, show valAddr j + 256 = valAddr (j + 1) by unfold valAddr; omega]
  · rw [w16, show p.card - j - 1 = p.card - (j + 1) by omega]
  · rw [G3 _ (by decide) (by decide) (by decide), G2 _ (by decide) (by decide) (by decide) (by decide), RP.x15, show 34359738368 + 392 * j + 392 = 34359738368 + 392 * (j + 1) by ring]
  · rw [G3 _ (by decide) (by decide) (by decide), G2 _ (by decide) (by decide) (by decide) (by decide), RP.x22, show Qb o m p salts + 572 * j + 572 = Qb o m p salts + 572 * (j + 1) by ring]
  · rw [G3 _ (by decide) (by decide) (by decide), G2 _ (by decide) (by decide) (by decide) (by decide), RP.x23, show Qb o m p salts + 572 * j + 572 = Qb o m p salts + 572 * (j + 1) by ring]
  · rw [G3 _ (by decide) (by decide) (by decide), kv _ (by decide) (by decide) (by decide) (by decide)
      (by unfold C20Q.Unchanged Kept; decide)]; exact h.x5
  · intro q hq
    rw [G3 q (hq.ne (by decide)) (hq.ne (by decide)) (hq.ne (by decide)),
      kv q (hq.ne (by decide)) (hq.ne (by decide)) (hq.ne (by decide)) (hq.ne (by decide)) (rk_unch hq)]
    exact h.regs q hq
  · intro a al hi c0 c1 c2 c3 c4
    have va : valAddr (j + 1) = valAddr j + 256 := by unfold valAddr; omega
    rw [wm a al hi c1 c3, RP.mem a al hi c0 c2 (by rcases c4 with c | c <;> [left; right] <;> unfold valAddr at * <;> omega)]
    exact h.mem a al hi c0 c1 c2 c3 (by rcases c4 with c | c <;> [left; right] <;> unfold valAddr at * <;> omega)
  · have d := RP.dec.move (t := w) fun a al hi lo =>
      wm a al hi (Or.inr (by unfold C20B.proofBase at lo; omega)) (Or.inr (by unfold C20B.proofBase at lo; omega))
    rw [show 34359738368 + 392 * j + 392 = 34359738368 + 392 * (j + 1) by ring,
      show Qb o m p salts + 572 * j + 572 = Qb o m p salts + 572 * (j + 1) by ring] at d
    exact d
  · intro y lo hi hb
    by_cases e : y = 512 + I / 32768
    · subst e; exact gslot
    · rw [wlow y lo hi e] at hb
      rw [blk y hi e]; exact h.seen y lo hi hb
  · intro n hn
    by_cases e : n = 512 + I / 32768
    · subst e; rw [gslot]; exact hG_bound o m salts _ (by omega) (by omega)
    · rw [blk n hn e]; exact h.slots n hn
  · intro k hk hkj
    have cgk := cg_val ((ordP p)[k]).val
    by_cases e : c4Group ((ordP p)[k]).val = 512 + I / 32768
    · rw [e]; exact sw
    · have kj : k < j := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hkj with h' | h'
        · exact h'
        · subst h'; exact absurd cg e
      have kb : ((ordP p)[k]).val.val < 16777216 := ((ordP p)[k]).val.isLt
      rw [wlow _ (by omega) (by omega) e]
      exact h.done k hk kj
  · intro _
    have pm : ∀ a, a % 8 = 0 → a + 8 ≤ 512 → w.getMem (bv a) = u.getMem (bv a) :=
      fun a al hi => wm a al (by omega) (Or.inl hi) (Or.inl (by omega))
    have pu := RP.pad
    exact ⟨by rw [pm 160 (by decide) (by decide)]; exact pu.1,
      by rw [pm 168 (by decide) (by decide)]; exact pu.2.1,
      by rw [pm 176 (by decide) (by decide)]; exact pu.2.2.1,
      by rw [pm 184 (by decide) (by decide)]; exact pu.2.2.2⟩

theorem hi_end (o : Oracle) (m : Message) (p : Positions) (salts : CompleteSaltTape120)
    (s : MachineState) (pos : 0 < p.card) (hs : HonestPre o m p salts (A93.hh o (hD o m salts)) s)
    {t : MachineState} (h : HI o m p salts s p.card t) : RecEnd o m p salts s t := by
  refine ⟨?_, h.x15, h.x22, h.x23, h.x5, h.regs, h.mem, h.slots, h.pad pos, ?_⟩
  · have := h.pc; rwa [if_pos rfl] at this
  · intro k lo hi fk
    have fe : G93.flag t k = G93.flag s k :=
      byte_frame (by omega) (h.mem _ (by omega) (by omega) (by omega) (Or.inr (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by unfold valAddr; omega)))
    rw [fe] at fk
    have cm := (hs.marks.h15 k (by omega) hi).mp fk
    unfold capIsMarked at cm
    obtain ⟨G, hG, eG⟩ := List.any_eq_true.mp cm
    have eG' : G = k := by simpa using eG
    subst eG'
    unfold sortedGroups at hG
    obtain ⟨idx, hidx, eidx⟩ := List.mem_map.mp hG
    obtain ⟨k', hk', ek'⟩ := List.mem_iff_getElem.mp hidx
    have hk'' : k' < p.card := by simpa [ordP] using hk'
    have dn := h.done k' hk' hk''
    have e1 : c4Group ((ordP p)[k']).val = (c4Group ∘ Subtype.val) idx := by rw [ek']; rfl
    rw [e1, eidx] at dn
    have sv := h.seen _ lo hi dn
    show nw t (16384 + 32 * _) 4 = _
    rw [sv, hh_hG o m salts _ (by omega)]

/-- **The honest record loop.** -/
theorem honest_records : HonestRecords := by
  intro o m p salts s pos hs
  have loop : ∀ j, j ≤ p.card → ∃ t L, Reach o s t L ∧ HI o m p salts s j t := by
    intro j
    induction j with
    | zero => intro _; exact ⟨s, [], .refl s, hi_start o m p salts s pos hs⟩
    | succ j ih =>
      intro hj
      obtain ⟨t, L, R, h⟩ := ih (by omega)
      obtain ⟨w, L', R', h'⟩ := hi_step o m p salts s hs h (by omega)
      exact ⟨w, _, R.trans R', h'⟩
  obtain ⟨t, L, R, h⟩ := loop p.card le_rfl
  exact ⟨t, L, R, hi_end o m p salts s pos hs h⟩

/-- **The honest P93 prefix pc 0 → 5223** (ACC's `A93.PrefixM`). -/
theorem prefixM : A93.PrefixM := prefixM_of_records honest_records

end C20P
