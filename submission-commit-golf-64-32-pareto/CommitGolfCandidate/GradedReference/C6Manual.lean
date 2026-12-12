import CommitGolfCandidate.GradedReference.C6Steps

/-! # C6: the hand-proved edges of the table region

Each theorem covers one edge the table declares hand-proved (`Data.manual`): it re-establishes the
target region's ghost facts and bounds the potential, from the official step semantics and the
kernel-checked table intervals. The cap loop's call (word 5801) is `edge_5801`: the potential falls
from `#marks[1,t2]` to `#marks[1,t2-1]` because `M[t2] ≠ 0` on the path to the call. -/

namespace GradedParent.C6
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64

set_option autoImplicit false

def tabRW (k : Nat) : Option (Nat × Nat) := (Data.tab[k]?).map (fun e => (e.region, e.w))

theorem tab_rw {k : Nat} {e : Entry} {r w : Nat} (he : Data.tab[k]? = some e) (h : tabRW k = some (r, w)) :
    e.region = r ∧ e.w = w := by
  simp only [tabRW, he, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
  exact h

def tabItv (k n : Nat) : Option Itv := (Data.tab[k]?).map (fun e => aget e.st n)

theorem tab_itv {k : Nat} {e : Entry} {st : MachineState} (he : Data.tab[k]? = some e) (hH : Holds e.st st)
    (r : Reg) {lo hi : Nat} (h : tabItv k r.toNat = some ⟨lo, hi⟩) : lo ≤ reg st r ∧ reg st r ≤ hi := by
  simp only [tabItv, he, Option.map_some, Option.some.injEq] at h
  have := hH r
  rw [h] at this
  exact this

def Goal (K : Nat) (e e' : Entry) (st nxt : MachineState) : Prop :=
  AInv K e' nxt ∧ pot K e'.region e'.w nxt ≤ pot K e.region e.w st

theorem sx0 : signExtend12 (0#12) = 0#64 := by decide
theorem sx8 : signExtend12 (8#12) = 8#64 := by decide
theorem sxm1 : signExtend12 (4095#12) = BitVec.ofNat 64 18446744073709551615 := by decide
theorem sxm1793 : signExtend12 (2303#12) = BitVec.ofNat 64 18446744073709549823 := by decide

theorem toNat_ne {x y : Word} (h : x ≠ y) : x.toNat ≠ y.toNat := fun e => h (BitVec.eq_of_toNat_eq e)

theorem beq_false {x y : Word} (h : (x == y) = false) : x.toNat ≠ y.toNat := by
  apply toNat_ne; intro e; rw [e] at h; simp at h

theorem beq_true {x y : Word} (h : (x == y) = true) : x.toNat = y.toNat := by
  rw [beq_iff_eq] at h; rw [h]

theorem bne_true {x y : Word} (h : (x != y) = true) : x.toNat ≠ y.toNat := by
  apply toNat_ne; intro e; rw [e] at h; simp at h

theorem bne_false {x y : Word} (h : (x != y) = false) : x.toNat = y.toNat := by
  simp only [bne_eq_false_iff_eq] at h; rw [h]

/-- The direction of a branch is fixed by where it went. -/
theorem branch_dir {st nxt : MachineState} {c : Bool} {off : Word} (hb : Branches st nxt c off)
    {P Q o : Nat} (hpc : st.pc.toNat = 4096 + 4 * P) (hoff : off.toNat = o) (hq : nxt.pc.toNat = 4096 + 4 * Q) :
    (c = true → (4096 + 4 * P + o) % 18446744073709551616 = 4096 + 4 * Q) ∧
      (c = false → (4096 + 4 * P + 4) % 18446744073709551616 = 4096 + 4 * Q) := by
  constructor
  · intro hc
    have := hb.taken hc
    rw [this, BitVec.toNat_add, hpc, hoff, two_pow_64] at hq
    exact hq
  · intro hc
    have := hb.fall hc
    rw [this, BitVec.toNat_add, hpc, two_pow_64] at hq
    simpa using hq

theorem capCnt_mono (st : MachineState) {s t : Nat} (h : s ≤ t) : capCnt st s ≤ capCnt st t := by
  unfold capCnt
  apply Finset.card_le_card
  intro m hm
  simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
  exact ⟨⟨hm.1.1, le_trans hm.1.2 h⟩, hm.2⟩

theorem capCnt_step (st : MachineState) {t : Nat} (ht : 1 ≤ t) (hm : mb st t ≠ 0) :
    capCnt st (t - 1) + 1 = capCnt st t := by
  unfold capCnt
  have split : (Finset.Icc 1 t).filter (fun m => mb st m ≠ 0) =
      insert t ((Finset.Icc 1 (t - 1)).filter (fun m => mb st m ≠ 0)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · intro ⟨⟨h1, h2⟩, h3⟩
      by_cases hmt : m = t
      · exact Or.inl hmt
      · exact Or.inr ⟨⟨h1, by omega⟩, h3⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨⟨ht, le_refl _⟩, hm⟩
      · exact ⟨⟨h1, by omega⟩, h3⟩
  rw [split, Finset.card_insert_of_notMem]
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega

theorem mb_of_reg (st : MachineState) (r : Reg) : st.getByte (st.getReg r + signExtend12 (0#12)) = mb st (reg st r) := by
  rw [sx0, BitVec.add_zero]
  unfold mb
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ### Region 1 → 2 → 3 → 4 → 5: the length check and record-loop entry -/

theorem edge_4879 (K : Nat) {e e' : Entry} {st nxt : MachineState} (he : Data.tab[0]? = some e)
    (he' : Data.tab[1]? = some e') (hinv : AInv K e st)
    (hstep : ordinaryStep st (.base (.ADDI .x3 .x6 0#12)) = some nxt) (frame : LowFrame st nxt)
    (hH : Holds e'.st nxt) : Goal K e e' st nxt := by
  obtain ⟨r1, w1⟩ := tab_rw (r := 1) (w := 0) he (by decide +kernel)
  obtain ⟨r2, w2⟩ := tab_rw (r := 2) (w := 0) he' (by decide +kernel)
  obtain ⟨hcap, hK1, hg⟩ := hinv.2.2 (by rw [r1]; decide)
  rw [r1] at hg; simp only [ghost] at hg
  have W := step_ADDI hstep
  have h3 : reg nxt .x3 = reg st .x6 := by
    show (nxt.getReg .x3).toNat = _; rw [W.dest (by decide), sx0, BitVec.add_zero]
  have h18 : reg nxt .x18 = reg st .x18 := by show (nxt.getReg .x18).toNat = _; rw [W.other _ (by decide)]
  refine ⟨⟨hH, G2.of_frame hinv.2.1 frame, fun _ => ⟨by rw [Cap_frame frame]; exact hcap, hK1, ?_⟩⟩, ?_⟩
  · rw [r2]; simp only [ghost]; rw [h3, h18]; exact hg
  · rw [r1, r2]; simp only [pot]; rw [Cap_frame frame]

theorem edge_4913 (K : Nat) (hK : K ≤ 16777216) {e e' : Entry} {st nxt : MachineState}
    (he : Data.tab[34]? = some e) (he' : Data.tab[35]? = some e') (hinv : AInv K e st)
    (hstep : ordinaryStep st (.base (.SLLI .x15 .x18 3#6)) = some nxt) (frame : LowFrame st nxt)
    (hH : Holds e'.st nxt) : Goal K e e' st nxt := by
  obtain ⟨r1, w1⟩ := tab_rw (r := 2) (w := 0) he (by decide +kernel)
  obtain ⟨r2, w2⟩ := tab_rw (r := 3) (w := 0) he' (by decide +kernel)
  obtain ⟨hcap, hK1, hg⟩ := hinv.2.2 (by rw [r1]; decide)
  rw [r1] at hg; simp only [ghost] at hg
  have W := step_SLLI hstep
  have h15 : reg nxt .x15 = 8 * K := by
    show (nxt.getReg .x15).toNat = _
    rw [W.dest (by decide), BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    change (st.getReg .x18).toNat * 2 ^ 3 % 2 ^ 64 = _
    have : (st.getReg .x18).toNat = K := hg.1
    rw [this, two_pow_64]; omega
  have h18 : reg nxt .x18 = reg st .x18 := by show (nxt.getReg .x18).toNat = _; rw [W.other _ (by decide)]
  have h3 : reg nxt .x3 = reg st .x3 := by show (nxt.getReg .x3).toNat = _; rw [W.other _ (by decide)]
  refine ⟨⟨hH, G2.of_frame hinv.2.1 frame, fun _ => ⟨by rw [Cap_frame frame]; exact hcap, hK1, ?_⟩⟩, ?_⟩
  · rw [r2]; simp only [ghost]; rw [h15, h18, h3]; exact ⟨hg.1, hg.2, rfl⟩
  · rw [r1, r2]; simp only [pot]; rw [Cap_frame frame]

theorem edge_4914 (K : Nat) (hK : K ≤ 16777216) {e e' : Entry} {st nxt : MachineState}
    (he : Data.tab[35]? = some e) (he' : Data.tab[36]? = some e') (hinv : AInv K e st)
    (hstep : ordinaryStep st (.base (.ADD .x15 .x15 .x9)) = some nxt) (frame : LowFrame st nxt)
    (hH : Holds e'.st nxt) : Goal K e e' st nxt := by
  obtain ⟨r1, w1⟩ := tab_rw (r := 3) (w := 0) he (by decide +kernel)
  obtain ⟨r2, w2⟩ := tab_rw (r := 4) (w := 0) he' (by decide +kernel)
  obtain ⟨hcap, hK1, hg⟩ := hinv.2.2 (by rw [r1]; decide)
  rw [r1] at hg; simp only [ghost] at hg
  have s1 := tab_itv he hinv.1 .x9 (lo := 8187289632) (hi := 8187289632) (by decide +kernel)
  have W := step_ADD hstep
  have h15 : reg nxt .x15 = IDX + 8 * K := by
    show (nxt.getReg .x15).toNat = _
    rw [W.dest (by decide), BitVec.toNat_add, two_pow_64]
    have e15 : (st.getReg .x15).toNat = 8 * K := hg.2.2
    have e9 : (st.getReg .x9).toNat = 8187289632 := by
      have := s1; simp only [reg] at this; omega
    rw [e15, e9]; unfold IDX; omega
  have h3 : reg nxt .x3 = reg st .x3 := by show (nxt.getReg .x3).toNat = _; rw [W.other _ (by decide)]
  refine ⟨⟨hH, G2.of_frame hinv.2.1 frame, fun _ => ⟨by rw [Cap_frame frame]; exact hcap, hK1, ?_⟩⟩, ?_⟩
  · rw [r2]; simp only [ghost]; rw [h15, h3]; exact ⟨hg.2.1, rfl⟩
  · rw [r1, r2]; simp only [pot]; rw [Cap_frame frame]

theorem edge_4915 (K : Nat) {e e' : Entry} {st nxt : MachineState}
    (he : Data.tab[36]? = some e) (he' : Data.tab[37]? = some e') (hinv : AInv K e st)
    (hstep : ordinaryStep st (.base (.ADDI .x5 .x0 0#12)) = some nxt) (frame : LowFrame st nxt)
    (hH : Holds e'.st nxt) : Goal K e e' st nxt := by
  obtain ⟨r1, w1⟩ := tab_rw (r := 4) (w := 0) he (by decide +kernel)
  obtain ⟨r2, w2⟩ := tab_rw (r := 5) (w := 90) he' (by decide +kernel)
  obtain ⟨hcap, hK1, hg⟩ := hinv.2.2 (by rw [r1]; decide)
  rw [r1] at hg; simp only [ghost] at hg
  have a4 := tab_itv he hinv.1 .x14 (lo := 8187289632) (hi := 8187289632) (by decide +kernel)
  have W := step_ADDI hstep
  have h14 : reg nxt .x14 = IDX := by
    show (nxt.getReg .x14).toNat = _; rw [W.other _ (by decide)]; unfold IDX; simp only [reg] at a4; omega
  have h15 : reg nxt .x15 = reg st .x15 := by show (nxt.getReg .x15).toNat = _; rw [W.other _ (by decide)]
  have h3 : reg nxt .x3 = reg st .x3 := by show (nxt.getReg .x3).toNat = _; rw [W.other _ (by decide)]
  refine ⟨⟨hH, G2.of_frame hinv.2.1 frame, fun _ => ⟨by rw [Cap_frame frame]; exact hcap, hK1, ?_⟩⟩, ?_⟩
  · rw [r2]; simp only [ghost]; rw [h15, h3, h14]; exact ⟨hg.1, hg.2, 0, by omega, by omega⟩
  · rw [r1, r2, w2]; simp only [pot, jOf]; rw [h14, Cap_frame frame]; simp only [Nat.sub_self, Nat.zero_div]
    omega

/-! ### Record-loop advance (regions 5 → 6 → 7/8 → 5) -/

theorem edge_5747 (K : Nat) (hK : K ≤ 16777216) {e e' : Entry} {st nxt : MachineState}
    (he : Data.tab[868]? = some e) (he' : Data.tab[869]? = some e') (hinv : AInv K e st)
    (hstep : ordinaryStep st (.base (.ADDI .x14 .x14 8#12)) = some nxt) (frame : LowFrame st nxt)
    (hH : Holds e'.st nxt) : Goal K e e' st nxt := by
  obtain ⟨r1, w1⟩ := tab_rw (r := 5) (w := 0) he (by decide +kernel)
  obtain ⟨r2, w2⟩ := tab_rw (r := 6) (w := 0) he' (by decide +kernel)
  obtain ⟨hcap, hK1, hg⟩ := hinv.2.2 (by rw [r1]; decide)
  rw [r1] at hg; simp only [ghost] at hg
  obtain ⟨g3, g15, j, hj, g14⟩ := hg
  have W := step_ADDI hstep
  have h14 : reg nxt .x14 = IDX + 8 * (j + 1) := by
    show (nxt.getReg .x14).toNat = _
    rw [W.dest (by decide), sx8, BitVec.toNat_add, two_pow_64]
    have : (st.getReg .x14).toNat = IDX + 8 * j := g14
    rw [this]; unfold IDX; simp; omega
  have h15 : reg nxt .x15 = reg st .x15 := by show (nxt.getReg .x15).toNat = _; rw [W.other _ (by decide)]
  have h3 : reg nxt .x3 = reg st .x3 := by show (nxt.getReg .x3).toNat = _; rw [W.other _ (by decide)]
  refine ⟨⟨hH, G2.of_frame hinv.2.1 frame, fun _ => ⟨by rw [Cap_frame frame]; exact hcap, hK1, ?_⟩⟩, ?_⟩
  · rw [r2]; simp only [ghost]; rw [h15, h3, h14]; exact ⟨g3, g15, j + 1, by omega, rfl⟩
  · rw [r1, r2, w1]; simp only [pot, jOf]; rw [h14, g14, Cap_frame frame]
    have a : (IDX + 8 * (j + 1) - IDX) / 8 = j + 1 := by omega
    have b : (IDX + 8 * j - IDX) / 8 = j := by omega
    rw [a, b]; omega

theorem edge_5748_fall (K : Nat) {e e' : Entry} {st nxt : MachineState}
    (he : Data.tab[869]? = some e) (he' : Data.tab[870]? = some e') (hinv : AInv K e st)
    (hpc : st.pc.toNat = 4096 + 4 * 5748) (hq : nxt.pc.toNat = 4096 + 4 * 5749)
    (hstep : ordinaryStep st (.base (.BEQ .x14 .x15 8#13)) = some nxt) (frame : LowFrame st nxt)
    (hH : Holds e'.st nxt) : Goal K e e' st nxt := by
  obtain ⟨r1, w1⟩ := tab_rw (r := 6) (w := 0) he (by decide +kernel)
  obtain ⟨r2, w2⟩ := tab_rw (r := 7) (w := 0) he' (by decide +kernel)
  obtain ⟨hcap, hK1, hg⟩ := hinv.2.2 (by rw [r1]; decide)
  rw [r1] at hg; simp only [ghost] at hg
  obtain ⟨g3, g15, j, hj, g14⟩ := hg
  have B := step_BEQ hstep
  have dir := branch_dir B hpc (o := 8) (by decide) hq
  have hc : (st.getReg .x14 == st.getReg .x15) = false := by
    cases hc : (st.getReg .x14 == st.getReg .x15)
    · rfl
    · have := dir.1 hc; omega
  have ne := beq_false hc
  have hr : ∀ r, reg nxt r = reg st r := fun r => by show (nxt.getReg r).toNat = _; rw [B.regs]
  refine ⟨⟨hH, G2.of_frame hinv.2.1 frame, fun _ => ⟨by rw [Cap_frame frame]; exact hcap, hK1, ?_⟩⟩, ?_⟩
  · rw [r2]; simp only [ghost]; rw [hr, hr, hr]
    refine ⟨g3, g15, j, ?_, g14⟩
    rcases Nat.lt_or_ge j K with h | h
    · exact h
    · exfalso; apply ne; change reg st .x14 = reg st .x15; rw [g14, g15]; omega
  · rw [r1, r2]; simp only [pot, jOf]; rw [hr, Cap_frame frame]

theorem edge_5748_taken (K : Nat) {e e' : Entry} {st nxt : MachineState}
    (he : Data.tab[869]? = some e) (he' : Data.tab[871]? = some e') (hinv : AInv K e st)
    (hpc : st.pc.toNat = 4096 + 4 * 5748) (hq : nxt.pc.toNat = 4096 + 4 * 5750)
    (hstep : ordinaryStep st (.base (.BEQ .x14 .x15 8#13)) = some nxt) (frame : LowFrame st nxt)
    (hH : Holds e'.st nxt) : Goal K e e' st nxt := by
  obtain ⟨r1, w1⟩ := tab_rw (r := 6) (w := 0) he (by decide +kernel)
  obtain ⟨r2, w2⟩ := tab_rw (r := 8) (w := 0) he' (by decide +kernel)
  obtain ⟨hcap, hK1, hg⟩ := hinv.2.2 (by rw [r1]; decide)
  rw [r1] at hg; simp only [ghost] at hg
  obtain ⟨g3, g15, j, hj, g14⟩ := hg
  have B := step_BEQ hstep
  have dir := branch_dir B hpc (o := 8) (by decide) hq
  have hc : (st.getReg .x14 == st.getReg .x15) = true := by
    cases hc : (st.getReg .x14 == st.getReg .x15)
    · have := dir.2 hc; omega
    · rfl
  have eq := beq_true hc
  have hjK : j = K := by
    have : reg st .x14 = reg st .x15 := eq
    rw [g14, g15] at this; omega
  have hr : ∀ r, reg nxt r = reg st r := fun r => by show (nxt.getReg r).toNat = _; rw [B.regs]
  refine ⟨⟨hH, G2.of_frame hinv.2.1 frame, fun _ => ⟨by rw [Cap_frame frame]; exact hcap, hK1, ?_⟩⟩, ?_⟩
  · rw [r2]; simp only [ghost]; rw [hr]; exact g3
  · rw [r1, r2]; simp only [pot, jOf]; rw [g14, Cap_frame frame]
    have : (IDX + 8 * j - IDX) / 8 = j := by omega
    rw [this, hjK]; omega

theorem edge_5749 (K : Nat) {e e' : Entry} {st nxt : MachineState}
    (he : Data.tab[870]? = some e) (he' : Data.tab[37]? = some e') (hinv : AInv K e st)
    (hstep : ordinaryStep st (.base (.JAL .x0 2093820#21)) = some nxt) (frame : LowFrame st nxt)
    (hH : Holds e'.st nxt) : Goal K e e' st nxt := by
  obtain ⟨r1, w1⟩ := tab_rw (r := 7) (w := 0) he (by decide +kernel)
  obtain ⟨r2, w2⟩ := tab_rw (r := 5) (w := 90) he' (by decide +kernel)
  obtain ⟨hcap, hK1, hg⟩ := hinv.2.2 (by rw [r1]; decide)
  rw [r1] at hg; simp only [ghost] at hg
  obtain ⟨g3, g15, j, hj, g14⟩ := hg
  obtain ⟨regs, -, -⟩ := step_JAL0 hstep
  have hr : ∀ r, reg nxt r = reg st r := fun r => by show (nxt.getReg r).toNat = _; rw [regs]
  refine ⟨⟨hH, G2.of_frame hinv.2.1 frame, fun _ => ⟨by rw [Cap_frame frame]; exact hcap, hK1, ?_⟩⟩, ?_⟩
  · rw [r2]; simp only [ghost]; rw [hr, hr, hr]; exact ⟨g3, g15, j, hj, g14⟩
  · rw [r1, r2, w2]; simp only [pot, jOf]; rw [hr, g14, Cap_frame frame]
    have : (IDX + 8 * j - IDX) / 8 = j := by omega
    rw [this]; omega

/-! ### Frontier records (regions 8 → 9 → 10 → 9/8) -/

theorem edge_5753 (K : Nat) {e e' : Entry} {st nxt : MachineState}
    (he : Data.tab[874]? = some e) (he' : Data.tab[875]? = some e') (hinv : AInv K e st)
    (hpc : st.pc.toNat = 4096 + 4 * 5753) (hq : nxt.pc.toNat = 4096 + 4 * 5754)
    (hstep : ordinaryStep st (.base (.BEQ .x6 .x3 144#13)) = some nxt) (frame : LowFrame st nxt)
    (hH : Holds e'.st nxt) : Goal K e e' st nxt := by
  obtain ⟨r1, w1⟩ := tab_rw (r := 8) (w := 0) he (by decide +kernel)
  obtain ⟨r2, w2⟩ := tab_rw (r := 9) (w := 0) he' (by decide +kernel)
  obtain ⟨hcap, hK1, hg⟩ := hinv.2.2 (by rw [r1]; decide)
  rw [r1] at hg; simp only [ghost] at hg
  have t1 := tab_itv he hinv.1 .x6 (lo := 512) (hi := 512) (by decide +kernel)
  have gp := tab_itv he hinv.1 .x3 (lo := 512) (hi := 2552) (by decide +kernel)
  have B := step_BEQ hstep
  have dir := branch_dir B hpc (o := 144) (by decide) hq
  have hc : (st.getReg .x6 == st.getReg .x3) = false := by
    cases hc : (st.getReg .x6 == st.getReg .x3)
    · rfl
    · have := dir.1 hc; omega
  have ne := beq_false hc
  have hr : ∀ r, reg nxt r = reg st r := fun r => by show (nxt.getReg r).toNat = _; rw [B.regs]
  refine ⟨⟨hH, G2.of_frame hinv.2.1 frame, fun _ => ⟨by rw [Cap_frame frame]; exact hcap, hK1, ?_⟩⟩, ?_⟩
  · rw [r2]; simp only [ghost]; rw [hr, hr]
    have : reg st .x6 ≠ reg st .x3 := ne
    omega
  · rw [r1, r2]; simp only [pot]; rw [Cap_frame frame]

theorem edge_5787 (K : Nat) {e e' : Entry} {st nxt : MachineState}
    (he : Data.tab[908]? = some e) (he' : Data.tab[909]? = some e') (hinv : AInv K e st)
    (hstep : ordinaryStep st (.base (.ADDI .x6 .x6 8#12)) = some nxt) (frame : LowFrame st nxt)
    (hH : Holds e'.st nxt) : Goal K e e' st nxt := by
  obtain ⟨r1, w1⟩ := tab_rw (r := 9) (w := 0) he (by decide +kernel)
  obtain ⟨r2, w2⟩ := tab_rw (r := 10) (w := 0) he' (by decide +kernel)
  obtain ⟨hcap, hK1, hg⟩ := hinv.2.2 (by rw [r1]; decide)
  rw [r1] at hg; simp only [ghost] at hg
  have gp := tab_itv he hinv.1 .x3 (lo := 512) (hi := 2552) (by decide +kernel)
  have W := step_ADDI hstep
  have h6 : reg nxt .x6 = reg st .x6 + 8 := by
    show (nxt.getReg .x6).toNat = _
    rw [W.dest (by decide), sx8, BitVec.toNat_add, two_pow_64]
    simp only [reg] at hg gp; simp; omega
  have h3 : reg nxt .x3 = reg st .x3 := by show (nxt.getReg .x3).toNat = _; rw [W.other _ (by decide)]
  refine ⟨⟨hH, G2.of_frame hinv.2.1 frame, fun _ => ⟨by rw [Cap_frame frame]; exact hcap, hK1, ?_⟩⟩, ?_⟩
  · rw [r2]; simp only [ghost]; rw [h6, h3]; omega
  · rw [r1, r2]; simp only [pot]; rw [Cap_frame frame]

theorem edge_5788_taken (K : Nat) {e e' : Entry} {st nxt : MachineState} {a : AState}
    (he : Data.tab[909]? = some e) (he' : Data.tab[875]? = some e') (hinv : AInv K e st)
    (hpc : st.pc.toNat = 4096 + 4 * 5788) (hq : nxt.pc.toNat = 4096 + 4 * 5754)
    (hstep : ordinaryStep st (.base (.BNE .x6 .x3 8056#13)) = some nxt) (frame : LowFrame st nxt)
    (hHa : Holds a nxt) (hale : ale ([(6, ⟨512, 2544⟩)] ++ a) e'.st = true) : Goal K e e' st nxt := by
  obtain ⟨r1, w1⟩ := tab_rw (r := 10) (w := 0) he (by decide +kernel)
  obtain ⟨r2, w2⟩ := tab_rw (r := 9) (w := 0) he' (by decide +kernel)
  obtain ⟨hcap, hK1, hg⟩ := hinv.2.2 (by rw [r1]; decide)
  rw [r1] at hg; simp only [ghost] at hg
  have gp := tab_itv he hinv.1 .x3 (lo := 512) (hi := 2552) (by decide +kernel)
  have B := step_BNE hstep
  have dir := branch_dir B hpc (o := 18446744073709551480) (by decide) hq
  have hc : (st.getReg .x6 != st.getReg .x3) = true := by
    cases hc : (st.getReg .x6 != st.getReg .x3)
    · have := dir.2 hc; omega
    · rfl
  have ne := bne_true hc
  have hr : ∀ r, reg nxt r = reg st r := fun r => by show (nxt.getReg r).toNat = _; rw [B.regs]
  have lt : reg st .x6 < reg st .x3 := by have : reg st .x6 ≠ reg st .x3 := ne; omega
  have hH : Holds e'.st nxt := by
    apply holds_of_ale _ hale
    apply holds_override hHa
    intro p hp r hr6
    simp only [List.mem_singleton] at hp
    subst hp
    have : r = .x6 := reg_toNat_inj hr6
    subst this
    show 512 ≤ reg nxt .x6 ∧ reg nxt .x6 ≤ 2544
    rw [hr]; omega
  refine ⟨⟨hH, G2.of_frame hinv.2.1 frame, fun _ => ⟨by rw [Cap_frame frame]; exact hcap, hK1, ?_⟩⟩, ?_⟩
  · rw [r2]; simp only [ghost]; rw [hr, hr]; omega
  · rw [r1, r2]; simp only [pot]; rw [Cap_frame frame]

theorem edge_5788_fall (K : Nat) {e e' : Entry} {st nxt : MachineState}
    (he : Data.tab[909]? = some e) (he' : Data.tab[910]? = some e') (hinv : AInv K e st)
    (hstep : ordinaryStep st (.base (.BNE .x6 .x3 8056#13)) = some nxt) (frame : LowFrame st nxt)
    (hH : Holds e'.st nxt) : Goal K e e' st nxt := by
  obtain ⟨r1, w1⟩ := tab_rw (r := 10) (w := 0) he (by decide +kernel)
  obtain ⟨r2, w2⟩ := tab_rw (r := 8) (w := 0) he' (by decide +kernel)
  obtain ⟨hcap, hK1, hg⟩ := hinv.2.2 (by rw [r1]; decide)
  rw [r1] at hg; simp only [ghost] at hg
  have B := step_BNE hstep
  have hr : ∀ r, reg nxt r = reg st r := fun r => by show (nxt.getReg r).toNat = _; rw [B.regs]
  refine ⟨⟨hH, G2.of_frame hinv.2.1 frame, fun _ => ⟨by rw [Cap_frame frame]; exact hcap, hK1, ?_⟩⟩, ?_⟩
  · rw [r2]; simp only [ghost]; rw [hr]; exact hg.1
  · rw [r1, r2]; simp only [pot]; rw [Cap_frame frame]

/-! ### Cap loop (regions 8 → 11 → 12 → 13/14, call 13 → 14, 14 → 15 → 16 → 11) -/

theorem edge_5794 (K : Nat) {e e' : Entry} {st nxt : MachineState}
    (he : Data.tab[915]? = some e) (he' : Data.tab[916]? = some e') (hinv : AInv K e st)
    (hstep : ordinaryStep st (.base (.ADDI .x6 .x20 2303#12)) = some nxt) (frame : LowFrame st nxt)
    (hH : Holds e'.st nxt) : Goal K e e' st nxt := by
  obtain ⟨r1, w1⟩ := tab_rw (r := 8) (w := 0) he (by decide +kernel)
  obtain ⟨r2, w2⟩ := tab_rw (r := 11) (w := 0) he' (by decide +kernel)
  obtain ⟨hcap, hK1, -⟩ := hinv.2.2 (by rw [r1]; decide)
  have s4 := tab_itv he hinv.1 .x20 (lo := 2048) (hi := 2048) (by decide +kernel)
  have t2 := tab_itv he hinv.1 .x7 (lo := 255) (hi := 255) (by decide +kernel)
  have W := step_ADDI hstep
  have h6 : reg nxt .x6 = 255 := by
    show (nxt.getReg .x6).toNat = _
    rw [W.dest (by decide), sxm1793, BitVec.toNat_add, two_pow_64]
    simp only [reg] at s4; simp; omega
  have h7 : reg nxt .x7 = 255 := by
    show (nxt.getReg .x7).toNat = _; rw [W.other _ (by decide)]; simp only [reg] at t2; omega
  refine ⟨⟨hH, G2.of_frame hinv.2.1 frame, fun _ => ⟨by rw [Cap_frame frame]; exact hcap, hK1, ?_⟩⟩, ?_⟩
  · rw [r2]; simp only [ghost]; rw [h6, h7]; omega
  · rw [r1, r2]; simp only [pot]; rw [h7, capCnt_frame frame (by norm_num)]; exact le_refl _

theorem edge_5795 (K : Nat) {e e' : Entry} {st nxt : MachineState}
    (he : Data.tab[916]? = some e) (he' : Data.tab[917]? = some e') (hinv : AInv K e st)
    (hstep : ordinaryStep st (.base (.LBU .x28 .x6 0#12)) = some nxt) (frame : LowFrame st nxt)
    (hH : Holds e'.st nxt) : Goal K e e' st nxt := by
  obtain ⟨r1, w1⟩ := tab_rw (r := 11) (w := 0) he (by decide +kernel)
  obtain ⟨r2, w2⟩ := tab_rw (r := 12) (w := 0) he' (by decide +kernel)
  obtain ⟨hcap, hK1, hg⟩ := hinv.2.2 (by rw [r1]; decide)
  rw [r1] at hg; simp only [ghost] at hg
  have W := step_LBU hstep
  have h28 : reg nxt .x28 = (mb st (reg st .x6)).toNat := by
    show (nxt.getReg .x28).toNat = _
    rw [W.dest (by decide), mb_of_reg, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le (BitVec.isLt _) (by norm_num))
  have h6 : reg nxt .x6 = reg st .x6 := by show (nxt.getReg .x6).toNat = _; rw [W.other _ (by decide)]
  have h7 : reg nxt .x7 = reg st .x7 := by show (nxt.getReg .x7).toNat = _; rw [W.other _ (by decide)]
  refine ⟨⟨hH, G2.of_frame hinv.2.1 frame, fun _ => ⟨by rw [Cap_frame frame]; exact hcap, hK1, ?_⟩⟩, ?_⟩
  · rw [r2]; simp only [ghost]; rw [h6, h7, h28, mb_frame frame (by omega), hg.1]; exact ⟨⟨rfl, hg.2⟩, rfl⟩
  · rw [r1, r2]; simp only [pot]; rw [h7, capCnt_frame frame (by omega)]

theorem edge_5796_fall (K : Nat) {e e' : Entry} {st nxt : MachineState}
    (he : Data.tab[917]? = some e) (he' : Data.tab[918]? = some e') (hinv : AInv K e st)
    (hpc : st.pc.toNat = 4096 + 4 * 5796) (hq : nxt.pc.toNat = 4096 + 4 * 5797)
    (hstep : ordinaryStep st (.base (.BEQ .x28 .x0 36#13)) = some nxt) (frame : LowFrame st nxt)
    (hH : Holds e'.st nxt) : Goal K e e' st nxt := by
  obtain ⟨r1, w1⟩ := tab_rw (r := 12) (w := 0) he (by decide +kernel)
  obtain ⟨r2, w2⟩ := tab_rw (r := 13) (w := 0) he' (by decide +kernel)
  obtain ⟨hcap, hK1, hg⟩ := hinv.2.2 (by rw [r1]; decide)
  rw [r1] at hg; simp only [ghost] at hg
  obtain ⟨⟨g1, g2, g3⟩, g28⟩ := hg
  have B := step_BEQ hstep
  have dir := branch_dir B hpc (o := 36) (by decide) hq
  have hc : (st.getReg .x28 == st.getReg .x0) = false := by
    cases hc : (st.getReg .x28 == st.getReg .x0)
    · rfl
    · have := dir.1 hc; omega
  have ne := beq_false hc
  have hr : ∀ r, reg nxt r = reg st r := fun r => by show (nxt.getReg r).toNat = _; rw [B.regs]
  have nz : mb st (reg st .x7) ≠ 0 := by
    intro h0
    apply ne
    have : (st.getReg .x0).toNat = 0 := by simp [MachineState.getReg]
    rw [this]; change reg st .x28 = 0; rw [g28, h0]; rfl
  refine ⟨⟨hH, G2.of_frame hinv.2.1 frame, fun _ => ⟨by rw [Cap_frame frame]; exact hcap, hK1, ?_⟩⟩, ?_⟩
  · rw [r2]; simp only [ghost]; rw [hr, hr, mb_frame frame (by omega)]; exact ⟨⟨g1, g2, g3⟩, nz⟩
  · rw [r1, r2]; simp only [pot]; rw [hr, capCnt_frame frame (by omega)]

theorem edge_5796_taken (K : Nat) {e e' : Entry} {st nxt : MachineState}
    (he : Data.tab[917]? = some e) (he' : Data.tab[926]? = some e') (hinv : AInv K e st)
    (_hpc : st.pc.toNat = 4096 + 4 * 5796) (_hq : nxt.pc.toNat = 4096 + 4 * 5805)
    (hstep : ordinaryStep st (.base (.BEQ .x28 .x0 36#13)) = some nxt) (frame : LowFrame st nxt)
    (hH : Holds e'.st nxt) : Goal K e e' st nxt := by
  obtain ⟨r1, w1⟩ := tab_rw (r := 12) (w := 0) he (by decide +kernel)
  obtain ⟨r2, w2⟩ := tab_rw (r := 14) (w := 0) he' (by decide +kernel)
  obtain ⟨hcap, hK1, hg⟩ := hinv.2.2 (by rw [r1]; decide)
  rw [r1] at hg; simp only [ghost] at hg
  obtain ⟨⟨g1, g2, g3⟩, g28⟩ := hg
  have B := step_BEQ hstep
  have hr : ∀ r, reg nxt r = reg st r := fun r => by show (nxt.getReg r).toNat = _; rw [B.regs]
  refine ⟨⟨hH, G2.of_frame hinv.2.1 frame, fun _ => ⟨by rw [Cap_frame frame]; exact hcap, hK1, ?_⟩⟩, ?_⟩
  · rw [r2]; simp only [ghost]; rw [hr, hr]; exact ⟨g1, g2, g3⟩
  · rw [r1, r2]; simp only [pot]; rw [hr, capCnt_frame frame (by omega)]
    exact capCnt_mono st (by omega)

/-- **The cap loop's public call** (word 5801): the potential falls by one for every reply. -/
theorem edge_5801 (K : Nat) {e e' : Entry} {st nxt : MachineState}
    (he : Data.tab[922]? = some e) (he' : Data.tab[923]? = some e') (hinv : AInv K e st)
    (regs : ∀ r, nxt.getReg r = st.getReg r) (frame : LowFrame st nxt) (hH : Holds e'.st nxt) :
    AInv K e' nxt ∧ pot K e'.region e'.w nxt + 1 ≤ pot K e.region e.w st := by
  obtain ⟨r1, w1⟩ := tab_rw (r := 13) (w := 0) he (by decide +kernel)
  obtain ⟨r2, w2⟩ := tab_rw (r := 14) (w := 0) he' (by decide +kernel)
  obtain ⟨hcap, hK1, hg⟩ := hinv.2.2 (by rw [r1]; decide)
  rw [r1] at hg; simp only [ghost] at hg
  obtain ⟨⟨g1, g2, g3⟩, nz⟩ := hg
  have hr : ∀ r, reg nxt r = reg st r := fun r => by show (nxt.getReg r).toNat = _; rw [regs]
  refine ⟨⟨hH, G2.of_frame hinv.2.1 frame, fun _ => ⟨by rw [Cap_frame frame]; exact hcap, hK1, ?_⟩⟩, ?_⟩
  · rw [r2]; simp only [ghost]; rw [hr, hr]; exact ⟨g1, g2, g3⟩
  · rw [r1, r2]; simp only [pot]; rw [hr, capCnt_frame frame (by omega)]
    exact le_of_eq (capCnt_step st g2 nz)

theorem edge_5805 (K : Nat) {e e' : Entry} {st nxt : MachineState}
    (he : Data.tab[926]? = some e) (he' : Data.tab[927]? = some e') (hinv : AInv K e st)
    (hstep : ordinaryStep st (.base (.ADDI .x6 .x6 4095#12)) = some nxt) (frame : LowFrame st nxt)
    (hH : Holds e'.st nxt) : Goal K e e' st nxt := by
  obtain ⟨r1, w1⟩ := tab_rw (r := 14) (w := 0) he (by decide +kernel)
  obtain ⟨r2, w2⟩ := tab_rw (r := 15) (w := 0) he' (by decide +kernel)
  obtain ⟨hcap, hK1, hg⟩ := hinv.2.2 (by rw [r1]; decide)
  rw [r1] at hg; simp only [ghost] at hg
  have W := step_ADDI hstep
  have h6 : reg nxt .x6 = reg st .x6 - 1 := by
    show (nxt.getReg .x6).toNat = _
    rw [W.dest (by decide), sxm1, BitVec.toNat_add, BitVec.toNat_ofNat, two_pow_64]
    simp only [reg] at hg ⊢; omega
  have h7 : reg nxt .x7 = reg st .x7 := by show (nxt.getReg .x7).toNat = _; rw [W.other _ (by decide)]
  refine ⟨⟨hH, G2.of_frame hinv.2.1 frame, fun _ => ⟨by rw [Cap_frame frame]; exact hcap, hK1, ?_⟩⟩, ?_⟩
  · rw [r2]; simp only [ghost]; rw [h6, h7]; omega
  · rw [r1, r2]; simp only [pot]; rw [h7, capCnt_frame frame (by omega)]

theorem edge_5806 (K : Nat) {e e' : Entry} {st nxt : MachineState}
    (he : Data.tab[927]? = some e) (he' : Data.tab[928]? = some e') (hinv : AInv K e st)
    (hstep : ordinaryStep st (.base (.ADDI .x7 .x7 4095#12)) = some nxt) (frame : LowFrame st nxt)
    (hH : Holds e'.st nxt) : Goal K e e' st nxt := by
  obtain ⟨r1, w1⟩ := tab_rw (r := 15) (w := 0) he (by decide +kernel)
  obtain ⟨r2, w2⟩ := tab_rw (r := 16) (w := 0) he' (by decide +kernel)
  obtain ⟨hcap, hK1, hg⟩ := hinv.2.2 (by rw [r1]; decide)
  rw [r1] at hg; simp only [ghost] at hg
  have W := step_ADDI hstep
  have h7 : reg nxt .x7 = reg st .x7 - 1 := by
    show (nxt.getReg .x7).toNat = _
    rw [W.dest (by decide), sxm1, BitVec.toNat_add, BitVec.toNat_ofNat, two_pow_64]
    simp only [reg] at hg ⊢; omega
  have h6 : reg nxt .x6 = reg st .x6 := by show (nxt.getReg .x6).toNat = _; rw [W.other _ (by decide)]
  refine ⟨⟨hH, G2.of_frame hinv.2.1 frame, fun _ => ⟨by rw [Cap_frame frame]; exact hcap, hK1, ?_⟩⟩, ?_⟩
  · rw [r2]; simp only [ghost]; rw [h6, h7]; omega
  · rw [r1, r2]; simp only [pot]; rw [h7, capCnt_frame frame (by omega)]

theorem edge_5807 (K : Nat) {e e' : Entry} {st nxt : MachineState}
    (he : Data.tab[928]? = some e) (he' : Data.tab[916]? = some e') (hinv : AInv K e st)
    (hpc : st.pc.toNat = 4096 + 4 * 5807) (hq : nxt.pc.toNat = 4096 + 4 * 5795)
    (hstep : ordinaryStep st (.base (.BNE .x7 .x0 8144#13)) = some nxt) (frame : LowFrame st nxt)
    (hH : Holds e'.st nxt) : Goal K e e' st nxt := by
  obtain ⟨r1, w1⟩ := tab_rw (r := 16) (w := 0) he (by decide +kernel)
  obtain ⟨r2, w2⟩ := tab_rw (r := 11) (w := 0) he' (by decide +kernel)
  obtain ⟨hcap, hK1, hg⟩ := hinv.2.2 (by rw [r1]; decide)
  rw [r1] at hg; simp only [ghost] at hg
  have B := step_BNE hstep
  have dir := branch_dir B hpc (o := 18446744073709551568) (by decide) hq
  have hc : (st.getReg .x7 != st.getReg .x0) = true := by
    cases hc : (st.getReg .x7 != st.getReg .x0)
    · have := dir.2 hc; omega
    · rfl
  have ne := bne_true hc
  have z : (st.getReg .x0).toNat = 0 := by simp [MachineState.getReg]
  have hr : ∀ r, reg nxt r = reg st r := fun r => by show (nxt.getReg r).toNat = _; rw [B.regs]
  refine ⟨⟨hH, G2.of_frame hinv.2.1 frame, fun _ => ⟨by rw [Cap_frame frame]; exact hcap, hK1, ?_⟩⟩, ?_⟩
  · rw [r2]; simp only [ghost]; rw [hr, hr]
    have : reg st .x7 ≠ 0 := by rw [← z]; exact ne
    omega
  · rw [r1, r2]; simp only [pot]; rw [hr, capCnt_frame frame (by omega)]

end GradedParent.C6
