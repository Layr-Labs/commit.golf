import CommitGolfCandidate.C20C.Record
import CommitGolfCandidate.C20C.Interface
set_option linter.deprecated false

/-! # C20-C. The record loop over an arbitrary accepted input -/
namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open GradedTwoPermutation.Checker GradedTwoPermutation.Sampling
open GradedParent.C2
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Entries are determined by their 32 machine-word chunks. -/
theorem entry_of_chunks {e e' : Entry} (h : ∀ m, m < 32 → chunk e.toNat m = chunk e'.toNat m) :
    e = e' := by
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < 2048
  · have hm := h (b / 64) (by omega)
    have tb := congrArg (fun a => Nat.testBit a (b % 64)) hm
    simp only [chunk, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow] at tb
    have e1 : b % 64 + 64 * (b / 64) = b := by omega
    rw [e1] at tb
    simpa [show b % 64 < 64 by omega] using tb
  · have l1 : e.toNat < 2 ^ b := lt_of_lt_of_le e.isLt (Nat.pow_le_pow_right (by norm_num) (by
      show LEAF_SIZE ≤ b; unfold LEAF_SIZE; omega))
    have l2 : e'.toNat < 2 ^ b := lt_of_lt_of_le e'.isLt (Nat.pow_le_pow_right (by norm_num) (by
      show LEAF_SIZE ≤ b; unfold LEAF_SIZE; omega))
    rw [Nat.testBit_eq_false_of_lt l1, Nat.testBit_eq_false_of_lt l2]

theorem idx_lt (i : Index) : i.val < 2 ^ 24 := i.isLt

theorem index_of_word {i i' : Index} (h : bv i.val = bv i'.val) : i = i' := by
  have a := idx_lt i
  have b := idx_lt i'
  apply Fin.ext
  exact (bv_inj (by omega) (by omega)).mp h

theorem nw_of_bytes {s t : MachineState} {a : Nat} (al : a % 8 = 0) (ha : a + 32 ≤ W64)
    (h : ∀ y, a ≤ y → y < a + 32 → t.getByte (bv y) = s.getByte (bv y)) : nw t a 4 = nw s a 4 := by
  apply nw_congr
  intro j hj
  apply mem_of_bytes (by omega) (by omega) (by omega) (by omega)
  intro i hi
  exact h _ (by omega) (by omega)

theorem word_of_bytes {s t : MachineState} {a : Nat} (al : a % 8 = 0) (ha : a + 8 ≤ W64)
    (h : ∀ y, a ≤ y → y < a + 8 → t.getByte (bv y) = s.getByte (bv y)) : t.getMem (bv a) = s.getMem (bv a) :=
  mem_of_bytes al al ha ha (fun i hi => h _ (by omega) (by omega))

section Loop
variable (o : Oracle) (x : CheckInput) (f g : Nat) (s : MachineState)

/-- Proof stream B cursor in bits at the first record. -/
def Q0 : Nat := 8 * (34359738368 + 392 * x.positions.card + 24 * f + 8 * g)

/-- The record-loop invariant after `j` records. -/
structure RL (j : Nat) (t : MachineState) (L : List PublicRow) : Prop where
  reach : Reach o s t L
  pc : At (if j = x.positions.card then 5223 else 4396) t
  x18 : t.getReg .x18 = bv (ixAddr j)
  x14 : t.getReg .x14 = bv (valAddr j)
  x16 : t.getReg .x16 = bv (x.positions.card - j)
  x15 : t.getReg .x15 = bv (34359738368 + 392 * j)
  x22 : t.getReg .x22 = bv (8 * ((Q0 x f g + 572 * j) / 64))
  x23 : t.getReg .x23 = bv ((Q0 x f g + 572 * j) % 64)
  x5 : t.getReg .x5 = 0
  regs : ∀ q, RK q → t.getReg q = s.getReg q
  bytes : ∀ y, y < W64 → 336 ≤ y → (y < 512 ∨ 1024 ≤ y) → (y < 4096 ∨ 4304 ≤ y) →
    (y < 32768 ∨ 49152 ≤ y) → (y < valAddr 0 ∨ valAddr j ≤ y) → t.getByte (bv y) = s.getByte (bv y)
  slots : ∀ n, n < 1024 → w2Bound (nw t (16384 + 32 * n) 4) 46
  pad : 0 < j → PadOK t
  done : ∀ j', j' < j → ∀ (i : Index) (e : Entry), s.getMem (bv (ixAddr j')) = bv i.val →
    (∀ m, m < 32 → (s.getMem (bv (valAddr j' + 8 * m))).toNat = chunk e.toNat m) →
    t.getByte (bv (seenOf i.val)) ≠ 0 ∧ ∃ salt : BitVec 128,
      C18.Trace L o.compression o.permutation i salt (entryWords e) ∧
      T.Rows.Path (T.Rows.GradedStep L) (nodeAt i.val 0) 0 15
        (C18.digest o.compression o.permutation i (entryWords e) salt)
        (BitVec.ofNat 256 (nw t (slotOf i.val) 4))

theorem card_le (x : CheckInput) : x.positions.card ≤ 16777216 := by
  change x.positions.card ≤ LENGTH
  simpa [Index] using Finset.card_le_univ x.positions

theorem rl_start (P : PreRecord x f g s) (pos : 0 < x.positions.card) : RL o x f g s 0 s [] := by
  have k := card_le x
  have fr := P.front
  have gl := P.gle
  refine ⟨.refl _, ?_, P.x18, P.x14, by rw [Nat.sub_zero]; exact P.x16, P.x15, ?_, ?_, P.x5,
    fun _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, P.slots, fun h => absurd h (Nat.not_lt_zero _),
    fun j' h => absurd h (Nat.not_lt_zero _)⟩
  · rw [if_neg (by omega)]; exact P.pc
  · rw [P.x22]; unfold Q0; congr 1; omega
  · rw [P.x23]; unfold Q0; rw [show 8 * (34359738368 + 392 * x.positions.card + 24 * f + 8 * g) + 572 * 0 = 64 * (
      (34359738368 + 392 * x.positions.card + 24 * f + 8 * g) / 8) by omega, Nat.mul_mod_right]; rfl

theorem rl_step (P : PreRecord x f g s) {j : Nat} {t : MachineState} {L : List PublicRow}
    (h : RL o x f g s j t L) (hj : j < x.positions.card) :
    (∃ u M, Reach o s u M ∧ At 7096 u) ∨ ∃ u M, RL o x f g s (j + 1) u M := by
  have K := card_le x
  have fr := P.front
  have gl := P.gle
  obtain ⟨i, e, hi, he⟩ := P.record j hj
  have mI : t.getMem (bv (ixAddr j)) = bv i.val := by
    rw [← hi]; apply word_of_bytes (by unfold ixAddr; omega) (by unfold ixAddr; omega)
    intro y a b; apply h.bytes y (by unfold ixAddr at b; omega) (by unfold ixAddr at a; omega)
      (by unfold ixAddr at a; omega) (by unfold ixAddr at a; omega) (by unfold ixAddr at a; omega)
      (by unfold ixAddr valAddr at *; omega)
  have Ev : ∀ m, m < 32 → (t.getMem (bv (valAddr j + 8 * m))).toNat = e.toNat / 2 ^ (64 * m) % 2 ^ 64 := by
    intro m hm
    rw [← chunk, ← he m hm]; congr 1
    apply word_of_bytes (by unfold valAddr; omega) (by unfold valAddr; omega)
    intro y a b; apply h.bytes y (by unfold valAddr at b; omega) (by unfold valAddr at a; omega)
      (by unfold valAddr at a; omega) (by unfold valAddr at a; omega) (by unfold valAddr at a; omega)
      (by right; omega)
  have pc : At 4396 t := by have := h.pc; rwa [if_neg (by omega)] at this
  rcases record_run (o := o) (X := ixAddr j) (v := valAddr j) (A := 34359738368 + 392 * j)
      (Q := Q0 x f g + 572 * j) (c := x.positions.card - j) i e pc h.x18 h.x14 h.x15 h.x22 h.x23 h.x5
      (by rw [h.regs _ (by unfold RK rkList; decide)]; exact P.x9) h.x16 (by omega) (by omega) mI Ev
      (by unfold ixAddr; omega) (by unfold ixAddr; omega) (by unfold valAddr; omega)
      (by unfold valAddr; omega) (by unfold valAddr; omega) (by omega) (by omega)
      (by unfold Q0; omega) (by unfold Q0; omega) with
    ⟨u, M, R, A⟩ | ⟨u, M, R, A, TR, PA, bd, sn, y18, y14, y16, y15, y22, y23, y5, pad, G, B, U⟩
  · exact Or.inl ⟨u, L ++ M, h.reach.trans R, A⟩
  right
  have inc : ∀ r ∈ L, r ∈ L ++ M := fun r hr => List.mem_append_left _ hr
  have inc' : ∀ r ∈ M, r ∈ L ++ M := fun r hr => List.mem_append_right _ hr
  have hg : i.val / 32768 < 512 := by have := idx_lt i; omega
  -- bytes outside this record's slot, seen byte and value block are kept
  have keep : ∀ y, y < W64 → 336 ≤ y → (y < 4096 ∨ 4304 ≤ y) → (y < valAddr j ∨ valAddr j + 256 ≤ y) → y ≠ seenOf i.val →
      (y < slotOf i.val ∨ slotOf i.val + 32 ≤ y) → u.getByte (bv y) = t.getByte (bv y) := B
  refine ⟨u, L ++ M, ⟨h.reach.trans R, ?_, ?_, ?_, ?_, ?_, ?_, ?_, y5, ?_, ?_, ?_, fun _ => pad, ?_⟩⟩
  · by_cases e1 : j + 1 = x.positions.card
    · rw [if_pos e1]; rw [if_pos (by omega)] at A; exact A
    · rw [if_neg e1]; rw [if_neg (by omega)] at A; exact A
  · rw [y18]; unfold ixAddr; congr 1; try ring
  · rw [y14]; unfold valAddr; congr 1; try ring
  · rw [y16]; congr 1; try omega
  · rw [y15]; congr 1; try ring
  · rw [y22]; congr 2; try ring
  · rw [y23]; congr 2; try ring
  · intro q hq; rw [G q hq, h.regs q hq]
  · intro y hy lo sb scr sl va
    rw [keep y hy lo scr (by unfold valAddr at *; omega) (by unfold seenOf; omega)
      (by unfold slotOf; omega)]
    exact h.bytes y hy lo sb scr sl (by unfold valAddr at *; omega)
  · intro n hn
    by_cases same : 16384 + 32 * n = slotOf i.val
    · rw [same]; exact w2Bound_mono bd (by decide)
    · rw [nw_of_bytes (by omega) (by omega) (fun y a b => keep y (by omega) (by omega) (by omega)
        (by unfold valAddr; omega) (by unfold seenOf; omega) (by unfold slotOf at *; omega))]
      exact h.slots n hn
  · intro j' hj' i' e' hi' he'
    by_cases last : j' = j
    · subst last
      have ii : i' = i := index_of_word (hi'.symm.trans hi)
      subst ii
      have ee : e' = e := entry_of_chunks (fun m hm => (he' m hm).symm.trans (he m hm))
      subst ee
      exact ⟨sn, _, TR.mono inc', path_mono inc' PA⟩
    · obtain ⟨sn', salt, T', P'⟩ := h.done j' (by omega) i' e' hi' he'
      have hg' : i'.val / 32768 < 512 := by have := idx_lt i'; omega
      by_cases grp : i'.val / 32768 = i.val / 32768
      · have es : seenOf i'.val = seenOf i.val := by unfold seenOf; rw [grp]
        have el : slotOf i'.val = slotOf i.val := by unfold slotOf; rw [grp]
        rw [es] at sn' ⊢; rw [el] at P' ⊢
        rw [U sn']
        exact ⟨sn, salt, T'.mono inc, path_mono inc P'⟩
      · have sb : u.getByte (bv (seenOf i'.val)) = t.getByte (bv (seenOf i'.val)) :=
          keep _ (by unfold seenOf; omega) (by unfold seenOf; omega) (by unfold seenOf; omega)
            (by unfold seenOf valAddr; omega) (by unfold seenOf; omega) (by unfold seenOf slotOf; omega)
        have sl : nw u (slotOf i'.val) 4 = nw t (slotOf i'.val) 4 :=
          nw_of_bytes (by unfold slotOf; omega) (by unfold slotOf; omega) (fun y a b =>
            keep y (by unfold slotOf at b; omega) (by unfold slotOf at a; omega) (by unfold slotOf at a; omega)
              (by unfold slotOf valAddr at *; omega) (by unfold slotOf seenOf at *; omega)
              (by unfold slotOf at *; omega))
        rw [sb, sl]
        exact ⟨sn', salt, T'.mono inc, path_mono inc P'⟩

theorem rl_loop (P : PreRecord x f g s) (pos : 0 < x.positions.card) :
    ∀ j, j ≤ x.positions.card → (∃ u M, Reach o s u M ∧ At 7096 u) ∨ ∃ u M, RL o x f g s j u M := by
  intro j
  induction j with
  | zero => intro _; exact Or.inr ⟨s, [], rl_start o x f g s P pos⟩
  | succ j ih =>
    intro hj
    rcases ih (by omega) with r | ⟨u, M, h⟩
    · exact Or.inl r
    · exact rl_step o x f g s P h (by omega)

end Loop
end C20C
