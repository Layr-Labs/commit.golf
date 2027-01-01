import CommitGolfCandidate.C20P.HonestPre
import CommitGolfCandidate.C20C.RecLoop
import CommitGolfCandidate.P93.CapWindow

/-! # C20-P. The honest record loop, reduced to `HonestRecords`.

`HonestRecords`: from the honest state at pc 4396, the record loop runs all records without
rejecting (soundness invariant `C20C.RL` at `j = card`) and every marked height-15 slot then
holds the honest heap value. `loop_of_records : HonestRecords → RecordLoopHonest` supplies all
other fields of `A93.AtFrontM` (queue, decoder at the frontier fields, widths, pad, marks,
commitment). Hence `prefixM_of_records : HonestRecords → A93.PrefixM`. -/
namespace C20P
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C
open GradedParent GradedParent.C8 GradedParent.P93 GradedTwoPermutation.Sampling.C18
open OracleComp GradedTwoPermutation.Checker GradedTwoPermutation.Sampling GradedParent.C2
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/-- The slow-stream base (bit address) of the honest payload. -/
abbrev Qb (o : Oracle) (m : Message) (p : Positions) (salts : CompleteSaltTape120) : Nat :=
  8 * C20B.slowBase (A93.payload93 (A93.hh o (hD o m salts)) p (fun i => salts i.val))

/-- The state after the honest record loop. -/
structure RecEnd (o : Oracle) (m : Message) (p : Positions) (salts : CompleteSaltTape120)
    (s t : MachineState) : Prop where
  pc : At 5223 t
  x15 : t.getReg .x15 = bv (34359738368 + 392 * p.card)
  x22 : t.getReg .x22 = bv (8 * ((Qb o m p salts + 572 * p.card) / 64))
  x23 : t.getReg .x23 = bv ((Qb o m p salts + 572 * p.card) % 64)
  x5 : t.getReg .x5 = 0
  regs : ∀ q, RK q → t.getReg q = s.getReg q
  mem : ∀ a, a % 8 = 0 → a + 8 ≤ W64 → 336 ≤ a → (a + 8 ≤ 512 ∨ 1024 ≤ a) → (a + 8 ≤ 4096 ∨ 4304 ≤ a) →
    (a + 8 ≤ 32768 ∨ 49152 ≤ a) → (a + 8 ≤ valAddr 0 ∨ valAddr p.card ≤ a) → t.getMem (bv a) = s.getMem (bv a)
  slots : ∀ n, n < 1024 → w2Bound (nw t (16384 + 32 * n) 4) 46
  pad : PadOK t
  recs : ∀ k, 512 ≤ k → k < 1024 → G93.flag t k ≠ 0 → A93.W t k = (A93.hh o (hD o m salts) k).toNat

/-- The remaining honest obligation: the record loop over an honest input. -/
def HonestRecords : Prop :=
  ∀ (o : Oracle) (m : Message) (p : Positions) (salts : CompleteSaltTape120)
    (s : MachineState), 0 < p.card → HonestPre o m p salts (A93.hh o (hD o m salts)) s →
    ∃ (t : MachineState) (L : List PublicRow), Reach o s t L ∧ RecEnd o m p salts s t

/-! ### Pure facts -/

theorem fw_eq : capW93 = A93.fw := by
  funext n; unfold capW93 cw A93.fw; rfl

theorem sm_hh (o : Oracle) (D : DigestTape) (n : Nat) (h1 : 128 ≤ n) (h2 : n < 1024) :
    w2Bound (A93.hh o D n).toNat (C20C.remBits n) := by
  have hL : LENGTH = 16777216 := rfl
  rw [A93.hh, heap93_high _ _ _ _ h1]
  by_cases h3 : n < 256
  · have r : C20C.remBits n = 46 := by unfold C20C.remBits; rw [if_neg (by omega), if_pos h3]
    rw [r]
    obtain ⟨c, hc⟩ := gradedHeap93_h17 o.compression D (n - 128) (by omega)
    rw [show 128 + (n - 128) = n by omega] at hc
    rw [hc, ← w2Bound_iff_swap _ _ (by norm_num)]
    unfold T.Rows.narrowStore
    rw [T.swapW23_involutive]
    rw [show (192 + 46 : Nat) = 238 by norm_num]
    rw [BitVec.toNat_append, show BitVec.toNat (0 : BitVec 18) = 0 from rfl, Nat.zero_shiftLeft, Nat.zero_or]
    have := (BitVec.extractLsb' 0 238 (T.swapW23 c)).isLt
    norm_num at this ⊢
    omega
  · have r : C20C.remBits n = 38 := by unfold C20C.remBits; rw [if_neg (by omega), if_neg h3]
    rw [r, gradedHeap93, dif_pos (by omega), if_pos (by omega)]
    unfold hardParent93 hardStore93
    rw [← w2Bound_iff_swap _ _ (by norm_num), T.swapW23_involutive, BitVec.toNat_ofNat]
    have hb : b93 (hardIndex n) = 230 := by
      unfold hardIndex
      split_ifs <;> first | rfl | omega
    rw [hb]
    unfold T.low
    exact lt_of_le_of_lt (Nat.mod_le _ _) (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (by norm_num))

theorem queue_bytes (s t : MachineState) :
    ∀ (ns : List Nat) (a : Nat), C20B.Queue s a ns → 8192 ≤ a → a % 2 = 0 → a + 2 * ns.length ≤ 10240 →
      (∀ y, 8192 ≤ y → y < 10240 → t.getByte (bv y) = s.getByte (bv y)) → C20B.Queue t a ns
  | [], _, _, _, _, _, _ => trivial
  | n :: ns, a, h, lo, al, hi, by' => by
    rw [List.length_cons] at hi
    have l2 : 8192 ≤ a + 2 := by omega
    have a2 : (a + 2) % 2 = 0 := by omega
    have h2 : a + 2 + 2 * ns.length ≤ 10240 := by omega
    refine ⟨?_, queue_bytes s t ns (a + 2) h.2 l2 a2 h2 by'⟩
    rw [← h.1]
    have e : alignToDword (bv a) = bv (a - a % 8) := by
      apply BitVec.eq_of_toNat_eq
      rw [C19B.align_toNat]
      show (BitVec.ofNat 64 a).toNat - (BitVec.ofNat 64 a).toNat % 8 = (BitVec.ofNat 64 (a - a % 8)).toNat
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : a - a % 8 < 2 ^ 64)]
    unfold MachineState.getHalfword
    rw [e, word_of_bytes (by omega) (by omega) (fun y l u => by' y (by omega) (by omega))]

theorem marks_congr {s t : MachineState} {g : List Nat} (h : A93.Marks93 s g)
    (e : ∀ n, n < 1024 → G93.flag t n = G93.flag s n) : A93.Marks93 t g := by
  refine ⟨fun k hk => ?_, fun j hj => ?_, fun k a b => ?_, fun k a b => ?_, fun k a b => ?_⟩
  · rw [e _ (by omega)]; exact h.u k hk
  · rw [e _ (by omega)]; exact h.t j hj
  · rw [e _ (by omega)]; exact h.h17 k a b
  · rw [e _ (by omega)]; exact h.h16 k a b
  · rw [e _ (by omega)]; exact h.h15 k a b

theorem byte_frame {s t : MachineState} {y : Nat} (hy : y < W64)
    (h : t.getMem (bv (y - y % 8)) = s.getMem (bv (y - y % 8))) : t.getByte (bv y) = s.getByte (bv y) :=
  byte_of_word hy h

/-- **The honest record loop from `HonestRecords`.** -/
theorem loop_of_records (h : HonestRecords) : RecordLoopHonest := by
  intro o m p salts s pos hs
  obtain ⟨t, L, R, E⟩ := h o m p salts s pos hs
  have P := hs.pre
  have fr := P.front
  have lim := card_bound p
  have mem := E.mem
  have far : ∀ a, a % 8 = 0 → a + 8 ≤ W64 → C20B.proofBase ≤ a → t.getMem (bv a) = s.getMem (bv a) :=
    fun a al hi lo => mem a al hi (by unfold C20B.proofBase at lo; omega) (Or.inr (by unfold C20B.proofBase at lo; omega))
      (Or.inr (by unfold C20B.proofBase at lo; omega)) (Or.inr (by unfold C20B.proofBase at lo; omega))
      (Or.inr (by unfold valAddr; unfold C20B.proofBase at lo; omega))
  have lowb : ∀ y, 1024 ≤ y → y < 4096 → t.getByte (bv y) = s.getByte (bv y) := fun y lo hi =>
    byte_frame (by omega) (mem _ (by omega) (by omega) (by omega) (Or.inr (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by unfold valAddr; omega)))
  have midb : ∀ y, 4304 ≤ y → y < 32768 → t.getByte (bv y) = s.getByte (bv y) := fun y lo hi =>
    byte_frame (by omega) (mem _ (by omega) (by omega) (by omega) (Or.inr (by omega)) (Or.inr (by omega))
      (Or.inl (by omega)) (Or.inl (by unfold valAddr; omega)))
  have rk : ∀ q, RK q → t.getReg q = s.getReg q := E.regs
  -- decoder at the frontier fields
  have d0 := hs.dec.move far
  unfold A93.payload93 at d0
  have d1 := d0.drop
  have wp := widths_positions93 p (A93.hh o (hD o m salts)) (fun i => salts i.val)
    (p.attach.sort (fun i j => i.val ≤ j.val))
  dsimp only at wp
  have hlen : (p.attach.sort (fun i j => i.val ≤ j.val)).length = p.card := by simp
  rw [wp.1, wp.2, hlen] at d1
  unfold frontierFields93 at d1
  rw [fw_eq] at d1
  have e1 : C20B.proofBase + 8 * (49 * p.card) = 34359738368 + 392 * p.card := by
    unfold C20B.proofBase; omega
  rw [e1] at d1
  refine ⟨t, L, 8192, 34359738368 + 392 * p.card, Qb o m p salts + 572 * p.card, R, ?_⟩
  refine ⟨E.pc, ?_, ?_, by norm_num, by omega, E.x5, ?_, ?_, E.x15, E.x22, E.x23, ?_, d1, ?_, ?_, E.pad, ?_,
    E.recs, ?_⟩
  · rw [rk _ (by unfold RK rkList; decide)]; exact P.x20
  · rw [rk _ (by unfold RK rkList; decide)]; exact P.x21
  · rw [rk _ (by unfold RK rkList; decide)]; exact P.x8
  · rw [rk _ (by unfold RK rkList; decide)]; exact P.x9
  · exact queue_bytes s t _ 8192 hs.queue le_rfl rfl (by omega) fun y lo hi =>
      midb y (by omega) (by omega)
  · exact fun n hn h128 => sm_hh o _ n h128 (frontier655_range _ n hn).2.1
  · exact fun k _ hk _ => E.slots k hk
  · exact marks_congr hs.marks fun n hn => lowb (1024 + n) (by omega) (by omega)
  · rw [nw_congr (n := 4) (a := 4294971392) (fun k hk => mem _ (by omega) (by omega) (by omega) (Or.inr (by omega))
      (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by unfold valAddr; omega)))]
    rw [P.commitment, hs.com]; rfl

/-- **`A93.PrefixM` from the honest record obligation.** -/
theorem prefixM_of_records (h : HonestRecords) : A93.PrefixM := prefixM_of_loop (loop_of_records h)

end C20P
