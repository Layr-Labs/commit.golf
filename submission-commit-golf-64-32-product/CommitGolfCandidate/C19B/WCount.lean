import CommitGolfCandidate.C19B.Span

/-! Weighted flag counter covering [1, 255] (weight 1) and [256, 511] (weight 12),
giving the exact 100 * K check-oracle budget: 80 (recordB) + 12 (b15) + 8 (b14..b7). -/
namespace C19B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def flagsA (s : MachineState) (t : Nat) : Finset Nat :=
  (Finset.Icc 256 t).filter fun j => mb s (1024 + j) ≠ 0

def wcnt (s : MachineState) (t : Nat) : Nat :=
  cnt s (min t 255) + 17 * (flagsA s t).card

theorem wcnt_eq {s n : MachineState} (h : LowFrame s n) {t : Nat} (ht : t ≤ 511) :
    wcnt n t = wcnt s t := by
  unfold wcnt
  rw [cnt_eq h (by omega)]
  congr 3
  apply Finset.filter_congr
  intro j hj
  rw [Finset.mem_Icc] at hj
  simp only [mb, MachineState.getByte, MachineState.getMem]
  rw [h _ (by rw [align_toNat, BitVec.toNat_ofNat, two_pow_64]; omega)
          (by rw [align_toNat, BitVec.toNat_ofNat, two_pow_64]; omega)]

theorem wcnt_pc (s : MachineState) (p : Word) (t : Nat) : wcnt (s.setPC p) t = wcnt s t := rfl

theorem wcnt_reg (s : MachineState) (r : Reg) (v : Word) (t : Nat) :
    wcnt (s.setReg r v) t = wcnt s t := by
  unfold wcnt flagsA
  rw [cnt_reg]
  cases r <;> rfl

theorem wcnt_zero (s : MachineState) : wcnt s 0 = 0 := by
  simp [wcnt, cnt, flags, flagsA]

theorem wcnt_le_255 (s : MachineState) {t : Nat} (ht : t ≤ 255) : wcnt s t = cnt s t := by
  unfold wcnt flagsA
  have hemp : Finset.Icc 256 t = ∅ := by ext x; simp; omega
  rw [Nat.min_eq_left ht, hemp]
  simp

theorem wcnt_split1 (s : MachineState) {j : Nat} (hj : j < 255) (h1 : 1 ≤ j) :
    wcnt s (j + 1) = wcnt s j + if mb s (1024 + (j + 1)) = 0 then 0 else 1 := by
  rw [wcnt_le_255 s (by omega), wcnt_le_255 s (by omega)]
  exact cnt_split s j h1

theorem wcnt_splitA (s : MachineState) (k : Nat) :
    wcnt s (256 + k) = wcnt s (255 + k) + if mb s (1024 + (256 + k)) = 0 then 0 else 17 := by
  unfold wcnt
  have hm1 : min (256 + k) 255 = 255 := by omega
  have hm2 : min (255 + k) 255 = 255 := by omega
  rw [hm1, hm2]
  have g : Finset.Icc 256 (256 + k) = insert (256 + k) (Finset.Icc 256 (255 + k)) := by
    ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  unfold flagsA
  rw [g, Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem (by simp)]
    omega
  · simp_all

theorem wcnt_byte_out (s : MachineState) (x : Word) (v : BitVec 8) {t : Nat} (ht : t ≤ 511)
    (out : 1536 ≤ x.toNat ∨ x.toNat + 1 ≤ 1024) :
    wcnt (s.setByte x v) t = wcnt s t := by
  unfold wcnt
  rw [cnt_byte_safe s x v (by omega) out]
  congr 3
  apply Finset.filter_congr
  intro j hj
  have le := Finset.mem_Icc.mp hj
  have g := getByte_setByte s (word_lt x) (m := 1024 + j) (by omega) v
  have ne : x.toNat ≠ 1024 + j := by omega
  simp only [mb, BitVec.ofNat_toNat, BitVec.setWidth_eq, ne, ↓reduceIte] at g ⊢
  rw [g]

theorem wcnt_byte_hi (s : MachineState) (x : Word) (v : BitVec 8)
    (hx : 1280 ≤ x.toNat ∧ x.toNat ≤ 1535) :
    wcnt (s.setByte x v) 511 ≤ wcnt s 511 + 17 := by
  unfold wcnt
  have hc : cnt (s.setByte x v) (min 511 255) = cnt s (min 511 255) := by
    unfold cnt flags
    congr 2
    apply Finset.filter_congr
    intro j hj
    have le := Finset.mem_Icc.mp hj
    have g := getByte_setByte s (word_lt x) (m := 1024 + j) (by omega) v
    have ne : x.toNat ≠ 1024 + j := by omega
    simp only [mb, BitVec.ofNat_toNat, BitVec.setWidth_eq, ne, ↓reduceIte] at g ⊢
    rw [g]
  rw [hc]
  have sub : flagsA (s.setByte x v) 511 ⊆ insert (x.toNat - 1024) (flagsA s 511) := by
    intro j hj
    rw [flagsA, Finset.mem_filter] at hj
    rw [Finset.mem_insert]
    by_cases e : x.toNat - 1024 = j
    · exact .inl e.symm
    right
    refine Finset.mem_filter.mpr ⟨hj.1, ?_⟩
    have le := Finset.mem_Icc.mp hj.1
    have g := getByte_setByte s (word_lt x) (m := 1024 + j) (by omega) v
    have ne : x.toNat ≠ 1024 + j := by omega
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, ne, ↓reduceIte] at g
    exact fun z => hj.2 (g.trans z)
  have hcard : (flagsA (s.setByte x v) 511).card ≤ (flagsA s 511).card + 1 :=
    (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  omega

theorem wcnt_byte_lo (s : MachineState) (x : Word) (v : BitVec 8)
    (hx : 1025 ≤ x.toNat ∧ x.toNat ≤ 1279) :
    wcnt (s.setByte x v) 511 ≤ wcnt s 511 + 1 := by
  unfold wcnt
  have hfA : flagsA (s.setByte x v) 511 = flagsA s 511 := by
    apply Finset.filter_congr
    intro j hj
    have le := Finset.mem_Icc.mp hj
    have g := getByte_setByte s (word_lt x) (m := 1024 + j) (by omega) v
    have ne : x.toNat ≠ 1024 + j := by omega
    simp only [mb, BitVec.ofNat_toNat, BitVec.setWidth_eq, ne, ↓reduceIte] at g ⊢
    rw [g]
  rw [hfA]
  have hc := cnt_byte s x v (t := min 511 255) (by omega)
  omega

/-- P93: the root byte 1025 is not a counted flag (node 1 is counted as a constant). -/
theorem wcnt_byte_one (s : MachineState) (x : Word) (v : BitVec 8)
    (hx : x.toNat = 1025) :
    wcnt (s.setByte x v) 511 = wcnt s 511 := by
  unfold wcnt
  have hfA : flagsA (s.setByte x v) 511 = flagsA s 511 := by
    apply Finset.filter_congr
    intro j hj
    have le := Finset.mem_Icc.mp hj
    have g := getByte_setByte s (word_lt x) (m := 1024 + j) (by omega) v
    have ne : x.toNat ≠ 1024 + j := by omega
    simp only [mb, BitVec.ofNat_toNat, BitVec.setWidth_eq, ne, ↓reduceIte] at g ⊢
    rw [g]
  have hc : cnt (s.setByte x v) (min 511 255) = cnt s (min 511 255) := by
    unfold cnt flags
    congr 2
    apply Finset.filter_congr
    intro j hj
    have le := Finset.mem_Icc.mp hj
    have g := getByte_setByte s (word_lt x) (m := 1024 + j) (by omega) v
    have ne : x.toNat ≠ 1024 + j := by omega
    simp only [mb, BitVec.ofNat_toNat, BitVec.setWidth_eq, ne, ↓reduceIte] at g ⊢
    rw [g]
  rw [hfA, hc]

theorem wtransfer {b : Block} {p : Nat} {s n : MachineState} {i : Instr} {fee t : Nat}
    (hp : At p s) (small : p < 15367) (hs : Holds (b.pre p) s) (ok : row b p = true)
    (hi : instr p = some i) (step : Move s i n fee) (ht : t ≤ 511)
    (no_unsafe_sb : ∀ a v off, i = .SB a v off → sbSafe (b.pre p) a off = true) :
    ∃ (q : Nat × AState) (d : Nat), edge b p d q = true ∧ At q.1 n ∧
      Holds q.2 n ∧ Keeps b s n ∧ wcnt n t + fee ≤ wcnt s t + d := by
  have low : 4096 + 4 * p + 4 < 18446744073709551616 := by omega
  simp only [row, hi] at ok
  cases step with
  | pub arg answer tag query =>
    simp only [isCall, ↓reduceIte, Bool.and_eq_true] at ok
    obtain ⟨pc, h, regs', fr⟩ := ecall_sound hp low hs ok.1 arg answer
    exact ⟨_, 1, ok.2, pc, h, fun r _ => regs' r, by rw [wcnt_eq fr ht]⟩
  | @ord i n st =>
    split at ok
    · rename_i e; cases tagCall e; contradiction
    split at ok
    · rename_i a v off _
      simp only [ordinaryStep] at st
      split at st
      · cases st
        have hsafe := no_unsafe_sb a v off rfl
        simp only [hsafe, ↓reduceIte] at ok
        have am := address_mem hs a off
        simp only [sbSafe, writeOK, Bool.and_eq_true, decide_eq_true_eq] at hsafe
        have out : 1536 ≤ (s.getReg a + signExtend12 off).toNat ∨
            (s.getReg a + signExtend12 off).toNat + 1 ≤ 1024 := by
          have := am.1; have := am.2; omega
        refine ⟨_, 0, ok, pc_next hp low, holds_same hs ?_, ?_, ?_⟩
        · intro r; simp [execInstrBr, getReg_setByte]
        · intro r _; simp [execInstrBr, getReg_setByte]
        · simp only [execInstrBr, wcnt_pc]
          rw [wcnt_byte_out _ _ _ ht out]
      contradiction
    · split at ok
      · rename_i u hu
        simp only [validEff, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
        obtain ⟨q, mem, pc, h, reg, frame⟩ := absStep_sound hu hp low hs ok.1.1 st
        exact ⟨q, 0, ok.2 q mem, pc, h, fun r hr => reg r (ok.1.2 r hr), by rw [wcnt_eq frame ht]⟩
      contradiction

def noUnsafeSB (b : Block) (p : Nat) : Bool :=
  match instr p with
  | some (.SB a _ off) => sbSafe (b.pre p) a off
  | _ => true

def blockNoUnsafeSB (b : Block) (p len : Nat) : Bool :=
  match len with
  | 0 => true
  | k + 1 => noUnsafeSB b p && blockNoUnsafeSB b (p + 1) k

theorem blockNoUnsafeSB_spec (b : Block) (p len : Nat) (h : blockNoUnsafeSB b p len = true) :
    ∀ q, p ≤ q → q < p + len → noUnsafeSB b q = true := by
  induction len generalizing p with
  | zero => intro q h1 h2; omega
  | succ k ih =>
    simp only [blockNoUnsafeSB, Bool.and_eq_true] at h
    intro q h1 h2
    by_cases e : q = p
    · subst q; exact h.1
    · exact ih (p + 1) h.2 q (by omega) (by omega)

theorem wspan {b : Block} (hb : Valid b) (ordered : b.first ≤ b.stop) {s : MachineState}
    (hp : At b.first s) (hs : Holds (b.pre b.first) s) {t T C : Nat}
    (ht : t ≤ 511) (hT : 2 ≤ T)
    (hsb : ∀ p, b.first ≤ p → p < b.stop → noUnsafeSB b p = true)
    (endB : ∀ n, At b.stop n → Holds (b.pre b.stop) n → Keeps b s n →
       Safe n T (C + wcnt n t)) :
    Safe s (T + b.time b.first) (C + wcnt s t + b.weight b.first) := by
  suffices run : ∀ fuel p z, b.first ≤ p → p ≤ b.stop → At p z → Holds (b.pre p) z →
      Keeps b s z → b.time p = fuel → Safe z (T + b.time p) (C + wcnt z t + b.weight p) by
    exact run _ b.first s le_rfl ordered hp hs (fun _ _ => rfl) rfl
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h f ih =>
    intro p z start finish pc hold keep large
    by_cases done : p = b.stop
    · subst p
      rw [hb.2.1, Nat.add_zero]
      exact (endB z pc hold keep).mono (by omega) le_rfl
    have ok := hb.2.2 p start (by omega)
    cases hi : instr p with
    | none => simp [row, hi] at ok
    | some i =>
      apply one pc hi
      intro n fee move
      have hsafe_p : ∀ a v off, i = .SB a v off → sbSafe (b.pre p) a off = true := by
        intro a v off ei
        have := hsb p start (by omega)
        simp [noUnsafeSB, hi, ei] at this
        exact this
      obtain ⟨q, d, edgeOk, pc', hold', kept, cost⟩ := wtransfer pc (by have := hb.1; omega)
        hold ok hi move ht hsafe_p
      unfold edge at edgeOk
      split at edgeOk
      · rename_i bad
        rw [bad] at pc'
        have : d = 0 := of_decide_eq_true edgeOk
        exact ⟨2, 0, by
          have tt : 0 < b.time p := by unfold Block.time; omega
          omega, by omega, reject pc'⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at edgeOk
      obtain ⟨⟨lo, hi', less, pays⟩, le⟩ := edgeOk
      refine ⟨T + b.time q.1, C + wcnt n t + b.weight q.1, by omega, by omega, ?_⟩
      exact ih (b.time q.1) (by omega) q.1 n lo hi' pc' (holds_of_ale hold' le)
        (fun r hr => (kept r hr).trans (keep r hr)) rfl

theorem noSB_of_safe_step (b : Block) (p : Nat) (h : noUnsafeSB b p = true) :
    ∀ a v off, instr p = some (.SB a v off) → sbSafe (b.pre p) a off = true := by
  intro a v off hi; simp [noUnsafeSB, hi] at h; exact h

theorem wspan_of_all {b : Block} (hb : Valid b) (ordered : b.first ≤ b.stop) {s : MachineState}
    (hp : At b.first s) (hs : Holds (b.pre b.first) s) {t T C : Nat}
    (ht : t ≤ 511) (hT : 2 ≤ T)
    (hsb : blockNoUnsafeSB b b.first (b.stop - b.first) = true)
    (endB : ∀ n, At b.stop n → Holds (b.pre b.stop) n → Keeps b s n →
       Safe n T (C + wcnt n t)) :
    Safe s (T + b.time b.first) (C + wcnt s t + b.weight b.first) :=
  wspan hb ordered hp hs ht hT
    (fun p h1 h2 => blockNoUnsafeSB_spec b b.first (b.stop - b.first) hsb p h1 (by omega))
    endB

theorem noUnsafeSB_of_zero_weight {b : Block} (hb : Valid b) (hw : ∀ p, b.weight p = 0)
    {p : Nat} (h1 : b.first ≤ p) (h2 : p < b.stop) : noUnsafeSB b p = true := by
  have ok := hb.2.2 p h1 h2
  unfold noUnsafeSB
  cases hi : instr p with
  | none => rfl
  | some i =>
    cases i with
    | SB a v off =>
      simp only [row, hi, isCall, isByte, ↓reduceIte] at ok
      by_cases hs : sbSafe (b.pre p) a off = true
      · exact hs
      · simp only [Bool.not_eq_true] at hs
        simp only [hs, Bool.false_eq_true, ↓reduceIte, edge] at ok
        split at ok
        · simp at ok
        · simp only [hw, Bool.and_eq_true, decide_eq_true_eq] at ok
          omega
    | _ => rfl

theorem wspan_zero_weight {b : Block} (hb : Valid b) (hw : ∀ p, b.weight p = 0)
    (ordered : b.first ≤ b.stop) {s : MachineState}
    (hp : At b.first s) (hs : Holds (b.pre b.first) s) {t T C : Nat}
    (ht : t ≤ 511) (hT : 2 ≤ T)
    (endB : ∀ n, At b.stop n → Holds (b.pre b.stop) n → Keeps b s n →
       Safe n T (C + wcnt n t)) :
    Safe s (T + b.time b.first) (C + wcnt s t + b.weight b.first) :=
  wspan hb ordered hp hs ht hT (fun _ h1 h2 => noUnsafeSB_of_zero_weight hb hw h1 h2) endB

def PosOK (s : MachineState) : Prop :=
  ∀ a : Word, 17179869184 ≤ a.toNat → a.toNat < 17314086912 → a.toNat % 8 = 0 →
    (s.getMem a).toNat < 16777216

theorem posOK_pc (s : MachineState) (p : Word) (h : PosOK s) : PosOK (s.setPC p) := h

theorem posOK_reg (s : MachineState) (r : Reg) (v : Word) (h : PosOK s) : PosOK (s.setReg r v) := by
  cases r <;> exact h

theorem posOK_setByte_low (s : MachineState) (x : Word) (v : BitVec 8)
    (hx : x.toNat < 4096) (h : PosOK s) : PosOK (s.setByte x v) := by
  intro a h1 h2 h3
  have ne : alignToDword x ≠ a := by
    intro e
    have ea := congrArg BitVec.toNat e
    rw [align_toNat] at ea
    omega
  have : (s.setByte x v).getMem a = s.getMem a := by
    simp [MachineState.getMem, MachineState.setByte, MachineState.setMem, ne.symm]
  rw [this]
  exact h a h1 h2 h3

end C19B
