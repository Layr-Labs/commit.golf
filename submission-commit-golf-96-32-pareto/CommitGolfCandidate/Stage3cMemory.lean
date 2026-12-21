import CommitGolfCandidate.LateModel
import CommitGolfCandidate.Stage3cRngTile
import CommitGolfCandidate.InputMemory
import CommitGolfCandidate.WriteMemoryCore
import CommitGolfCandidate.Stage3cTagStore

namespace CommitGolfCandidate.Chained.BinaryMachine
open CommitGolfCandidate.Late
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64

theorem salt_address_pair (i : Nat) :
    saltAddress i = pairAddress (i/2) + (if i.testBit 0 then 24 else 0) := by
  simp only [saltAddress, pairAddress, Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one]
  split <;> simp_all <;> omega

theorem pair_address_valid (j : Nat) (hi : j < LENGTH/2) :
    pairAddress j % 8 = 0 ∧ pairAddress j + 48 ≤ MEMORY_BYTES := by
  change j < 8388608 at hi
  change (5905588224 + 192*j + 72) % 8 = 0 ∧ 5905588224 + 192*j + 72 + 48 ≤ 2^36
  omega

theorem disjoint_pairs {j k : Nat} (h : j < k) : pairAddress j + 48 ≤ pairAddress k := by
  unfold pairAddress
  omega

/-- The low word of a pair's draw address is its tag. -/
theorem pair_tag (p : Nat) (hp : p < LENGTH/2) : BitVec.ofNat 32 (pairAddress p) = tagOf p := by
  change p < 8388608 at hp
  unfold tagOf pairAddress rowBase
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

theorem salt_byte (x : BitVec 32) (y : BitVec 152) (j : Nat) (hj : j < 24) :
    (x ++ (0 : BitVec 8) ++ y).extractLsb' (8*j) 8 =
      if j < 19 then y.extractLsb' (8*j) 8 else if j = 19 then 0 else x.extractLsb' (8*(j-20)) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  by_cases c : j < 19
  · rw [if_pos c]
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hb, decide_true, Bool.true_and,
      show 8*j+b < 152 by omega, ite_true]
  · rw [if_neg c]
    by_cases d : j = 19
    · subst d
      rw [if_pos rfl]
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hb, decide_true, Bool.true_and,
        show ¬ (8*19+b < 152) by omega, ite_false, show 8*19+b-152 < 8 by omega, BitVec.getLsbD_zero,
        if_true]
      simp
    · rw [if_neg d]
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hb, decide_true, Bool.true_and,
        show ¬ (8*j+b < 152) by omega, ite_false, show ¬ (8*j+b-152 < 8) by omega,
        show 8*j+b-152-8 = 8*(j-20)+b by omega]

theorem window_byte (w : PairCoins) (off j : Nat) (hj : j < 19) (ho : off + 152 ≤ 344) :
    (w.extractLsb' off 152).extractLsb' (8*j) 8 = w.extractLsb' (off+8*j) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
    show 8*j+b < 152 by omega, show off+(8*j+b) = off+8*j+b by omega]

/-- A pair's draw, tag stores and zero byte are recovered as the two tagged salt windows. The
odd salt's zero byte lies just past the draw, so it must already be zero. -/
theorem read_pair_salt (s : MachineState) (w : PairCoins) (i : Nat) (hi : i/2 < LENGTH/2)
    (fresh : s.getByte (BitVec.ofNat 64 (pairAddress (i/2) + 43)) = 0) :
    readBuffer (pairFill s (pairAddress (i/2)) w) (saltAddress i) 24 = pairSalts w (i.testBit 0) (i/2) := by
  obtain ⟨al, room⟩ := pair_address_valid (i/2) hi
  change pairAddress (i/2) + 48 ≤ 2^36 at room
  have fit : pairAddress (i/2) + 48 ≤ 2^64 := by omega
  suffices key : readBuffer (pairFill s (pairAddress (i/2)) w) (saltAddress i) 24 =
      (pairSalts w (i.testBit 0) (i/2)).extractLsb' (8*0) (8*24) by
    rw [key]; exact BitVec.extractLsb'_eq_self
  rw [salt_address_pair]
  apply read_serialized_slice (value := pairSalts w (i.testBit 0) (i/2)) (offset := 0)
  intro j hj
  rw [Nat.zero_add]
  unfold pairSalts tagPad
  rw [salt_byte _ _ j hj]
  cases odd : i.testBit 0 <;> simp only [Bool.false_eq_true, if_false, if_true, Nat.add_zero]
  · by_cases c : j < 19
    · rw [if_pos c, window_byte w 0 j c (by decide), Nat.zero_add]
      exact pair_fill_drawn s _ j w al fit (by omega) (by decide) (by omega) (by omega) (by omega)
    · rw [if_neg c]
      by_cases d : j = 19
      · subst d; rw [if_pos rfl]; exact pair_fill_zero s _ w al fit
      · rw [if_neg d, ← pair_tag (i/2) hi]
        have := pair_fill_tag s (pairAddress (i/2)) 20 w al fit (j-20) (by omega) (Or.inl rfl)
        rwa [show pairAddress (i/2) + 20 + (j-20) = pairAddress (i/2) + j by omega] at this
  · by_cases c : j < 19
    · rw [if_pos c, window_byte w 192 j c (by decide)]
      have := pair_fill_drawn s _ (24+j) w al fit (by omega) (by decide) (by omega) (by omega) (by omega)
      rwa [show pairAddress (i/2) + (24+j) = pairAddress (i/2) + 24 + j by omega,
        show 8*(24+j) = 192+8*j by omega] at this
    · rw [if_neg c]
      by_cases d : j = 19
      · subst d; rw [if_pos rfl]
        have := pair_fill_fresh s (pairAddress (i/2)) 43 w al fit (by decide) (by decide) (by decide)
        rw [show pairAddress (i/2) + 24 + 19 = pairAddress (i/2) + 43 by omega, this, fresh]
      · rw [if_neg d, ← pair_tag (i/2) hi]
        have := pair_fill_tag s (pairAddress (i/2)) 44 w al fit (j-20) (by omega) (Or.inr rfl)
        rwa [show pairAddress (i/2) + 44 + (j-20) = pairAddress (i/2) + 24 + j by omega] at this

/-- The later draw cannot overwrite either salt of any previously filled pair. -/
theorem later_pair_preserves_salt (s : MachineState) (w : PairCoins) (i j : Nat)
    (past : i/2 < j) (inside : j < LENGTH/2) :
    readBuffer (pairFill s (pairAddress j) w) (saltAddress i) 24 = readBuffer s (saltAddress i) 24 := by
  have d := disjoint_pairs past
  obtain ⟨al, e⟩ := pair_address_valid j inside
  change pairAddress j + 48 ≤ 2^36 at e
  have sep : saltAddress i + 24 ≤ pairAddress j := by rw [salt_address_pair]; split <;> omega
  exact pair_fill_read_outside s _ _ _ w al (by omega) (by decide) (by omega) (Or.inl sep)

end CommitGolfCandidate.Chained.BinaryMachine
