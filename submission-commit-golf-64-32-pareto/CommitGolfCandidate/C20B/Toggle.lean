import CommitGolfCandidate.C18.Trapdoor
import CommitGolfCandidate.C20B.Memory

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18

set_option autoImplicit false

/-- The selected feed-forward word within the individual permutation reply. -/
def feedSlot (i : Index) : Nat := if c3pEven i then 21 else 0

theorem feed_slot_bound (i : Index) : feedSlot i < 25 := by
  unfold feedSlot
  split <;> decide

/-- The sparse toggle changes exactly one word of either member of a pair. -/
theorem toggle_word (i : Index) (feed : Word) (stored : Block) (k : Nat) (hk : k < 25) :
    (toggle i feed stored).extractLsb' (64*k) 64 =
      if k = feedSlot i then stored.extractLsb' (64*k) 64 ^^^ feed
      else stored.extractLsb' (64*k) 64 := by
  have bitZero (j : Nat) : (0#192).getLsbD j = false := by simp
  by_cases even : c3pEven i
  · simp only [toggle, c3pSplit, ite_eq_left even, feedSlot]
    change
      (((stored.extractLsb' 1344 256 ^^^ ((0#192) ++ feed)) ++
        stored.extractLsb' 0 1344).extractLsb' (64*k) 64) = _
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have below : 64*k+j < 1344 ↔ k < 21 := by omega
    simp only [BitVec.getLsbD_extractLsb', decide_eq_true hj, Bool.true_and, BitVec.getLsbD_append,
      below, BitVec.getLsbD_xor, bitZero]
    by_cases pre : k < 21
    · simp [hj, pre, show k ≠ 21 by omega]
    · have within : 64*k+j-1344 < 256 := by omega
      by_cases same : k = 21
      · subst k
        simp [hj, show j < 256 by omega, show 64*21+j-1344=j by omega]
      · simp [hj, pre, same, within, show ¬64*k+j-1344 < 64 by omega,
          show 1344+(64*k+j-1344)=64*k+j by omega]
  · simp only [toggle, c3pSplit, ite_eq_right even, feedSlot]
    change (((stored.extractLsb' 256 1344) ++
      (stored.extractLsb' 0 256 ^^^ ((0#192) ++ feed))).extractLsb' (64*k) 64) = _
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have below : 64*k+j < 256 ↔ k < 4 := by omega
    simp only [BitVec.getLsbD_extractLsb', decide_eq_true hj, Bool.true_and, BitVec.getLsbD_append,
      below, BitVec.getLsbD_xor, bitZero]
    by_cases same : k = 0
    · subst k
      simp [hj]
    · by_cases pre : k < 4
      · simp [hj, same, pre, show ¬64*k+j < 64 by omega]
      · simp [hj, same, pre, show 64*k+j-256 < 1344 by omega,
          show 256+(64*k+j-256)=64*k+j by omega]

/-- The actual single-word store yields the reference permutation input
when the serialized source window contains the stored block. -/
theorem load_toggled_reply (state : MachineState) (source : Nat) (index : Index)
    (feed : Word) (stored : Block) (al : source%8=0) (bound : source+200 ≤ 2^64)
    (load : readBuffer state source 200 = stored) :
    let addr := source+8*feedSlot index
    readBuffer (state.setMem (BitVec.ofNat 64 addr) (wordAt state addr ^^^ feed)) source 200 =
      toggle index feed stored := by
  dsimp only
  apply read_buffer_of_words _ _ _ al
  intro k hk
  have valid : k < 25 := by omega
  have word := read_buffer_word state source 200 k al (by omega)
  rw [load] at word
  erw [toggle_word index feed stored k valid]
  unfold wordAt at *
  by_cases same : k = feedSlot index
  · subst k
    rw [ite_eq_left rfl, MachineState.getMem_setMem_eq]
    exact congrArg (· ^^^ feed) word.symm
  · have distinct : BitVec.ofNat 64 (source+8*k) ≠
        BitVec.ofNat 64 (source+8*feedSlot index) := by
      intro eq
      have slot := feed_slot_bound index
      have sameNat := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : source+8*k < 2^64),
        Nat.mod_eq_of_lt (by omega : source+8*feedSlot index < 2^64)] at sameNat
      exact same (by omega)
    rw [MachineState.getMem_setMem_ne distinct, ite_eq_right same]
    exact word.symm

end C20B
