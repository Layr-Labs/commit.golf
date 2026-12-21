import CommitGolfCandidate.Stage3cMemoryStep

namespace CommitGolfCandidate.Chained.BinaryMachine
open CommitGolfCandidate.Late
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
attribute [local irreducible] nextPair writeBits

theorem apply_preserves_salt (ws : List PairCoins) (p : Nat) (s : MachineState)
    (a : AtPair s p) (enough : p+ws.length ≤ pairCount) (i : Nat) (past : i/2 < p) :
    readBuffer (applyPairs p s ws) (saltAddress i) 24 = readBuffer s (saltAddress i) 24 := by
  induction ws generalizing p s with
  | nil => rfl
  | cons w ws ih =>
    have bound : p < pairCount := by simp only [List.length_cons] at enough; omega
    rw [applyPairs, ih (p+1) _ (next_pair_invariant a bound w)
      (by simp only [List.length_cons] at enough; omega) (by omega), read_next _ _ _ _ _ a]
    exact later_pair_preserves_salt s w i p past bound

/-- Bytes 43 of all later pairs: just past each draw, never written by the sampling loop. -/
def FreshFrom (s : MachineState) (p : Nat) : Prop :=
  ∀ q, p ≤ q → q < pairCount → s.getByte (BitVec.ofNat 64 (pairAddress q + 43)) = 0

theorem fresh_next (p : Nat) (s : MachineState) (w : PairCoins) (a : AtPair s p)
    (fresh : FreshFrom s p) : FreshFrom (nextPair p s w) (p+1) := by
  intro q lo hi
  have m := next_memory p s w a.dest
  have bound : p < pairCount := by omega
  obtain ⟨al, h⟩ := pair_address_valid p bound
  change pairAddress p + 48 ≤ 2^36 at h
  have hq : pairAddress q + 43 < 2^64 := by
    change q < 8388608 at hi; unfold pairAddress rowBase; omega
  have same : (nextPair p s w).getByte (BitVec.ofNat 64 (pairAddress q + 43)) =
      (pairFill s (pairAddress p) w).getByte (BitVec.ofNat 64 (pairAddress q + 43)) := by
    unfold MachineState.getByte MachineState.getMem; rw [m]
  rw [same, pair_fill_outside s (pairAddress p) _ w al (by omega) hq (by decide)
    (Or.inr (by unfold pairAddress; omega))]
  exact fresh q (by omega) hi

theorem apply_reads_salt (ws : List PairCoins) (p : Nat) (s : MachineState)
    (a : AtPair s p) (enough : p+ws.length ≤ pairCount) (fresh : FreshFrom s p) (i : Nat)
    (lo : p ≤ i/2) (hi : i/2 < p+ws.length) :
    readBuffer (applyPairs p s ws) (saltAddress i) 24 =
      pairSalts (ws[i/2-p]?.getD 0) (i.testBit 0) (i/2) := by
  induction ws generalizing p s with
  | nil => simp at hi; omega
  | cons w ws ih =>
    simp only [List.length_cons] at enough hi
    have bound : p < pairCount := by omega
    have a' := next_pair_invariant a bound w
    by_cases e : i/2 = p
    · rw [applyPairs, apply_preserves_salt _ _ _ a' (by omega) _ (by omega), read_next _ _ _ _ _ a]
      have f := fresh p le_rfl bound
      rw [← e] at f ⊢
      simpa using read_pair_salt s w i (by change i/2 < 8388608; change p < 8388608 at bound; omega) f
    · rw [applyPairs, ih (p+1) _ a' (by omega) (fresh_next p s w a fresh) (by omega) (by omega)]
      rw [show i/2-p = (i/2-(p+1))+1 by omega, List.getElem?_cons_succ]

theorem apply_preserves_buffer (ws : List PairCoins) (p : Nat) (s : MachineState)
    (a : AtPair s p) (enough : p+ws.length ≤ pairCount) (addr count : Nat)
    (inRange : addr+count ≤ 2^64)
    (sep : ∀ j, p ≤ j → j < p+ws.length →
      addr+count ≤ pairAddress j ∨ pairAddress j+48 ≤ addr) :
    readBuffer (applyPairs p s ws) addr count = readBuffer s addr count := by
  induction ws generalizing p s with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.length_cons] at enough sep
    have bound : p < pairCount := by omega
    have next := ih (p+1) _ (next_pair_invariant a bound w) (by omega)
      (fun j a b => sep j (by omega) (by omega))
    rw [applyPairs, next, read_next _ _ _ _ _ a]
    obtain ⟨al, h⟩ := pair_address_valid p bound
    change pairAddress p + 48 ≤ 2^36 at h
    exact pair_fill_read_outside s (pairAddress p) addr count w al (by omega) (by decide) inRange
      (sep p le_rfl (by omega))

end CommitGolfCandidate.Chained.BinaryMachine
