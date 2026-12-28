import CommitGolfCandidate.PentaGroupedDecode

/-! Index arithmetic and fetch lemmas for the 3,740-leaf counter-mode commit body. -/
namespace TwoPermutationPrototype.PentaGrouped
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype.RV64
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

theorem heads_succ (n : Nat) : heads (n + 1) = heads n + (if rank n = 0 then 1 else 0) := by
  unfold heads rank; split <;> omega

theorem keyedHeads_succ (n : Nat) :
    keyedHeads (n + 1) = keyedHeads n + (if rank n = 0 ∧ keyed n = true then 1 else 0) := by
  unfold keyedHeads rank keyed
  have hm : (n + 1) % 3740 = if n % 3740 = 3739 then 0 else n % 3740 + 1 := by split <;> omega
  have hd : (n + 1) / 3740 = if n % 3740 = 3739 then n / 3740 + 1 else n / 3740 := by split <;> omega
  rw [hm, hd]
  split_ifs <;> simp_all <;> omega

theorem bodySum_succ (n : Nat) : bodySum (n + 1) = bodySum n + bodyLen n := by
  unfold bodySum bodyLen
  rw [keyedHeads_succ]
  have hr : rank n = n % 11 := by unfold rank; omega
  have hr1 : rank (n + 1) = (n + 1) % 11 := by unfold rank; omega
  rw [hr, hr1]
  have hlt : n % 11 < 11 := Nat.mod_lt n (by decide)
  have hnext : (n + 1) % 11 = if n % 11 = 10 then 0 else n % 11 + 1 := by split <;> omega
  have hdiv : (n + 1) / 11 = if n % 11 = 10 then n / 11 + 1 else n / 11 := by split <;> omega
  rw [hnext, hdiv]
  have cases11 : n % 11 = 0 ∨ n % 11 = 1 ∨ n % 11 = 2 ∨ n % 11 = 3 ∨ n % 11 = 4 ∨
      n % 11 = 5 ∨ n % 11 = 6 ∨ n % 11 = 7 ∨ n % 11 = 8 ∨ n % 11 = 9 ∨ n % 11 = 10 := by omega
  rcases cases11 with h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> simp [rankOffset] <;> (try split_ifs) <;> omega

theorem rb_succ (n : Nat) : rb (n + 1) = rb n + (if rebase n then 1 else 0) := by
  have step : rb n ≤ rb (n + 1) ∧ rb (n + 1) ≤ rb n + 1 := by unfold rb; omega
  by_cases h : rebase n
  · rw [if_pos h]; unfold rebase at h; omega
  · rw [if_neg h]; unfold rebase at h; omega

theorem rb_le (n : Nat) (h : n < 3740) : rb n ≤ 43 := by unfold rb; omega
theorem rb_zero : rb 0 = 0 := by decide
theorem rb_last : rb 3739 = 43 := by decide
theorem rebase_last : rebase 3739 := by decide

/-- Total rebases over the 3,740-leaf passes: 44 per pass plus `rb` inside the current pass. -/
theorem rebases_succ (i : Nat) :
    44 * ((i + 1) / 3740) + rb ((i + 1) % 3740) =
      44 * (i / 3740) + rb (i % 3740) + (if rebase (i % 3740) then 1 else 0) := by
  by_cases last : i % 3740 = 3739
  · rw [show (i + 1) % 3740 = 0 by omega, show (i + 1) / 3740 = i / 3740 + 1 by omega,
      last, if_pos rebase_last, rb_zero, rb_last]
    omega
  · rw [show (i + 1) % 3740 = i % 3740 + 1 by omega, show (i + 1) / 3740 = i / 3740 by omega, rb_succ]
    by_cases h : rebase (i % 3740)
    · rw [if_pos h]; omega
    · rw [if_neg h]; omega

theorem packet_length (n : Nat) : (packet n).length = bodyLen n + (if rebase n then 1 else 0) := by
  unfold packet bodyLen
  split_ifs <;> first | rfl | omega

theorem packet_next (n : Nat) :
    firstWord n + (packet n).length = if n = 3314 then 35034 else firstWord (n + 1) := by
  by_cases test : n = 3314
  · subst n; decide
  rw [if_neg test, packet_length]; unfold firstWord
  rw [bodySum_succ, rb_succ]
  split_ifs <;> omega

theorem first_word_0 : firstWord 0 = 31 := by decide
theorem first_word_3315 : firstWord 3315 = 35036 := by decide
theorem first_word_3740 : firstWord 3740 = 39527 := by decide

theorem fetch_packet (n : Fin 3740) (i : Nat) (hi : i < (packet n.val).length)
    (state : MachineState) (pc : state.pc = wordPC (firstWord n.val + i)) :
    fetch image state = some (.base ((packet n.val)[i]?.getD .EBREAK)) := by
  have hn := n.isLt
  have len : (packet n.val).length ≤ 16 := by rw [packet_length]; unfold bodyLen; split_ifs <;> decide
  have ix : 64 * (n.val / 64) + n.val % 64 = n.val := Nat.div_add_mod ..
  have h := packet_tiles ⟨n.val / 64, by omega⟩ ⟨n.val % 64, by omega⟩ ⟨i, by omega⟩
  simp only [Fin.val_mk, ix] at h
  have rbBound := rb_le n.val hn
  have bBound : bodySum n.val ≤ 40000 := by
    unfold bodySum keyedHeads rankOffset rank
    have : n.val % 3740 % 11 < 11 := Nat.mod_lt _ (by decide)
    split <;> omega
  exact fetch_decoded state (firstWord n.val + i) (by unfold firstWord; split <;> omega) pc _ (h hn hi)

theorem fetch_trailing (i : Nat) (hi : i < trailingPacket.length)
    (state : MachineState) (pc : state.pc = wordPC (45190 + i)) :
    fetch image state = some (.base ((trailingPacket[i]?).getD .EBREAK)) := by
  have hi' : i < 11 := by simpa [trailingPacket] using hi
  exact fetch_decoded state (45190 + i) (by omega) pc _ (trailing_decode ⟨i, hi'⟩)

end TwoPermutationPrototype.PentaGrouped
