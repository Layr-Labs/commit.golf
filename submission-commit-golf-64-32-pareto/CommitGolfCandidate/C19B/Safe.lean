import CommitGolfCandidate.C19B.Table
import CommitGolfCandidate.C19B.Bytes

/-! Safety of supported executions under arbitrary public replies. -/
namespace C19B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000


def regs (s : MachineState) (r : Reg) : Nat := (s.getReg r).toNat
/-- P93: node 1 (the root, byte 1025) is counted as always present (the root permutation call is
unconditional), so the flag set starts at node 2 and `cnt` adds the constant `min t 1`. -/
def flags (s : MachineState) (t : Nat) :=
  (Finset.Icc 2 t).filter fun j => mb s (1024+j) ≠ 0
def cnt (s : MachineState) (t : Nat) := (flags s t).card + min t 1

theorem cnt_eq {s n : MachineState} (h : LowFrame s n) {t : Nat} (ht : t ≤ 511) :
    cnt n t = cnt s t := by
  unfold cnt flags
  congr 2
  apply Finset.filter_congr
  intro j hj
  rw [Finset.mem_Icc] at hj
  simp only [mb, MachineState.getByte, MachineState.getMem]
  rw [h _ (by rw [align_toNat,BitVec.toNat_ofNat,two_pow_64]; omega)
          (by rw [align_toNat,BitVec.toNat_ofNat,two_pow_64]; omega)]

theorem cnt_byte (s : MachineState) (x : Word) (v : BitVec 8) {t : Nat} (ht : t ≤ 511) :
    cnt (s.setByte x v) t ≤ cnt s t + 1 := by
  have sub : flags (s.setByte x v) t ⊆ insert (x.toNat - 1024) (flags s t) := by
    intro j hj
    rw [flags, Finset.mem_filter] at hj
    rw [Finset.mem_insert]
    by_cases e : x.toNat - 1024 = j
    · exact .inl e.symm
    right
    refine Finset.mem_filter.mpr ⟨hj.1,?_⟩
    have le := Finset.mem_Icc.mp hj.1
    have g := getByte_setByte s (word_lt x) (m := 1024+j) (by omega) v
    have ne : x.toNat ≠ 1024+j := by omega
    simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq,ne,↓reduceIte] at g
    exact fun z => hj.2 (g.trans z)
  have := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  unfold cnt
  omega

theorem cnt_pc (s : MachineState) (p : Word) (t : Nat) : cnt (s.setPC p) t = cnt s t := rfl
theorem cnt_reg (s : MachineState) (r : Reg) (v : Word) (t : Nat) :
    cnt (s.setReg r v) t = cnt s t := by cases r <;> rfl

theorem cnt_split (s : MachineState) (j : Nat) (hj : 1 ≤ j) :
    cnt s (j+1) = cnt s j + if mb s (1024+(j+1)) = 0 then 0 else 1 := by
  have g : Finset.Icc 2 (j+1) = insert (j+1) (Finset.Icc 2 j) := by
    ext i; simp only [Finset.mem_insert,Finset.mem_Icc]; omega
  have m1 : min (j+1) 1 = 1 := by omega
  have m2 : min j 1 = 1 := by omega
  unfold cnt flags
  rw [g, Finset.filter_insert, m1, m2]
  by_cases hz : mb s (1024 + (j + 1)) = 0
  · simp only [hz, ne_eq, not_true_eq_false, ↓reduceIte]
    try omega
  · simp only [hz, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [Finset.card_insert_of_notMem (by simp)]
    try omega

/-- Moving edges only. Faults, rejection and HALT have no successor. -/
inductive Move (s : MachineState) : Instr → MachineState → Nat → Prop
  | ord {i n} (st : ordinaryStep s (.base i) = some n) : Move s i n 0
  | pub (arg : PublicSpec.Domain) (answer : PublicSpec.Range arg)
      (tag : s.getReg .x5 = 0) (query : oracleInput s = some arg) :
      Move s .ECALL (writeOracleAnswer s (s.getReg .x12) arg answer) 1

def Safe (s : MachineState) (time calls : Nat) : Prop :=
  ∀ fuel, time < fuel → ∀ r ∈ support (execute image fuel s false),
    r.exit ≠ .unfinished ∧ r.oracleCalls ≤ calls

theorem Safe.mono {s : MachineState} {t c t' c' : Nat} (h : Safe s t c)
    (ht : t ≤ t') (hc : c ≤ c') : Safe s t' c' := by
  intro f hf r hr
  obtain ⟨exit, cost⟩ := h f (by omega) r hr
  exact ⟨exit, cost.trans hc⟩

theorem one {s : MachineState} {p t c : Nat} {i : Instr}
    (hp : At p s) (hi : instr p = some i)
    (next : ∀ n fee, Move s i n fee → ∃ u v, u < t ∧ v + fee ≤ c ∧ Safe n u v) :
    Safe s t c := by
  intro f hf r hr
  cases f with
  | zero => omega
  | succ f =>
    have cont (n : MachineState) (fee k : Nat) (m : Move s i n fee)
        (r : Execution) (reach : r ∈ support (execute image f n false)) :
        (r.charge k fee).exit ≠ .unfinished ∧ (r.charge k fee).oracleCalls ≤ c := by
      obtain ⟨u,v,hu,hv,safe⟩ := next n fee m
      obtain ⟨exit,cost⟩ := safe f (by omega) r reach
      exact ⟨exit,show fee + r.oracleCalls ≤ c by omega⟩
    simp only [execute, Bool.false_and, Bool.false_eq_true, ite_false] at hr
    have fetchEq := fetched hp hi
    split at hr
    · rename_i h; rw [fetchEq] at h; contradiction
    · rename_i h
      rw [fetchEq] at h
      cases h
      split at hr
      · rename_i tag
        split at hr
        · simp only [support_pure, Set.mem_singleton_iff] at hr
          subst r; simp
        · rename_i arg query
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
          obtain ⟨answer,_,n,hn,rfl⟩ := hr
          exact cont _ 1 _ (.pub arg answer tag query) n hn
      · split at hr
        · simp only [support_pure, Set.mem_singleton_iff] at hr
          subst r; dsimp only; split <;> simp
        · simp only [support_pure, Set.mem_singleton_iff] at hr
          subst r; simp
    · rename_i inst _ h
      rw [fetchEq] at h; cases h
      split at hr
      · simp only [support_pure, Set.mem_singleton_iff] at hr
        subst r; simp
      · rename_i n step
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
        obtain ⟨v,hv,rfl⟩ := hr
        exact cont _ 0 _ (.ord step) v hv

end C19B
