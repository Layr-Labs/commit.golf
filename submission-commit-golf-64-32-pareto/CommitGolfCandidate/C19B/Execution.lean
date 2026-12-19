import CommitGolfCandidate.C19B.CommitCode
import CommitGolfCandidate.C19B.Safe

/-! Success with exact accounting, quantified over all coin and oracle replies. -/
namespace C19B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000


namespace Prover

def Good (s : MachineState) (cycles calls : Nat) : Prop :=
  ∀ f, cycles ≤ f → ∀ r ∈ support (execute img f s true),
    r.exit = .success ∧ r.cycles = cycles ∧ r.oracleCalls = calls

theorem basic {s n : MachineState} {i : Instr} {c q : Nat}
    (h : fetch img s = some (.base i)) (nc : i ≠ .ECALL)
    (hc : instructionCycles (.base i) = 1) (act : ordinaryStep s (.base i) = some n)
    (tail : Good n c q) : Good s (1+c) q := by
  intro f hf r hr
  cases f with
  | zero => omega
  | succ f =>
    simp only [execute] at hr
    split at hr
    · rename_i eq; rw [h] at eq; contradiction
    · rename_i eq; rw [h] at eq; cases eq; contradiction
    · rename_i j _ eq
      rw [h] at eq; cases eq
      simp only [act,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hr
      obtain ⟨v,hv,rfl⟩ := hr
      obtain ⟨ok,cost,calls⟩ := tail f (by omega) v hv
      simp only [Execution.charge,hc,ok,cost,calls,zero_add,and_self]

theorem halt {s : MachineState} (h : fetch img s = some (.base .ECALL))
    (tag : regs s .x5 = 1) (status : regs s .x10 = 0) : Good s 1 0 := by
  have tag' : s.getReg .x5 = 1 := BitVec.eq_of_toNat_eq tag
  have status' : s.getReg .x10 = 0 := BitVec.eq_of_toNat_eq status
  intro f hf r hr
  cases f with
  | zero => omega
  | succ f =>
    simp [execute,h,tag',status'] at hr
    subst r; exact ⟨rfl,rfl,rfl⟩

theorem after_bits {bits : Nat} (s : MachineState) (a : Word) (v : BitVec bits) :
    (writeBits s a v).pc = s.pc + 4 ∧ ∀ r, (writeBits s a v).getReg r = s.getReg r := by
  have eq (l : List Nat) (m : MachineState) :
      (l.foldl (fun t i => t.setByte (a + BitVec.ofNat 64 i)
        (BitVec.ofNat 8 (v.toNat / 2^(8*i)))) m).regs = m.regs := by
    induction l generalizing m with
    | nil => rfl
    | cons i t ih => rw [List.foldl_cons,ih]; rfl
  refine ⟨rfl,?_⟩
  intro r
  unfold writeBits
  rw [MachineState.getReg_setPC]
  cases r <;> simp only [MachineState.getReg,eq]

theorem after_reply (s : MachineState) (a : Word) (u : PublicSpec.Domain) (v : PublicSpec.Range u) :
    (writeOracleAnswer s a u v).pc = s.pc + 4 ∧
      ∀ r, (writeOracleAnswer s a u v).getReg r = s.getReg r := by
  rcases u with _|_|_ <;> exact after_bits _ _ _

theorem query {s : MachineState} {c q price : Nat}
    (h : fetch img s = some (.base .ECALL)) (tag : regs s .x5 = 0)
    (harg : ∃ u, oracleInput s = some u ∧ oracleCycles u = price)
    (tail : ∀ n : MachineState, n.pc = s.pc + 4 → (∀ r, n.getReg r = s.getReg r) →
      Good n c q) : Good s (price+c) (1+q) := by
  have tag' : s.getReg .x5 = 0 := BitVec.eq_of_toNat_eq tag
  obtain ⟨u,hu,rfl⟩ := harg
  have pos : 0 < oracleCycles u := by cases u <;> simp [oracleCycles,COMPRESSION_CYCLES,PERMUTATION_CYCLES]
  intro f hf r hr
  cases f with
  | zero => omega
  | succ f =>
    simp only [execute,h,tag',↓reduceIte,hu,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hr
    obtain ⟨v,_,z,hz,rfl⟩ := hr
    obtain ⟨pc,reg⟩ := after_reply s (s.getReg .x12) u v
    obtain ⟨ok,cost,calls⟩ := tail _ pc reg f (by omega) z hz
    exact ⟨ok,congrArg (oracleCycles u + ·) cost,congrArg (1+·) calls⟩

theorem random16 {s : MachineState} {c q : Nat}
    (h : fetch img s = some (.base .ECALL)) (tag : regs s .x5 = 2)
    (len : regs s .x11 = 16) (ok : randomArgumentsValid s = true)
    (tail : ∀ n : MachineState, n.pc = s.pc + 4 → (∀ r, n.getReg r = s.getReg r) →
      Good n c q) : Good s (3+c) q := by
  have tag' : s.getReg .x5 = 2 := BitVec.eq_of_toNat_eq tag
  intro f hf r hr
  cases f with
  | zero => omega
  | succ f =>
    have nz : (2 : Word) ≠ 0 := by decide
    have no : (2 : Word) ≠ 1 := by decide
    simp only [execute,h,tag',nz,no,ok,↓reduceIte,Bool.true_and,decide_true,
      mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hr
    obtain ⟨v,_,z,hz,rfl⟩ := hr
    obtain ⟨pc,reg⟩ := after_bits s (s.getReg .x10) v
    obtain ⟨ex,cost,calls⟩ := tail _ pc reg f (by omega) z hz
    unfold regs at len
    simp only [Execution.charge,len,ex,cost,calls,zero_add]
    exact ⟨trivial,trivial,trivial⟩

theorem oracle_ok {s : MachineState} {k : Nat}
    (kind : regs s .x13 = k) (hk : k ≤ 1)
    (bytes : regs s .x11 = if k = 0 then 64 else 200)
    (a : regs s .x10 % 8 = 0) (b : regs s .x12 % 8 = 0)
    (l : regs s .x10 + (if k = 0 then 64 else 200) ≤ 68719476736)
    (r : regs s .x12 + (if k = 0 then 32 else 200) ≤ 68719476736) :
    ∃ u, oracleInput s = some u ∧ oracleCycles u = if k = 0 then 8 else 30 := by
  unfold regs at *
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl <;>
    simp [oracleInput,kind,bytes,a,b,rangeValid,MEMORY_BYTES,COMPRESSION_INPUT_LENGTH,
      COMPRESSION_OUTPUT_LENGTH,PERMUTATION_WIDTH,oracleCycles,COMPRESSION_CYCLES,
      PERMUTATION_CYCLES] at * <;> omega

end Prover
end C19B
