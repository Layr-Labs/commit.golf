import CommitGolfCandidate.C19B.Linear

/-! Compositional execution rules for fixed segments, repeated unrolled
segments, and counter loops closed by a BNE. -/
namespace C19B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Prover


structure Site where
  pc : Nat
  env : Env

def Ready (a : Site) (t i : Nat) (s : MachineState) : Prop :=
  At a.pc s ∧ Fit a.env t i s

def Path (x : Nat) (a b : Site) (c q : Nat) : Prop :=
  ∀ t, t ≤ x → ∀ s, Ready a t 0 s → ∀ c' q',
    (∀ n, Ready b t 0 n → Good n c' q') → Good s (c+c') (q+q')

theorem Path.join {x : Nat} {a b d : Site} {c q u v : Nat}
    (h : Path x a b c q) (k : Path x b d u v) : Path x a d (c+u) (q+v) := by
  intro t ht s r c' q' tail
  rw [Nat.add_assoc,Nat.add_assoc]
  exact h t ht s r _ _ (fun n hn => k t ht n hn _ _ tail)

theorem plain {x : Nat} {a b : Site} {c q : Nat} (k : Nat) (len : b.pc = a.pc+k)
    (bound : b.pc ≤ 260868)
    (ok : claims x 0 a.pc k a.env b.env c q = true) : Path x a b c q := by
  intro t ht s hs c' q' tail
  rw [len] at bound
  exact linear (e := a.pc) ht le_rfl hs.1 bound (fun _ _ => rfl) hs.2 ok
    (fun n hn f => tail n ⟨by rw [len]; exact hn,f⟩)

theorem enter {x : Nat} {a b : Site} {c q : Nat} (k : Nat) (out : Env)
    (len : b.pc = a.pc+k) (bound : b.pc ≤ 260868)
    (ok : claims x 0 a.pc k a.env out c q = true)
    (init : link out b.env id (fixI 0) = true) : Path x a b c q := by
  intro t ht s hs c' q' tail
  rw [len] at bound
  apply linear (e := a.pc) ht le_rfl hs.1 bound (fun _ _ => rfl) hs.2 ok
  intro n hn f
  exact tail n ⟨by rw [len]; exact hn,link_ok init (idF t 0) (fixI_ok t 0 0) f⟩

theorem repeatPath {x : Nat} {a b : Site} {c q : Nat} (m stride : Nat)
    (step : ∀ t, t ≤ x → ∀ j, j ≤ m → ∀ s, At (a.pc+stride*j) s → Fit a.env t j s →
      ∀ c' q', (∀ n, (if j = m then Ready b t 0 n else
        At (a.pc+stride*(j+1)) n ∧ Fit a.env t (j+1) n) → Good n c' q') →
        Good s (c+c') (q+q')) :
    Path x a b ((m+1)*c) ((m+1)*q) := by
  intro t ht s hs c' q' tail
  suffices loop : ∀ r j, j+r=m → ∀ v, At (a.pc+stride*j) v → Fit a.env t j v →
      Good v ((r+1)*c+c') ((r+1)*q+q') by
    exact loop m 0 (by omega) s (by simpa using hs.1) hs.2
  intro r
  induction r with
  | zero =>
    intro j e v hp f
    have eq : j = m := by omega
    simp only [zero_add,one_mul]
    apply step t ht j (by omega) v hp f
    intro n h
    rw [ite_eq_left eq] at h
    exact tail n h
  | succ r ih =>
    intro j e v hp f
    have ne : j ≠ m := by omega
    rw [Nat.succ_mul (r+1) c,Nat.succ_mul (r+1) q]
    rw [show (r.succ*c+c)+c'=c+(r.succ*c+c') by omega,
        show (r.succ*q+q)+q'=q+(r.succ*q+q') by omega]
    apply step t ht j (by omega) v hp f
    intro n h
    rw [ite_eq_right ne] at h
    exact ih (j+1) (by omega) n h.1 h.2

theorem unroll {x : Nat} {a b : Site} {c q : Nat}
    (m k : Nat) (out : Env)
    (len : b.pc = a.pc+k*(m+1)) (bound : b.pc ≤ 260868) (period : Periodic a.pc k m)
    (ok : claims x m a.pc k a.env out c q = true)
    (again : link out a.env id bumpI = true)
    (done : link out b.env (fixI m) id = true) :
    Path x a b ((m+1)*c) ((m+1)*q) := by
  apply repeatPath m k
  intro t ht j hj s hp fit c' q' tail
  have le : a.pc+k*j+k ≤ 260868 := by
    have u := Nat.mul_le_mul_left k hj
    rw [len,Nat.mul_succ] at bound; omega
  apply linear (e := a.pc) ht hj hp le (period j hj) fit ok
  intro n hn f
  apply tail n
  split
  · rename_i eq; subst j
    exact ⟨by rw [len,Nat.mul_succ,← Nat.add_assoc]; exact hn,
      link_ok done (fixI_ok t 0 m) (idF t 0) f⟩
  · exact ⟨by rw [Nat.mul_succ,← Nat.add_assoc]; exact hn,
      link_ok again (idF t j) (bumpI_ok t j) f⟩

theorem direct {s : MachineState} {p : Nat} {op : Instr} (hp : At p s)
    (h : p < 260868) (hi : read p = op) (ne : op ≠ .NOP) :
    fetch img s = some (.base op) := by
  rw [fetch_at hp h (by rw [hi]; exact ne),hi]

theorem rolled {x : Nat} {a b : Site} {c q : Nat}
    (m k : Nat) (out : Env) (r d : Reg) (off : BitVec 13)
    (len : b.pc = a.pc+k+1) (bound : b.pc ≤ 260868)
    (ok : claims x m a.pc k a.env out c q = true)
    (br : read (a.pc+k) = .BNE r d off)
    (target : tgt (a.pc+k) (signExtend13 off).toNat = some a.pc)
    (again : link out a.env id bumpI = true)
    (done : link out b.env (fixI m) id = true)
    (test : ∀ t j, t ≤ x → j ≤ m → ∀ n, Fit out t j n → (regs n r = regs n d ↔ j = m)) :
    Path x a b ((m+1)*(c+1)) ((m+1)*q) := by
  apply repeatPath m 0
  intro t ht j hj s hp fit c' q' tail
  simp only [zero_mul,add_zero] at hp tail
  have le : a.pc+k < 260868 := by omega
  rw [Nat.add_assoc]
  apply linear (e := a.pc) ht hj hp le.le (fun _ _ => rfl) fit ok
  intro n hn f
  apply basic (direct hn le br (by simp)) (by simp) rfl
    (n := execInstrBr n (.BNE r d off)) rfl
  apply tail
  have iff' : n.getReg r = n.getReg d ↔ j = m :=
    (show n.getReg r = n.getReg d ↔ regs n r = regs n d from
      ⟨congrArg BitVec.toNat,BitVec.eq_of_toNat_eq⟩).trans (test t j ht hj n f)
  simp only [execInstrBr,bne_iff_ne,ne_eq,iff']
  by_cases eq : j = m
  · simp only [eq,not_true_eq_false,↓reduceIte]
    subst j
    refine ⟨?_,?_⟩
    · rw [len]; exact pc_next hn (by omega)
    · exact (link_ok done (fixI_ok t 0 m) (idF t 0) f).same (fun _ => by simp)
  · simp only [eq,not_false_eq_true,↓reduceIte]
    exact ⟨pc_branch hn _ rfl target,
      (link_ok again (idF t j) (bumpI_ok t j) f).same (fun _ => by simp)⟩

end Prover
end C19B
