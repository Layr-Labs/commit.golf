import CommitGolfCandidate.C20A.Linear

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

/-! Hoare rules for the repeated code and BNE loops. In addition to
Ready, P j records the memory and the tape cursor before iteration j. -/
theorem repeatWay {t : Nat} {a z : Site} {c : Nat} {b : Ctx} (m stride : Nat)
    (P : Nat → Inv)
    (step : ∀ j, j ≤ m → ∀ s, At (a.pc+stride*j) s → Fit a.env t j s →
      ∀ q, P j (view s) q → ∀ c', (∀ n r, (if j = m then Ready z t 0 n else
        At (a.pc+stride*(j+1)) n ∧ Fit a.env t (j+1) n) → P (j+1) (view n) r → Runs b n c' r) →
        Runs b s (c+c') q) : Way b t a z ((m+1)*c) (P 0) (P (m+1)) := by
  intro s hs q pre c' tail
  suffices loop : ∀ r j, j+r=m → ∀ v, At (a.pc+stride*j) v → Fit a.env t j v →
      ∀ u, P j (view v) u → Runs b v ((r+1)*c+c') u by
    exact loop m 0 (by omega) s (by simpa using hs.1) hs.2 q pre
  intro r
  induction r with
  | zero =>
    intro j e v hp f u p
    have eq : j = m := by omega
    subst j
    simp only [zero_add,one_mul]
    apply step m le_rfl v hp f u p
    intro n l h
    rw [ite_eq_left rfl] at h
    exact tail n l h
  | succ r ih =>
    intro j e v hp f u p
    have ne : j ≠ m := by omega
    rw [Nat.succ_mul (r+1) c,show (r.succ*c+c)+c'=c+(r.succ*c+c') by omega]
    apply step j (by omega) v hp f u p
    intro n l h
    rw [ite_eq_right ne] at h
    exact ih (j+1) (by omega) n h.1 h.2 l

def Repeats (x m : Nat) (a z : Site) (c : Nat) (ops : List Act) : Prop :=
  ∀ (b : Ctx) (t : Nat), t ≤ x → ∀ P : Nat → Inv,
    (∀ j, j ≤ m → Maps b t j ops (P j) (P (j+1))) → Way b t a z ((m+1)*c) (P 0) (P (m+1))

theorem unrolled {x : Nat} {a z : Site} {c : Nat} {ops : List Act}
    (m k : Nat) (out : Env)
    (len : z.pc = a.pc+k*(m+1)) (bound : z.pc ≤ 249514) (period : Periodic a.pc k m)
    (ok : cert x m a.pc k a.env out c ops = true)
    (again : link out a.env id bumpI = true)
    (done : link out z.env (fixI m) id = true) : Repeats x m a z c ops := by
  intro b t ht P tr
  apply repeatWay m k P
  intro j hj s hp fit q pre c' tail
  have le : a.pc+k*j+k ≤ 249514 := by
    have u := Nat.mul_le_mul_left k hj
    rw [len,Nat.mul_succ] at bound;omega
  apply line (e := a.pc) ht hj hp le (period j hj) fit ok (tr j hj) pre
  intro n r hn f
  apply tail n r
  split
  · rename_i eq;subst j
    exact ⟨by rw [len,Nat.mul_succ,← Nat.add_assoc]; exact hn,
      link_ok done (fixI_ok t 0 m) (idF t 0) f⟩
  · exact ⟨by rw [Nat.mul_succ,← Nat.add_assoc];exact hn,
      link_ok again (idF t j) (bumpI_ok t j) f⟩

theorem looped {x : Nat} {a z : Site} {c : Nat} {ops : List Act}
    (m k : Nat) (out : Env) (r d : Reg) (off : BitVec 13)
    (len : z.pc = a.pc+k+1) (bound : z.pc ≤ 249514)
    (ok : cert x m a.pc k a.env out c ops = true)
    (br : read (a.pc+k) = .BNE r d off)
    (target : tgt (a.pc+k) (signExtend13 off).toNat = some a.pc)
    (again : link out a.env id bumpI = true)
    (done : link out z.env (fixI m) id = true)
    (test : ∀ t j, t ≤ x → j ≤ m → ∀ n, Fit out t j n → (regs n r = regs n d ↔ j = m)) :
    Repeats x m a z (c+1) ops := by
  intro b t ht P tr
  apply repeatWay m 0 P
  intro j hj s hp fit q pre c' tail
  simp only [zero_mul,add_zero] at hp tail
  have le : a.pc+k < 249514 := by omega
  rw [Nat.add_assoc]
  apply line (e := a.pc) ht hj hp le.le (fun _ _ => rfl) fit ok (tr j hj) pre
  intro n l hn f post
  apply ordinary (direct hn le br (by simp)) (by simp)
    (n := execInstrBr n (.BNE r d off)) rfl
  apply tail _ l _ (by simp only [execInstrBr];split <;> exact post)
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

def Connects (x : Nat) (a z : Site) (c : Nat) (ops : List Act) : Prop :=
  ∀ (b : Ctx) (t : Nat), t ≤ x → ∀ P Q : Inv, Maps b t 0 ops P Q → Way b t a z c P Q

end C20A
