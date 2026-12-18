import CommitGolfCandidate.C20A.Paths

/-! Chunked straight-line certificates for the value side: a `cert` check can be split
at any word boundary through an intermediate environment, concatenating the actions. -/
namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false

def Seg (x y e k : Nat) (a z : Env) (c : Nat) (ops : List Act) : Prop :=
  ∀ (t i p q c' : Nat) (s : MachineState) (b : Ctx), t ≤ x → i ≤ y → At p s → p+k ≤ 95253 →
    (∀ j, j < k → read (p+j) = read (e+j)) → Fit a t i s →
    (∀ n r, At (p+k) n → Fit z t i n → see n r = play b t i (see s q) ops → Runs b n c' r) →
    Runs b s (c+c') q

theorem Seg.of {x y e k : Nat} {a z : Env} {c : Nat} {ops : List Act}
    (h : cert x y e k a z c ops = true) : Seg x y e k a z c ops := by
  intro t i p q c' s b ht hi hp inside same fit tail
  unfold cert at h
  split at h
  · contradiction
  rename_i d hd
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  rw [←h.1.1]
  apply planRun ht hi hp inside same fit hd
  intro n r hn f eq
  exact tail n r hn (link_ok h.2 (idF t i) (idF t i) f) (by rw [eq,h.1.2])

theorem Seg.join {x y e k1 k2 : Nat} {a m z : Env} {c1 c2 : Nat} {o1 o2 : List Act}
    (h1 : Seg x y e k1 a m c1 o1) (h2 : Seg x y (e+k1) k2 m z c2 o2) :
    Seg x y e (k1+k2) a z (c1+c2) (o1++o2) := by
  intro t i p q c' s b ht hi hp inside same fit tail
  rw [Nat.add_assoc c1]
  apply h1 t i p q _ s b ht hi hp (by omega) (fun j hj => same j (by omega)) fit
  intro n r hn fn eq
  apply h2 t i (p+k1) r _ n b ht hi hn (by omega)
    (fun j hj => by rw [Nat.add_assoc,Nat.add_assoc]; exact same (k1+j) (by omega)) fn
  intro n' r' hn' fn' eq'
  exact tail n' r' (by rw [← Nat.add_assoc]; exact hn') fn' (by rw [eq',eq,play_add])

theorem Seg.line {x y t i : Nat} (ht : t ≤ x) (hi : i ≤ y)
    {k p e c q c' : Nat} {s : MachineState} {a z : Env} {b : Ctx} {ops : List Act} {P Q : Inv}
    (hp : At p s) (inside : p+k ≤ 95253)
    (same : ∀ j, j < k → read (p+j) = read (e+j)) (fit : Fit a t i s)
    (h : Seg x y e k a z c ops) (tr : Maps b t i ops P Q) (pre : P (view s) q)
    (tail : ∀ n r, At (p+k) n → Fit z t i n → Q (view n) r → Runs b n c' r) :
    Runs b s (c+c') q := by
  apply h t i p q c' s b ht hi hp inside same fit
  intro n r hn f eq
  apply tail n r hn f
  have post := tr (see s q) pre
  rw [←eq] at post
  exact post

theorem unrolledS {x : Nat} {a z : Site} {c : Nat} {ops : List Act}
    (m k : Nat) (out : Env)
    (len : z.pc = a.pc+k*(m+1)) (bound : z.pc ≤ 95253) (period : Periodic a.pc k m)
    (ok : Seg x m a.pc k a.env out c ops)
    (again : link out a.env id bumpI = true)
    (done : link out z.env (fixI m) id = true) : Repeats x m a z c ops := by
  intro b t ht P tr
  apply repeatWay m k P
  intro j hj s hp fit q pre c' tail
  have le : a.pc+k*j+k ≤ 95253 := by
    have u := Nat.mul_le_mul_left k hj
    rw [len,Nat.mul_succ] at bound;omega
  apply Seg.line (e := a.pc) ht hj hp le (period j hj) fit ok (tr j hj) pre
  intro n r hn f
  apply tail n r
  split
  · rename_i eq;subst j
    exact ⟨by rw [len,Nat.mul_succ,← Nat.add_assoc]; exact hn,
      link_ok done (fixI_ok t 0 m) (idF t 0) f⟩
  · exact ⟨by rw [Nat.mul_succ,← Nat.add_assoc];exact hn,
      link_ok again (idF t j) (bumpI_ok t j) f⟩

end C20A
