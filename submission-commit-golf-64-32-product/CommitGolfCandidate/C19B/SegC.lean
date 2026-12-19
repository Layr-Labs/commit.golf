import CommitGolfCandidate.C19B.Paths

/-! Chunked straight-line certificates for the resource side: a `claims` check can be
split at any word boundary through an intermediate abstract environment. -/
namespace C19B.Prover
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false

def SegC (x y e k : Nat) (a b : Env) (c q : Nat) : Prop :=
  ∀ (t i p c' q' : Nat) (s : MachineState), t ≤ x → i ≤ y → At p s → p+k ≤ 95349 →
    (∀ j, j < k → read (p+j) = read (e+j)) → Fit a t i s →
    (∀ n, At (p+k) n → Fit b t i n → Good n c' q') → Good s (c+c') (q+q')

theorem SegC.of {x y e k : Nat} {a b : Env} {c q : Nat}
    (h : claims x y e k a b c q = true) : SegC x y e k a b c q :=
  fun _ _ _ _ _ _ ht hi hp inside same fit tail => linear ht hi hp inside same fit h tail

theorem SegC.join {x y e k1 k2 : Nat} {a m b : Env} {c1 q1 c2 q2 : Nat}
    (h1 : SegC x y e k1 a m c1 q1) (h2 : SegC x y (e+k1) k2 m b c2 q2) :
    SegC x y e (k1+k2) a b (c1+c2) (q1+q2) := by
  intro t i p c' q' s ht hi hp inside same fit tail
  rw [Nat.add_assoc c1,Nat.add_assoc q1]
  apply h1 t i p _ _ s ht hi hp (by omega) (fun j hj => same j (by omega)) fit
  intro n hn fn
  apply h2 t i (p+k1) _ _ n ht hi hn (by omega)
    (fun j hj => by rw [Nat.add_assoc,Nat.add_assoc]; exact same (k1+j) (by omega)) fn
  intro n' hn' fn'
  exact tail n' (by rw [← Nat.add_assoc]; exact hn') fn'

theorem unrollS {x : Nat} {a b : Site} {c q : Nat}
    (m k : Nat) (out : Env)
    (len : b.pc = a.pc+k*(m+1)) (bound : b.pc ≤ 95349) (period : Periodic a.pc k m)
    (ok : SegC x m a.pc k a.env out c q)
    (again : link out a.env id bumpI = true)
    (done : link out b.env (fixI m) id = true) :
    Path x a b ((m+1)*c) ((m+1)*q) := by
  apply repeatPath m k
  intro t ht j hj s hp fit c' q' tail
  have le : a.pc+k*j+k ≤ 95349 := by
    have u := Nat.mul_le_mul_left k hj
    rw [len,Nat.mul_succ] at bound; omega
  apply ok t j _ _ _ s ht hj hp le (period j hj) fit
  intro n hn f
  apply tail n
  split
  · rename_i eq; subst j
    exact ⟨by rw [len,Nat.mul_succ,← Nat.add_assoc]; exact hn,
      link_ok done (fixI_ok t 0 m) (idF t 0) f⟩
  · exact ⟨by rw [Nat.mul_succ,← Nat.add_assoc]; exact hn,
      link_ok again (idF t j) (bumpI_ok t j) f⟩

end C19B.Prover
