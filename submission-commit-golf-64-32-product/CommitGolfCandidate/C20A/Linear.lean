import CommitGolfCandidate.C20A.Transfer

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

/-! A kernel-reduced instruction certificate emits an exact sequence
of memory events. The check reuses C19-B's register-domain links. -/
structure Plan where
  env : Env
  cost : Nat
  ops : List Act

def plan (x y : Nat) : Nat → Nat → Env → Option Plan
  | _,0,a => some ⟨a,0,[]⟩
  | p,k+1,a => if extra a (read p) then do
    let u ← effect x y a (read p)
    let d ← plan x y (p+1) k u.env
    some ⟨d.env,u.cycles+d.cost,emit x y a (read p) ++ d.ops⟩
    else none

def cert (x y p k : Nat) (a b : Env) (c : Nat) (ops : List Act) : Bool :=
  match plan x y p k a with
  | none => false
  | some u => decide (u.cost = c ∧ u.ops = ops) && link u.env b id id

theorem planRun {x y t i : Nat} (ht : t ≤ x) (hi : i ≤ y)
    {k p e c q : Nat} {s : MachineState} {a : Env} {z : Plan} {b : Ctx}
    (hp : At p s) (inside : p+k ≤ 260868)
    (same : ∀ j, j < k → read (p+j) = read (e+j)) (fit : Fit a t i s)
    (h : plan x y e k a = some z)
    (tail : ∀ n r, At (p+k) n → Fit z.env t i n →
      see n r = play b t i (see s q) z.ops → Runs b n c r) : Runs b s (z.cost+c) q := by
  induction k generalizing p e s a z q with
  | zero =>
    simp only [plan,Option.some.injEq] at h
    subst z; simp only [Nat.zero_add];exact tail s q hp fit rfl
  | succ k ih =>
    rw [plan] at h
    split at h
    · rename_i extraOk
      simp only [bind,Option.bind] at h
      cases hb : effect x y a (read e) with
      | none => simp [hb] at h
      | some u =>
        cases hd : plan x y (e+1) k u.env with
        | none => simp [hb,hd] at h
        | some d =>
          simp only [hb,hd,Option.some.injEq] at h
          subst z
          have op : read p = read e := same 0 (by omega)
          have non : read p ≠ .NOP := by intro eq; rw [← op,eq] at hb; contradiction
          have hf := fetch_at hp (by omega) non
          rw [op] at hf
          simp only [Nat.add_assoc]
          apply transfer fit ht hi hf hb extraOk
          intro n j pn fn eq
          apply ih (p := p+1) (e := e+1) (a := u.env) (s := n) (z := d)
            (by unfold At; rw [pn]; exact pc_next hp (by omega)) (by omega) _ fn hd
          · intro st r hst ft et
            apply tail st r (by rw [show p+k.succ=p+1+k by omega]; exact hst) ft
            rw [play_add,←eq,et]
          · intro l hl
            rw [show p+1+l=p+(l+1) by omega,show e+1+l=e+(l+1) by omega]
            exact same _ (by omega)
    · contradiction

abbrev Inv := Mem → Nat → Prop

def Maps (b : Ctx) (t i : Nat) (ops : List Act) (P Q : Inv) : Prop :=
  ∀ d : Data, P d.m d.q → Q (play b t i d ops).m (play b t i d ops).q

theorem skip (b : Ctx) (t i : Nat) (P : Inv) : Maps b t i [] P P := fun _ h => h

theorem line {x y t i : Nat} (ht : t ≤ x) (hi : i ≤ y)
    {k p e c q c' : Nat} {s : MachineState} {a z : Env} {b : Ctx} {ops : List Act} {P Q : Inv}
    (hp : At p s) (inside : p+k ≤ 260868)
    (same : ∀ j, j < k → read (p+j) = read (e+j)) (fit : Fit a t i s)
    (h : cert x y e k a z c ops = true) (tr : Maps b t i ops P Q) (pre : P (view s) q)
    (tail : ∀ n r, At (p+k) n → Fit z t i n → Q (view n) r → Runs b n c' r) :
    Runs b s (c+c') q := by
  unfold cert at h
  split at h
  · contradiction
  rename_i d hd
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  rw [←h.1.1]
  apply planRun ht hi hp inside same fit hd
  intro n r hn f eq
  apply tail n r hn (link_ok h.2 (idF t i) (idF t i) f)
  have post := tr (see s q) pre
  rw [←h.1.2,←eq] at post
  exact post

def Way (b : Ctx) (t : Nat) (a z : Site) (c : Nat) (P Q : Inv) : Prop :=
  ∀ s, Ready a t 0 s → ∀ q, P (view s) q → ∀ c',
    (∀ n r, Ready z t 0 n → Q (view n) r → Runs b n c' r) → Runs b s (c+c') q

theorem Way.join {b : Ctx} {t : Nat} {a z d : Site} {c u : Nat} {P Q R : Inv}
    (h : Way b t a z c P Q) (k : Way b t z d u Q R) : Way b t a d (c+u) P R := by
  intro s hs q pre c' tail
  rw [Nat.add_assoc]
  exact h s hs q pre _ (fun n r hn p => k n hn r p _ tail)

theorem straight {x t : Nat} {a z : Site} {c : Nat} {b : Ctx} {ops : List Act} {P Q : Inv}
    (ht : t ≤ x) (k : Nat) (len : z.pc = a.pc+k) (bound : z.pc ≤ 260868)
    (ok : cert x 0 a.pc k a.env z.env c ops = true) (tr : Maps b t 0 ops P Q) :
    Way b t a z c P Q := by
  intro s hs q pre c' tail
  rw [len] at bound
  exact line (e := a.pc) ht le_rfl hs.1 bound (fun _ _ => rfl) hs.2 ok tr pre
    (fun n r hn f => tail n r ⟨by rw [len];exact hn,f⟩)

theorem enterWay {x t : Nat} {a z : Site} {c : Nat} {b : Ctx} {ops : List Act} {P Q : Inv}
    (ht : t ≤ x) (k : Nat) (out : Env) (len : z.pc = a.pc+k) (bound : z.pc ≤ 260868)
    (ok : cert x 0 a.pc k a.env out c ops = true) (init : link out z.env id (fixI 0) = true)
    (tr : Maps b t 0 ops P Q) : Way b t a z c P Q := by
  intro s hs q pre c' tail
  rw [len] at bound
  apply line (e := a.pc) ht le_rfl hs.1 bound (fun _ _ => rfl) hs.2 ok tr pre
  intro n r hn f
  exact tail n r ⟨by rw [len];exact hn,link_ok init (idF t 0) (fixI_ok t 0 0) f⟩

end C20A
