import CommitGolfCandidate.C19B.Transfer

/-! Compose verified symbolic effects. Normalize loop counters by substituting
the next iteration, a fixed endpoint, or the next tile into a register form. -/
namespace C19B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Prover


def substF (t i : Nat) (g : F → F) (t' i' : Nat) : Prop :=
  ∀ f, (g f).val t i = f.val t' i'

def fixI (i : Nat) (a : F) : F := ⟨(a.b + a.y*i)%modulus,a.x,0⟩
def fixT (t : Nat) (a : F) : F := ⟨(a.b+a.x*t)%modulus,0,a.y⟩
def bumpI (a : F) : F := ⟨(a.b+a.y)%modulus,a.x,a.y⟩
def bumpT (a : F) : F := ⟨(a.b+a.x)%modulus,a.x,a.y⟩

theorem idF (t i : Nat) : substF t i id t i := fun _ => rfl
theorem fixI_ok (t i j : Nat) : substF t i (fixI j) t j := by
  intro f
  simp only [fixI,F.val,F.raw,zero_mul,add_zero,Nat.mod_add_mod]
  ac_rfl
theorem fixT_ok (t i u : Nat) : substF t i (fixT u) u i := by
  intro f
  simp only [fixT,F.val,F.raw,zero_mul,add_zero,Nat.mod_add_mod]
theorem bumpI_ok (t i : Nat) : substF t i bumpI t (i+1) := by
  intro f
  simp only [bumpI,F.val,F.raw,Nat.mul_succ]
  rw [Nat.add_assoc ((f.b+f.y)%modulus),Nat.mod_add_mod]
  ac_rfl
theorem bumpT_ok (t i : Nat) : substF t i bumpT (t+1) i := by
  intro f
  simp only [bumpT,F.val,F.raw,Nat.mul_succ]
  rw [Nat.add_assoc ((f.b+f.x)%modulus),Nat.mod_add_mod]
  ac_rfl

def link (a b : Env) (l r : F → F) : Bool :=
  b.all fun z => match z.2 with
    | none => true
    | some v => decide ((get a z.1).map l = some (r v))

theorem lookup_mem {a : Env} {r : Reg} {v : F} (h : lookup a r = some v) :
    (r,some v) ∈ a := by
  induction a with
  | nil => contradiction
  | cons z zs ih =>
    rcases z with ⟨d,f⟩
    simp only [lookup] at h
    split at h
    · subst r; subst f; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem link_ok {a b : Env} {s : MachineState} {l r : F → F} {t i x y j k : Nat}
    (hl : link a b l r = true) (al : substF x y l t i) (ar : substF x y r j k)
    (h : Fit a t i s) : Fit b j k s := by
  intro d v hv
  by_cases z : d = .x0
  · subst d; simp [get] at hv; subst v; simp [regs,MachineState.getReg,F.val,F.raw,con]
  simp only [get,z,↓reduceIte] at hv
  have test := List.all_eq_true.mp hl (d,some v) (lookup_mem hv)
  change decide ((get a d).map l = some (r v)) = true at test
  obtain ⟨u,e,eu⟩ := Option.map_eq_some_iff.mp (of_decide_eq_true test)
  rw [h _ _ e,←al,eu,ar]

def simulate (x y : Nat) : Nat → Nat → Env → Option Result
  | _,0,a => some ⟨a,0,0⟩
  | p,k+1,a => do
    let b ← effect x y a (read p)
    let d ← simulate x y (p+1) k b.env
    some ⟨d.env,b.cycles+d.cycles,b.calls+d.calls⟩

def claims (x y p k : Nat) (a b : Env) (c q : Nat) : Bool :=
  match simulate x y p k a with
  | none => false
  | some u => decide (u.cycles = c ∧ u.calls = q) && link u.env b id id

theorem exec_sim {x y t i : Nat} (ht : t ≤ x) (hi : i ≤ y)
    {k p e c q : Nat} {s : MachineState} {a : Env} {b : Result}
    (hp : At p s) (inside : p+k ≤ 253610)
    (same : ∀ j, j < k → read (p+j) = read (e+j)) (fit : Fit a t i s)
    (h : simulate x y e k a = some b)
    (tail : ∀ n, At (p+k) n → Fit b.env t i n → Good n c q) :
    Good s (b.cycles+c) (b.calls+q) := by
  induction k generalizing p e s a b with
  | zero =>
    simp only [simulate,Option.some.injEq] at h
    subst b; simp only [Nat.zero_add]; exact tail s hp fit
  | succ k ih =>
    simp only [simulate,bind,Option.bind] at h
    cases hb : effect x y a (read e) with
    | none => simp [hb] at h
    | some u =>
      cases hd : simulate x y (e+1) k u.env with
      | none => simp [hb,hd] at h
      | some d =>
        simp only [hb,hd,Option.some.injEq] at h
        subst b
        have op : read p = read e := same 0 (by omega)
        have non : read p ≠ .NOP := by intro eq; rw [← op,eq] at hb; contradiction
        have hf := fetch_at hp (by omega) non
        rw [op] at hf
        simp only [Nat.add_assoc]
        apply eff_sound fit ht hi hf hb
        intro n pn fn
        apply ih (p := p+1) (e := e+1) (a := u.env) (s := n) (b := d)
          (by unfold At; rw [pn]; exact pc_next hp (by omega)) (by omega) _ fn hd
        · intro st hst
          exact tail st (by rw [show p+k.succ=p+1+k by omega]; exact hst)
        · intro j hj
          rw [show p+1+j=p+(j+1) by omega,show e+1+j=e+(j+1) by omega]
          exact same _ (by omega)

theorem linear {x y t i : Nat} (ht : t ≤ x) (hi : i ≤ y)
    {k p e c q c' q' : Nat} {s : MachineState} {a b : Env}
    (hp : At p s) (inside : p+k ≤ 253610)
    (same : ∀ j, j < k → read (p+j) = read (e+j)) (fit : Fit a t i s)
    (h : claims x y e k a b c q = true)
    (tail : ∀ n, At (p+k) n → Fit b t i n → Good n c' q') :
    Good s (c+c') (q+q') := by
  unfold claims at h
  split at h
  · contradiction
  rename_i d hd
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  rw [←h.1.1,←h.1.2]
  apply exec_sim ht hi hp inside same fit hd
  intro n hn f
  exact tail n hn (link_ok h.2 (idF t i) (idF t i) f)

end Prover
end C19B
