import CommitGolfCandidate.C20A.Paths

/-! Chunked straight-line certificates for the value side: a `cert` check can be split
at any word boundary through an intermediate environment, concatenating the actions. -/
namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false

def Seg (x y e k : Nat) (a z : Env) (c : Nat) (ops : List Act) : Prop :=
  ∀ (t i p q c' : Nat) (s : MachineState) (b : Ctx), t ≤ x → i ≤ y → At p s → p+k ≤ 253610 →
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
    (hp : At p s) (inside : p+k ≤ 253610)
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
    (len : z.pc = a.pc+k*(m+1)) (bound : z.pc ≤ 253610) (period : Periodic a.pc k m)
    (ok : Seg x m a.pc k a.env out c ops)
    (again : link out a.env id bumpI = true)
    (done : link out z.env (fixI m) id = true) : Repeats x m a z c ops := by
  intro b t ht P tr
  apply repeatWay m k P
  intro j hj s hp fit q pre c' tail
  have le : a.pc+k*j+k ≤ 253610 := by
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


theorem straightSh {x t d : Nat} {a z : Site} {c : Nat} {b : Ctx} {ops : List Act} {P Q : Inv}
    (ht : t ≤ x) (k : Nat) (len : z.pc = a.pc+k) (bound : z.pc+d ≤ 253610)
    (same : ∀ j, j < k → read (a.pc+d+j) = read (a.pc+j))
    (ok : cert x 0 a.pc k a.env z.env c ops = true) (tr : Maps b t 0 ops P Q) :
    Way b t (a.sh d) (z.sh d) c P Q := by
  intro s hs q pre c' tail
  exact line (e := a.pc) ht le_rfl hs.1 (by dsimp [Site.sh]; omega) same hs.2 ok tr pre
    (fun n r hn f => tail n r ⟨by dsimp [Site.sh]; rw [len, show a.pc+k+d = a.pc+d+k by omega]; exact hn, f⟩)

theorem enterWaySh {x t d : Nat} {a z : Site} {c : Nat} {b : Ctx} {ops : List Act} {P Q : Inv}
    (ht : t ≤ x) (k : Nat) (out : Env) (len : z.pc = a.pc+k) (bound : z.pc+d ≤ 253610)
    (same : ∀ j, j < k → read (a.pc+d+j) = read (a.pc+j))
    (ok : cert x 0 a.pc k a.env out c ops = true) (init : link out z.env id (fixI 0) = true)
    (tr : Maps b t 0 ops P Q) : Way b t (a.sh d) (z.sh d) c P Q := by
  intro s hs q pre c' tail
  apply line (e := a.pc) ht le_rfl hs.1 (by dsimp [Site.sh]; omega) same hs.2 ok tr pre
  intro n r hn f
  exact tail n r ⟨by dsimp [Site.sh]; rw [len, show a.pc+k+d = a.pc+d+k by omega]; exact hn, link_ok init (idF t 0) (fixI_ok t 0 0) f⟩

theorem unrolledSh {x d : Nat} {a z : Site} {c : Nat} {ops : List Act}
    (m k : Nat) (out : Env)
    (len : z.pc = a.pc+k*(m+1)) (bound : z.pc+d ≤ 253610)
    (same : ∀ j, j < k*(m+1) → read (a.pc+d+j) = read (a.pc+j))
    (period : Periodic a.pc k m)
    (ok : cert x m a.pc k a.env out c ops = true)
    (again : link out a.env id bumpI = true)
    (done : link out z.env (fixI m) id = true) : Repeats x m (a.sh d) (z.sh d) c ops := by
  intro b t ht P tr
  apply repeatWay m k P
  intro j hj s hp fit q pre c' tail
  have le : a.pc+d+k*j+k ≤ 253610 := by
    have u := Nat.mul_le_mul_left k hj
    rw [len,Nat.mul_succ] at bound; omega
  have sm : ∀ i, i < k → read (a.pc+d+k*j+i) = read (a.pc+i) := by
    intro i hi
    have lt : k*j+i < k*(m+1) := by
      have u := Nat.mul_le_mul_left k hj
      rw [Nat.mul_succ]; omega
    rw [show a.pc+d+k*j+i = a.pc+d+(k*j+i) by omega, same _ lt,
        show a.pc+(k*j+i) = a.pc+k*j+i by omega]
    exact period j hj i hi
  apply line (e := a.pc) ht hj hp le sm fit ok (tr j hj) pre
  intro n r hn f
  apply tail n r
  split
  · rename_i eq; subst j
    refine ⟨?_, link_ok done (fixI_ok t 0 m) (idF t 0) f⟩
    dsimp [Site.sh]; rw [len, Nat.mul_succ, show a.pc + (k * m + k) + d = a.pc + d + k * m + k by omega]; exact hn
  · refine ⟨?_, link_ok again (idF t j) (bumpI_ok t j) f⟩
    dsimp [Site.sh]; rw [Nat.mul_succ, show a.pc + d + (k * j + k) = a.pc + d + k * j + k by omega]; exact hn

theorem unrolledSSh {x d : Nat} {a z : Site} {c : Nat} {ops : List Act}
    (m k : Nat) (out : Env)
    (len : z.pc = a.pc+k*(m+1)) (bound : z.pc+d ≤ 253610)
    (same : ∀ j, j < k*(m+1) → read (a.pc+d+j) = read (a.pc+j))
    (period : Periodic a.pc k m)
    (ok : Seg x m a.pc k a.env out c ops)
    (again : link out a.env id bumpI = true)
    (done : link out z.env (fixI m) id = true) : Repeats x m (a.sh d) (z.sh d) c ops := by
  intro b t ht P tr
  apply repeatWay m k P
  intro j hj s hp fit q pre c' tail
  have le : a.pc+d+k*j+k ≤ 253610 := by
    have u := Nat.mul_le_mul_left k hj
    rw [len,Nat.mul_succ] at bound; omega
  have sm : ∀ i, i < k → read (a.pc+d+k*j+i) = read (a.pc+i) := by
    intro i hi
    have lt : k*j+i < k*(m+1) := by
      have u := Nat.mul_le_mul_left k hj
      rw [Nat.mul_succ]; omega
    rw [show a.pc+d+k*j+i = a.pc+d+(k*j+i) by omega, same _ lt,
        show a.pc+(k*j+i) = a.pc+k*j+i by omega]
    exact period j hj i hi
  apply Seg.line (e := a.pc) ht hj hp le sm fit ok (tr j hj) pre
  intro n r hn f
  apply tail n r
  split
  · rename_i eq; subst j
    refine ⟨?_, link_ok done (fixI_ok t 0 m) (idF t 0) f⟩
    dsimp [Site.sh]; rw [len, Nat.mul_succ, show a.pc + (k * m + k) + d = a.pc + d + k * m + k by omega]; exact hn
  · refine ⟨?_, link_ok again (idF t j) (bumpI_ok t j) f⟩
    dsimp [Site.sh]; rw [Nat.mul_succ, show a.pc + d + (k * j + k) = a.pc + d + k * j + k by omega]; exact hn

theorem jump_view' (s : MachineState) (p : Word) (k : BitVec 21) :
    view (execInstrBr (s.setPC p) (.JAL .x0 k)) = view s :=
  (view_pc ((s.setPC p).setReg .x0 ((s.setPC p).pc+4))
    ((s.setPC p).pc + signExtend21 k)).trans
    ((view_reg (s.setPC p) .x0 ((s.setPC p).pc+4)).trans (view_pc s p))

def OuterRepeats (m m_in : Nat) (a₀ z : Site) (c_in : Nat) (ops : List Act) : Prop :=
  ∀ (b : Ctx) (Q : Nat → Inv),
    (∀ t, t ≤ m → ∀ j, j ≤ m_in → Maps b t j ops (Q ((m_in+1)*t + j)) (Q ((m_in+1)*t + j + 1))) →
    Way b 0 a₀ z ((m+1)*((m_in+1)*c_in) + 2*m + 1) (Q 0) (Q ((m+1)*(m_in+1)))

theorem outerWayJ {a₀ a latch z : Site} {c_in : Nat} {ops : List Act}
    (m m_in : Nat) (r d : Reg) (off : BitVec 21)
    (hpc : a₀.pc = a.pc) (init : link a₀.env a.env id (fun f => fixI 0 (fixT 0 f)) = true)
    (inner : Repeats m m_in a latch c_in ops)
    (len : z.pc = latch.pc + 2) (bound : z.pc ≤ 253610)
    (br : read latch.pc = .BEQ r d 8)
    (btgt : tgt latch.pc (signExtend13 8).toNat = some z.pc)
    (jmp : read (latch.pc + 1) = .JAL .x0 off)
    (jtgt : tgt (latch.pc + 1) (signExtend21 off).toNat = some a.pc)
    (again : link latch.env a.env id (fun f => fixI 0 (bumpT f)) = true)
    (done : link latch.env z.env (fixT m) id = true)
    (test : ∀ t, t ≤ m → ∀ n, Fit latch.env t 0 n → (regs n r = regs n d ↔ t = m)) :
    OuterRepeats m m_in a₀ z c_in ops := by
  intro b Q tr
  intro s hs q pre c' tail
  have ha : Ready a 0 0 s := ⟨hpc ▸ hs.1,
    link_ok init (idF 0 0) (fun f => (fixI_ok 0 0 0 (fixT 0 f)).trans (fixT_ok 0 0 0 f)) hs.2⟩
  let C := (m_in + 1) * c_in
  suffices loop : ∀ rem t, t+rem = m → ∀ v, Ready a t 0 v → ∀ u, Q ((m_in+1)*t) (view v) u →
      Runs b v (((rem+1)*C + 2*rem + 1)+c') u by
    simpa [C, Nat.mul_zero] using loop m 0 (by omega) s ha q pre
  intro rem
  induction rem with
  | zero =>
    intro t eq v hv u pu
    have htm : t = m := by omega
    subst t
    have hC0 : ((0+1)*C + 2*0 + 1)+c' = C+(1+c') := by
      generalize (C : Nat) = K; omega
    rw [hC0]
    have w := inner b m le_rfl (fun j => Q ((m_in+1)*m + j)) (fun j hj => tr m le_rfl j hj)
    apply w v hv u (by simpa using pu) (1+c')
    intro n l hn qn
    have eqr : n.getReg r = n.getReg d :=
      BitVec.eq_of_toNat_eq ((test m le_rfl n hn.2).mpr rfl)
    apply ordinary (direct hn.1 (by omega) br (by simp)) (by simp)
      (n := n.setPC (n.pc + signExtend13 8))
      (by simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,eqr])
    exact tail _ l ⟨pc_branch hn.1 (signExtend13 8) rfl btgt,
      (link_ok done (fixT_ok 0 0 m) (idF 0 0) hn.2).same (fun _ => by simp)⟩
      (by rw [view_pc, show (m + 1) * (m_in + 1) = (m_in + 1) * m + (m_in + 1) by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]]; exact qn)
  | succ rem ih =>
    intro t eq v hv u pu
    have ne : t ≠ m := by omega
    have hCs : ((rem.succ+1)*C + 2*rem.succ + 1)+c' = C+(1+(1+(((rem+1)*C + 2*rem + 1)+c'))) := by
      generalize (C : Nat) = K; rw [Nat.succ_eq_add_one, Nat.succ_mul]; omega
    rw [hCs]
    have w := inner b t (by omega) (fun j => Q ((m_in+1)*t + j)) (fun j hj => tr t (by omega) j hj)
    apply w v hv u (by simpa using pu) _
    intro n l hn qn
    have ner : n.getReg r ≠ n.getReg d := by
      intro e; exact ne ((test t (by omega) n hn.2).mp (congrArg BitVec.toNat e))
    have jpc : At (latch.pc + 1) (n.setPC (n.pc + 4)) := pc_next hn.1 (by omega)
    apply ordinary (direct hn.1 (by omega) br (by simp)) (by simp)
      (n := n.setPC (n.pc + 4))
      (by simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,ner])
    apply ordinary (direct jpc (by omega) jmp (by simp)) (by simp)
      (n := execInstrBr (n.setPC (n.pc + 4)) (.JAL .x0 off)) rfl
    apply ih (t+1) (by omega) (execInstrBr (n.setPC (n.pc + 4)) (.JAL .x0 off))
      ⟨pc_branch jpc (signExtend21 off) rfl jtgt,
      (link_ok again (idF t 0) (fun f => (fixI_ok t 0 0 (bumpT f)).trans (bumpT_ok t 0 f)) hn.2).same
        (fun _ => by simp [execInstrBr,MachineState.setReg])⟩ l
    rw [jump_view', Nat.mul_add, Nat.mul_one]
    exact qn

end C20A
