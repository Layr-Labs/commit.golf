import CommitGolfCandidate.C19B.Paths

/-! Chunked straight-line certificates for the resource side: a `claims` check can be
split at any word boundary through an intermediate abstract environment. -/
namespace C19B.Prover
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false

def SegC (x y e k : Nat) (a b : Env) (c q : Nat) : Prop :=
  ∀ (t i p c' q' : Nat) (s : MachineState), t ≤ x → i ≤ y → At p s → p+k ≤ 252676 →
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
    (len : b.pc = a.pc+k*(m+1)) (bound : b.pc ≤ 252676) (period : Periodic a.pc k m)
    (ok : SegC x m a.pc k a.env out c q)
    (again : link out a.env id bumpI = true)
    (done : link out b.env (fixI m) id = true) :
    Path x a b ((m+1)*c) ((m+1)*q) := by
  apply repeatPath m k
  intro t ht j hj s hp fit c' q' tail
  have le : a.pc+k*j+k ≤ 252676 := by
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


def Site.sh (d : Nat) (a : Site) : Site := ⟨a.pc + d, a.env⟩

theorem plainSh {x d : Nat} {a b : Site} {c q : Nat} (k : Nat) (len : b.pc = a.pc+k)
    (bound : b.pc+d ≤ 252676) (same : ∀ j, j < k → read (a.pc+d+j) = read (a.pc+j))
    (ok : claims x 0 a.pc k a.env b.env c q = true) : Path x (a.sh d) (b.sh d) c q := by
  intro t ht s hs c' q' tail
  exact linear (e := a.pc) ht le_rfl hs.1 (by dsimp [Site.sh]; omega) same hs.2 ok
    (fun n hn f => tail n ⟨by dsimp [Site.sh]; rw [len, show a.pc+k+d = a.pc+d+k by omega]; exact hn, f⟩)

theorem enterSh {x d : Nat} {a b : Site} {c q : Nat} (k : Nat) (out : Env)
    (len : b.pc = a.pc+k) (bound : b.pc+d ≤ 252676)
    (same : ∀ j, j < k → read (a.pc+d+j) = read (a.pc+j))
    (ok : claims x 0 a.pc k a.env out c q = true)
    (init : link out b.env id (fixI 0) = true) : Path x (a.sh d) (b.sh d) c q := by
  intro t ht s hs c' q' tail
  apply linear (e := a.pc) ht le_rfl hs.1 (by dsimp [Site.sh]; omega) same hs.2 ok
  intro n hn f
  exact tail n ⟨by dsimp [Site.sh]; rw [len, show a.pc+k+d = a.pc+d+k by omega]; exact hn, link_ok init (idF t 0) (fixI_ok t 0 0) f⟩

theorem unrollSh {x d : Nat} {a b : Site} {c q : Nat}
    (m k : Nat) (out : Env)
    (len : b.pc = a.pc+k*(m+1)) (bound : b.pc+d ≤ 252676)
    (same : ∀ j, j < k*(m+1) → read (a.pc+d+j) = read (a.pc+j))
    (period : Periodic a.pc k m)
    (ok : claims x m a.pc k a.env out c q = true)
    (again : link out a.env id bumpI = true)
    (done : link out b.env (fixI m) id = true) :
    Path x (a.sh d) (b.sh d) ((m+1)*c) ((m+1)*q) := by
  apply repeatPath m k
  intro t ht j hj s hp fit c' q' tail
  have le : a.pc+d+k*j+k ≤ 252676 := by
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
  apply linear (e := a.pc) ht hj hp le sm fit ok
  intro n hn f
  apply tail n
  split
  · rename_i eq; subst j
    refine ⟨?_, link_ok done (fixI_ok t 0 m) (idF t 0) f⟩
    dsimp [Site.sh]; rw [len, Nat.mul_succ, show a.pc + (k * m + k) + d = a.pc + d + k * m + k by omega]; exact hn
  · refine ⟨?_, link_ok again (idF t j) (bumpI_ok t j) f⟩
    dsimp [Site.sh]; rw [Nat.mul_succ, show a.pc + d + (k * j + k) = a.pc + d + k * j + k by omega]; exact hn

theorem unrollSSh {x d : Nat} {a b : Site} {c q : Nat}
    (m k : Nat) (out : Env)
    (len : b.pc = a.pc+k*(m+1)) (bound : b.pc+d ≤ 252676)
    (same : ∀ j, j < k*(m+1) → read (a.pc+d+j) = read (a.pc+j))
    (period : Periodic a.pc k m)
    (ok : SegC x m a.pc k a.env out c q)
    (again : link out a.env id bumpI = true)
    (done : link out b.env (fixI m) id = true) :
    Path x (a.sh d) (b.sh d) ((m+1)*c) ((m+1)*q) := by
  apply repeatPath m k
  intro t ht j hj s hp fit c' q' tail
  have le : a.pc+d+k*j+k ≤ 252676 := by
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
  apply ok t j _ _ _ s ht hj hp le sm fit
  intro n hn f
  apply tail n
  split
  · rename_i eq; subst j
    refine ⟨?_, link_ok done (fixI_ok t 0 m) (idF t 0) f⟩
    dsimp [Site.sh]; rw [len, Nat.mul_succ, show a.pc + (k * m + k) + d = a.pc + d + k * m + k by omega]; exact hn
  · refine ⟨?_, link_ok again (idF t j) (bumpI_ok t j) f⟩
    dsimp [Site.sh]; rw [Nat.mul_succ, show a.pc + d + (k * j + k) = a.pc + d + k * j + k by omega]; exact hn

theorem outerJ {a₀ a latch b : Site} {C Q : Nat}
    (m : Nat) (r d : Reg) (off : BitVec 21)
    (hpc : a₀.pc = a.pc) (init : link a₀.env a.env id (fun f => fixI 0 (fixT 0 f)) = true)
    (inner : Path m a latch C Q)
    (len : b.pc = latch.pc + 2) (bound : b.pc ≤ 252676)
    (br : read latch.pc = .BEQ r d 8)
    (btgt : tgt latch.pc (signExtend13 8).toNat = some b.pc)
    (jmp : read (latch.pc + 1) = .JAL .x0 off)
    (jtgt : tgt (latch.pc + 1) (signExtend21 off).toNat = some a.pc)
    (again : link latch.env a.env id (fun f => fixI 0 (bumpT f)) = true)
    (done : link latch.env b.env (fixT m) id = true)
    (test : ∀ t, t ≤ m → ∀ n, Fit latch.env t 0 n → (regs n r = regs n d ↔ t = m)) :
    Path 0 a₀ b ((m+1)*C + 2*m + 1) ((m+1)*Q) := by
  intro t0 ht0 s hs c' q' tail
  obtain rfl : t0 = 0 := by omega
  have ha : Ready a 0 0 s := ⟨hpc ▸ hs.1,
    link_ok init (idF 0 0) (fun f => (fixI_ok 0 0 0 (fixT 0 f)).trans (fixT_ok 0 0 0 f)) hs.2⟩
  suffices loop : ∀ rem t, t+rem = m → ∀ v, Ready a t 0 v →
      Good v (((rem+1)*C + 2*rem + 1)+c') ((rem+1)*Q + q') by
    simpa [Nat.zero_add] using loop m 0 (by omega) s ha
  intro rem
  induction rem with
  | zero =>
    intro t eq v hv
    have htm : t = m := by omega
    subst t
    rw [show ((0+1)*C + 2*0 + 1)+c' = C+(1+c') by omega,
        show (0+1)*Q + q' = Q+q' by omega]
    apply inner m le_rfl v hv (1+c') q'
    intro n hn
    have eqr : n.getReg r = n.getReg d :=
      BitVec.eq_of_toNat_eq ((test m le_rfl n hn.2).mpr rfl)
    apply basic (direct hn.1 (by omega) br (by simp)) (by simp) rfl
      (n := n.setPC (n.pc + signExtend13 8))
      (by simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,eqr])
    exact tail _ ⟨pc_branch hn.1 (signExtend13 8) rfl btgt,
      (link_ok done (fixT_ok 0 0 m) (idF 0 0) hn.2).same (fun _ => by simp)⟩
  | succ rem ih =>
    intro t eq v hv
    have ne : t ≠ m := by omega
    have hC : ((rem.succ+1)*C + 2*rem.succ + 1)+c' = C+(1+(1+(((rem+1)*C + 2*rem + 1)+c'))) := by
      rw [Nat.succ_eq_add_one, Nat.succ_mul]; omega
    have hQ : (rem.succ+1)*Q + q' = Q+((rem+1)*Q + q') := by
      rw [Nat.succ_eq_add_one, Nat.succ_mul]; omega
    rw [hC, hQ]
    apply inner t (by omega) v hv _ _
    intro n hn
    have ner : n.getReg r ≠ n.getReg d := by
      intro e; exact ne ((test t (by omega) n hn.2).mp (congrArg BitVec.toNat e))
    have jpc : At (latch.pc + 1) (n.setPC (n.pc + 4)) := pc_next hn.1 (by omega)
    apply basic (direct hn.1 (by omega) br (by simp)) (by simp) rfl
      (n := n.setPC (n.pc + 4))
      (by simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,ner])
    apply basic (direct jpc (by omega) jmp (by simp)) (by simp) rfl
      (n := execInstrBr (n.setPC (n.pc + 4)) (.JAL .x0 off)) rfl
    exact ih (t+1) (by omega) _ ⟨pc_branch jpc (signExtend21 off) rfl jtgt,
      (link_ok again (idF t 0) (fun f => (fixI_ok t 0 0 (bumpT f)).trans (bumpT_ok t 0 f)) hn.2).same
        (fun _ => by simp [execInstrBr,MachineState.setReg])⟩

end C19B.Prover
