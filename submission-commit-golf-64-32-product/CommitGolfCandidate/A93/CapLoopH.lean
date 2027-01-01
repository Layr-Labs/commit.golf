import CommitGolfCandidate.G93.CapPaths

/-! # ACC: honest direction of the binary P93 cap loops (loop A 15305: nodes 511..256, loop 5296: nodes 255..128).

Machine level only: every marked slot `k ∈ [128, 512)` ends up holding the graded parent of the final words
of its children (`par`), unmarked slots keep their words. Relating `par` to `gradedHeap93` is separate. -/
namespace A93
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent.C2
open GradedTwoPermutation.Sampling GradedTwoPermutation.Checker
open G93
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

/-- The word of slot `k`. -/
abbrev W (s : MachineState) (k : Nat) : Nat := nw s (addr k) 4

/-- Height-17 parent (narrow graded row, 46-bit word 2). -/
def parL (o : Oracle) (a b : Nat) : Nat := maskW2 (o.compression (BitVec.ofNat 512 (a + 2 ^ 256 * b))).toNat 46
/-- Height-16 parent (17-call hardened chain, 38-bit word 2). -/
def parA (o : Oracle) (a b : Nat) : Nat :=
  maskW2 (o.compression (ck o.compression (273 * 2 ^ 176)
    (BitVec.ofNat 512 (a + 2 ^ 256 * (b + 2 ^ 176 * 17))) 16)).toNat 38
def par (o : Oracle) (k a b : Nat) : Nat := if k < 256 then parL o a b else parA o a b

theorem cin_W (s : MachineState) (k : Nat) (hk : k < 1024) :
    cin s (addr k) = BitVec.ofNat 512 (W s k + 2 ^ 256 * W s (k + 1)) := by
  have h := cin_nw s (addr k) (by unfold addr; omega) (by unfold addr; omega)
  rw [nw_split, show addr k + 32 = addr (k + 1) by unfold addr; ring] at h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← h, Nat.mod_eq_of_lt (cin s _).isLt]

/-- One honest iteration of the loop at 5296. -/
theorem iterH (o : Oracle) {s : MachineState} {n : Nat} (lo : 127 ≤ n) (hn : n < 255)
    (pc : At 5296 s) (regs : CapRegs s (n+1)) (small : Small s) :
    ∃ t L, Reach o s t L ∧ At (if n=127 then 5309 else 5296) t ∧ CapRegs t n ∧ Small t ∧
      (∀ j, j < 512 → flag t j = flag s j) ∧ nw t 4294971392 4 = nw s 4294971392 4 ∧
      (∀ k, k < 1024 → k ≠ n+1 → W t k = W s k) ∧
      W t (n+1) = (if flag s (n+1) = 0 then W s (n+1) else parL o (W s (2*(n+1))) (W s (2*(n+1)+1))) := by
  obtain ⟨u,r,a,g,m⟩ := capBranch o pc regs (by omega)
  by_cases zero : flag s (n+1) = 0
  · rw [ite_eq_left zero] at a
    obtain ⟨t,rt,at',gt,mt⟩ := decrement o a g lo hn
    have eq := mt.trans m
    refine ⟨t,[],r.trans rt,at',gt,?_,?_,nw_of_mem eq _ _,fun k _ _ => nw_of_mem eq _ _,
      by rw [if_pos zero]; exact nw_of_mem eq _ _⟩
    · intro k hk0 hk
      rw [nw_of_mem eq];exact small k hk0 hk
    · intro j _
      unfold flag C19B.mb MachineState.getByte MachineState.getMem
      rw [eq]
  rw [ite_eq_right zero] at a
  obtain ⟨v,rv,av,gv,val,M⟩ := write_row o a g (by omega)
  obtain ⟨t,rt,at',gt,mt⟩ := decrement o av gv lo hn
  let j := n+1
  have frame (b : Nat) (al : b%8=0) (hi : b+8 ≤ W64)
      (far : b+8 ≤ addr j ∨ addr j+32 ≤ b) : t.getMem (bv b) = s.getMem (bv b) := by
    exact (show t.getMem (bv b) = v.getMem (bv b) from congrFun mt _).trans
      ((M b al hi far).trans (congrFun m _))
  have same (k : Nat) (hk : k < 1024) (ne : k ≠ j) :
      nw t (addr k) 4 = nw s (addr k) 4 := by
    apply nw_congr
    intro q hq
    apply frame <;> first | omega | unfold addr;omega
  have out : nw t (addr j) 4 = maskW2 (o.compression (cin s (addr (2*j)))).toNat 46 := by
    rw [nw_of_mem mt,val,cin_of_mem m]
  refine ⟨t,_,(r.trans rv).trans rt,at',gt,?_,?_,?_,fun k hk ne => same k hk ne,?_⟩
  · intro k hk0 hk
    by_cases eq : k=j
    · rw [eq,out]
      exact w2Bound_maskW2 _ 46 (by decide)
    · rw [same k hk eq];exact small k hk0 hk
  · intro k hk
    exact byte_move (by omega) (frame _ (by omega) (by omega) (by unfold addr;omega))
  · apply nw_congr
    intro q hq
    apply frame <;> first | omega | unfold addr;omega
  · rw [if_neg zero]
    show nw t (addr j) 4 = _
    rw [out, cin_W s _ (by omega)]
    rfl

/-- One honest iteration of loop A at 15305. -/
theorem iterHA (o : Oracle) {s : MachineState} {n : Nat} (lo : 255 ≤ n) (hn : n < 511)
    (pc : At 15305 s) (regs : CapRegs s (n+1)) (small : Small s) (pad : PadOK s) :
    ∃ t L, Reach o s t L ∧ At (if n=255 then 5296 else 15305) t ∧ CapRegs t n ∧ PadOK t ∧ Small t ∧
      (∀ j, j < 512 → flag t j = flag s j) ∧ nw t 4294971392 4 = nw s 4294971392 4 ∧
      (∀ k, k < 1024 → k ≠ n+1 → W t k = W s k) ∧
      W t (n+1) = (if flag s (n+1) = 0 then W s (n+1) else parA o (W s (2*(n+1))) (W s (2*(n+1)+1))) := by
  obtain ⟨u,r,a,g,m⟩ := capBranchA o pc regs (by omega)
  have upad : PadOK u :=
    ⟨by rw [show u.getMem (bv 160) = s.getMem (bv 160) from congrFun m _]; exact pad.1,
     by rw [show u.getMem (bv 168) = s.getMem (bv 168) from congrFun m _]; exact pad.2.1,
     by rw [show u.getMem (bv 176) = s.getMem (bv 176) from congrFun m _]; exact pad.2.2.1,
     by rw [show u.getMem (bv 184) = s.getMem (bv 184) from congrFun m _]; exact pad.2.2.2⟩
  by_cases zero : flag s (n+1) = 0
  · rw [ite_eq_left zero] at a
    obtain ⟨t,rt,at',gt,mt⟩ := decrementA o a g lo hn
    have eq := mt.trans m
    have tpad : PadOK t :=
      ⟨by rw [show t.getMem (bv 160) = s.getMem (bv 160) from congrFun eq _]; exact pad.1,
       by rw [show t.getMem (bv 168) = s.getMem (bv 168) from congrFun eq _]; exact pad.2.1,
       by rw [show t.getMem (bv 176) = s.getMem (bv 176) from congrFun eq _]; exact pad.2.2.1,
       by rw [show t.getMem (bv 184) = s.getMem (bv 184) from congrFun eq _]; exact pad.2.2.2⟩
    refine ⟨t,[],r.trans rt,at',gt,tpad,?_,?_,nw_of_mem eq _ _,fun k _ _ => nw_of_mem eq _ _,
      by rw [if_pos zero]; exact nw_of_mem eq _ _⟩
    · intro k hk0 hk
      rw [nw_of_mem eq];exact small k hk0 hk
    · intro j _
      unfold flag C19B.mb MachineState.getByte MachineState.getMem
      rw [eq]
  rw [ite_eq_right zero] at a
  let j := n+1
  have hY : w2Bound (nw u (addr (2*j+1)) 4) 46 := by
    rw [nw_of_mem m]; exact small (2*j+1) (by unfold j; omega) (by unfold j; omega)
  obtain ⟨K,v,L,hK,rv,hL,av,gv,vpad,val,M⟩ := capWriteA o a g (by omega) (by omega) upad hY
  obtain ⟨t,rt,at',gt,mt⟩ := decrementA o av gv lo hn
  have tpad : PadOK t :=
    ⟨by rw [show t.getMem (bv 160) = v.getMem (bv 160) from congrFun mt _]; exact vpad.1,
     by rw [show t.getMem (bv 168) = v.getMem (bv 168) from congrFun mt _]; exact vpad.2.1,
     by rw [show t.getMem (bv 176) = v.getMem (bv 176) from congrFun mt _]; exact vpad.2.2.1,
     by rw [show t.getMem (bv 184) = v.getMem (bv 184) from congrFun mt _]; exact vpad.2.2.2⟩
  have frame (b : Nat) (al : b%8=0) (hi : b+8 ≤ W64) (age : 192 ≤ b)
      (far : b+8 ≤ addr j ∨ addr j+32 ≤ b) : t.getMem (bv b) = s.getMem (bv b) := by
    exact (show t.getMem (bv b) = v.getMem (bv b) from congrFun mt _).trans
      ((M b al hi age far).trans (congrFun m _))
  have same (k : Nat) (hk : k < 1024) (ne : k ≠ j) :
      nw t (addr k) 4 = nw s (addr k) 4 := by
    apply nw_congr
    intro q hq
    apply frame <;> first | omega | unfold addr;omega
  have out : nw t (addr j) 4 = maskW2 (o.compression (ck o.compression (273 * 2^176) K 16)).toNat 38 := by
    rw [nw_of_mem mt, val]
  have hKs : K = BitVec.ofNat 512 (nw s (addr (2*j)) 4 + 2^256 * (nw s (addr (2*j+1)) 4 + 2^176 * 17)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, ← nw_of_mem m, ← nw_of_mem m (addr (2*j+1)), ← hK, Nat.mod_eq_of_lt K.isLt]
  refine ⟨t,[] ++ L ++ [],by simpa using (r.trans rv).trans rt,at',gt,tpad,?_,?_,?_,fun k hk ne => same k hk ne,?_⟩
  · intro k hk0 hk
    by_cases eq : k=j
    · rw [eq, out]
      exact w2Bound_mono (w2Bound_maskW2 _ 38 (by decide)) (by decide)
    · rw [same k hk eq]; exact small k hk0 hk
  · intro k hk
    exact byte_move (by omega) (frame _ (by omega) (by omega) (by omega) (by unfold addr;omega))
  · apply nw_congr
    intro q hq
    apply frame <;> first | omega | unfold addr;omega
  · rw [if_neg zero]
    show nw t (addr j) 4 = _
    rw [out, hKs]
    rfl

/-! ### The whole descending loop -/

/-- Honest loop invariant after processing every slot above `n` (from the loop-A entry state `s`). -/
structure CH (o : Oracle) (s t : MachineState) (n : Nat) : Prop where
  small : Small t
  flags : ∀ j, j < 512 → flag t j = flag s j
  root : nw t 4294971392 4 = nw s 4294971392 4
  keep : ∀ k, k < 1024 → (k ≤ n ∨ 512 ≤ k) → W t k = W s k
  vals : ∀ k, n < k → k < 512 →
    W t k = (if flag s k = 0 then W s k else par o k (W t (2*k)) (W t (2*k+1)))

theorem ch_step {o : Oracle} {s u t : MachineState} {n : Nat} (lo : 127 ≤ n) (hn : n < 511)
    (h : CH o s u (n+1))
    (sm : Small t) (fl : ∀ j, j < 512 → flag t j = flag u j)
    (rt : nw t 4294971392 4 = nw u 4294971392 4)
    (kp : ∀ k, k < 1024 → k ≠ n+1 → W t k = W u k)
    (v : W t (n+1) = (if flag u (n+1) = 0 then W u (n+1) else par o (n+1) (W u (2*(n+1))) (W u (2*(n+1)+1)))) :
    CH o s t n := by
  refine ⟨sm, fun j hj => (fl j hj).trans (h.flags j hj), rt.trans h.root, ?_, ?_⟩
  · intro k hk hk'
    rw [kp k hk (by omega)]
    exact h.keep k hk (by omega)
  · intro k lt hk
    by_cases e : k = n + 1
    · subst e
      rw [v, h.flags _ hk, h.keep _ (by omega) (Or.inl le_rfl), kp _ (by omega) (by omega),
        kp _ (by omega) (by omega)]
    · rw [kp k (by omega) e, h.vals k (by omega) hk, kp _ (by omega) (by omega), kp _ (by omega) (by omega)]

theorem loop_h (o : Oracle) {s : MachineState} :
    ∀ m n (t : MachineState), m = n - 127 → 127 ≤ n → n ≤ 255 →
      At (if n=127 then 5309 else 5296) t → CapRegs t n → CH o s t n →
      ∃ t' L, Reach o t t' L ∧ At 5309 t' ∧ CapRegs t' 127 ∧ CH o s t' 127 := by
  intro m
  induction m with
  | zero =>
    intro n t e lo hi pc g h
    have hn : n = 127 := by omega
    subst hn
    rw [if_pos rfl] at pc
    exact ⟨t, [], .refl _, pc, g, h⟩
  | succ m ih =>
    intro n t e lo hi pc g h
    have hn : n ≠ 127 := by omega
    rw [if_neg hn] at pc
    have gn : CapRegs t ((n - 1) + 1) := by rwa [show n - 1 + 1 = n by omega]
    obtain ⟨u, A, ru, pu, gu, su, fu, rtu, ku, vu⟩ := iterH o (by omega) (by omega) pc gn h.small
    have hn1 : CH o s t (n - 1 + 1) := by rwa [show n - 1 + 1 = n by omega]
    have hu : CH o s u (n - 1) := ch_step (by omega) (by omega) hn1 su fu rtu ku
      (by rw [vu, par, if_pos (show n - 1 + 1 < 256 by omega)])
    obtain ⟨t', B, rt', pt', gt', ht'⟩ := ih (n - 1) u (by omega) (by omega) (by omega) pu gu hu
    exact ⟨t', _, ru.trans rt', pt', gt', ht'⟩

theorem loop_hA (o : Oracle) {s : MachineState} :
    ∀ m n (t : MachineState), m = n - 255 → 255 ≤ n → n ≤ 511 →
      At (if n=255 then 5296 else 15305) t → CapRegs t n → PadOK t → CH o s t n →
      ∃ t' L, Reach o t t' L ∧ At 5309 t' ∧ CapRegs t' 127 ∧ CH o s t' 127 := by
  intro m
  induction m with
  | zero =>
    intro n t e lo hi pc g _ h
    have hn : n = 255 := by omega
    subst hn
    rw [if_pos rfl] at pc
    exact loop_h o (255 - 127) 255 t rfl (by decide) le_rfl (by rw [if_neg (by decide)]; exact pc) g h
  | succ m ih =>
    intro n t e lo hi pc g pad h
    have hn : n ≠ 255 := by omega
    rw [if_neg hn] at pc
    have gn : CapRegs t ((n - 1) + 1) := by rwa [show n - 1 + 1 = n by omega]
    obtain ⟨u, A, ru, pu, gu, padu, su, fu, rtu, ku, vu⟩ := iterHA o (by omega) (by omega) pc gn h.small pad
    have hn1 : CH o s t (n - 1 + 1) := by rwa [show n - 1 + 1 = n by omega]
    have hu : CH o s u (n - 1) := ch_step (by omega) (by omega) hn1 su fu rtu ku
      (by rw [vu, par, if_neg (show ¬ (n - 1 + 1 < 256) by omega)])
    obtain ⟨t', B, rt', pt', gt', ht'⟩ := ih (n - 1) u (by omega) (by omega) (by omega) pu gu padu hu
    exact ⟨t', _, ru.trans rt', pt', gt', ht'⟩

/-- **Honest binary cap**: from the loop-A entry (pc 15305, cursor 511) the checker reaches the
permutation stage (pc 5309) with every marked slot of `[128, 512)` holding `par` of its children. -/
theorem cap_binary_h (o : Oracle) {s : MachineState} (pc : At 15305 s) (g : CapRegs s 511)
    (small : Small s) (pad : PadOK s) :
    ∃ t L, Reach o s t L ∧ At 5309 t ∧ CapRegs t 127 ∧ CH o s t 127 :=
  loop_hA o (511 - 255) 511 s rfl (by decide) le_rfl (by rw [if_neg (by decide)]; exact pc) g pad
    ⟨small, fun _ _ => rfl, rfl, fun _ _ _ => rfl, fun k lt hk => absurd hk (by omega)⟩

end A93
