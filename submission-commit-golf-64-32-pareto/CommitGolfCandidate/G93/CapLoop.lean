import CommitGolfCandidate.G93.CapDec
set_option linter.deprecated false
namespace G93
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent.C2
open GradedTwoPermutation.Sampling GradedTwoPermutation.Checker
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

-- ===== from C20G/Iteration.lean =====



/-- A loop iteration preserves all other slots, all flags and the commitment.
A nonzero flag gives the parent link for either child. -/
structure Effect (s t : MachineState) (n : Nat) (L : List PublicRow) : Prop where
  small : Small t
  flags : ∀ j, j < 512 → flag t j = flag s j
  root : nw t 4294971392 4 = nw s 4294971392 4
  keep : ∀ k, k < 1024 → n < k → value t k = value s k
  link : flag s n ≠ 0 → ∀ k h, k/2=n → (if n < 256 then 16 ≤ h else h = 15) →
    T.Rows.GradedStep L k h (value t k) (value t n)

theorem iteration (o : Oracle) {s : MachineState} {n : Nat} (lo : 127 ≤ n) (hn : n < 255)
    (pc : At 5296 s) (regs : CapRegs s (n+1)) (small : Small s) :
    ∃ t L, Reach o s t L ∧ At (if n=127 then 5309 else 5296) t ∧
      CapRegs t n ∧ Effect s t (n+1) L := by
  obtain ⟨u,r,a,g,m⟩ := capBranch o pc regs (by omega)
  by_cases zero : flag s (n+1) = 0
  · rw [ite_eq_left zero] at a
    obtain ⟨t,rt,at',gt,mt⟩ := decrement o a g lo hn
    have eq := mt.trans m
    refine ⟨t,[],r.trans rt,at',gt,?_,?_,nw_of_mem eq _ _,?_,fun nz => False.elim (nz zero)⟩
    · intro k hk0 hk
      rw [nw_of_mem eq];exact small k hk0 hk
    · intro j _
      unfold flag C19B.mb MachineState.getByte MachineState.getMem
      rw [eq]
    · intro k _ _
      unfold value;rw [nw_of_mem eq]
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
  have roweq : row o u j = row o s j := by unfold row;rw [cin_of_mem m]
  have run : Reach o s t [row o s j] := by rw [← roweq];exact (r.trans rv).trans rt
  refine ⟨t,_,run,at',gt,?_,?_,?_,?_,?_⟩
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
  · intro k hk lt
    unfold value;rw [same k hk (by unfold j;omega)]
  · intro _ k h par lo
    have lo' : 16 ≤ h := by rw [ite_eq_left (by omega)] at lo; exact lo
    have e : value t k = value s k := by
      unfold value;rw [same k (by omega) (by unfold j;omega)]
    rw [e]
    exact row_step (o := o) small (by omega) (by omega) par lo' (by simp [j]) out

theorem iterationA (o : Oracle) {s : MachineState} {n : Nat} (lo : 255 ≤ n) (hn : n < 511)
    (pc : At 15305 s) (regs : CapRegs s (n+1)) (small : Small s) (pad : PadOK s) :
    ∃ t L, Reach o s t L ∧ At (if n=255 then 5296 else 15305) t ∧
      CapRegs t n ∧ PadOK t ∧ Effect s t (n+1) L := by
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
    refine ⟨t,[],r.trans rt,at',gt,tpad,?_,?_,nw_of_mem eq _ _,?_,fun nz => False.elim (nz zero)⟩
    · intro k hk0 hk
      rw [nw_of_mem eq];exact small k hk0 hk
    · intro j _
      unfold flag C19B.mb MachineState.getByte MachineState.getMem
      rw [eq]
    · intro k _ _
      unfold value;rw [nw_of_mem eq]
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
  have hKs : K.toNat = nw s (addr (2*j)) 4 + 2^256 * (nw s (addr (2*j+1)) 4 + 2^176 * 17) := by
    rw [hK, nw_of_mem m, nw_of_mem m]
  refine ⟨t,[] ++ L ++ [],by simpa using (r.trans rv).trans rt,at',gt,tpad,?_,?_,?_,?_,?_⟩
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
  · intro k hk lt
    unfold value; rw [same k hk (by unfold j; omega)]
  · intro _ k h par hh
    have h15 : h = 15 := by rw [ite_eq_right (by omega)] at hh; exact hh
    subst h15
    have e : value t k = value s k := by
      unfold value; rw [same k (by omega) (by unfold j; omega)]
    rw [e]
    exact row_step_A (o := o) small (by omega) (by omega) par hKs (by simpa using hL) out


end G93
