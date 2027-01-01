import CommitGolfCandidate.A93.Rows

/-! # ACC: honest direction of the P93 permutation cap stage (pc 5309–7098).

The soundness lemmas of `G93` (CHECK) run the stage forward; here they are re-used for the honest direction:
`reach_perm_row` turns every recorded permutation row into the oracle's forward permutation, and the
flag-guarded blocks additionally export that an unmarked node keeps its (frontier) value. -/
namespace A93
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent.C2
open GradedTwoPermutation.Sampling GradedTwoPermutation.Checker
open GradedParent.P93 (capWindow capChild capNode)
open G93
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

theorem capNode_top (o : Oracle) (lv : Nat) (cs : List (BitVec 256)) :
    capNode o.permutation lv cs = C18.capTop (o.permutation (capWindow lv cs)) := rfl

theorem value_of_mem {s t : MachineState} (h : ∀ c, t.getMem c = s.getMem c) (k : Nat) :
    value t k = value s k := by
  unfold value; rw [nw_of_mem (funext h)]

/-- `tblock_run` with the honest value of node `32 + j`. -/
theorem tblock_runH (o : Oracle) {s : MachineState} {j : Nat} (hj : j ≤ 20)
    (pc : At (5316 + 65 * j) s)
    (r14 : s.getReg .x14 = bv (addr (128 + 6 * j))) (r9 : s.getReg .x9 = bv 16384)
    (r5 : s.getReg .x5 = 0) (r11 : s.getReg .x11 = 200) (r13 : s.getReg .x13 = 1) :
    ∃ t L, Reach o s t L ∧ At (5316 + 65 * (j + 1)) t ∧ t.getReg .x14 = bv (addr (128 + 6 * (j + 1))) ∧
      (∀ r, r ≠ .x1 → r ≠ .x10 → r ≠ .x12 → r ≠ .x14 → t.getReg r = s.getReg r) ∧
      Frame s t (addr (32 + j)) (addr (32 + j) + 32) ∧
      value t (32 + j) = (if flag s (32 + j) = 0 then value s (32 + j)
        else capNode o.permutation 1 (tcs s j)) := by
  have hd : covers (5316 + 65 * j) ([Instr.LBU .x1 .x0 (BitVec.ofNat 12 (1056 + j))] ++
      [Instr.BEQ .x1 .x0 (BitVec.ofNat 13 (4 * 63))]) = true := t_head j hj
  obtain ⟨c1, c2⟩ := (covers_append _ _ _).mp hd
  have op2 : instr (5316 + 65 * j + 1) = some (.BEQ .x1 .x0 (BitVec.ofNat 13 (4 * 63))) := (covers_at c2).1
  have tl : covers (5316 + 65 * j + 64) [.ADDI .x14 .x14 192] = true := by
    have := t_tail j (by omega); rwa [if_neg (by omega), Nat.sub_zero] at this
  let l := [Instr.LBU .x1 .x0 (BitVec.ofNat 12 (1056 + j))]
  have e1 := se12 (1056 + j) (by omega)
  have s0 : s.getReg .x0 = bv 0 := rfl
  obtain ⟨r1, a1⟩ := straight (o := o) pc c1 (by sym [l, e1, s0])
  obtain ⟨u, hu⟩ : ∃ u, u = seq s l := ⟨_, rfl⟩
  rw [← hu] at r1 a1
  have ux1 : u.getReg .x1 = (flag s (32 + j)).zeroExtend 64 := by
    rw [hu]; unfold flag C19B.mb; rw [show 1024 + (32 + j) = 1056 + j by omega]; sym [l, e1, s0]; rw [Nat.zero_add]
  have ug : ∀ q, q ≠ .x1 → u.getReg q = s.getReg q := by
    intro q h; have h' := Ne.symm h; rw [hu]; sym [l, h, h']
  have um : ∀ c, u.getMem c = s.getMem c := fun c => by rw [hu]; rfl
  obtain ⟨v, rv, av, gv, mv, _⟩ := beq_to (o := o) 63 (show At (5316 + 65 * j + 1) u from a1) op2
    (by decide) (by decide) (by omega)
  have hA : addr (128 + 6 * (j + 1)) = addr (128 + 6 * j) + 192 := by unfold addr; ring
  by_cases z : flag s (32 + j) = 0
  · rw [ite_eq_left (show u.getReg .x1 = u.getReg .x0 by rw [ux1, z]; rfl)] at av
    obtain ⟨t, rt, at', t14, gt, mt⟩ := tail14_run (o := o) (A := addr (128 + 6 * j))
      (show At (5316 + 65 * j + 64) v by rw [show 5316 + 65 * j + 64 = 5316 + 65 * j + 1 + 63 by ring]; exact av) tl
      (by rw [gv, ug _ (by decide)]; exact r14) (by unfold addr; omega)
    have tm : ∀ c, t.getMem c = s.getMem c := fun c => by rw [mt, mv, um]
    refine ⟨t, [], r1.trans (rv.trans rt), by rw [show 5316 + 65 * (j + 1) = 5316 + 65 * j + 64 + 1 by ring]; exact at',
      by rw [hA]; exact t14, ?_, fun c _ _ _ _ => tm _, ?_⟩
    · intro q h1 _ _ h14; rw [gt q h14, gv, ug q h1]
    · rw [if_pos z]; exact value_of_mem tm _
  · rw [ite_eq_right (show u.getReg .x1 ≠ u.getReg .x0 by rw [ux1]; exact zext_ne z)] at av
    obtain ⟨w, L, rw', aw, gw, mw, hw⟩ := tbody_run o hj (show At (5316 + 65 * j + 2) v from av)
      (by rw [gv, ug _ (by decide)]; exact r14) (by rw [gv, ug _ (by decide)]; exact r9)
      (by rw [gv, ug _ (by decide)]; exact r5) (by rw [gv, ug _ (by decide)]; exact r11)
      (by rw [gv, ug _ (by decide)]; exact r13)
    obtain ⟨t, rt, at', t14, gt, mt⟩ := tail14_run (o := o) (A := addr (128 + 6 * j)) aw tl
      (by rw [gw _ (by decide) (by decide) (by decide), gv, ug _ (by decide)]; exact r14) (by unfold addr; omega)
    have tcs_eq : tcs v j = tcs s j := by
      unfold tcs value; congr 1; funext k; rw [nw_of_mem (show v.mem = s.mem from funext fun c => (mv c).trans (um c))]
    refine ⟨t, [] ++ L ++ [], by simpa using r1.trans (rv.trans (rw'.trans rt)),
      by rw [show 5316 + 65 * (j + 1) = 5316 + 65 * j + 64 + 1 by ring]; exact at',
      by rw [hA]; exact t14, ?_, ?_, ?_⟩
    · intro q h1 h10 h12 h14; rw [gt q h14, gw q h1 h10 h12, gv, ug q h1]
    · intro c al hc lo far; rw [mt, mw c al hc lo far, mv, um]
    · obtain ⟨y, hy, hv⟩ := hw
      have ey := reach_perm_row rw' hy
      rw [if_neg z, capNode_top, ← tcs_eq, ← ey, value_of_mem mt]
      exact hv

/-- `lblock_run` with the honest value of node `D`. -/
theorem lblock_runH (o : Oracle) {s : MachineState} {p F : Nat} {ra : Reg} {A off0 nc level D N0 : Nat}
    (hnc : nc ≤ 5) (hl : 1 ≤ level ∧ level ≤ 3) (pc : At p s) (hF : F < 1024) (hq : p + (4 * nc + 40) < 15367)
    (head : covers p [.LBU .x1 .x0 (BitVec.ofNat 12 (1024 + F)), .BEQ .x1 .x0 (BitVec.ofNat 13 (4 * (4 * nc + 39)))] = true)
    (code : covers (p + 2) (lBody ra off0 nc (2 ^ (level - 1)) D) = true)
    (n1 : ra ≠ .x1) (rA : s.getReg ra = bv A) (hsrc : A + off0 = addr N0) (alA : A % 8 = 0) (al0 : off0 % 8 = 0)
    (mA : A + 2048 ≤ 68719476736) (ho : off0 + 160 ≤ 2048) (lo : 456 ≤ addr N0) (hN : N0 + 5 ≤ 1024)
    (hD : D < 60) (r9 : s.getReg .x9 = bv 16384) (r5 : s.getReg .x5 = 0) (r11 : s.getReg .x11 = 200)
    (r13 : s.getReg .x13 = 1) :
    ∃ t L, Reach o s t L ∧ At (p + (4 * nc + 40)) t ∧
      (∀ r, r ≠ .x1 → r ≠ .x10 → r ≠ .x12 → t.getReg r = s.getReg r) ∧
      Frame s t (addr D) (addr D + 32) ∧
      value t D = (if flag s F = 0 then value s D else capNode o.permutation level (lcs s N0 nc)) := by
  have hd : covers p ([Instr.LBU .x1 .x0 (BitVec.ofNat 12 (1024 + F))] ++
      [Instr.BEQ .x1 .x0 (BitVec.ofNat 13 (4 * (4 * nc + 39)))]) = true := head
  obtain ⟨c1, c2⟩ := (covers_append _ _ _).mp hd
  have op2 : instr (p + 1) = some (.BEQ .x1 .x0 (BitVec.ofNat 13 (4 * (4 * nc + 39)))) := (covers_at c2).1
  let l := [Instr.LBU .x1 .x0 (BitVec.ofNat 12 (1024 + F))]
  have e1 := se12 (1024 + F) (by omega)
  have s0 : s.getReg .x0 = bv 0 := rfl
  obtain ⟨r1, a1⟩ := straight (o := o) pc c1 (by sym [l, e1, s0])
  obtain ⟨u, hu⟩ : ∃ u, u = seq s l := ⟨_, rfl⟩
  rw [← hu] at r1 a1
  have ux1 : u.getReg .x1 = (flag s F).zeroExtend 64 := by
    rw [hu]; unfold flag C19B.mb; sym [l, e1, s0]; rw [Nat.zero_add]
  have ug : ∀ q, q ≠ .x1 → u.getReg q = s.getReg q := by
    intro q h; have h' := Ne.symm h; rw [hu]; sym [l, h, h']
  have um : ∀ c, u.getMem c = s.getMem c := fun c => by rw [hu]; rfl
  obtain ⟨v, rv, av, gv, mv, _⟩ := beq_to (o := o) (4 * nc + 39) (show At (p + 1) u from a1) op2
    (by omega) (by omega) (by omega)
  by_cases z : flag s F = 0
  · rw [ite_eq_left (show u.getReg .x1 = u.getReg .x0 by rw [ux1, z]; rfl)] at av
    have vm : ∀ c, v.getMem c = s.getMem c := fun c => by rw [mv, um]
    refine ⟨v, [], r1.trans rv, by rw [show p + (4 * nc + 40) = p + 1 + (4 * nc + 39) by ring]; exact av,
      ?_, fun c _ _ _ _ => vm _, by rw [if_pos z]; exact value_of_mem vm _⟩
    intro q h1 _ _; rw [gv, ug q h1]
  · rw [ite_eq_right (show u.getReg .x1 ≠ u.getReg .x0 by rw [ux1]; exact zext_ne z)] at av
    have vs : ∀ q, q ≠ .x1 → v.getReg q = s.getReg q := fun q h => by rw [gv, ug q h]
    obtain ⟨t, L, rt, at', gt, mt, ht⟩ := lbody_run o hnc hl (show At (p + 2) v from av) code n1
      ((vs _ n1).trans rA) hsrc alA al0 mA ho lo hN hD ((vs _ (by decide)).trans r9)
      ((vs _ (by decide)).trans r5) ((vs _ (by decide)).trans r11) ((vs _ (by decide)).trans r13)
    have lcs_eq : lcs v N0 nc = lcs s N0 nc := by
      unfold lcs value; congr 1; funext k
      rw [nw_of_mem (show v.mem = s.mem from funext fun c => (mv c).trans (um c))]
    refine ⟨t, [] ++ L, r1.trans (rv.trans rt), by rw [show p + (4 * nc + 40) = p + 2 + (4 * nc + 38) by ring]; exact at',
      ?_, ?_, ?_⟩
    · intro q h1 h10 h12; rw [gt q h1 h10 h12, vs q h1]
    · intro c al hc lo' far; rw [mt c al hc lo' far, mv, um]
    · obtain ⟨y, hy, hv⟩ := ht
      have ey := reach_perm_row rt hy
      rw [if_neg z, capNode_top, ← lcs_eq, ← ey]
      exact hv

/-- `lbody_run` (unguarded) with the honest value of node `D`. -/
theorem lbody_runH (o : Oracle) {s : MachineState} {p : Nat} {ra : Reg} {A off0 nc level D N0 : Nat}
    (hnc : nc ≤ 5) (hl : 1 ≤ level ∧ level ≤ 3) (pc : At p s)
    (code : covers p (lBody ra off0 nc (2 ^ (level - 1)) D) = true)
    (n1 : ra ≠ .x1) (rA : s.getReg ra = bv A) (hsrc : A + off0 = addr N0) (alA : A % 8 = 0) (al0 : off0 % 8 = 0)
    (mA : A + 2048 ≤ 68719476736) (ho : off0 + 160 ≤ 2048) (lo : 456 ≤ addr N0) (hN : N0 + 5 ≤ 1024)
    (hD : D < 60) (r9 : s.getReg .x9 = bv 16384) (r5 : s.getReg .x5 = 0) (r11 : s.getReg .x11 = 200)
    (r13 : s.getReg .x13 = 1) :
    ∃ t L, Reach o s t L ∧ At (p + (4 * nc + 38)) t ∧
      (∀ r, r ≠ .x1 → r ≠ .x10 → r ≠ .x12 → t.getReg r = s.getReg r) ∧
      Frame s t (addr D) (addr D + 32) ∧
      value t D = capNode o.permutation level (lcs s N0 nc) := by
  obtain ⟨t, L, rt, at', gt, mt, y, hy, hv⟩ := lbody_run o hnc hl pc code n1 rA hsrc alA al0 mA ho lo hN hD r9 r5 r11 r13
  refine ⟨t, L, rt, at', gt, mt, ?_⟩
  rw [capNode_top, ← reach_perm_row rt hy]
  exact hv

/-! ### Honest T loop -/

structure TH (o : Oracle) (s t : MachineState) (j : Nat) : Prop where
  pc : At (5316 + 65 * j) t
  x14 : t.getReg .x14 = bv (addr (128 + 6 * j))
  regs : ∀ r, r ≠ .x1 → r ≠ .x10 → r ≠ .x12 → r ≠ .x14 → t.getReg r = s.getReg r
  mem : Frame s t (addr 32) (addr (32 + j))
  vals : ∀ i, i < j → value t (32 + i) =
    (if flag s (32 + i) = 0 then value s (32 + i) else capNode o.permutation 1 (tcs s i))

theorem th_step (o : Oracle) {s t : MachineState} {j : Nat} (hj : j ≤ 20)
    (h : TH o s t j) (r9 : s.getReg .x9 = bv 16384)
    (r5 : s.getReg .x5 = 0) (r11 : s.getReg .x11 = 200) (r13 : s.getReg .x13 = 1) :
    ∃ t' L', Reach o t t' L' ∧ TH o s t' (j + 1) := by
  have kept : ∀ r, r ≠ .x1 → r ≠ .x10 → r ≠ .x12 → r ≠ .x14 → t.getReg r = s.getReg r := h.regs
  obtain ⟨t', L', R, A, x14, G, M, V⟩ := tblock_runH o hj h.pc h.x14
    (by rw [kept _ (by decide) (by decide) (by decide) (by decide)]; exact r9)
    (by rw [kept _ (by decide) (by decide) (by decide) (by decide)]; exact r5)
    (by rw [kept _ (by decide) (by decide) (by decide) (by decide)]; exact r11)
    (by rw [kept _ (by decide) (by decide) (by decide) (by decide)]; exact r13)
  have tcs_eq : tcs t j = tcs s j :=
    tcs_of_mem (by omega) (fun c al hc lo hi => h.mem c al hc (by unfold addr at lo; omega) (Or.inr (by unfold addr at lo ⊢; omega)))
  have flag_eq : flag t (32 + j) = flag s (32 + j) := h.mem.flagk (by unfold addr; omega) (by omega)
  have val_eq : value t (32 + j) = value s (32 + j) := h.mem.valk (by omega) (Or.inr le_rfl)
  refine ⟨t', L', R, ⟨A, x14, fun r h1 h10 h12 h14 => by rw [G r h1 h10 h12 h14, kept r h1 h10 h12 h14], ?_, ?_⟩⟩
  · intro c al hc lo far
    rw [M c al hc lo (by unfold addr at far ⊢; omega)]
    exact h.mem c al hc lo (by unfold addr at far ⊢; omega)
  · intro i hi
    by_cases e : i = j
    · subst e
      rw [V, flag_eq, val_eq, tcs_eq]
    · rw [M.valk (by omega) (Or.inl (by unfold addr; omega))]
      exact h.vals i (by omega)

theorem th_loop (o : Oracle) {s : MachineState} (pc : At 5316 s) (r14 : s.getReg .x14 = bv (addr 128))
    (r9 : s.getReg .x9 = bv 16384) (r5 : s.getReg .x5 = 0) (r11 : s.getReg .x11 = 200)
    (r13 : s.getReg .x13 = 1) :
    ∀ j, j ≤ 21 → ∃ t L, Reach o s t L ∧ TH o s t j := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨s, [], .refl _, ⟨by simpa using pc, by simpa using r14, fun _ _ _ _ _ => rfl,
      fun _ _ _ _ _ => rfl, fun i hi => absurd hi (by omega)⟩⟩
  | succ j ih =>
    intro hj
    obtain ⟨t, L, R, h⟩ := ih (by omega)
    obtain ⟨t', L', R', h'⟩ := th_step o (by omega) h r9 r5 r11 r13
    exact ⟨t', L ++ L', R.trans R', h'⟩

/-! ### Honest U loop -/

structure UH (o : Oracle) (s t : MachineState) (k : Nat) : Prop where
  pc : At (6730 + 60 * k) t
  regs : ∀ r, r ≠ .x1 → r ≠ .x10 → r ≠ .x12 → t.getReg r = s.getReg r
  mem : Frame s t (addr 16) (addr (16 + k))
  vals : ∀ i, i < k → value t (16 + i) =
    (if flag s (16 + i) = 0 then value s (16 + i) else capNode o.permutation 2 (lcs s (32 + 5 * i) 5))

theorem uh_step (o : Oracle) {s t : MachineState} {k : Nat} (hk : k < 4)
    (h : UH o s t k) (r9 : s.getReg .x9 = bv 16384)
    (r5 : s.getReg .x5 = 0) (r11 : s.getReg .x11 = 200) (r13 : s.getReg .x13 = 1) :
    ∃ t' L', Reach o t t' L' ∧ UH o s t' (k + 1) := by
  have code : covers (6730 + 60 * k + 2) (lBody .x9 (32 * (32 + 5 * k)) 5 (2 ^ (2 - 1)) (16 + k)) = true := by
    rw [show 6730 + 60 * k + 2 = 6732 + 60 * k by ring]; exact u_code k hk
  have tr : ∀ q, q ≠ .x1 → q ≠ .x10 → q ≠ .x12 → t.getReg q = s.getReg q := h.regs
  obtain ⟨t', L', R, at', gt, mt, V⟩ := lblock_runH o (A := 16384) (F := 16 + k) (off0 := 32 * (32 + 5 * k)) (nc := 5) (level := 2) (D := 16 + k) (N0 := 32 + 5 * k) (by decide) (by decide) h.pc (by omega) (by omega)
    (u_head k hk) code (by decide) ((tr _ (by decide) (by decide) (by decide)).trans r9)
    (by unfold addr; ring) (by decide) (by omega) (by decide) (by omega) (by unfold addr; omega) (by omega) (by omega)
    ((tr _ (by decide) (by decide) (by decide)).trans r9) ((tr _ (by decide) (by decide) (by decide)).trans r5)
    ((tr _ (by decide) (by decide) (by decide)).trans r11) ((tr _ (by decide) (by decide) (by decide)).trans r13)
  refine ⟨t', L', R, ⟨by rw [show 6730 + 60 * (k + 1) = 6730 + 60 * k + (4 * 5 + 40) by ring]; exact at', ?_, ?_, ?_⟩⟩
  · intro q h1 h10 h12; rw [gt q h1 h10 h12, tr q h1 h10 h12]
  · intro c al hc lo far
    rw [mt c al hc lo (by unfold addr at far ⊢; omega), h.mem c al hc lo (by unfold addr at far ⊢; omega)]
  · intro i hi
    by_cases ik : i < k
    · rw [mt.valk (by omega) (Or.inl (by unfold addr; omega))]
      exact h.vals i ik
    · have ie : i = k := by omega
      subst ie
      rw [V, h.mem.flagk (by unfold addr; omega) (by omega), h.mem.valk (by omega) (Or.inr le_rfl),
        h.mem.lcsk (by omega) (Or.inr (by unfold addr; omega))]

theorem uh_loop (o : Oracle) {s : MachineState} (pc : At 6730 s) (r9 : s.getReg .x9 = bv 16384)
    (r5 : s.getReg .x5 = 0) (r11 : s.getReg .x11 = 200) (r13 : s.getReg .x13 = 1) :
    ∀ k, k ≤ 4 → ∃ t L, Reach o s t L ∧ UH o s t k := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨s, [], .refl _, ⟨by simpa using pc, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
      fun i hi => absurd hi (by omega)⟩⟩
  | succ k ih =>
    intro hk
    obtain ⟨t, L, R, h⟩ := ih (by omega)
    obtain ⟨t', L', R', h'⟩ := uh_step o (by omega) h r9 r5 r11 r13
    exact ⟨t', L ++ L', R.trans R', h'⟩

/-! ### Honest root comparison (pc 7076–7095) -/

theorem compareWordH (o : Oracle) {s : MachineState} {p k X Y : Nat} {a b : Reg}
    (pc : At (p+4*k) s) (hk : k < 4) (hp : p+16 < 15367)
    (code : covers (p+4*k) (compareCode p a b k) = true)
    (rA : s.getReg a = bv X) (rB : s.getReg b = bv Y) (nb : b ≠ .x1)
    (xa : X%8=0) (xb : X+32 ≤ 68719476736) (ya : Y%8=0) (yb : Y+32 ≤ 68719476736)
    (eq : nw s X 4 = nw s Y 4) :
    ∃ t, Reach o s t [] ∧ At (p+4*(k+1)) t ∧ Same s t := by
  let l : List Instr := [.LD .x1 a (BitVec.ofNat 12 (8*k)),.LD .x2 b (BitVec.ofNat 12 (8*k))]
  have h : covers (p+4*k) (l ++ [.BEQ .x1 .x2 8,
      .JAL .x0 (BitVec.ofNat 21 (4*(7096-(p+3+4*k))))]) = true := code
  obtain ⟨cov,tail⟩ := (covers_append _ _ _).mp h
  have sk := se12 (8*k) (by omega)
  have nb' := Ne.symm nb
  have ok : linearOK s l := by sym [l,rA,rB,sk,nb,nb']
  obtain ⟨run,at'⟩ := straight (o := o) pc cov ok
  let u := seq s l
  have dif : u.getReg .x1 = u.getReg .x2 := by
    have e := nw_eq_words eq k hk
    unfold u;sym [l,rA,rB,sk,nb,nb',e]
  have g : Same s u := by
    refine ⟨?_,rfl⟩
    intro q h1 h2
    have h1' := Ne.symm h1
    have h2' := Ne.symm h2
    unfold u;sym [l,h1,h2,h1',h2']
  have op : instr (p+4*k+2) = some (.BEQ .x1 .x2 (BitVec.ofNat 13 (4*2))) := (covers_at tail).1
  obtain ⟨t,r,at2,regs,mem,_⟩ := beq_to (o := o) 2 (show At (p+4*k+2) u from at') op
    (by decide) (by decide) (by omega)
  rw [ite_eq_left dif] at at2
  exact ⟨t,run.trans r,by rw [show p+4*(k+1)=p+4*k+2+2 by omega];exact at2,
    g.trans ⟨fun q _ _ => regs q,funext mem⟩⟩

theorem matchDigestH (o : Oracle) {s : MachineState} {p X Y : Nat} {a b : Reg}
    (pc : At p s) (hp : p+16 < 15367)
    (codes : ∀ k < 4, covers (p+4*k) (compareCode p a b k) = true)
    (rA : s.getReg a = bv X) (rB : s.getReg b = bv Y)
    (a1 : a ≠ .x1) (a2 : a ≠ .x2) (b1 : b ≠ .x1) (b2 : b ≠ .x2)
    (xa : X%8=0) (xb : X+32 ≤ 68719476736) (ya : Y%8=0) (yb : Y+32 ≤ 68719476736)
    (eq : nw s X 4 = nw s Y 4) :
    ∃ t, Reach o s t [] ∧ At (p+16) t ∧ Same s t := by
  suffices loop : ∀ k ≤ 4, ∃ t, Reach o s t [] ∧ At (p+4*k) t ∧ Same s t from loop 4 le_rfl
  intro k hk
  induction k with
  | zero => exact ⟨s,.refl _,pc,fun _ _ _ => rfl,rfl⟩
  | succ k ih =>
    obtain ⟨u,r,a',hu⟩ := ih (by omega)
    have val : nw u X 4 = nw u Y 4 := by
      have e (z : Nat) : nw u z 4 = nw s z 4 := nw_congr fun _ _ => congrFun hu.2 _
      rw [e,e,eq]
    obtain ⟨t,b',c,d⟩ := compareWordH o a' hk hp (codes k hk)
      ((hu.1 _ a1 a2).trans rA) ((hu.1 _ b1 b2).trans rB) b1 xa xb ya yb val
    exact ⟨t,r.trans b',c,hu.trans d⟩

theorem root_acceptH (o : Oracle) {s : MachineState} (pc : At 7076 s)
    (r9 : s.getReg .x9 = bv 16384) (r8 : s.getReg .x8 = bv 4294971392)
    (eq : nw s 4294971392 4 = nw s (addr 1) 4) : Succeeds o s := by
  let l : List Instr := [.ADDI .x26 .x9 32]
  obtain ⟨run, at'⟩ := straight (o := o) pc (show covers 7076 l = true by decide +kernel) (by sym [l, r9])
  have u26 : (seq s l).getReg .x26 = bv (addr 1) := by unfold addr; sym [l, r9]
  have u8 : (seq s l).getReg .x8 = bv 4294971392 := by sym [l, r8]
  have um : (seq s l).mem = s.mem := rfl
  obtain ⟨t, rt, at2, _⟩ := matchDigestH o (show At 7077 (seq s l) from at') (by decide) root_blocks
    u8 u26 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by unfold addr; decide) (by unfold addr; decide)
    (by rw [nw_of_mem um, nw_of_mem um]; exact eq)
  exact wp_reach (run.trans rt) (accepting o at2)

/-! ### Honest values of the cap and the main theorem -/

open GradedParent.P93 (tChildren uChildren)

/-- Honest `T_j` over height-17 values `G (128 + c)`. -/
def tN (o : Oracle) (G : Nat → BitVec 256) (j : Nat) : BitVec 256 :=
  capNode o.permutation 1 ((tChildren j).map fun c => G (128 + c))
/-- Honest `U_k`. -/
def uN (o : Oracle) (G : Nat → BitVec 256) (k : Nat) : BitVec 256 :=
  capNode o.permutation 2 ((uChildren k).map (tN o G))
/-- Honest root. -/
def rN (o : Oracle) (G : Nat → BitVec 256) : BitVec 256 :=
  capNode o.permutation 3 ((List.range 5).map (uN o G))

theorem tChildren_low {j : Nat} (hj : j ≤ 20) : tChildren j = (List.range 6).map (fun i => 6 * j + i) := by
  unfold tChildren
  rw [List.range'_eq_map_range, List.filter_eq_self]
  intro a ha
  simp only [List.mem_map, List.mem_range] at ha
  obtain ⟨i, hi, rfl⟩ := ha
  simp only [decide_eq_true_eq]; omega

theorem uChildren_low {k : Nat} (hk : k ≤ 3) : uChildren k = (List.range 5).map (fun i => 5 * k + i) := by
  unfold uChildren
  rw [List.range'_eq_map_range, List.filter_eq_self]
  intro a ha
  simp only [List.mem_map, List.mem_range] at ha
  obtain ⟨i, hi, rfl⟩ := ha
  simp only [decide_eq_true_eq]; omega

theorem tChildren_21 : tChildren 21 = [126, 127] := by decide
theorem uChildren_4 : uChildren 4 = [20, 21] := by decide

theorem lcs_two (s : MachineState) (N0 : Nat) : lcs s N0 2 = [value s N0, value s (N0 + 1)] := by
  simp [lcs, List.range_succ]

theorem lcs_eq_map (s : MachineState) (N0 nc : Nat) :
    lcs s N0 nc = (List.range nc).map (fun i => value s (N0 + i)) := rfl

theorem perm_honest (o : Oracle) {t0 : MachineState} (pc : At 5309 t0) (g : CapRegs t0 127)
    (G : Nat → BitVec 256)
    (hT : ∀ j, j < 22 → flag t0 (32 + j) ≠ 0 → ∀ c ∈ tChildren j, value t0 (128 + c) = G (128 + c))
    (hTv : ∀ j, j < 22 → flag t0 (32 + j) = 0 → flag t0 (16 + j / 5) ≠ 0 → value t0 (32 + j) = tN o G j)
    (hUv : ∀ k, k < 5 → flag t0 (16 + k) = 0 → value t0 (16 + k) = uN o G k)
    (cm : nw t0 4294971392 4 = (rN o G).toNat) : Succeeds o t0 := by
  -- setup 5309–5315
  have z0 : t0.getReg .x0 = bv 0 := rfl
  obtain ⟨R0, A0⟩ := straight (o := o) pc (show covers 5309 setupL = true by decide +kernel)
    (by sym [setupL, z0, g.x9])
  set s1 := seq t0 setupL with hs1
  have s11 : s1.getReg .x11 = 200 := by rw [hs1]; sym [setupL, z0, g.x9]
  have s13 : s1.getReg .x13 = 1 := by rw [hs1]; sym [setupL, z0, g.x9]
  have s14 : s1.getReg .x14 = bv (addr 128) := by unfold addr; rw [hs1]; sym [setupL, z0, g.x9]
  have sk : ∀ q, q ≠ .x11 → q ≠ .x13 → q ≠ .x14 → s1.getReg q = t0.getReg q := by
    intro q a b c; have a' := Ne.symm a; have b' := Ne.symm b; have c' := Ne.symm c
    rw [hs1]; sym [setupL, z0, g.x9, a, b, c, a', b', c']
  have f01 : Frame t0 s1 16384 16384 := frame_refl (fun c => by rw [hs1]; rfl) 16384 16384
  have s9 : s1.getReg .x9 = bv 16384 := (sk _ (by decide) (by decide) (by decide)).trans g.x9
  have s5 : s1.getReg .x5 = 0 := (sk _ (by decide) (by decide) (by decide)).trans g.x5
  have s8 : s1.getReg .x8 = bv 4294971392 := (sk _ (by decide) (by decide) (by decide)).trans g.x8
  -- T_0 … T_20
  obtain ⟨t1, L1, R1, h1⟩ := th_loop o (show At 5316 s1 from A0) s14 s9 s5 s11 s13 21 le_rfl
  have k1 : ∀ q, q ≠ .x1 → q ≠ .x10 → q ≠ .x12 → q ≠ .x14 → t1.getReg q = s1.getReg q := h1.regs
  have m1 : Frame s1 t1 (addr 32) (addr (32 + 21)) := h1.mem
  -- T_21
  obtain ⟨t2, L2, R2, A2, k2, m2, V2⟩ := lblock_runH o (A := addr 254) (F := 53) (off0 := 0) (nc := 2) (level := 1)
    (D := 53) (N0 := 254) (ra := .x14) (by decide) (by decide) h1.pc (by decide) (by decide) t21_head t21_code
    (by decide) h1.x14 (by rfl) (by unfold addr; omega) (by decide) (by unfold addr; omega) (by decide)
    (by unfold addr; omega) (by decide) (by decide)
    ((k1 _ (by decide) (by decide) (by decide) (by decide)).trans s9)
    ((k1 _ (by decide) (by decide) (by decide) (by decide)).trans s5)
    ((k1 _ (by decide) (by decide) (by decide) (by decide)).trans s11)
    ((k1 _ (by decide) (by decide) (by decide) (by decide)).trans s13)
  obtain ⟨t3, R3, A3, _, g3, mt3⟩ := tail14_run (o := o) (A := addr 254) (show At 6729 t2 from A2) t21_tail
    ((k2 _ (by decide) (by decide) (by decide)).trans h1.x14) (by unfold addr; omega)
  have f23 : Frame t2 t3 16384 16384 := frame_refl mt3 16384 16384
  have k3 : ∀ q, q ≠ .x1 → q ≠ .x10 → q ≠ .x12 → q ≠ .x14 → t3.getReg q = s1.getReg q := by
    intro q a b c d; rw [g3 q d, k2 q a b c, k1 q a b c d]
  -- U_0 … U_3
  obtain ⟨t4, L4, R4, h4⟩ := uh_loop o (show At 6730 t3 from A3)
    ((k3 _ (by decide) (by decide) (by decide) (by decide)).trans s9)
    ((k3 _ (by decide) (by decide) (by decide) (by decide)).trans s5)
    ((k3 _ (by decide) (by decide) (by decide) (by decide)).trans s11)
    ((k3 _ (by decide) (by decide) (by decide) (by decide)).trans s13) 4 le_rfl
  have k4 : ∀ q, q ≠ .x1 → q ≠ .x10 → q ≠ .x12 → q ≠ .x14 → t4.getReg q = s1.getReg q := by
    intro q a b c d; rw [h4.regs q a b c, k3 q a b c d]
  have m4 : Frame t3 t4 (addr 16) (addr (16 + 4)) := h4.mem
  -- U_4
  obtain ⟨t5, L5, R5, A5, k5, m5, V5⟩ := lblock_runH o (A := 16384) (F := 20) (off0 := 1664) (nc := 2) (level := 2)
    (D := 20) (N0 := 52) (ra := .x9) (by decide) (by decide) h4.pc (by decide) (by decide) u4_head u4_code
    (by decide) ((k4 _ (by decide) (by decide) (by decide) (by decide)).trans s9) (by unfold addr; rfl) (by decide)
    (by decide) (by decide) (by decide) (by unfold addr; omega) (by decide) (by decide)
    ((k4 _ (by decide) (by decide) (by decide) (by decide)).trans s9)
    ((k4 _ (by decide) (by decide) (by decide) (by decide)).trans s5)
    ((k4 _ (by decide) (by decide) (by decide) (by decide)).trans s11)
    ((k4 _ (by decide) (by decide) (by decide) (by decide)).trans s13)
  have k5' : ∀ q, q ≠ .x1 → q ≠ .x10 → q ≠ .x12 → q ≠ .x14 → t5.getReg q = s1.getReg q := by
    intro q a b c d; rw [k5 q a b c, k4 q a b c d]
  -- root window
  obtain ⟨t6, L6, R6, A6, k6, m6, V6⟩ := lbody_runH o (A := 16384) (off0 := 512) (nc := 5) (level := 3)
    (D := 1) (N0 := 16) (ra := .x9) (by decide) (by decide) (show At 7018 t5 from A5) root_code
    (by decide) ((k5' _ (by decide) (by decide) (by decide) (by decide)).trans s9) (by unfold addr; rfl) (by decide)
    (by decide) (by decide) (by decide) (by unfold addr; omega) (by decide) (by decide)
    ((k5' _ (by decide) (by decide) (by decide) (by decide)).trans s9)
    ((k5' _ (by decide) (by decide) (by decide) (by decide)).trans s5)
    ((k5' _ (by decide) (by decide) (by decide) (by decide)).trans s11)
    ((k5' _ (by decide) (by decide) (by decide) (by decide)).trans s13)
  have k6' : ∀ q, q ≠ .x1 → q ≠ .x10 → q ≠ .x12 → q ≠ .x14 → t6.getReg q = s1.getReg q := by
    intro q a b c d; rw [k6 q a b c, k5' q a b c d]
  have R := R0.trans (R1.trans (R2.trans (R3.trans (R4.trans (R5.trans R6)))))
  -- flags and values along the run
  have fl1 : ∀ n, n < 1024 → flag s1 n = flag t0 n := fun n hn => f01.flagk (by omega) hn
  have fl3 : ∀ n, n < 1024 → flag t3 n = flag t0 n := by
    intro n hn
    rw [f23.flagk (by decide) hn, m2.flagk (by unfold addr; omega) hn, m1.flagk (by unfold addr; omega) hn,
      f01.flagk (by omega) hn]
  have v1 : ∀ n, n < 1024 → value s1 n = value t0 n := fun n hn => f01.valk hn (Or.inr (by unfold addr; omega))
  -- T values in t3
  have tval : ∀ j, j < 22 → flag t0 (16 + j / 5) ≠ 0 → value t3 (32 + j) = tN o G j := by
    intro j hj fu
    rw [f23.valk (by omega) (Or.inr (by unfold addr; omega))]
    by_cases j21 : j < 21
    · rw [m2.valk (by omega) (Or.inl (by unfold addr; omega)), h1.vals j j21, fl1 _ (by omega)]
      by_cases z : flag t0 (32 + j) = 0
      · rw [if_pos z, v1 _ (by omega)]; exact hTv j hj z fu
      · rw [if_neg z, tN, tChildren_low (by omega), List.map_map]
        congr 1
        unfold tcs
        apply List.map_congr_left
        intro i hi
        rw [List.mem_range] at hi
        have e := hT j hj z (6 * j + i) (by rw [tChildren_low (by omega)]; exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
        simp only [Function.comp]
        rw [v1 _ (by omega), show 128 + 6 * j + i = 128 + (6 * j + i) by ring]
        exact e
    · have j21' : j = 21 := by omega
      subst j21'
      rw [V2, m1.flagk (by unfold addr; omega) (by omega), fl1 _ (by omega)]
      by_cases z : flag t0 (32 + 21) = 0
      · rw [if_pos z, m1.valk (by omega) (Or.inr le_rfl), v1 _ (by omega)]; exact hTv 21 hj z fu
      · rw [if_neg z, tN, tChildren_21, lcs_two, m1.valk (by omega) (Or.inr (by unfold addr; omega)),
          m1.valk (by omega) (Or.inr (by unfold addr; omega)), v1 _ (by omega), v1 _ (by omega),
          hT 21 hj z 126 (by rw [tChildren_21]; simp), hT 21 hj z 127 (by rw [tChildren_21]; simp)]
        rfl
  -- U values in t5
  have v3 : ∀ n, n < 32 → value t3 n = value t0 n := by
    intro n hn
    rw [f23.valk (by omega) (Or.inr (by unfold addr; omega)), m2.valk (by omega) (Or.inl (by unfold addr; omega)),
      m1.valk (by omega) (Or.inl (by unfold addr; omega)), v1 _ (by omega)]
  have uval : ∀ k, k < 5 → value t5 (16 + k) = uN o G k := by
    intro k hk
    by_cases k4' : k < 4
    · rw [m5.valk (by omega) (Or.inl (by unfold addr; omega)), h4.vals k k4', fl3 _ (by omega)]
      by_cases z : flag t0 (16 + k) = 0
      · rw [if_pos z, v3 _ (by omega)]; exact hUv k hk z
      · rw [if_neg z, uN, uChildren_low (by omega), List.map_map, lcs_eq_map]
        congr 1
        apply List.map_congr_left
        intro i hi
        rw [List.mem_range] at hi
        simp only [Function.comp]
        rw [show 32 + 5 * k + i = 32 + (5 * k + i) by ring]
        exact tval (5 * k + i) (by omega) (by rw [show (5 * k + i) / 5 = k by omega]; exact z)
    · have k4'' : k = 4 := by omega
      subst k4''
      rw [V5, m4.flagk (by unfold addr; omega) (by omega), fl3 _ (by omega)]
      by_cases z : flag t0 (16 + 4) = 0
      · rw [if_pos z, m4.valk (by omega) (Or.inr (by unfold addr; omega)), v3 _ (by omega)]; exact hUv 4 hk z
      · rw [if_neg z, uN, uChildren_4, lcs_two, m4.valk (by omega) (Or.inr (by unfold addr; omega)),
          m4.valk (by omega) (Or.inr (by unfold addr; omega)), tval 20 (by omega) z, tval 21 (by omega) z]
        rfl
  have rootv : value t6 1 = rN o G := by
    rw [V6, rN, lcs_eq_map]
    congr 1
    apply List.map_congr_left
    intro k hk
    rw [List.mem_range] at hk
    exact uval k hk
  have cmE : nw t6 4294971392 4 = nw t0 4294971392 4 := by
    rw [m6.nwk (by decide) (by decide) (by decide) (Or.inr (by unfold addr; omega)),
      m5.nwk (by decide) (by decide) (by decide) (Or.inr (by unfold addr; omega)),
      m4.nwk (by decide) (by decide) (by decide) (Or.inr (by unfold addr; omega)),
      f23.nwk (by decide) (by decide) (by decide) (Or.inr (by omega)),
      m2.nwk (by decide) (by decide) (by decide) (Or.inr (by unfold addr; omega)),
      m1.nwk (by decide) (by decide) (by decide) (Or.inr (by unfold addr; omega)),
      f01.nwk (by decide) (by decide) (by decide) (Or.inr (by omega))]
  have vt : (value t6 1).toNat = nw t6 (addr 1) 4 := by
    unfold value; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (nw_lt _ _ 4)]
  exact wp_reach R (root_acceptH o (show At 7076 t6 from A6)
    ((k6' _ (by decide) (by decide) (by decide) (by decide)).trans s9)
    ((k6' _ (by decide) (by decide) (by decide) (by decide)).trans s8)
    (by rw [cmE, cm, ← rootv, vt]))

end A93
