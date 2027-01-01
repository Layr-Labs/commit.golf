import CommitGolfCandidate.C20C.FrontRead
import CommitGolfCandidate.C20C.CapInterface
import CommitGolfCandidate.Graft.Binding
set_option linter.deprecated false

/-! # C20-C. Frontier, padding and the `RecordedPaths` composition -/
namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open GradedTwoPermutation.Checker GradedTwoPermutation.Sampling
open GradedParent.C2
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- `reject` halts with failure. -/
theorem reject_wp (o : Oracle) {s : MachineState} (pc : At 5313 s) :
    WP o s (fun e _ => e ≠ .success) := by
  let l := [Instr.ADDI .x5 .x0 1, .ADDI .x10 .x0 1]
  obtain ⟨r, a⟩ := straight (o := o) pc (show covers 5313 l = true by decide +kernel) (by sym [l])
  have h := halt_step (o := o) (show At 5315 (seq s l) from a) (by decide +kernel) rfl
  have z : ¬ (seq s l).getReg .x10 = 0 := by
    rw [show (seq s l).getReg .x10 = 1#64 from rfl]; decide
  rw [if_neg z] at h
  exact wp_reach r (wp_stop h (fun e => by cases e))

/-- The padding guard at 5274 and the cap set-up at 5278 → 14284. -/
theorem pad_run (o : Oracle) {s : MachineState} {Q : Nat} (pc : At 5274 s)
    (r22 : s.getReg .x22 = bv (8 * (Q / 64))) (r23 : s.getReg .x23 = bv (Q % 64))
    (hQ : 8 * (Q / 64) + 8 ≤ 68719476736) :
    (∃ t, Reach o s t [] ∧ At 5313 t) ∨
    (∃ t, Reach o s t [] ∧ At 14287 t ∧ t.getReg .x26 = bv 511 ∧ t.getReg .x11 = 64 ∧
      t.getReg .x13 = 0 ∧
      (∀ q, q ≠ .x1 → q ≠ .x26 → q ≠ .x11 → q ≠ .x13 → t.getReg q = s.getReg q) ∧
      (∀ c, t.getMem c = s.getMem c)) := by
  let l := [Instr.LD .x1 .x22 0, .SRL .x1 .x1 .x23]
  have eu : (bv (Q % 64)).toNat % 64 = Q % 64 := by rw [bv_toNat (by omega)]; omega
  have ok : linearOK s l := by sym [l, r22, r23, eu]
  obtain ⟨r, a⟩ := straight (o := o) pc (show covers 5274 l = true by decide +kernel) ok
  obtain ⟨u, hu⟩ : ∃ u, u = seq s l := ⟨_, rfl⟩
  rw [← hu] at r a
  have um : ∀ c, u.getMem c = s.getMem c := fun c => by rw [hu]; rfl
  have ug : ∀ q, q ≠ .x1 → u.getReg q = s.getReg q := by
    intro q h1; rw [hu]
    simp only [l, seq, List.foldl, execInstrBr, MachineState.getReg_setPC]
    rw [getReg_setReg_other _ _ _ _ (Ne.symm h1)]
    simp only [MachineState.getReg_setPC]
    rw [getReg_setReg_other _ _ _ _ (Ne.symm h1)]
  have op : instr 5276 = some (.BEQ .x1 .x0 (BitVec.ofNat 13 (4 * 2))) := by decide +kernel
  obtain ⟨v, rv, av, G, M, _⟩ := beq_to (o := o) 2 (show At 5276 u from a) op (by decide) (by decide)
    (by decide)
  by_cases eq : u.getReg .x1 = u.getReg .x0
  · rw [if_pos eq] at av
    have op1 : instr 5278 = some (.JAL .x0 (BitVec.ofNat 21 (4 * (14284 - 5278)))) := by decide +kernel
    obtain ⟨v1, rv1, av1, G1, M1, _⟩ := jal_to (o := o) 14284 (show At 5278 v from av) op1 (by decide) (by decide)
    let b := [Instr.ADDI .x26 .x0 511, .ADDI .x11 .x0 64, .ADDI .x13 .x0 0]
    obtain ⟨rt, at'⟩ := straight (o := o) (show At 14284 v1 from av1)
      (show covers 14284 b = true by decide +kernel) (by sym [b])
    right
    refine ⟨_, r.trans (rv.trans (rv1.trans rt)), at', rfl, rfl, rfl, ?_, fun c => by rw [← um, ← M, ← M1]; rfl⟩
    intro q h1 h26 h11 h13
    rw [← ug q h1, ← G q, ← G1 q]
    simp only [b, seq, List.foldl, execInstrBr, MachineState.getReg_setPC]
    rw [getReg_setReg_other _ _ _ _ (Ne.symm h13)]
    simp only [MachineState.getReg_setPC]
    rw [getReg_setReg_other _ _ _ _ (Ne.symm h11)]
    simp only [MachineState.getReg_setPC]
    rw [getReg_setReg_other _ _ _ _ (Ne.symm h26)]
  · rw [if_neg eq] at av
    have op2 : instr 5277 = some (.JAL .x0 (BitVec.ofNat 21 (4 * (5313 - 5277)))) := by decide +kernel
    obtain ⟨t, rt, at', _⟩ := jal_to (o := o) 5313 (show At 5277 v from av) op2 (by decide) (by decide)
    exact Or.inl ⟨t, r.trans (rv.trans rt), at'⟩

theorem half_eq {s t : MachineState} {a : Nat} (ha : a < W64)
    (h : t.getMem (bv (a - a % 8)) = s.getMem (bv (a - a % 8))) :
    t.getHalfword (bv a) = s.getHalfword (bv a) := by
  unfold MachineState.getHalfword; rw [C19B.align_ofNat ha, h]

theorem nodeAt_cap (I h : Nat) (hI : I < 2 ^ 24) (h15 : 15 ≤ h) : nodeAt I h < 1024 := by
  have a : nodeAt I h ≤ nodeAt I 15 := by
    unfold nodeAt; exact Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) h15) (by positivity)
  have b : nodeAt I 15 < 1024 := by unfold nodeAt; omega
  omega

theorem cap_group (I : Nat) (hI : I < 2 ^ 24) : capAddr (nodeAt I 15) = slotOf I := by
  unfold capAddr nodeAt slotOf; omega

section Front
variable (o : Oracle) (x : CheckInput) (f : Nat) (t : MachineState)

/-- The frontier-loop invariant after `p` entries, relative to the record-loop exit `t`. -/
structure FL (p Q : Nat) (w : MachineState) : Prop where
  reach : Reach o t w []
  pc : At 5221 w
  x20 : w.getReg .x20 = bv (8192 + 2 * p)
  x15 : w.getReg .x15 = bv (34359738368 + 392 * x.positions.card + 24 * p)
  x22 : w.getReg .x22 = bv (8 * (Q / 64))
  x23 : w.getReg .x23 = bv (Q % 64)
  qlo : Q0 x f + 575 * x.positions.card ≤ Q
  qhi : Q ≤ Q0 x f + 575 * x.positions.card + 46 * p
  regs : ∀ q, FKept q → w.getReg q = t.getReg q
  mem : ∀ c, c % 8 = 0 → c + 8 ≤ W64 → (c + 8 ≤ 16384 ∨ 49152 ≤ c) → w.getMem (bv c) = t.getMem (bv c)
  groups : ∀ i ∈ x.positions, nw w (capAddr (nodeAt i.val 15)) 4 = nw t (capAddr (nodeAt i.val 15)) 4
  slots : ∀ n, n < 1024 → w2Bound (nw w (capAddr n) 4) 46

theorem fl_step (hf : f ≤ 1022) (hk : x.positions.card ≤ 16777216)
    (t9 : t.getReg .x9 = bv 16384) (t21 : t.getReg .x21 = bv (8192 + 2 * f))
    (listed : ∀ p, p < f → (t.getHalfword (bv (8192 + 2 * p))).toNat < 1024 ∧
      ∀ i ∈ x.positions, (t.getHalfword (bv (8192 + 2 * p))).toNat ≠ nodeAt i.val 15)
    {p Q : Nat} {w : MachineState} (h : FL o x f t p Q w) (hp : p < f) :
    ∃ Q' w', FL o x f t (p + 1) Q' w' := by
  have hQ0 : Q0 x f = 8 * (34359738368 + 392 * x.positions.card + 24 * f) := rfl
  have hw : (w.getHalfword (bv (8192 + 2 * p))).toNat = (t.getHalfword (bv (8192 + 2 * p))).toNat := by
    rw [half_eq (by omega) (h.mem _ (by omega) (by omega) (by omega))]
  obtain ⟨hn5, hng⟩ := listed p hp
  rw [← hw] at hn5 hng
  obtain ⟨u, R, A, u20, u15, u22, u23, G, B, M⟩ := front_step (Q := Q) o h.pc h.x20
    (by rw [h.regs _ (by unfold FKept FPKept; decide)]; exact t21) (by omega) (by omega) (by omega)
    (by rw [h.regs _ (by unfold FKept FPKept; decide)]; exact t9) h.x15 h.x22 h.x23 rfl hn5
    (by omega) (by omega) (by omega) (by have := h.qlo; omega) (by have := h.qhi; omega)
  set n := (w.getHalfword (bv (8192 + 2 * p))).toNat with hn
  have rb : remBits n ≤ 46 := by unfold remBits; split <;> omega
  refine ⟨Q + remBits n, u, ⟨by simpa using h.reach.trans R, A, by rw [u20, show 8192 + 2 * p + 2 = 8192 + 2 * (p + 1) by ring],
    by rw [u15, show 34359738368 + 392 * x.positions.card + 24 * p + 24 =
      34359738368 + 392 * x.positions.card + 24 * (p + 1) by ring],
    u22, u23, by have := h.qlo; omega, by have := h.qhi; omega,
    fun q hq => by rw [G q hq, h.regs q hq], ?_, ?_, ?_⟩⟩
  · intro c al hc out
    rw [M c al hc (by omega), h.mem c al hc out]
  · intro i hi
    have hI := idx_lt i
    have ne := hng i hi
    have g5 := nodeAt_cap i.val 15 hI le_rfl
    rw [← h.groups i hi]
    apply nw_congr
    intro j hj
    apply M _ (by unfold capAddr; omega) (by unfold capAddr; omega)
    unfold capAddr
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · right; omega
    · left; omega
  · intro m hm
    by_cases same : m = n
    · subst same; unfold capAddr; exact B
    · have e : nw u (capAddr m) 4 = nw w (capAddr m) 4 := by
        apply nw_congr
        intro j hj
        apply M _ (by unfold capAddr; omega) (by unfold capAddr; omega)
        unfold capAddr
        rcases Nat.lt_or_gt_of_ne same with lt | gt
        · left; omega
        · right; omega
      rw [e]; exact h.slots m hm

theorem fl_loop (hf : f ≤ 1022) (hk : x.positions.card ≤ 16777216)
    (t9 : t.getReg .x9 = bv 16384) (t21 : t.getReg .x21 = bv (8192 + 2 * f))
    (listed : ∀ p, p < f → (t.getHalfword (bv (8192 + 2 * p))).toNat < 1024 ∧
      ∀ i ∈ x.positions, (t.getHalfword (bv (8192 + 2 * p))).toNat ≠ nodeAt i.val 15)
    (h0 : FL o x f t 0 (Q0 x f + 575 * x.positions.card) t) :
    ∀ p, p ≤ f → ∃ Q w, FL o x f t p Q w := by
  intro p
  induction p with
  | zero => intro _; exact ⟨_, _, h0⟩
  | succ p ih =>
    intro hp
    obtain ⟨Q, w, h⟩ := ih (by omega)
    exact fl_step o x f t hf hk t9 t21 listed h (by omega)

end Front

/-- The `RecordedPaths` postcondition after the rows `M` already emitted. -/
def Goal (o : Oracle) (x : CheckInput) (M : List PublicRow) (e : Exit) (ts : List PublicRow) : Prop :=
  e = .success → ∀ i : {i // i ∈ x.positions},
    Nonempty (C18.GraftOpening i.val (x.values i) x.commitment (M ++ ts))

theorem goal_reach {o : Oracle} {x : CheckInput} {s t : MachineState} {M rs : List PublicRow}
    (R : Reach o s t rs) (w : WP o t (Goal o x (M ++ rs))) : WP o s (Goal o x M) :=
  wp_reach R (wp_mono w (fun e ts h ok i => by have := h ok i; rwa [List.append_assoc] at this))

theorem goal_reject {o : Oracle} {x : CheckInput} {s : MachineState} {M : List PublicRow}
    (pc : At 5313 s) : WP o s (Goal o x M) :=
  wp_mono (reject_wp o pc) (fun _ _ ne ok => absurd ok ne)

/-- The full positive branch: from the record-loop entry to the recorded openings. -/
theorem post_wp (cap : CapSpec) (o : Oracle) (x : CheckInput) {f : Nat} {s : MachineState}
    (P : PreRecord x f s) (pos : 0 < x.positions.card) : WP o s (Goal o x []) := by
  have hk := card_le x
  have hf := P.front
  rcases rl_loop o x f s P pos x.positions.card le_rfl with ⟨u, M, R, A⟩ | ⟨t, M, h⟩
  · exact goal_reach R (goal_reject A)
  apply goal_reach h.reach
  -- facts about the record-loop exit `t`
  have tpc : At 5221 t := by have := h.pc; rwa [if_pos rfl] at this
  have treg : ∀ q, RK q → t.getReg q = s.getReg q := h.regs
  have tb : ∀ y, y < W64 → 336 ≤ y → 1024 ≤ y → (y < 4096 ∨ 4384 ≤ y) → y < 32768 → t.getByte (bv y) = s.getByte (bv y) :=
    fun y a b c scr d => h.bytes y a b (Or.inr c) scr (Or.inl d) (Or.inl (by unfold valAddr; omega))
  have twd : ∀ c, c % 8 = 0 → 1024 ≤ c → (c + 8 ≤ 4096 ∨ 4384 ≤ c) → c + 8 ≤ 32768 → t.getMem (bv c) = s.getMem (bv c) :=
    fun c al lo scr hi => word_of_bytes al (by omega) (fun y a b => tb y (by omega) (by omega) (by omega) (by omega) (by omega))
  have listed : ∀ p, p < f → (t.getHalfword (bv (8192 + 2 * p))).toNat < 1024 ∧
      ∀ i ∈ x.positions, (t.getHalfword (bv (8192 + 2 * p))).toNat ≠ nodeAt i.val 15 := by
    intro p hp
    rw [half_eq (by omega) (twd _ (by omega) (by omega) (Or.inr (by omega)) (by omega))]
    exact P.listed p hp
  have t9 : t.getReg .x9 = bv 16384 := by rw [treg _ (by unfold RK rkList; decide)]; exact P.x9
  have t21 : t.getReg .x21 = bv (8192 + 2 * f) := by rw [treg _ (by unfold RK rkList; decide)]; exact P.x21
  have h0 : FL o x f t 0 (Q0 x f + 575 * x.positions.card) t :=
    ⟨.refl _, tpc, by rw [treg _ (by unfold RK rkList; decide)]; exact P.x20, by rw [h.x15]; congr 1,
      h.x22, h.x23, le_rfl, by omega, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
      fun n hn => by unfold capAddr; exact h.slots n hn⟩
  obtain ⟨Q, w, F⟩ := fl_loop o x f t hf hk t9 t21 listed h0 f le_rfl
  have hQ0 : Q0 x f = 8 * (34359738368 + 392 * x.positions.card + 24 * f) := rfl
  apply goal_reach F.reach
  -- leave the frontier loop
  have op : instr 5221 = some (.BEQ .x20 .x21 (BitVec.ofNat 13 (4 * 53))) := by decide +kernel
  obtain ⟨v, rv, av, G, MV, _⟩ := beq_to (o := o) 53 F.pc op (by decide) (by decide) (by decide)
  have eq : w.getReg .x20 = w.getReg .x21 := by
    rw [F.x20, F.regs _ (by unfold FKept FPKept; decide), t21]
  rw [if_pos eq] at av
  apply goal_reach rv
  rcases pad_run (Q := Q) o av (by rw [G]; exact F.x22) (by rw [G]; exact F.x23)
      (by have := F.qhi; omega) with ⟨z, rz, az⟩ | ⟨e0, rz, az, z26, z11, z13, ZG, ZM⟩
  · exact goal_reach rz (goal_reject az)
  apply goal_reach rz
  -- the cap entry state
  have ezm : ∀ c, e0.getMem c = w.getMem c := fun c => by rw [ZM, MV]
  have e5 : e0.getReg .x5 = 0 := by
    rw [ZG _ (by decide) (by decide) (by decide) (by decide), G, F.regs _ (by unfold FKept FPKept; decide)]
    exact h.x5
  have e8 : e0.getReg .x8 = bv 4294971392 := by
    rw [ZG _ (by decide) (by decide) (by decide) (by decide), G, F.regs _ (by unfold FKept FPKept; decide),
      treg _ (by unfold RK rkList; decide)]
    exact P.x8
  have e9 : e0.getReg .x9 = bv 16384 := by
    rw [ZG _ (by decide) (by decide) (by decide) (by decide), G, F.regs _ (by unfold FKept FPKept; decide)]
    exact t9
  have ewt : ∀ c, c % 8 = 0 → c + 8 ≤ W64 → (c + 8 ≤ 16384 ∨ 49152 ≤ c) →
      e0.getMem (bv c) = t.getMem (bv c) := fun c a b d => by rw [ezm]; exact F.mem c a b d
  have nwe : ∀ a, nw e0 a 4 = nw w a 4 := fun a => nw_congr (fun j _ => ezm _)
  have occ : ∀ i ∈ x.positions, ∀ hh, 15 ≤ hh → hh ≤ 24 →
      e0.getByte (bv (1024 + nodeAt i.val hh)) ≠ 0 := by
    intro i hi hh a b
    have n5 := nodeAt_cap i.val hh (idx_lt i) a
    have y : e0.getByte (bv (1024 + nodeAt i.val hh)) = s.getByte (bv (1024 + nodeAt i.val hh)) := by
      rw [getByte_bv _ (by omega), getByte_bv _ (by omega), ewt _ (by omega) (by omega) (by omega),
        twd _ (by omega) (by omega) (Or.inl (by omega)) (by omega)]
    rw [y]; exact P.occupied i hi hh a b
  have com : nw e0 4294971392 4 = x.commitment.toNat := by
    rw [← P.commitment, nwe]
    rw [show nw w 4294971392 4 = nw t 4294971392 4 from
      nw_congr (fun j hj => F.mem _ (by omega) (by omega) (by omega))]
    exact nw_of_bytes (by norm_num) (by norm_num) (fun y a b =>
      h.bytes y (by omega) (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
        (Or.inl (by unfold valAddr; omega)))
  have epad : PadOK e0 := by
    have hp := h.pad pos
    exact ⟨by rw [ewt 160 (by decide) (by decide) (by decide)]; exact hp.1,
      by rw [ewt 168 (by decide) (by decide) (by decide)]; exact hp.2.1,
      by rw [ewt 176 (by decide) (by decide) (by decide)]; exact hp.2.2.1,
      by rw [ewt 184 (by decide) (by decide) (by decide)]; exact hp.2.2.2⟩
  have entry : CapEntry x e0 :=
    ⟨az, e5, e8, e9, z11, z13, z26, occ, fun n hn => by rw [nwe]; exact F.slots n hn, com, epad⟩
  refine wp_mono (R := Goal o x ([] ++ M ++ [] ++ [] ++ [])) (cap o x e0 entry) ?_
  intro ex ts H ok i
  have Hp := H ok i.val i.prop
  obtain ⟨j, hj, hix, hch⟩ := P.cover i
  obtain ⟨_, salt, TR, P15⟩ := h.done j hj i.val (x.values i) hix hch
  have hI := idx_lt i.val
  have mid : nw e0 (capAddr (nodeAt i.val.val 15)) 4 = nw t (slotOf i.val.val) 4 := by
    rw [nwe, F.groups i.val i.prop, cap_group _ hI]
  rw [mid] at Hp
  have e1 : nodeAt i.val.val 0 = LENGTH + i.val.val := by
    unfold nodeAt LENGTH LOG_LENGTH; simp
  have P24 := seg_append (k := 0) (a := 15)
    (path_mono (c := [] ++ M ++ [] ++ [] ++ [] ++ ts) (fun r hr => by simp [hr]) P15)
    (by rw [Nat.zero_add]; exact path_mono (fun r hr => by simp [hr]) Hp)
  rw [e1] at P24
  exact ⟨⟨salt, _, TR.mono (fun r hr => by simp [hr]), P24⟩⟩

/-- The graft form of `C19B.RecordedPaths`: every accepted position has a recorded two-permutation
leaf evaluation and a graded path to the commitment. -/
def GraftRecordedPaths : Prop :=
  ∀ (o : Oracle) (x : CheckInput), x.proof.length ≤ candidate.sizes.proof →
    (checkObservation candidate o x).1.1.exit = .success →
      ∀ i : {i // i ∈ x.positions}, Nonempty (C18.GraftOpening i.val (x.values i) x.commitment
        (checkObservation candidate o x).1.2)

/-- The graft accepted trace (`Graft/Binding.lean`) from recorded paths. -/
theorem graft_trace_of_paths (h : GraftRecordedPaths) : C18.GraftAcceptedTrace candidate := by
  intro o x
  dsimp only
  intro ok
  exact ⟨C19B.replay_limit o x, h o x (C19B.accepted_length o x ok) ok⟩

/-- `GraftRecordedPaths` from the pre-record and cap obligations. -/
theorem recorded_paths_of (pre : PreRecordSpec) (cap : CapSpec) : GraftRecordedPaths := by
  intro o x valid ok i
  have pos : 0 < x.positions.card := Finset.card_pos.mpr ⟨i.val, i.prop⟩
  have w : WP o (candidate.initialState .check x) (Goal o x []) := by
    rcases pre o x valid pos with ⟨t, R, A⟩ | ⟨t, f, R, P⟩
    · exact goal_reach R (goal_reject A)
    · exact goal_reach R (post_wp cap o x P pos)
  exact observation_of_wp o x valid w ok i

end C20C
