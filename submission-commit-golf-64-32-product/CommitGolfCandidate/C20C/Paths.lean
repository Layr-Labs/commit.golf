import CommitGolfCandidate.C20C.FrontRead
import CommitGolfCandidate.C20C.CapInterface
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
theorem reject_wp (o : Oracle) {s : MachineState} (pc : At 7096 s) :
    WP o s (fun e _ => e ≠ .success) := by
  let l := [Instr.ADDI .x5 .x0 1, .ADDI .x10 .x0 1]
  obtain ⟨r, a⟩ := straight (o := o) pc (show covers 7096 l = true by decide +kernel) (by sym [l])
  have h := halt_step (o := o) (show At 7098 (seq s l) from a) (by decide +kernel) rfl
  have z : ¬ (seq s l).getReg .x10 = 0 := by
    rw [show (seq s l).getReg .x10 = 1#64 from rfl]; decide
  rw [if_neg z] at h
  exact wp_reach r (wp_stop h (fun e => by cases e))

/-- The padding guard at 5289 and the cap set-up at 5293 → 15302. -/
theorem pad_run (o : Oracle) {s : MachineState} {Q : Nat} (pc : At 5289 s)
    (r22 : s.getReg .x22 = bv (8 * (Q / 64))) (r23 : s.getReg .x23 = bv (Q % 64))
    (hQ : 8 * (Q / 64) + 8 ≤ 68719476736) :
    (∃ t, Reach o s t [] ∧ At 7096 t) ∨
    (∃ t, Reach o s t [] ∧ At 15305 t ∧ t.getReg .x26 = bv 511 ∧ t.getReg .x11 = 64 ∧
      t.getReg .x13 = 0 ∧
      (∀ q, q ≠ .x1 → q ≠ .x26 → q ≠ .x11 → q ≠ .x13 → t.getReg q = s.getReg q) ∧
      (∀ c, t.getMem c = s.getMem c)) := by
  let l := [Instr.LD .x1 .x22 0, .SRL .x1 .x1 .x23]
  have eu : (bv (Q % 64)).toNat % 64 = Q % 64 := by rw [bv_toNat (by omega)]; omega
  have ok : linearOK s l := by sym [l, r22, r23, eu]
  obtain ⟨r, a⟩ := straight (o := o) pc (show covers 5289 l = true by decide +kernel) ok
  obtain ⟨u, hu⟩ : ∃ u, u = seq s l := ⟨_, rfl⟩
  rw [← hu] at r a
  have um : ∀ c, u.getMem c = s.getMem c := fun c => by rw [hu]; rfl
  have ug : ∀ q, q ≠ .x1 → u.getReg q = s.getReg q := by
    intro q h1; rw [hu]
    simp only [l, seq, List.foldl, execInstrBr, MachineState.getReg_setPC]
    rw [getReg_setReg_other _ _ _ _ (Ne.symm h1)]
    simp only [MachineState.getReg_setPC]
    rw [getReg_setReg_other _ _ _ _ (Ne.symm h1)]
  have op : instr 5291 = some (.BEQ .x1 .x0 (BitVec.ofNat 13 (4 * 2))) := by decide +kernel
  obtain ⟨v, rv, av, G, M, _⟩ := beq_to (o := o) 2 (show At 5291 u from a) op (by decide) (by decide)
    (by decide)
  by_cases eq : u.getReg .x1 = u.getReg .x0
  · rw [if_pos eq] at av
    have op1 : instr 5293 = some (.JAL .x0 (BitVec.ofNat 21 (4 * (15302 - 5293)))) := by decide +kernel
    obtain ⟨v1, rv1, av1, G1, M1, _⟩ := jal_to (o := o) 15302 (show At 5293 v from av) op1 (by decide) (by decide)
    let b := [Instr.ADDI .x26 .x0 511, .ADDI .x11 .x0 64, .ADDI .x13 .x0 0]
    obtain ⟨rt, at'⟩ := straight (o := o) (show At 15302 v1 from av1)
      (show covers 15302 b = true by decide +kernel) (by sym [b])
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
    have op2 : instr 5292 = some (.JAL .x0 (BitVec.ofNat 21 (4 * (7096 - 5292)))) := by decide +kernel
    obtain ⟨t, rt, at', _⟩ := jal_to (o := o) 7096 (show At 5292 v from av) op2 (by decide) (by decide)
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
variable (o : Oracle) (x : CheckInput) (f g : Nat) (t : MachineState)

/-- Stream-A start of the frontier fields (end of the records). -/
abbrev A0 : Nat := 34359738368 + 392 * x.positions.card

/-- The frontier-loop invariant after `p` entries, relative to the record-loop exit `t`. -/
structure FL (p Q A : Nat) (w : MachineState) : Prop where
  reach : Reach o t w []
  pc : At 5223 w
  x20 : w.getReg .x20 = bv (8192 + 2 * p)
  x15 : w.getReg .x15 = bv A
  alA : A % 8 = 0
  loA : A0 x ≤ A
  hiA : A ≤ A0 x + 32 * p
  x22 : w.getReg .x22 = bv (8 * (Q / 64))
  x23 : w.getReg .x23 = bv (Q % 64)
  qlo : Q0 x f g + 572 * x.positions.card ≤ Q
  qhi : Q ≤ Q0 x f g + 572 * x.positions.card + 46 * p
  regs : ∀ q, FKept q → w.getReg q = t.getReg q
  mem : ∀ c, c % 8 = 0 → c + 8 ≤ W64 → (c + 8 ≤ 16384 ∨ 49152 ≤ c) → w.getMem (bv c) = t.getMem (bv c)
  groups : ∀ i ∈ x.positions, nw w (capAddr (nodeAt i.val 15)) 4 = nw t (capAddr (nodeAt i.val 15)) 4
  slots : ∀ n, 128 ≤ n → n < 1024 → w2Bound (nw w (capAddr n) 4) 46

theorem fl_step (hf : f ≤ 1022) (hg : g ≤ f) (hk : x.positions.card ≤ 16777216)
    (t9 : t.getReg .x9 = bv 16384) (t21 : t.getReg .x21 = bv (8192 + 2 * f))
    (listed : ∀ p, p < f → (t.getHalfword (bv (8192 + 2 * p))).toNat < 1024 ∧
      ∀ i ∈ x.positions, (t.getHalfword (bv (8192 + 2 * p))).toNat ≠ nodeAt i.val 15)
    {p Q A : Nat} {w : MachineState} (h : FL o x f g t p Q A w) (hp : p < f) :
    ∃ Q' A' w', FL o x f g t (p + 1) Q' A' w' := by
  have hQ0 : Q0 x f g = 8 * (34359738368 + 392 * x.positions.card + 24 * f + 8 * g) := rfl
  have hw : (w.getHalfword (bv (8192 + 2 * p))).toNat = (t.getHalfword (bv (8192 + 2 * p))).toNat := by
    rw [half_eq (by omega) (h.mem _ (by omega) (by omega) (by omega))]
  obtain ⟨hn5, hng⟩ := listed p hp
  rw [← hw] at hn5 hng
  have la := h.loA
  have ha := h.hiA
  have aA := h.alA
  unfold A0 at la ha
  obtain ⟨u, R, A', u20, u15, u22, u23, G, B, M⟩ := front_step (Q := Q) o h.pc h.x20
    (by rw [h.regs _ (by unfold FKept FPKept; decide)]; exact t21) (by omega) (by omega) (by omega)
    (by rw [h.regs _ (by unfold FKept FPKept; decide)]; exact t9) h.x15 h.x22 h.x23 rfl hn5
    h.alA (by omega) (by omega) (by have := h.qlo; omega) (by have := h.qhi; omega)
  set n := (w.getHalfword (bv (8192 + 2 * p))).toNat with hn
  have rb : remBits n ≤ 46 := by unfold remBits; split <;> (try split) <;> omega
  have fb : frontBytes n % 8 = 0 ∧ frontBytes n ≤ 32 := by unfold frontBytes; split <;> omega
  refine ⟨Q + remBits n, A + frontBytes n, u, ⟨by simpa using h.reach.trans R, A',
    by rw [u20, show 8192 + 2 * p + 2 = 8192 + 2 * (p + 1) by ring], u15, by omega,
    by unfold A0; omega, by unfold A0; omega,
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
  · intro m hm1 hm
    by_cases same : m = n
    · subst same; unfold capAddr; exact B hm1
    · have e : nw u (capAddr m) 4 = nw w (capAddr m) 4 := by
        apply nw_congr
        intro j hj
        apply M _ (by unfold capAddr; omega) (by unfold capAddr; omega)
        unfold capAddr
        rcases Nat.lt_or_gt_of_ne same with lt | gt
        · left; omega
        · right; omega
      rw [e]; exact h.slots m hm1 hm

theorem fl_loop (hf : f ≤ 1022) (hg : g ≤ f) (hk : x.positions.card ≤ 16777216)
    (t9 : t.getReg .x9 = bv 16384) (t21 : t.getReg .x21 = bv (8192 + 2 * f))
    (listed : ∀ p, p < f → (t.getHalfword (bv (8192 + 2 * p))).toNat < 1024 ∧
      ∀ i ∈ x.positions, (t.getHalfword (bv (8192 + 2 * p))).toNat ≠ nodeAt i.val 15)
    (h0 : FL o x f g t 0 (Q0 x f g + 572 * x.positions.card) (A0 x) t) :
    ∀ p, p ≤ f → ∃ Q A w, FL o x f g t p Q A w := by
  intro p
  induction p with
  | zero => intro _; exact ⟨_, _, _, h0⟩
  | succ p ih =>
    intro hp
    obtain ⟨Q, A, w, h⟩ := ih (by omega)
    exact fl_step o x f g t hf hg hk t9 t21 listed h (by omega)

end Front

/-- The P93 `RecordedPaths` postcondition after the rows `M` already emitted. -/
def Goal (o : Oracle) (x : CheckInput) (M : List PublicRow) (e : Exit) (ts : List PublicRow) : Prop :=
  e = .success → ∀ i : {i // i ∈ x.positions},
    Nonempty (C18.Opening93 o i.val (x.values i) x.commitment (M ++ ts))

theorem goal_reach {o : Oracle} {x : CheckInput} {s t : MachineState} {M rs : List PublicRow}
    (R : Reach o s t rs) (w : WP o t (Goal o x (M ++ rs))) : WP o s (Goal o x M) :=
  wp_reach R (wp_mono w (fun e ts h ok i => by have := h ok i; rwa [List.append_assoc] at this))

theorem goal_reject {o : Oracle} {x : CheckInput} {s : MachineState} {M : List PublicRow}
    (pc : At 7096 s) : WP o s (Goal o x M) :=
  wp_mono (reject_wp o pc) (fun _ _ ne ok => absurd ok ne)

/-- The full positive branch: from the record-loop entry to the recorded openings. -/
theorem post_wp (cap : CapSpec) (o : Oracle) (x : CheckInput) {f g : Nat} {s : MachineState}
    (P : PreRecord x f g s) (pos : 0 < x.positions.card) : WP o s (Goal o x []) := by
  have hk := card_le x
  have hf := P.front
  have hg := P.gle
  rcases rl_loop o x f g s P pos x.positions.card le_rfl with ⟨u, M, R, A⟩ | ⟨t, M, h⟩
  · exact goal_reach R (goal_reject A)
  apply goal_reach h.reach
  -- facts about the record-loop exit `t`
  have tpc : At 5223 t := by have := h.pc; rwa [if_pos rfl] at this
  have treg : ∀ q, RK q → t.getReg q = s.getReg q := h.regs
  have tb : ∀ y, y < W64 → 336 ≤ y → 1024 ≤ y → (y < 4096 ∨ 4304 ≤ y) → y < 32768 → t.getByte (bv y) = s.getByte (bv y) :=
    fun y a b c scr d => h.bytes y a b (Or.inr c) scr (Or.inl d) (Or.inl (by unfold valAddr; omega))
  have twd : ∀ c, c % 8 = 0 → 1024 ≤ c → (c + 8 ≤ 4096 ∨ 4304 ≤ c) → c + 8 ≤ 32768 → t.getMem (bv c) = s.getMem (bv c) :=
    fun c al lo scr hi => word_of_bytes al (by omega) (fun y a b => tb y (by omega) (by omega) (by omega) (by omega) (by omega))
  have listed : ∀ p, p < f → (t.getHalfword (bv (8192 + 2 * p))).toNat < 1024 ∧
      ∀ i ∈ x.positions, (t.getHalfword (bv (8192 + 2 * p))).toNat ≠ nodeAt i.val 15 := by
    intro p hp
    rw [half_eq (by omega) (twd _ (by omega) (by omega) (Or.inr (by omega)) (by omega))]
    exact ⟨(P.listed p hp).2.1, (P.listed p hp).2.2⟩
  have t9 : t.getReg .x9 = bv 16384 := by rw [treg _ (by unfold RK rkList; decide)]; exact P.x9
  have t21 : t.getReg .x21 = bv (8192 + 2 * f) := by rw [treg _ (by unfold RK rkList; decide)]; exact P.x21
  have h0 : FL o x f g t 0 (Q0 x f g + 572 * x.positions.card) (A0 x) t :=
    ⟨.refl _, tpc, by rw [treg _ (by unfold RK rkList; decide)]; exact P.x20, by rw [h.x15],
      by unfold A0; omega, le_rfl, by omega,
      h.x22, h.x23, le_rfl, by omega, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
      fun n _ hn => by unfold capAddr; exact h.slots n hn⟩
  obtain ⟨Q, A, w, F⟩ := fl_loop o x f g t hf hg hk t9 t21 listed h0 f le_rfl
  have hQ0 : Q0 x f g = 8 * (34359738368 + 392 * x.positions.card + 24 * f + 8 * g) := rfl
  apply goal_reach F.reach
  -- leave the frontier loop
  have op : instr 5223 = some (.BEQ .x20 .x21 (BitVec.ofNat 13 (4 * 66))) := by decide +kernel
  obtain ⟨v, rv, av, G, MV, _⟩ := beq_to (o := o) 66 F.pc op (by decide) (by decide) (by decide)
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
  have mark : ∀ k, k < 1024 → e0.getByte (bv (1024 + k)) = s.getByte (bv (1024 + k)) := by
    intro k hk
    rw [getByte_bv _ (by omega), getByte_bv _ (by omega), ewt _ (by omega) (by omega) (by omega),
      twd _ (by omega) (by omega) (Or.inl (by omega)) (by omega)]
  have occ : ∀ i ∈ x.positions, (∀ hh, 15 ≤ hh → hh ≤ 17 →
      e0.getByte (bv (1024 + nodeAt i.val hh)) ≠ 0) ∧
      e0.getByte (bv (1024 + 32 + i.val / 2 ^ 17 / 6)) ≠ 0 ∧
      e0.getByte (bv (1024 + 16 + i.val / 2 ^ 17 / 30)) ≠ 0 := by
    intro i hi
    have hI := idx_lt i
    obtain ⟨o1, o2, o3⟩ := P.occupied i hi
    refine ⟨fun hh a b => ?_, ?_, ?_⟩
    · rw [mark _ (nodeAt_cap i.val hh hI a)]; exact o1 hh a b
    · rw [show 1024 + 32 + i.val / 2 ^ 17 / 6 = 1024 + (32 + i.val / 2 ^ 17 / 6) by omega,
        mark _ (by omega)]
      rw [show 1024 + 32 + i.val / 2 ^ 17 / 6 = 1024 + (32 + i.val / 2 ^ 17 / 6) by omega] at o2
      exact o2
    · rw [show 1024 + 16 + i.val / 2 ^ 17 / 30 = 1024 + (16 + i.val / 2 ^ 17 / 30) by omega,
        mark _ (by omega)]
      rw [show 1024 + 16 + i.val / 2 ^ 17 / 30 = 1024 + (16 + i.val / 2 ^ 17 / 30) by omega] at o3
      exact o3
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
    ⟨az, e5, e8, e9, z11, z13, z26, occ, fun n h1 hn => by rw [nwe]; exact F.slots n h1 hn, com, epad⟩
  refine wp_mono (R := Goal o x ([] ++ M ++ [] ++ [] ++ [])) (cap o x e0 entry) ?_
  intro ex ts H ok i
  obtain ⟨mid, Hp, Hc⟩ := H ok i.val i.prop
  obtain ⟨j, hj, hix, hch⟩ := P.cover i
  obtain ⟨_, salt, TR, P15⟩ := h.done j hj i.val (x.values i) hix hch
  have hI := idx_lt i.val
  have mid' : nw e0 (capAddr (nodeAt i.val.val 15)) 4 = nw t (slotOf i.val.val) 4 := by
    rw [nwe, F.groups i.val i.prop, cap_group _ hI]
  rw [mid'] at Hp
  have e1 : nodeAt i.val.val 0 = LENGTH + i.val.val := by
    unfold nodeAt LENGTH LOG_LENGTH; simp
  have P17 := seg_append (k := 0) (a := 15)
    (path_mono (c := [] ++ M ++ [] ++ [] ++ [] ++ ts) (fun r hr => by simp [hr]) P15)
    (by rw [Nat.zero_add]; exact path_mono (fun r hr => by simp [hr]) Hp)
  rw [e1] at P17
  exact ⟨⟨salt, TR.mono (fun r hr => by simp [hr]), mid, P17, Hc.mono (fun r hr => by simp [hr])⟩⟩

/-- The P93 recorded-paths property: every accepted run records an `Opening93` per position. -/
def RecordedPaths93 : Prop :=
  ∀ (o : Oracle) (x : CheckInput), x.proof.length ≤ candidate.sizes.proof →
    (checkObservation candidate o x).1.1.exit = .success →
      ∀ i : {i // i ∈ x.positions}, Nonempty (C18.Opening93
        o i.val (x.values i) x.commitment (checkObservation candidate o x).1.2)

/-- `RecordedPaths93` from the pre-record and cap obligations. -/
theorem recorded_paths_of (pre : PreRecordSpec) (cap : CapSpec) : RecordedPaths93 := by
  intro o x valid ok i
  have pos : 0 < x.positions.card := Finset.card_pos.mpr ⟨i.val, i.prop⟩
  have w : WP o (candidate.initialState .check x) (Goal o x []) := by
    rcases pre o x valid pos with ⟨t, R, A⟩ | ⟨t, f, g, R, P⟩
    · exact goal_reach R (goal_reject A)
    · exact goal_reach R (post_wp cap o x P pos)
  exact observation_of_wp o x valid w ok i

end C20C
