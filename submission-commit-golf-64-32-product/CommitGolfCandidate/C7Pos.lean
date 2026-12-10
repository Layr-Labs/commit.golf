import CommitGolfCandidate.C7Leaf

/-! # C7: one opened position, from its leaf to its group root

`PI … h cb sb a rows` is the state at the start of the level whose child height is `h`: the recorded
rows hold a graded path prefix from the leaf digest at node `LENGTH + P`, height 0, to the stored value
`v` at height `h`, and `KB` holds `v` at the parity of its node next to a sibling. `cb`, `sb` bound
`v` and the sibling. Each wrapper below runs one level of the frozen image and extends the prefix by
one `GradedStep` built from the row the level records. -/

namespace CommitGolfCandidate.C7
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open CommitGolfCandidate.ShortTree CommitGolfCandidate.C2.T CommitGolfCandidate.C2.T.Rows

set_option autoImplicit false

/-! ### Paths -/

theorem path_snoc {step : Nat → Nat → State → State → Prop} {N h len : Nat} {a b c : State}
    (p : C2.T.Rows.Path step N h len a b) (s : step (N / 2 ^ len) (h + len) b c) : C2.T.Rows.Path step N h (len + 1) a c := by
  induction p generalizing c with
  | done N h v => exact C2.T.Rows.Path.next (by simpa using s) (C2.T.Rows.Path.done _ _ _)
  | @next node height length child parent root f t ih =>
    refine C2.T.Rows.Path.next f (ih ?_)
    have e : node / 2 / 2 ^ length = node / 2 ^ (length + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ']
    rw [e, show height + 1 + length = height + (length + 1) by omega]
    exact s

theorem path_rows_mono {a c : List PublicRow} (inc : ∀ v ∈ a, v ∈ c) {N h len : Nat} {x y : State}
    (p : C2.T.Rows.Path (GradedStep a) N h len x y) : C2.T.Rows.Path (GradedStep c) N h len x y :=
  C2.T.Rows.Path.mono_step (fun _ _ _ _ s => stepAt_mono inc s) p

theorem node_par (P j : Nat) (hj : j < 24) : (LENGTH + P) / 2 ^ j % 2 = P / 2 ^ j % 2 := by
  have e : LENGTH = 2 ^ j * 2 ^ (24 - j) := by
    rw [← pow_add, show j + (24 - j) = 24 by omega]
    rfl
  have z : 2 ^ (24 - j) % 2 = 0 := by
    rw [show 24 - j = (24 - j - 1) + 1 by omega, pow_succ, Nat.mul_mod_left]
  rw [e, Nat.mul_add_div (by positivity), Nat.add_mod, z, Nat.zero_add, Nat.mod_mod]

theorem padLow_lt (x : BitVec 256) : (padLow x).toNat < 2 ^ 240 := by
  unfold padLow
  rw [BitVec.toNat_append]
  simpa using (low240 x).isLt

theorem narrowStore_lt (x : BitVec 256) : (narrowStore x).toNat < 2 ^ 238 := by
  unfold narrowStore
  rw [BitVec.toNat_append]
  simpa using (low238 x).isLt

theorem hardStore_lt (h : H) (x : BitVec 256) : (hardStore h x).toNat < 2 ^ 235 := by
  rw [hardStore_toNat]
  unfold low
  exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by decide) (b_le h))

/-! ### The level invariant -/

/-- The registers a position may change. -/
def posRegs : List Reg :=
  [.x1, .x6, .x7, .x10, .x11, .x12, .x13, .x22, .x23, .x24, .x27, .x28, .x29, .x30, .x31]

theorem lv_pos : ∀ g : Reg, g ∈ lvRegs → g ∈ posRegs := by decide

theorem leaf_pos : ∀ g : Reg, g ∈ leafRegs → g ∈ posRegs := by decide

structure PI (oracle : Oracle) (a0 : AS) (rows0 : List PublicRow) (P : Nat) (leaf : State) (h cb sb : Nat)
    (a : AS) (rows : List PublicRow) : Prop where
  lr : LR a
  x27 : a.get .x27 = BitVec.ofNat 64 P
  regs : ∀ g, g ∉ posRegs → a.get g = a0.get g
  mem : ∀ X, X < 320 ∨ 394 ≤ X → a.m X = a0.m X
  pad : Pad a.m
  grow : ∀ x ∈ rows0, x ∈ rows
  path : ∃ v s, C2.T.Rows.Path (GradedStep rows) (LENGTH + P) 0 h leaf v ∧ KB a.m (P / 2 ^ h % 2) v s ∧
    v.toNat < 2 ^ cb ∧ s.toNat < 2 ^ sb

/-- Frame facts of a level that writes only `KB`. -/
theorem PI.next_kb {oracle : Oracle} {a0 : AS} {rows0 : List PublicRow} {P : Nat} {leaf : State}
    {h cb sb h' cb' sb' : Nat} {a a' : AS} {rows rows' : List PublicRow}
    (pi : PI oracle a0 rows0 P leaf h cb sb a rows) (hg : ∀ g, g ∉ lvRegs → a'.get g = a.get g)
    (hm : ∀ X, X < 320 ∨ 328 ≤ X → a'.m X = a.m X) (inc : ∀ x ∈ rows, x ∈ rows')
    (path : ∃ v s, C2.T.Rows.Path (GradedStep rows') (LENGTH + P) 0 h' leaf v ∧ KB a'.m (P / 2 ^ h' % 2) v s ∧
      v.toNat < 2 ^ cb' ∧ s.toNat < 2 ^ sb') :
    PI oracle a0 rows0 P leaf h' cb' sb' a' rows' :=
  ⟨LR.of_frame pi.lr hg, (hg _ (by decide)).trans pi.x27,
    fun g hg' => (hg g (fun h => hg' (lv_pos g h))).trans (pi.regs g hg'),
    fun X hX => (hm X (by omega)).trans (pi.mem X hX),
    pad_congr pi.pad (fun X h1 h2 => hm X (by omega)) (by rw [hm 335 (by omega)]; exact pi.pad.2.2.2),
    fun x hx => inc x (pi.grow x hx), path⟩

/-! ### The level wrappers -/

/-- Level 1 (parent height 1, the full reply). -/
theorem pos_full (oracle : Oracle) {w : Nat} (hc : CodeAt w lvFull) (hw : w + 17 ≤ 5830)
    {a0 : AS} {rows0 : List PublicRow} {P : Nat} {leaf : State} {cb sb : Nat} (hP : P < 2 ^ 24)
    {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * w)
    (pi : PI oracle a0 rows0 P leaf 0 cb sb a rows) {R : Cfg → Prop}
    (hR : ∀ (st' : MachineState) (a' : AS) (rows' : List PublicRow), Sim st' a' →
      st'.pc.toNat = 4096 + 4 * (w + 17) → PI oracle a0 rows0 P leaf 1 256 256 a' rows' → R (st', rows')) :
    Reach oracle (st, rows) R := by
  obtain ⟨v, s, path, kb, -, -⟩ := pi.path
  refine lvl_full oracle hc hw hs hpc pi.lr hP pi.x27 ?_
  intro st' a' hs1 hpc1 hg1 hm1 ⟨s', kb'⟩
  have key : packWords8 (window a.m 320) = pathPair ((LENGTH + P) / 2 ^ 0) v s :=
    pack_kb kb (node_par P 0 (by omega))
  have inc : ∀ x ∈ rows, x ∈ rows ++ [.compression (packWords8 (window a.m 320))
      (oracle.compression (packWords8 (window a.m 320)))] := fun x hx => List.mem_append_left _ hx
  refine hR st' a' _ hs1 hpc1 (pi.next_kb hg1 hm1 inc ⟨_, s', path_snoc (path_rows_mono inc path) ?_, kb',
    BitVec.isLt _, BitVec.isLt _⟩)
  refine ⟨s, _, ?_, rfl⟩
  show PublicRow.compression _ _ ∈ _
  rw [← key]
  exact List.mem_append_right _ (List.mem_singleton.2 rfl)

/-- A wide level (parent height `h + 1` in 2–5). -/
theorem pos_wide (oracle : Oracle) {w h o : Nat} (hc : CodeAt w (lvWide (h + 1) o ++ bitRead 48))
    (hw : w + 34 ≤ 5830) (hh : h + 1 < 24) (ho : o + 16 < 2048) (hg : grade (0 + h + 1) = .wide)
    {a0 : AS} {rows0 : List PublicRow} {P : Nat} {leaf : State} {cb sb : Nat} (hP : P < 2 ^ 24)
    {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * w)
    (pi : PI oracle a0 rows0 P leaf h cb sb a rows) {R : Cfg → Prop}
    (hR : ∀ (st' : MachineState) (a' : AS) (rows' : List PublicRow), Sim st' a' →
      st'.pc.toNat = 4096 + 4 * (w + 34) → PI oracle a0 rows0 P leaf (h + 1) 240 240 a' rows' → R (st', rows')) :
    Reach oracle (st, rows) R := by
  obtain ⟨v, s, path, kb, -, -⟩ := pi.path
  refine lvl_wide oracle hc hw (by omega) hh ho hs hpc pi.lr hP pi.x27 ?_
  intro st' a' hs1 hpc1 hg1 hm1 ⟨s', hs', kb'⟩
  have key : packWords8 (window a.m 320) = pathPair ((LENGTH + P) / 2 ^ h) v s :=
    pack_kb kb (node_par P h (by omega))
  have inc : ∀ x ∈ rows, x ∈ rows ++ [.compression (packWords8 (window a.m 320))
      (oracle.compression (packWords8 (window a.m 320)))] := fun x hx => List.mem_append_left _ hx
  refine hR st' a' _ hs1 hpc1 (pi.next_kb hg1 hm1 inc ⟨_, s', path_snoc (path_rows_mono inc path) ?_, kb',
    padLow_lt _, hs'⟩)
  show StepAt _ (grade (0 + h + 1)) _ _ _
  rw [hg]
  refine ⟨s, _, ?_, rfl⟩
  show PublicRow.compression _ _ ∈ _
  rw [← key]
  exact List.mem_append_right _ (List.mem_singleton.2 rfl)

/-- A narrow level (parent height `h + 1` in 6–8). -/
theorem pos_narrow (oracle : Oracle) {w h o : Nat} (hc : CodeAt w (lvNarrow (h + 1) o ++ bitRead 46))
    (hw : w + 36 ≤ 5830) (hh : h + 1 < 24) (ho : o + 16 < 2048) (hg : grade (0 + h + 1) = .narrow)
    {a0 : AS} {rows0 : List PublicRow} {P : Nat} {leaf : State} {cb sb : Nat} (hcb : cb ≤ 240) (hsb : sb ≤ 240)
    (hP : P < 2 ^ 24)
    {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * w)
    (pi : PI oracle a0 rows0 P leaf h cb sb a rows) {R : Cfg → Prop}
    (hR : ∀ (st' : MachineState) (a' : AS) (rows' : List PublicRow), Sim st' a' →
      st'.pc.toNat = 4096 + 4 * (w + 36) → PI oracle a0 rows0 P leaf (h + 1) 238 238 a' rows' → R (st', rows')) :
    Reach oracle (st, rows) R := by
  obtain ⟨v, s, path, kb, hv, hsv⟩ := pi.path
  refine lvl_narrow oracle hc hw (by omega) hh ho hs hpc pi.lr hP pi.x27 ?_
  intro st' a' hs1 hpc1 hg1 hm1 ⟨s', hs', kb'⟩
  have key : packWords8 (window a.m 320) = pathPair ((LENGTH + P) / 2 ^ h) v s :=
    pack_kb kb (node_par P h (by omega))
  have inc : ∀ x ∈ rows, x ∈ rows ++ [.compression (packWords8 (window a.m 320))
      (oracle.compression (packWords8 (window a.m 320)))] := fun x hx => List.mem_append_left _ hx
  refine hR st' a' _ hs1 hpc1 (pi.next_kb hg1 hm1 inc ⟨_, s', path_snoc (path_rows_mono inc path) ?_, kb',
    narrowStore_lt _, hs'⟩)
  show StepAt _ (grade (0 + h + 1)) _ _ _
  rw [hg]
  refine ⟨s, _, ?_, ?_, rfl⟩
  · show PublicRow.compression _ _ ∈ _
    rw [← key]
    exact List.mem_append_right _ (List.mem_singleton.2 rfl)
  · exact u_pathPair _ _ _ (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hcb))
      (lt_of_lt_of_le hsv (Nat.pow_le_pow_right (by decide) hsb))

/-- A hardened level (parent height `9 + hh`). -/
theorem pos_hard (oracle : Oracle) (hh : H) {w o r : Nat}
    (hc : CodeAt w (lvHard (hh.val + 9) (k hh - 2) (2 ^ (b hh - 224) - 1) o ++ bitRead r))
    (hw : w + k hh + 41 ≤ 5830) (hr1 : 1 ≤ r) (hr2 : r ≤ 46) (ho : o + 16 < 2048)
    {a0 : AS} {rows0 : List PublicRow} {P : Nat} {leaf : State} {cb sb : Nat} (hcb : cb ≤ 238) (hsb : sb ≤ 238)
    (hP : P < 2 ^ 24)
    {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * w)
    (pi : PI oracle a0 rows0 P leaf (hh.val + 8) cb sb a rows) {R : Cfg → Prop}
    (hR : ∀ (st' : MachineState) (a' : AS) (rows' : List PublicRow), Sim st' a' →
      st'.pc.toNat = 4096 + 4 * (w + k hh + 41) → PI oracle a0 rows0 P leaf (hh.val + 9) 235 (192 + r) a' rows' →
      R (st', rows')) :
    Reach oracle (st, rows) R := by
  obtain ⟨v, s, path, kb, hv, hsv⟩ := pi.path
  have hv' : v.toNat < 2 ^ 238 := lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hcb)
  have hs' : s.toNat < 2 ^ 238 := lt_of_lt_of_le hsv (Nat.pow_le_pow_right (by decide) hsb)
  refine lvl_hard oracle hh hc hw hr1 (by omega) ho hs hpc pi.lr hP pi.x27 kb
    (node_par P (hh.val + 8) (by have := hh.isLt; omega)) hv' hs' pi.pad ?_
  intro st' a' rows' hs1 hpc1 hg1 hm1 hpad1 hinc hchain ⟨s', hs'', kb'⟩
  refine hR st' a' rows' hs1 hpc1 ⟨LR.of_frame pi.lr hg1, (hg1 _ (by decide)).trans pi.x27,
    fun g hg' => (hg1 g (fun h => hg' (lv_pos g h))).trans (pi.regs g hg'),
    fun X hX => (hm1 X (by omega)).trans (pi.mem X hX), hpad1, fun x hx => hinc x (pi.grow x hx),
    ⟨_, s', path_snoc (path_rows_mono hinc path) ?_, kb', hardStore_lt _ _, hs''⟩⟩
  show StepAt _ (grade (0 + (hh.val + 8) + 1)) _ _ _
  rw [show 0 + (hh.val + 8) + 1 = 9 + hh.val by omega, grade_hard]
  exact ⟨canonical_of_lt hv', c238 s, _, ⟨hardKey_first _ _ _ _, oracle.compression, hchain, rfl⟩, rfl⟩

/-- The state at the group-root block: the path reaches height 16 with the group root in `GR`. -/
structure PG (oracle : Oracle) (a0 : AS) (rows0 : List PublicRow) (P : Nat) (leaf : State) (a : AS)
    (rows : List PublicRow) : Prop where
  lr : LR a
  x27 : a.get .x27 = BitVec.ofNat 64 P
  regs : ∀ g, g ∉ posRegs → a.get g = a0.get g
  mem : ∀ X, X < 320 ∨ 398 ≤ X → a.m X = a0.m X
  pad : Pad a.m
  grow : ∀ x ∈ rows0, x ∈ rows
  path : C2.T.Rows.Path (GradedStep rows) (LENGTH + P) 0 16 leaf (W4 a.m 394)
  small : (W4 a.m 394).toNat < 2 ^ 235

/-- Level 16 (parent height 16), whose parent is the group root. -/
theorem pos_16 (oracle : Oracle) {w : Nat} (hc : CodeAt w lv16) (hw : w + 24 ≤ 5830)
    {a0 : AS} {rows0 : List PublicRow} {P : Nat} {leaf : State} {cb sb : Nat} (hcb : cb ≤ 238) (hsb : sb ≤ 238)
    {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * w)
    (pi : PI oracle a0 rows0 P leaf 15 cb sb a rows) {R : Cfg → Prop}
    (hR : ∀ (st' : MachineState) (a' : AS) (rows' : List PublicRow), Sim st' a' →
      st'.pc.toNat = 4096 + 4 * (w + 24) → PG oracle a0 rows0 P leaf a' rows' → R (st', rows')) :
    Reach oracle (st, rows) R := by
  obtain ⟨v, s, path, kb, hv, hsv⟩ := pi.path
  have hv' : v.toNat < 2 ^ 238 := lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hcb)
  have hs' : s.toNat < 2 ^ 238 := lt_of_lt_of_le hsv (Nat.pow_le_pow_right (by decide) hsb)
  refine lvl_16 oracle hc hw hs hpc pi.lr kb (node_par P 15 (by omega)) hv' hs' pi.pad ?_
  intro st' a' rows' hs1 hpc1 hg1 hm1 hpad1 hinc hchain hgr
  refine hR st' a' rows' hs1 hpc1 ⟨LR.of_frame pi.lr hg1, (hg1 _ (by decide)).trans pi.x27,
    fun g hg' => (hg1 g (fun h => hg' (lv_pos g h))).trans (pi.regs g hg'),
    fun X hX => (hm1 X (by omega)).trans (pi.mem X (by omega)), hpad1, fun x hx => hinc x (pi.grow x hx),
    ?_, by rw [hgr]; exact hardStore_lt _ _⟩
  rw [hgr]
  refine path_snoc (path_rows_mono hinc path) ?_
  show StepAt _ (grade (0 + 15 + 1)) _ _ _
  rw [show 0 + 15 + 1 = 9 + (7 : H).val from rfl, grade_hard]
  exact ⟨canonical_of_lt hv', c238 s, _, ⟨hardKey_first _ _ _ _, oracle.compression, hchain, rfl⟩, rfl⟩

/-! ### The code of the record loop, checked against the image -/

def disp : List Instr := [.LD .x27 .x14 0#12, .ANDI .x6 .x27 1#12]

set_option maxRecDepth 20000 in
theorem code_leafE : CodeAt 4919 (leafE ++ [.JAL .x0 316#21]) := codeAt_A (m := 40) (by rfl) (by decide)
set_option maxRecDepth 20000 in
theorem code_leafO : CodeAt 4999 (leafO) := codeAt_A (m := 120) (by rfl) (by decide)
set_option maxRecDepth 20000 in
theorem code_l1 : CodeAt 5077 (lvFull) := codeAt_A (m := 198) (by rfl) (by decide)
set_option maxRecDepth 20000 in
theorem code_l2 : CodeAt 5094 (lvWide 2 80 ++ bitRead 48) := codeAt_A (m := 215) (by rfl) (by decide)
set_option maxRecDepth 20000 in
theorem code_l3 : CodeAt 5128 (lvWide 3 104 ++ bitRead 48) := codeAt_A (m := 249) (by rfl) (by decide)
set_option maxRecDepth 20000 in
theorem code_l4 : CodeAt 5162 (lvWide 4 128 ++ bitRead 48) := codeAt_A (m := 283) (by rfl) (by decide)
set_option maxRecDepth 20000 in
theorem code_l5 : CodeAt 5196 (lvWide 5 152 ++ bitRead 48) := codeAt_A (m := 317) (by rfl) (by decide)
set_option maxRecDepth 20000 in
theorem code_l6 : CodeAt 5230 (lvNarrow 6 176 ++ bitRead 46) := codeAt_A (m := 351) (by rfl) (by decide)
set_option maxRecDepth 20000 in
theorem code_l7 : CodeAt 5266 (lvNarrow 7 200 ++ bitRead 46) := codeAt_A (m := 387) (by rfl) (by decide)
set_option maxRecDepth 20000 in
theorem code_l8 : CodeAt 5302 (lvNarrow 8 224 ++ bitRead 46) := codeAt_A (m := 423) (by rfl) (by decide)
set_option maxRecDepth 20000 in
theorem code_l9 : CodeAt 5338 (lvHard 9 1 2047 248 ++ bitRead 43) := codeAt_A (m := 459) (by rfl) (by decide)
set_option maxRecDepth 20000 in
theorem code_l10 : CodeAt 5382 (lvHard 10 4 511 272 ++ bitRead 41) := codeAt_A (m := 503) (by rfl) (by decide)
set_option maxRecDepth 20000 in
theorem code_l11 : CodeAt 5429 (lvHard 11 7 255 296 ++ bitRead 40) := codeAt_A (m := 550) (by rfl) (by decide)
set_option maxRecDepth 20000 in
theorem code_l12 : CodeAt 5479 (lvHard 12 10 127 320 ++ bitRead 39) := codeAt_A (m := 600) (by rfl) (by decide)
set_option maxRecDepth 20000 in
theorem code_l13 : CodeAt 5532 (lvHard 13 10 127 344 ++ bitRead 39) := codeAt_A (m := 653) (by rfl) (by decide)
set_option maxRecDepth 20000 in
theorem code_l14 : CodeAt 5585 (lvHard 14 10 127 368 ++ bitRead 39) := codeAt_A (m := 706) (by rfl) (by decide)
set_option maxRecDepth 20000 in
theorem code_l15 : CodeAt 5638 (lvHard 15 10 127 392 ++ bitRead 39) := codeAt_A (m := 759) (by rfl) (by decide)
set_option maxRecDepth 20000 in
theorem code_l16 : CodeAt 5691 (lv16) := codeAt_A (m := 812) (by rfl) (by decide)
set_option maxRecDepth 20000 in
theorem code_disp : CodeAt 4916 (disp ++ [.BNE .x6 .x0 324#13]) := codeAt_A (m := 37) (by rfl) (by decide)

/-! ### Heights 0–16 -/

set_option maxHeartbeats 1000000 in
/-- **Levels 1–16** of one position, from `PI` at height 0 (word 5077) to `PG` (word 5715). -/
theorem pos_levels (oracle : Oracle) {a0 : AS} {rows0 : List PublicRow} {P : Nat} {leaf : State} {cb sb : Nat}
    (hP : P < 2 ^ 24) {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a)
    (hpc : st.pc.toNat = 4096 + 4 * 5077) (pi : PI oracle a0 rows0 P leaf 0 cb sb a rows) {R : Cfg → Prop}
    (hR : ∀ (st' : MachineState) (a' : AS) (rows' : List PublicRow), Sim st' a' →
      st'.pc.toNat = 4096 + 4 * 5715 → PG oracle a0 rows0 P leaf a' rows' → R (st', rows')) :
    Reach oracle (st, rows) R := by
  refine Reach.bind (Q := fun c => Reach oracle c R) (pos_full oracle code_l1 (by norm_num) hP hs hpc pi ?_) (fun _ h => h)
  intro st a rows hs hpc pi
  refine Reach.bind (Q := fun c => Reach oracle c R) (pos_wide oracle (h := 1) code_l2 (by norm_num) (by norm_num) (by norm_num) rfl hP hs hpc pi ?_) (fun _ h => h)
  intro st a rows hs hpc pi
  refine Reach.bind (Q := fun c => Reach oracle c R) (pos_wide oracle (h := 2) code_l3 (by norm_num) (by norm_num) (by norm_num) rfl hP hs hpc pi ?_) (fun _ h => h)
  intro st a rows hs hpc pi
  refine Reach.bind (Q := fun c => Reach oracle c R) (pos_wide oracle (h := 3) code_l4 (by norm_num) (by norm_num) (by norm_num) rfl hP hs hpc pi ?_) (fun _ h => h)
  intro st a rows hs hpc pi
  refine Reach.bind (Q := fun c => Reach oracle c R) (pos_wide oracle (h := 4) code_l5 (by norm_num) (by norm_num) (by norm_num) rfl hP hs hpc pi ?_) (fun _ h => h)
  intro st a rows hs hpc pi
  refine Reach.bind (Q := fun c => Reach oracle c R) (pos_narrow oracle (h := 5) code_l6 (by norm_num) (by norm_num) (by norm_num) rfl le_rfl le_rfl hP hs hpc
    pi ?_) (fun _ h => h)
  intro st a rows hs hpc pi
  refine Reach.bind (Q := fun c => Reach oracle c R) (pos_narrow oracle (h := 6) code_l7 (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) hP hs hpc pi ?_) (fun _ h => h)
  intro st a rows hs hpc pi
  refine Reach.bind (Q := fun c => Reach oracle c R) (pos_narrow oracle (h := 7) code_l8 (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) hP hs hpc pi ?_) (fun _ h => h)
  intro st a rows hs hpc pi
  refine Reach.bind (Q := fun c => Reach oracle c R) (pos_hard oracle 0 code_l9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hP hs
    hpc pi ?_) (fun _ h => h)
  intro st a rows hs hpc pi
  refine Reach.bind (Q := fun c => Reach oracle c R) (pos_hard oracle 1 code_l10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hP hs
    hpc pi ?_) (fun _ h => h)
  intro st a rows hs hpc pi
  refine Reach.bind (Q := fun c => Reach oracle c R) (pos_hard oracle 2 code_l11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hP hs
    hpc pi ?_) (fun _ h => h)
  intro st a rows hs hpc pi
  refine Reach.bind (Q := fun c => Reach oracle c R) (pos_hard oracle 3 code_l12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hP hs
    hpc pi ?_) (fun _ h => h)
  intro st a rows hs hpc pi
  refine Reach.bind (Q := fun c => Reach oracle c R) (pos_hard oracle 4 code_l13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hP hs
    hpc pi ?_) (fun _ h => h)
  intro st a rows hs hpc pi
  refine Reach.bind (Q := fun c => Reach oracle c R) (pos_hard oracle 5 code_l14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hP hs
    hpc pi ?_) (fun _ h => h)
  intro st a rows hs hpc pi
  refine Reach.bind (Q := fun c => Reach oracle c R) (pos_hard oracle 6 code_l15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hP hs
    hpc pi ?_) (fun _ h => h)
  intro st a rows hs hpc pi
  exact pos_16 oracle code_l16 (by norm_num) (by decide) (by decide) hs hpc pi hR

end CommitGolfCandidate.C7
