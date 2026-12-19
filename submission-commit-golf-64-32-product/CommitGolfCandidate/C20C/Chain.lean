import CommitGolfCandidate.C20C.Leaf
import CommitGolfCandidate.C20C.Levels
set_option linter.deprecated false

/-! # C20-C. The sixteen record levels as one graded path over the recorded rows -/
namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open GradedTwoPermutation.Checker GradedTwoPermutation.Sampling
open GradedParent.C2
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

/-! ### Paths -/

theorem path_append {step : Nat → Nat → T.State → T.State → Prop} {n h a b : Nat} {x y z : T.State}
    (p : T.Rows.Path step n h a x y) (q : T.Rows.Path step (n / 2 ^ a) (h + a) b y z) :
    T.Rows.Path step n h (a + b) x z := by
  induction p generalizing b with
  | done node height v => simpa using q
  | @next node height length child parent root first tail ih =>
    rw [show length + 1 + b = (length + b) + 1 by omega]
    refine .next first (ih ?_)
    have e1 : node / 2 / 2 ^ length = node / 2 ^ (length + 1) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
    rw [e1, show height + 1 + length = height + (length + 1) by omega]
    exact q

theorem nodeAt_div (I k a : Nat) : nodeAt I k / 2 ^ a = nodeAt I (k + a) := by
  unfold nodeAt; rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]

theorem seg_append {step : Nat → Nat → T.State → T.State → Prop} {I k a b : Nat} {x y z : T.State}
    (p : T.Rows.Path step (nodeAt I k) k a x y) (q : T.Rows.Path step (nodeAt I (k + a)) (k + a) b y z) :
    T.Rows.Path step (nodeAt I k) k (a + b) x z :=
  path_append p (by rw [nodeAt_div]; exact q)

theorem seg_cons {step : Nat → Nat → T.State → T.State → Prop} {I k m : Nat} {x y z : T.State}
    (st : step (nodeAt I k) k x y) (q : T.Rows.Path step (nodeAt I (k + 1)) (k + 1) m y z) :
    T.Rows.Path step (nodeAt I k) k (m + 1) x z :=
  .next st (by rw [nodeAt_succ]; exact q)

theorem gs_mono {a c : List PublicRow} (inc : ∀ v ∈ a, v ∈ c) {node height : Nat} {x y : T.State}
    (st : T.Rows.GradedStep a node height x y) : T.Rows.GradedStep c node height x y :=
  T.Rows.stepAt_mono inc st

theorem path_mono {a c : List PublicRow} (inc : ∀ v ∈ a, v ∈ c) {node height m : Nat} {x y : T.State}
    (p : T.Rows.Path (T.Rows.GradedStep a) node height m x y) :
    T.Rows.Path (T.Rows.GradedStep c) node height m x y :=
  T.Rows.Path.mono_step (fun _ _ _ _ st => gs_mono inc st) p

theorem grade_full : T.Rows.grade 1 = .full := rfl
theorem grade_wide {g : Nat} (h2 : 2 ≤ g) (h5 : g ≤ 5) : T.Rows.grade g = .wide := by
  unfold T.Rows.grade; rw [if_neg (by omega), if_pos h5]
theorem grade_narrow {g : Nat} (h6 : 6 ≤ g) (h8 : g ≤ 8) : T.Rows.grade g = .narrow := by
  unfold T.Rows.grade; rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega)]

/-! ### Level invariant -/

structure LI (s : MachineState) (I A Q : Nat) : Prop where
  r19 : s.getReg .x19 = bv I
  r26 : s.getReg .x26 = bv 128
  r15 : s.getReg .x15 = bv A
  r22 : s.getReg .x22 = bv (8 * (Q / 64))
  r23 : s.getReg .x23 = bv (Q % 64)
  r5 : s.getReg .x5 = 0
  r11 : s.getReg .x11 = 64
  r13 : s.getReg .x13 = 0
  pad : PadOK s

def Fr (s t : MachineState) : Prop :=
  (∀ q, Kept q → t.getReg q = s.getReg q) ∧
  (∀ a, a % 8 = 0 → a + 8 ≤ W64 → 192 ≤ a → t.getMem (bv a) = s.getMem (bv a))

theorem Fr.trans {s t u : MachineState} (a : Fr s t) (b : Fr t u) : Fr s u :=
  ⟨fun q k => by rw [b.1 q k, a.1 q k], fun x al hx lo => by rw [b.2 x al hx lo, a.2 x al hx lo]⟩

theorem kept19 : Kept .x19 := by unfold Kept; decide
theorem kept5 : Kept .x5 := by unfold Kept; decide
theorem kept11 : Kept .x11 := by unfold Kept; decide
theorem kept13 : Kept .x13 := by unfold Kept; decide

structure Bnd (A Q : Nat) : Prop where
  al : A % 8 = 0
  loA : 32768 ≤ A
  hiA : A + 32 ≤ 68719476736
  loT : 32768 * 8 ≤ Q
  hiT : 8 * (Q / 64) + 16 ≤ 68719476736

theorem stepW {o : Oracle} {s : MachineState} {p I A Q sh : Nat} (pc : At p s)
    (code : covers p (pre3 sh ++ restP 48 ++ tailN 16) = true) (inv : LI s I A Q) (hI : I < 2 ^ 24)
    (h2 : 2 ≤ sh) (h4 : sh ≤ 4) (B : Bnd A Q) :
    ∃ t L, Reach o s t L ∧ At (p + 41) t ∧ LI t I (A + 24) (Q + 48) ∧
      T.Rows.GradedStep L (nodeAt I sh) sh (BitVec.ofNat 256 (nw s 128 4)) (BitVec.ofNat 256 (nw t 128 4)) ∧
      nw t 128 4 < 2 ^ 240 ∧ Fr s t := by
  obtain ⟨t, L, S, R, A1, hS, ⟨K, hK, mem, out⟩, y26, y15, y22, y23, pad, G, M⟩ :=
    lvlP_run (o := o) (r := 48) (mk := 16) pc code inv.r19 hI (by omega) inv.r26 inv.r15 inv.r22 inv.r23
      inv.r5 inv.r11 inv.r13 inv.pad (by norm_num) (by norm_num) (by norm_num) B.al B.loA B.hiA B.loT B.hiT
  rw [show (256 : Nat) - 16 = 240 from rfl] at out
  refine ⟨t, L, R, A1, ⟨by rw [G _ kept19]; exact inv.r19, y26, y15, y22, y23,
    by rw [G _ kept5]; exact inv.r5, by rw [G _ kept11]; exact inv.r11, by rw [G _ kept13]; exact inv.r13, pad⟩,
    ?_, by rw [out]; exact Nat.mod_lt _ (by norm_num), G, M⟩
  unfold T.Rows.GradedStep
  rw [grade_wide (by omega) (by omega), out]
  exact step_wide (nw4_lt s 128) (lt_of_lt_of_le hS (by norm_num)) hK mem

theorem stepN {o : Oracle} {s : MachineState} {p I A Q sh r : Nat} (pc : At p s)
    (code : covers p (pre3 sh ++ restP r ++ tailN 18) = true) (inv : LI s I A Q) (hI : I < 2 ^ 24)
    (h5 : 5 ≤ sh) (h7 : sh ≤ 7) (hr1 : 1 ≤ r) (hr : r ≤ 48) (hX : nw s 128 4 < 2 ^ 240) (B : Bnd A Q) :
    ∃ t L, Reach o s t L ∧ At (p + 41) t ∧ LI t I (A + 24) (Q + r) ∧
      T.Rows.GradedStep L (nodeAt I sh) sh (BitVec.ofNat 256 (nw s 128 4)) (BitVec.ofNat 256 (nw t 128 4)) ∧
      nw t 128 4 < 2 ^ 238 ∧ Fr s t := by
  obtain ⟨t, L, S, R, A1, hS, ⟨K, hK, mem, out⟩, y26, y15, y22, y23, pad, G, M⟩ :=
    lvlP_run (o := o) (r := r) (mk := 18) pc code inv.r19 hI (by omega) inv.r26 inv.r15 inv.r22 inv.r23
      inv.r5 inv.r11 inv.r13 inv.pad hr1 (by omega) (by norm_num) B.al B.loA B.hiA B.loT B.hiT
  rw [show (256 : Nat) - 18 = 238 from rfl] at out
  refine ⟨t, L, R, A1, ⟨by rw [G _ kept19]; exact inv.r19, y26, y15, y22, y23,
    by rw [G _ kept5]; exact inv.r5, by rw [G _ kept11]; exact inv.r11, by rw [G _ kept13]; exact inv.r13, pad⟩,
    ?_, by rw [out]; exact Nat.mod_lt _ (by norm_num), G, M⟩
  unfold T.Rows.GradedStep
  rw [grade_narrow (by omega) (by omega), out]
  exact step_narrow hX (lt_of_lt_of_le hS (Nat.pow_le_pow_right (by norm_num) (by omega))) hK mem

theorem stepH {o : Oracle} {s : MachineState} {p I A Q hv r n mk : Nat} (h : T.H) (pc : At p s)
    (code : covers p (pre3 (hv - 1) ++ restP r ++ tailH hv n mk) = true)
    (hh : h.val + 9 = hv) (hk : T.k h = n + 1) (hb : T.b h = 256 - mk)
    (inv : LI s I A Q) (hI : I < 2 ^ 24) (hX : nw s 128 4 < 2 ^ 238)
    (hr1 : 1 ≤ r) (hr : r ≤ 46) (hmk : mk < 64) (B : Bnd A Q) :
    ∃ t L, Reach o s t L ∧ At (p + 46 + n) t ∧ LI t I (A + 24) (Q + r) ∧
      T.Rows.GradedStep L (nodeAt I (hv - 1)) (hv - 1) (BitVec.ofNat 256 (nw s 128 4))
        (BitVec.ofNat 256 (nw t 128 4)) ∧
      nw t 128 4 < 2 ^ (256 - mk) ∧ Fr s t := by
  obtain ⟨t, L, R, A1, st, bd, y26, y15, y22, y23, pad, G, M⟩ :=
    lvlH_run (o := o) h pc code hh hk hb inv.r19 hI inv.r26 inv.r15 inv.r22 inv.r23 inv.r5 inv.r11
      inv.r13 inv.pad hX hr1 hr hmk B.al B.loA B.hiA B.loT B.hiT
  refine ⟨t, L, R, A1, ⟨by rw [G _ kept19]; exact inv.r19, y26, y15, y22, y23,
    by rw [G _ kept5]; exact inv.r5, by rw [G _ kept11]; exact inv.r11, by rw [G _ kept13]; exact inv.r13, pad⟩,
    ?_, bd, G, M⟩
  unfold T.Rows.GradedStep
  rw [show hv - 1 + 1 = 9 + h.val by omega, T.Rows.grade_hard]
  exact st

/-! ### The level code in the deployed image -/

theorem code1 : covers 4437 (pre3 0 ++ restF ++ tail1) = true := by decide +kernel
theorem code2 : covers 4466 (pre3 1 ++ restF ++ tailN 16) = true := by decide +kernel
theorem code3 : covers 4494 (pre3 2 ++ restP 48 ++ tailN 16) = true := by decide +kernel
theorem code4 : covers 4535 (pre3 3 ++ restP 48 ++ tailN 16) = true := by decide +kernel
theorem code5 : covers 4576 (pre3 4 ++ restP 48 ++ tailN 16) = true := by decide +kernel
theorem code6 : covers 4617 (pre3 5 ++ restP 48 ++ tailN 18) = true := by decide +kernel
theorem code7 : covers 4658 (pre3 6 ++ restP 46 ++ tailN 18) = true := by decide +kernel
theorem code8 : covers 4699 (pre3 7 ++ restP 46 ++ tailN 18) = true := by decide +kernel
theorem code9 : covers 4740 (pre3 (9 - 1) ++ restP 46 ++ tailH 9 2 21) = true := by decide +kernel
theorem code10 : covers 4788 (pre3 (10 - 1) ++ restP 43 ++ tailH 10 5 23) = true := by decide +kernel
theorem code11 : covers 4839 (pre3 (11 - 1) ++ restP 41 ++ tailH 11 11 25) = true := by decide +kernel
theorem code12 : covers 4896 (pre3 (12 - 1) ++ restP 39 ++ tailH 12 11 25) = true := by decide +kernel
theorem code13 : covers 4953 (pre3 (13 - 1) ++ restP 39 ++ tailH 13 11 25) = true := by decide +kernel
theorem code14 : covers 5010 (pre3 (14 - 1) ++ restP 39 ++ tailH 14 11 25) = true := by decide +kernel
theorem code15 : covers 5067 (pre3 (15 - 1) ++ restP 39 ++ tailH 15 11 25) = true := by decide +kernel
theorem i5124_skip : instr 5124 = some (.JAL .x0 (BitVec.ofNat 21 (4 * (5181 - 5124)))) := by decide +kernel

end C20C
