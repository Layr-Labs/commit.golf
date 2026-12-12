import CommitGolfCandidate.GradedReference.C6Absint

/-! # C6: the table checker and its soundness

A table assigns every word index `pc ≥ base` an abstract state, a region and a weight. `entryOK`
checks one entry against the instruction at that index:

* stores and oracle replies write only at or above `2560` (so the mark array and frontier list
  survive arbitrary replies);
* every successor's abstract post-state is below the successor's table state (after the declared
  overrides of a hand-proved edge);
* an edge that is not declared hand-proved stays in its region (or enters the zero region `0`),
  does not write a register its region's ghost facts read (`foot`), and does not increase the
  weight; a public call strictly decreases it.

`entryOK` is evaluated by the kernel on the concrete table (`C6Table`); the theorems here turn a
passing entry into facts about the official `ordinaryStep` and `writeOracleAnswer`. -/

namespace GradedParent.C6
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64

set_option autoImplicit false

structure Entry where
  st : AState
  region : Nat
  w : Nat

structure Manual where
  src : Nat
  dst : Nat
  ov : AState

/-- First word index covered by the table. -/
def base : Nat := 4879

/-- Registers (by number) that each region's ghost facts and potential read. -/
def foot : Nat → List Nat
  | 1 => [6, 18] | 2 => [18, 3] | 3 => [18, 3, 15] | 4 => [3, 15]
  | 5 => [3, 15, 14] | 6 => [3, 15, 14] | 7 => [3, 15, 14] | 8 => [3]
  | 9 => [3, 6] | 10 => [3, 6] | 11 => [6, 7] | 12 => [6, 7, 28] | 13 => [6, 7] | 14 => [6, 7]
  | 15 => [6, 7] | 16 => [6, 7] | _ => []

def manualOv (man : List Manual) (s d : Nat) : Option AState :=
  (man.find? (fun m => m.src == s && m.dst == d)).map (·.ov)

def destOK (fp : List Nat) : Option Reg → Bool
  | none => true
  | some r => !(fp.contains r.toNat)

def edgeOK (tab : List Entry) (man : List Manual) (pc : Nat) (e : Entry) (call : Bool)
    (dest : Option Reg) (q : Nat × AState) : Bool :=
  decide (base ≤ q.1) &&
  match tab[q.1 - base]? with
  | none => false
  | some e' =>
    match manualOv man pc q.1 with
    | some ov => ale (ov ++ q.2) e'.st
    | none => ale q.2 e'.st && ((!call && e'.region == 0) || (e'.region == e.region &&
        destOK (foot e.region) dest && (if call then decide (e'.w + 1 ≤ e.w) else decide (e'.w ≤ e.w))))

def entryOK (tab : List Entry) (man : List Manual) (pc : Nat) (e : Entry) (i : Instr) : Bool :=
  if i = .ECALL then
    decide (1 ≤ (rv e.st .x5).lo) ||
      (writeOK (some (rv e.st .x12, 200)) && edgeOK tab man pc e true none (pc + 1, e.st))
  else
    match absStep pc e.st i with
    | none => false
    | some s => writeOK s.write && s.succs.all (edgeOK tab man pc e false s.dest)

def allOK (tab : List Entry) (man : List Manual) : Nat → List Entry → List Instr → Bool
  | k, e :: es, i :: is => entryOK tab man (base + k) e i && allOK tab man (k + 1) es is
  | _, [], [] => true
  | _, _ :: _, [] => false
  | _, [], _ :: _ => false

theorem allOK_get {tab : List Entry} {man : List Manual} :
    ∀ (es : List Entry) (is : List Instr) (k : Nat), allOK tab man k es is = true →
      ∀ (n : Nat) (e : Entry) (i : Instr), es[n]? = some e → is[n]? = some i →
        entryOK tab man (base + k + n) e i = true := by
  intro es
  induction es with
  | nil => intro is k _ n e i he; simp at he
  | cons e0 es ih =>
    intro is k h n e i he hi
    cases is with
    | nil => simp [allOK] at h
    | cons i0 is =>
      simp only [allOK, Bool.and_eq_true] at h
      cases n with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at he hi
        subst he hi
        simpa using h.1
      | succ n =>
        simp only [List.getElem?_cons_succ] at he hi
        have := ih is (k + 1) h.2 n e i he hi
        rwa [show base + (k + 1) + n = base + k + (n + 1) by omega] at this

/-- Overrides: an abstract state prefixed by facts proved separately. -/
theorem holds_override {a : AState} {st : MachineState} (h : Holds a st) :
    ∀ (ov : AState), (∀ p ∈ ov, ∀ r : Reg, r.toNat = p.1 → p.2.Mem (st.getReg r).toNat) →
      Holds (ov ++ a) st := by
  intro ov
  induction ov with
  | nil => intro _; simpa using h
  | cons p rest ih =>
    intro hov r
    simp only [List.cons_append, aget]
    split
    · rename_i hp
      exact hov p List.mem_cons_self r hp.symm
    · exact ih (fun q hq => hov q (List.mem_cons_of_mem _ hq)) r

theorem destOK_spec {fp : List Nat} {dest : Option Reg} (h : destOK fp dest = true) (r : Reg)
    (hr : r.toNat ∈ fp) : dest ≠ some r := by
  intro hd
  subst hd
  simp [destOK] at h
  exact h hr

theorem edge_unpack {tab : List Entry} {man : List Manual} {pc : Nat} {e : Entry} {call : Bool}
    {dest : Option Reg} {q : Nat × AState} (h : edgeOK tab man pc e call dest q = true) :
    base ≤ q.1 ∧ ∃ e', tab[q.1 - base]? = some e' ∧
      ((∃ ov, manualOv man pc q.1 = some ov ∧ ale (ov ++ q.2) e'.st = true) ∨
       (manualOv man pc q.1 = none ∧ ale q.2 e'.st = true ∧
         ((call = false ∧ e'.region = 0) ∨ (e'.region = e.region ∧ destOK (foot e.region) dest = true ∧
           (if call then e'.w + 1 ≤ e.w else e'.w ≤ e.w))))) := by
  unfold edgeOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hb, h⟩ := h
  refine ⟨hb, ?_⟩
  split at h
  · simp at h
  · rename_i e' he'
    refine ⟨e', he', ?_⟩
    split at h
    · rename_i ov hov
      exact Or.inl ⟨ov, hov, h⟩
    · rename_i hov
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      obtain ⟨h1, h2⟩ := h
      refine Or.inr ⟨hov, h1, ?_⟩
      rcases h2 with ⟨hc, z⟩ | ⟨⟨hr, hd⟩, hw⟩
      · exact Or.inl ⟨by simpa using hc, z⟩
      · refine Or.inr ⟨hr, hd, ?_⟩
        cases call <;> simpa using hw

/-- What a checked entry guarantees about one transition to `nxt`. -/
def SuccFacts (tab : List Entry) (man : List Manual) (pc : Nat) (e : Entry) (call : Bool)
    (st nxt : MachineState) : Prop :=
  ∃ q e', base ≤ q ∧ tab[q - base]? = some e' ∧ nxt.pc.toNat = 4096 + 4 * q ∧ LowFrame st nxt ∧
    ((∃ ov a, manualOv man pc q = some ov ∧ Holds a nxt ∧ ale (ov ++ a) e'.st = true) ∨
     (manualOv man pc q = none ∧ Holds e'.st nxt ∧
       ((call = false ∧ e'.region = 0) ∨ (e'.region = e.region ∧
         (if call then e'.w + 1 ≤ e.w else e'.w ≤ e.w) ∧
         ∀ r : Reg, r.toNat ∈ foot e.region → nxt.getReg r = st.getReg r))))

theorem succ_of_edge {tab : List Entry} {man : List Manual} {pc : Nat} {e : Entry} {call : Bool}
    {dest : Option Reg} {q : Nat × AState} {st nxt : MachineState}
    (h : edgeOK tab man pc e call dest q = true) (hpc : nxt.pc.toNat = 4096 + 4 * q.1)
    (hH : Holds q.2 nxt) (regs : ∀ r : Reg, dest ≠ some r → nxt.getReg r = st.getReg r)
    (frame : LowFrame st nxt) : SuccFacts tab man pc e call st nxt := by
  obtain ⟨hb, e', he', rest⟩ := edge_unpack h
  refine ⟨q.1, e', hb, he', hpc, frame, ?_⟩
  rcases rest with ⟨ov, hov, hale⟩ | ⟨hov, hale, hreg⟩
  · exact Or.inl ⟨ov, q.2, hov, hH, hale⟩
  · refine Or.inr ⟨hov, holds_of_ale hH hale, ?_⟩
    rcases hreg with z | ⟨hr, hd, hw⟩
    · exact Or.inl z
    · exact Or.inr ⟨hr, hw, fun r hm => regs r (destOK_spec hd r hm)⟩

/-- **One ordinary step** from a checked entry. -/
theorem step_sound {tab : List Entry} {man : List Manual} {pc : Nat} {e : Entry} {i : Instr}
    {st nxt : MachineState} (hok : entryOK tab man pc e i = true)
    (hpc : st.pc.toNat = 4096 + 4 * pc) (small : 4096 + 4 * pc + 4 < 18446744073709551616)
    (hH : Holds e.st st) (hG : G2 st) (hstep : ordinaryStep st (.base i) = some nxt) :
    SuccFacts tab man pc e false st nxt := by
  unfold entryOK at hok
  split at hok
  · rename_i hi
    subst hi
    simp [ordinaryStep] at hstep
  · split at hok
    · simp at hok
    · rename_i s hs
      simp only [Bool.and_eq_true, List.all_eq_true] at hok
      obtain ⟨hw, hall⟩ := hok
      obtain ⟨q, hq, hqpc, hqH, regs, frame⟩ := absStep_sound hs hpc small hH hG hw hstep
      exact succ_of_edge (hall q hq) hqpc hqH regs frame

/-- **One public call** from a checked entry, for every reply. -/
theorem call_sound {tab : List Entry} {man : List Manual} {pc : Nat} {e : Entry} {st : MachineState}
    (hok : entryOK tab man pc e .ECALL = true)
    (hpc : st.pc.toNat = 4096 + 4 * pc) (small : 4096 + 4 * pc + 4 < 18446744073709551616)
    (hH : Holds e.st st) (hx5 : st.getReg .x5 = 0)
    (input : PublicSpec.Domain) (answer : PublicSpec.Range input) :
    SuccFacts tab man pc e true st (writeOracleAnswer st (st.getReg .x12) input answer) := by
  unfold entryOK at hok
  simp only [ite_true, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hok
  rcases hok with halt | ⟨hw, hedge⟩
  · have m := rv_mem hH .x5
    rw [hx5] at m
    have := m.1
    simp at this
    omega
  · obtain ⟨p1, p2, p3, p4⟩ := ecall_sound hpc small hH hw input answer
    exact succ_of_edge hedge p1 p2 (fun r _ => p3 r) p4

end GradedParent.C6
