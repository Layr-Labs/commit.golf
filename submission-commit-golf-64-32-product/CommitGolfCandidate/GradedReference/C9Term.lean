import CommitGolfCandidate.GradedReference.C6Budget
import CommitGolfCandidate.GradedReference.C8Cert

/-! # C9: `CheckTerminates` for the frozen check image

**Generic part.** A *step potential* (`StepPotential`) is a reply-independent invariant `I` and a
natural number `P` that strictly decreases at every ordinary step and at every public call from an
`I`-state. Then every coin-free execution from an `I`-state with `P < fuel` ends with `success` or
`failure`, never `unfinished` (`execute_finishes`). `checkTerminates_of_potential` turns this into
the official-semantics premise `C8.CheckTerminates s` (oversized proofs included: they are rejected
without running).

**Concrete part.** The invariant is C6's check-image invariant `C6.Inv K`, already proved preserved by
every step (`C6.potential`). The potential `SP K` is the distance of the current word to the end of
its part of the image plus, for each of the four loops, its back-edge weight times its remaining
iterations:

* positions loop (back-edge 30 → 20, weight 11), remaining `K − 1 − i`, `i` read from `t1`;
* record loop (5749 → 4916, weight 834), remaining `K − 1 − j`, `j` read from `a4` (C6 `jOf`);
* frontier loop (5788 → 5754, weight 35), remaining `(gp − t1)/8 − 1`, at most 254 (`gp ≤ 2552`);
* cap loop (5807 → 5795, weight 13), remaining `t2 − 1`, at most 254.

Every forward step lowers the distance term; every back-edge raises it by one less than its weight
and lowers the loop term by the weight. Two kernel-checked tables (`front_ok`, `tab_ok9`) state,
for every word, which successor words its instruction can reach (forward only, except the four
back-edges, three of which are C6's hand-proved edges) and which region each table word belongs to.
The start value is at most `845K + 18,022 < 34,628,239,360` (the image's check fuel) for every
`K ≤ 2^24`. -/

namespace GradedParent.C9
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp GradedParent
open GradedTwoPermutation.Checker
open GradedParent.C6

set_option autoImplicit false
set_option maxRecDepth 65536

/-! ### Generic reduction -/

/-- A reply-independent strictly decreasing step potential for one image under coin-free execution. -/
structure StepPotential (image : Image) (I : MachineState → Prop) (P : MachineState → Nat) : Prop where
  ordinary : ∀ (state : MachineState) (instruction : Instruction) (next : MachineState),
    I state → fetch image state = some instruction → ordinaryStep state instruction = some next →
      I next ∧ P next < P state
  call : ∀ (state : MachineState) (input : PublicSpec.Domain) (answer : PublicSpec.Range input),
    I state → fetch image state = some (.base .ECALL) → state.getReg .x5 = 0 →
      oracleInput state = some input →
      I (writeOracleAnswer state (state.getReg .x12) input answer) ∧
        P (writeOracleAnswer state (state.getReg .x12) input answer) < P state

theorem charge_exit (r : Execution) (c q : Nat) : (r.charge c q).exit = r.exit := rfl

/-- Every supported coin-free execution from an invariant state whose potential is below the fuel
ends with `success` or `failure`, for every reply sequence. -/
theorem execute_finishes {image : Image} {I : MachineState → Prop} {P : MachineState → Nat}
    (pot : StepPotential image I P) (steps : Nat) :
    ∀ (state : MachineState), I state → P state < steps → ∀ (result : Execution),
      result ∈ support (execute image steps state false) → result.exit ≠ .unfinished := by
  induction steps with
  | zero => intro state _ bound; omega
  | succ steps ih =>
    intro state invariant bound result h
    simp only [execute, Bool.false_and, Bool.false_eq_true, ite_false] at h
    split at h
    · simp only [support_pure, Set.mem_singleton_iff] at h
      subst result
      simp
    · rename_i fetched
      split at h
      · rename_i call
        split at h
        · simp only [support_pure, Set.mem_singleton_iff] at h
          subst result
          simp
        · rename_i input queried
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
          obtain ⟨answer, _, next, hnext, rfl⟩ := h
          obtain ⟨keeps, drops⟩ := pot.call state input answer invariant fetched call queried
          rw [charge_exit]
          exact ih _ keeps (by omega) _ hnext
      · split at h
        · simp only [support_pure, Set.mem_singleton_iff] at h
          subst result
          dsimp only
          split <;> simp
        · simp only [support_pure, Set.mem_singleton_iff] at h
          subst result
          simp
    · rename_i instruction _ fetched
      split at h
      · simp only [support_pure, Set.mem_singleton_iff] at h
        subst result
        simp
      · rename_i next stepped
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
        obtain ⟨final, hfinal, rfl⟩ := h
        obtain ⟨keeps, drops⟩ := pot.ordinary state instruction next invariant fetched stepped
        rw [charge_exit]
        exact ih _ keeps (by omega) _ hfinal

/-- **`CheckTerminates` from an input-indexed step potential below the check fuel**, under the
official `Submission.run` and `checkObservation`. -/
theorem checkTerminates_of_potential (s : Submission)
    (I : CheckInput → MachineState → Prop) (P : CheckInput → MachineState → Nat)
    (pot : ∀ input, StepPotential (s.image .check) (I input) (P input))
    (initial : ∀ input, I input (s.initialState .check input))
    (start : ∀ input, P input (s.initialState .check input) < s.steps .check) :
    C8.CheckTerminates s := by
  intro oracle input
  have erased := congrArg Prod.fst (check_record_erase oracle (s.run .check input))
  simp only at erased
  unfold checkObservation
  rw [erased]
  have mem := check_evaluation_support oracle (s.run .check input)
  revert mem
  unfold Submission.run
  dsimp only
  split
  · have : (Program.check != Program.check) = false := by decide
    simp only [this]
    exact fun mem => execute_finishes (pot input) _ _ (initial input) (start input) _ mem
  · intro mem
    simp only [support_pure, Set.mem_singleton_iff] at mem
    rw [mem]
    simp

/-! ### Shape of one ordinary step (pc and untouched registers), without memory side conditions -/

theorem alu_shape {pc : Nat} {a : AState} {rd : Reg} {v : Itv} {st : MachineState} {value : Word}
    (hpc : st.pc.toNat = 4096 + 4 * pc) (small : 4096 + 4 * pc + 4 < 18446744073709551616) :
    ∃ q ∈ (alu pc a rd v).succs, ((st.setReg rd value).setPC (st.pc + 4)).pc.toNat = 4096 + 4 * q.1 ∧
      ∀ r : Reg, (alu pc a rd v).dest ≠ some r →
        ((st.setReg rd value).setPC (st.pc + 4)).getReg r = st.getReg r := by
  refine ⟨(pc + 1, aset a rd v), List.mem_singleton_self _, pc_next hpc small, fun r hr => ?_⟩
  simp only [alu, ne_eq, Option.some.injEq] at hr
  simp only [MachineState.getReg_setPC]
  exact MachineState.getReg_setReg_ne _ _ _ _ hr

theorem store_shape {pc : Nat} {a : AState} {address : Itv} {width : Nat} {st nxt : MachineState}
    (hpc : st.pc.toNat = 4096 + 4 * pc) (small : 4096 + 4 * pc + 4 < 18446744073709551616)
    (shape : nxt.pc = st.pc + 4) (regs : ∀ r, nxt.getReg r = st.getReg r) :
    ∃ q ∈ (storeStep pc a address width).succs, nxt.pc.toNat = 4096 + 4 * q.1 ∧
      ∀ r : Reg, (storeStep pc a address width).dest ≠ some r → nxt.getReg r = st.getReg r :=
  ⟨(pc + 1, a), List.mem_singleton_self _, by rw [shape]; exact pc_next hpc small, fun r _ => regs r⟩

theorem branch_shape {pc t : Nat} {pa pb : AState} {st : MachineState} (cond : Bool) (off : Word)
    (hpc : st.pc.toNat = 4096 + 4 * pc) (small : 4096 + 4 * pc + 4 < 18446744073709551616)
    (ht : tgt pc off.toNat = some t) :
    ∃ q ∈ [(pc + 1, pa), (t, pb)],
      (if cond then st.setPC (st.pc + off) else st.setPC (st.pc + 4)).pc.toNat = 4096 + 4 * q.1 ∧
      (∀ r : Reg, (none : Option Reg) ≠ some r →
        (if cond then st.setPC (st.pc + off) else st.setPC (st.pc + 4)).getReg r = st.getReg r) := by
  cases cond with
  | false => exact ⟨(pc + 1, pa), by simp, pc_next hpc small, fun r _ => by simp⟩
  | true => exact ⟨(t, pb), by simp, pc_branch hpc off rfl ht, fun r _ => by simp⟩

/-- `absStep_sound` without its memory-write side condition, keeping only the pc and the untouched
registers (the front's stores into the mark array are below C6's write bound). -/
theorem absStep_shape {pc : Nat} {a : AState} {i : Instr} {s : AStep} (hs : absStep pc a i = some s)
    {st nxt : MachineState} (hpc : st.pc.toNat = 4096 + 4 * pc)
    (small : 4096 + 4 * pc + 4 < 18446744073709551616)
    (hstep : ordinaryStep st (.base i) = some nxt) :
    ∃ q ∈ s.succs, nxt.pc.toNat = 4096 + 4 * q.1 ∧
      (∀ r : Reg, s.dest ≠ some r → nxt.getReg r = st.getReg r) := by
  obtain ⟨_, exec⟩ := ordinary_base hstep ⟨s, pc, a, hs⟩
  subst exec
  cases i with
  | ADD rd rs1 rs2 => simp only [absStep, Option.some.injEq] at hs; subst hs; exact alu_shape hpc small
  | SUB rd rs1 rs2 => simp only [absStep, Option.some.injEq] at hs; subst hs; exact alu_shape hpc small
  | SLL rd _ _ => simp only [absStep, Option.some.injEq] at hs; subst hs; exact alu_shape hpc small
  | SRL rd _ _ => simp only [absStep, Option.some.injEq] at hs; subst hs; exact alu_shape hpc small
  | AND rd _ _ => simp only [absStep, Option.some.injEq] at hs; subst hs; exact alu_shape hpc small
  | OR rd _ _ => simp only [absStep, Option.some.injEq] at hs; subst hs; exact alu_shape hpc small
  | SLTU rd _ _ => simp only [absStep, Option.some.injEq] at hs; subst hs; exact alu_shape hpc small
  | MUL rd _ _ => simp only [absStep, Option.some.injEq] at hs; subst hs; exact alu_shape hpc small
  | SLTIU rd _ _ => simp only [absStep, Option.some.injEq] at hs; subst hs; exact alu_shape hpc small
  | LWU rd _ _ => simp only [absStep, Option.some.injEq] at hs; subst hs; exact alu_shape hpc small
  | LBU rd _ _ => simp only [absStep, Option.some.injEq] at hs; subst hs; exact alu_shape hpc small
  | ADDI rd rs1 imm => simp only [absStep, Option.some.injEq] at hs; subst hs; exact alu_shape hpc small
  | ANDI rd rs1 imm => simp only [absStep, Option.some.injEq] at hs; subst hs; exact alu_shape hpc small
  | SLLI rd rs1 sh => simp only [absStep, Option.some.injEq] at hs; subst hs; exact alu_shape hpc small
  | SRLI rd rs1 sh => simp only [absStep, Option.some.injEq] at hs; subst hs; exact alu_shape hpc small
  | LUI rd imm => simp only [absStep, Option.some.injEq] at hs; subst hs; exact alu_shape hpc small
  | LD rd rs1 off => simp only [absStep, Option.some.injEq] at hs; subst hs; exact alu_shape hpc small
  | SD rs1 rs2 off =>
    simp only [absStep, Option.some.injEq] at hs; subst hs
    exact store_shape hpc small rfl (fun r => by simp [execInstrBr, getReg_setMem])
  | SW rs1 rs2 off =>
    simp only [absStep, Option.some.injEq] at hs; subst hs
    exact store_shape hpc small rfl (fun r => by simp [execInstrBr, getReg_setWord32])
  | SH rs1 rs2 off =>
    simp only [absStep, Option.some.injEq] at hs; subst hs
    exact store_shape hpc small rfl (fun r => by simp [execInstrBr, getReg_setHalfword])
  | SB rs1 rs2 off =>
    simp only [absStep, Option.some.injEq] at hs; subst hs
    exact store_shape hpc small rfl (fun r => by simp [execInstrBr, getReg_setByte])
  | BEQ rs1 rs2 off =>
    simp only [absStep] at hs
    cases ht : tgt pc (signExtend13 off).toNat with
    | none => rw [ht] at hs; simp at hs
    | some t =>
      rw [ht] at hs; simp only [Option.map_some, Option.some.injEq] at hs; subst hs
      have := branch_shape (pa := refNe a rs1 rs2) (pb := refEq a rs1 rs2)
        (st.getReg rs1 == st.getReg rs2) (signExtend13 off) hpc small ht
      simpa [execInstrBr] using this
  | BNE rs1 rs2 off =>
    simp only [absStep] at hs
    cases ht : tgt pc (signExtend13 off).toNat with
    | none => rw [ht] at hs; simp at hs
    | some t =>
      rw [ht] at hs; simp only [Option.map_some, Option.some.injEq] at hs; subst hs
      have := branch_shape (pa := refEq a rs1 rs2) (pb := refNe a rs1 rs2)
        (st.getReg rs1 != st.getReg rs2) (signExtend13 off) hpc small ht
      simpa [execInstrBr] using this
  | BLTU rs1 rs2 off =>
    simp only [absStep] at hs
    cases ht : tgt pc (signExtend13 off).toNat with
    | none => rw [ht] at hs; simp at hs
    | some t =>
      rw [ht] at hs; simp only [Option.map_some, Option.some.injEq] at hs; subst hs
      have := branch_shape (pa := a) (pb := a)
        (BitVec.ult (st.getReg rs1) (st.getReg rs2)) (signExtend13 off) hpc small ht
      simpa [execInstrBr] using this
  | BGEU rs1 rs2 off =>
    simp only [absStep] at hs
    cases ht : tgt pc (signExtend13 off).toNat with
    | none => rw [ht] at hs; simp at hs
    | some t =>
      rw [ht] at hs; simp only [Option.map_some, Option.some.injEq] at hs; subst hs
      have := branch_shape (pa := a) (pb := a)
        (!BitVec.ult (st.getReg rs1) (st.getReg rs2)) (signExtend13 off) hpc small ht
      simpa [execInstrBr] using this
  | JAL rd off =>
    simp only [absStep] at hs
    split at hs
    · rename_i h0
      subst h0
      cases ht : tgt pc (signExtend21 off).toNat with
      | none => rw [ht] at hs; simp at hs
      | some t =>
        rw [ht] at hs; simp only [Option.map_some, Option.some.injEq] at hs; subst hs
        refine ⟨(t, a), List.mem_singleton_self _, ?_, ?_⟩
        · exact pc_branch hpc (signExtend21 off) rfl ht
        · intro r _; simp [execInstrBr, MachineState.setReg]
    · simp at hs
  | _ => simp [absStep] at hs

/-! ### Kernel-checked successor tables -/

/-- What a front word's instruction may reach: forward words only (except the positions back-edge
30 → 20), never past 4879 except the reject word 5827; from words ≤ 13 at most word 29, from words
14..28 at most word 29, and words 14..28 do not write `t1`. -/
def fchk (w : Nat) (i : Instr) : Bool :=
  if i = .ECALL then true else
  match absStep w [] i with
  | none => false
  | some s =>
    s.succs.all (fun q => (decide (w < q.1) || (w == 30 && q.1 == 20)) &&
      (decide (q.1 ≤ 4879) || q.1 == 5827) &&
      (decide (14 ≤ w) || decide (q.1 ≤ 29) || decide (4879 ≤ q.1)) &&
      (decide (w < 14) || decide (29 ≤ w) || decide (q.1 ≤ 29) || decide (4879 ≤ q.1))) &&
    (decide (w < 14) || decide (29 ≤ w) || decide (s.dest ≠ some .x6))

def fall : Nat → List Instr → Bool
  | _, [] => true
  | w, i :: is => fchk w i && fall (w + 1) is

set_option maxRecDepth 200000 in
theorem front_ok : fall 0 progB = true := by decide +kernel

theorem fall_get : ∀ (is : List Instr) (w : Nat), fall w is = true →
    ∀ n, n < is.length → fchk (w + n) (is.getD n .ECALL) = true := by
  intro is
  induction is with
  | nil => intro w _ n hn; simp at hn
  | cons i rest ih =>
    intro w h n hn
    simp only [fall, Bool.and_eq_true] at h
    cases n with
    | zero => simpa using h.1
    | succ n =>
      have := ih (w + 1) h.2 n (by simpa using hn)
      rw [show w + (n + 1) = w + 1 + n by omega]
      simpa using this

theorem fchk_at {w : Nat} (hw : w < 4879) : fchk w (prog.getD w .ECALL) = true := by
  rw [prog_lt hw]
  have := fall_get progB 0 front_ok w (by rw [progB_length]; exact hw)
  simpa using this

/-- The C6 regions of the table words (the generator's `region`). -/
def regionOf (pc : Nat) : Nat :=
  if pc = 4879 then 1 else if pc ≤ 4913 then 2 else if pc = 4914 then 3 else if pc = 4915 then 4
  else if pc ≤ 5747 then 5 else if pc = 5748 then 6 else if pc = 5749 then 7
  else if pc ≤ 5753 then 8 else if pc ≤ 5787 then 9 else if pc = 5788 then 10
  else if pc ≤ 5794 then 8 else if pc = 5795 then 11 else if pc = 5796 then 12
  else if pc ≤ 5801 then 13 else if pc ≤ 5805 then 14 else if pc = 5806 then 15
  else if pc = 5807 then 16 else 0

/-- Registers that the hand-proved edge leaving a word must keep (the loop counters it reads). -/
def needed : Nat → List Reg
  | 5748 => [.x14]
  | 5749 => [.x14]
  | 5788 => [.x3, .x6]
  | 5795 => [.x7]
  | 5796 => [.x7]
  | 5801 => [.x7]
  | 5805 => [.x7]
  | 5807 => [.x7]
  | _ => []

def keepD (pc : Nat) (d : Option Reg) : Bool := (needed pc).all fun r => decide (d ≠ some r)

/-- A table word: its entry's region is `regionOf`; every successor of a non-call instruction is a
later word or a hand-proved edge, and on a hand-proved edge the instruction keeps the registers that
edge reads. -/
def tchk (pc : Nat) (e : C6.Entry) (i : Instr) : Bool :=
  decide (e.region = regionOf pc) &&
  (if i = .ECALL then true else match absStep pc e.st i with
    | none => false
    | some s => s.succs.all fun q =>
        (decide (pc < q.1) || (manualOv Data.manual pc q.1).isSome) &&
        (!(manualOv Data.manual pc q.1).isSome || keepD pc s.dest))

def tall : Nat → List C6.Entry → List Instr → Bool
  | k, e :: es, i :: is => tchk (base + k) e i && tall (k + 1) es is
  | _, _, _ => true

set_option maxRecDepth 200000 in
theorem tab_ok9 : tall 0 Data.tab Data.progA = true := by decide +kernel

theorem tall_get : ∀ (es : List C6.Entry) (is : List Instr) (k : Nat), tall k es is = true →
    ∀ (n : Nat) (e : C6.Entry) (i : Instr), es[n]? = some e → is[n]? = some i →
      tchk (base + (k + n)) e i = true := by
  intro es
  induction es with
  | nil => intro is k _ n e i he; simp at he
  | cons e0 rest ih =>
    intro is k h n e i he hi
    cases is with
    | nil => simp at hi
    | cons i0 irest =>
      simp only [tall, Bool.and_eq_true] at h
      cases n with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at he hi
        subst he hi
        simpa using h.1
      | succ n =>
        simp only [List.getElem?_cons_succ] at he hi
        have := ih irest (k + 1) h.2 n e i he hi
        rw [show k + (n + 1) = k + 1 + n by omega]
        exact this

theorem tchk_at {k : Nat} {e : C6.Entry} (he : Data.tab[k]? = some e) :
    tchk (base + k) e (prog.getD (base + k) .ECALL) = true := by
  have hk := tab_lt he
  obtain ⟨i, hi⟩ : ∃ i, Data.progA[k]? = some i :=
    ⟨Data.progA[k]'(by rw [progA_length]; exact hk), List.getElem?_eq_getElem _⟩
  have := tall_get Data.tab Data.progA 0 tab_ok9 k e i he hi
  rw [show base + (0 + k) = base + k by omega] at this
  rw [show base + k = 4879 + k from rfl, prog_getD_A, List.getD_eq_getElem?_getD, hi]
  exact this

theorem region_at {k : Nat} {e : C6.Entry} (he : Data.tab[k]? = some e) : e.region = regionOf (base + k) := by
  have := tchk_at he
  unfold tchk at this
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1

/-! ### The step potential -/

def AFTER : Nat := 35 * 254 + 13 * 254
def CAPQ : Nat := 13 * 254

/-- Remaining-work term of a table word, by C6 region. -/
def Qr (K : Nat) : Nat → Nat → MachineState → Nat
  | 1, _, _ => 834 * K + AFTER
  | 2, _, _ => 834 * K + AFTER
  | 3, _, _ => 834 * K + AFTER
  | 4, _, _ => 834 * K + AFTER
  | 5, _, st => 834 * (K - 1 - jOf st) + AFTER
  | 6, _, st => 834 * (K - jOf st) + AFTER
  | 7, _, st => 834 * (K - jOf st) + AFTER
  | 8, w, _ => if w ≤ 5753 then AFTER else CAPQ
  | 9, _, st => 35 * ((reg st .x3 - reg st .x6) / 8 - 1) + CAPQ
  | 10, _, st => 35 * ((reg st .x3 - reg st .x6) / 8) + CAPQ
  | 11, _, st => 13 * (reg st .x7 - 1)
  | 12, _, st => 13 * (reg st .x7 - 1)
  | 13, _, st => 13 * (reg st .x7 - 1)
  | 14, _, st => 13 * (reg st .x7 - 1)
  | 15, _, st => 13 * (reg st .x7 - 1)
  | 16, _, st => 13 * reg st .x7
  | _, _, _ => 0

def wd (st : MachineState) : Nat := (st.pc.toNat - 4096) / 4

def i6 (st : MachineState) : Nat := (reg st .x6 - IDX) / 8

def Arem (K w : Nat) (st : MachineState) : Nat :=
  if w ≤ 13 then K - 1 else if w ≤ 29 then K - 1 - i6 st else if w = 30 then K - i6 st else 0

def EK (K : Nat) : Nat := 834 * K + AFTER + 951

/-- **The step potential** of the frozen check image, for `K` opened positions. -/
def SP (K : Nat) (st : MachineState) : Nat :=
  if wd st < 4879 then (4879 - wd st) + 11 * Arem K (wd st) st + EK K
  else Qr K (regionOf (wd st)) (wd st) st + (5830 - wd st)

theorem wd_of {st : MachineState} {w : Nat} (h : st.pc.toNat = 4096 + 4 * w) : wd st = w := by
  unfold wd; omega

theorem SP_front {K w : Nat} {st : MachineState} (h : st.pc.toNat = 4096 + 4 * w) (hw : w < 4879) :
    SP K st = (4879 - w) + 11 * Arem K w st + EK K := by
  unfold SP; rw [wd_of h, ite_eq_left hw]

theorem SP_tab {K w : Nat} {st : MachineState} (h : st.pc.toNat = 4096 + 4 * w) (hw : 4879 ≤ w) :
    SP K st = Qr K (regionOf w) w st + (5830 - w) := by
  unfold SP; rw [wd_of h, ite_eq_right (by omega)]

/-- Same region, later word, footprint registers unchanged: the remaining-work term does not grow. -/
theorem Qr_frozen (K : Nat) {r : Nat} (hr : r ≤ 16) {w q : Nat} (hwq : w < q) {st nxt : MachineState}
    (regs : ∀ x : Reg, x.toNat ∈ foot r → nxt.getReg x = st.getReg x) :
    Qr K r q nxt ≤ Qr K r w st := by
  interval_cases r <;> simp only [Qr, le_refl]
  · simp only [jOf]; rw [regEq regs .x14 (by decide)]
  · simp only [jOf]; rw [regEq regs .x14 (by decide)]
  · simp only [jOf]; rw [regEq regs .x14 (by decide)]
  · split_ifs <;> (try simp only [AFTER, CAPQ]) <;> omega
  · rw [regEq regs .x3 (by decide), regEq regs .x6 (by decide)]
  · rw [regEq regs .x3 (by decide), regEq regs .x6 (by decide)]
  · rw [regEq regs .x7 (by decide)]
  · rw [regEq regs .x7 (by decide)]
  · rw [regEq regs .x7 (by decide)]
  · rw [regEq regs .x7 (by decide)]
  · rw [regEq regs .x7 (by decide)]
  · rw [regEq regs .x7 (by decide)]

theorem reg_eq_of {st nxt : MachineState} {r : Reg} (h : nxt.getReg r = st.getReg r) : reg nxt r = reg st r := by
  show (nxt.getReg r).toNat = (st.getReg r).toNat; rw [h]

/-! ### The hand-proved edges -/

/-- The frontier end pointer is at most 2552 at the frontier loop head (word 5754, table entry 875). -/
theorem x3_5754 {e : C6.Entry} {st : MachineState} (he : Data.tab[875]? = some e) (h : Holds e.st st) :
    reg st .x3 ≤ 2552 := by
  have m := h .x3
  have c : (Data.tab[875]?.map fun e => decide ((aget e.st 3).hi ≤ 2552)) = some true := by decide +kernel
  rw [he] at c
  simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq] at c
  exact le_trans m.2 c

/-- **Every hand-proved edge lowers the step potential**, from the ghost facts of both ends, the
registers the edge keeps, and the semantics of the three counter updates. -/
theorem manual_dec (K : Nat) (hK : K ≤ 16777216) {w q : Nat} {st nxt : MachineState}
    (hm : ∃ m ∈ Data.manual, m.src = w ∧ m.dst = q)
    (g : regionOf w ≠ 0 → ghost K (regionOf w) st) (g' : regionOf q ≠ 0 → ghost K (regionOf q) nxt)
    (x3b : q = 5754 → reg nxt .x3 ≤ 2552)
    (keep : ∀ r ∈ needed w, reg nxt r = reg st r)
    (s5747 : w = 5747 → reg nxt .x14 = (reg st .x14 + 8) % 18446744073709551616)
    (s5787 : w = 5787 → reg nxt .x6 = (reg st .x6 + 8) % 18446744073709551616 ∧ reg nxt .x3 = reg st .x3)
    (s5806 : w = 5806 → reg nxt .x6 = reg st .x6) :
    Qr K (regionOf q) q nxt + (5830 - q) < Qr K (regionOf w) w st + (5830 - w) := by
  obtain ⟨m, hm, hs, hd⟩ := hm
  simp only [Data.manual, List.mem_cons, List.mem_nil_iff, or_false] at hm
  have hIDX : IDX = 8187289632 := rfl
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  all_goals (dsimp only at hs hd; subst hs hd)
  · -- 4879 → 4880
    rw [show regionOf 4879 = 1 by decide, show regionOf 4880 = 2 by decide]
    simp only [Qr]; omega
  · -- 4913 → 4914
    rw [show regionOf 4913 = 2 by decide, show regionOf 4914 = 3 by decide]
    simp only [Qr]; omega
  · -- 4914 → 4915
    rw [show regionOf 4914 = 3 by decide, show regionOf 4915 = 4 by decide]
    simp only [Qr]; omega
  · -- 4915 → 4916
    rw [show regionOf 4915 = 4 by decide, show regionOf 4916 = 5 by decide]
    simp only [Qr]; omega
  · -- 5747 → 5748: the record counter `a4` advances by 8
    rw [show regionOf 5747 = 5 by decide] at g
    rw [show regionOf 5747 = 5 by decide, show regionOf 5748 = 6 by decide]
    have gg := g (by decide)
    simp only [ghost] at gg
    obtain ⟨-, -, j, hj, h14⟩ := gg
    have s := s5747 rfl
    simp only [Qr, jOf]
    omega
  · -- 5748 → 5749
    rw [show regionOf 5748 = 6 by decide, show regionOf 5749 = 7 by decide]
    have k14 := keep .x14 (by decide)
    simp only [Qr, jOf]
    omega
  · -- 5748 → 5750
    rw [show regionOf 5748 = 6 by decide, show regionOf 5750 = 8 by decide]
    simp only [Qr]
    try split_ifs
    all_goals omega
  · -- 5749 → 4916: the record loop's back-edge
    rw [show regionOf 5749 = 7 by decide] at g
    rw [show regionOf 5749 = 7 by decide, show regionOf 4916 = 5 by decide]
    have gg := g (by decide)
    simp only [ghost] at gg
    obtain ⟨-, -, j, hj, h14⟩ := gg
    have k14 := keep .x14 (by decide)
    simp only [Qr, jOf]
    omega
  · -- 5753 → 5754: entering the frontier loop, at most 255 frontier entries
    rw [show regionOf 5754 = 9 by decide] at g'
    rw [show regionOf 5753 = 8 by decide, show regionOf 5754 = 9 by decide]
    have gg := g' (by decide)
    simp only [ghost] at gg
    obtain ⟨-, -, h6, h63⟩ := gg
    have h3 := x3b rfl
    simp only [Qr, AFTER, CAPQ]
    try split_ifs
    all_goals omega
  · -- 5787 → 5788: the frontier pointer `t1` advances by 8
    rw [show regionOf 5787 = 9 by decide] at g
    rw [show regionOf 5787 = 9 by decide, show regionOf 5788 = 10 by decide]
    have gg := g (by decide)
    simp only [ghost] at gg
    obtain ⟨m3, m6, h6, h63⟩ := gg
    obtain ⟨s6, s3⟩ := s5787 rfl
    have lt3 : reg st .x3 < 18446744073709551616 := (st.getReg .x3).isLt
    simp only [Qr]
    omega
  · -- 5788 → 5754: the frontier loop's back-edge
    rw [show regionOf 5754 = 9 by decide] at g'
    rw [show regionOf 5788 = 10 by decide, show regionOf 5754 = 9 by decide]
    have gg := g' (by decide)
    simp only [ghost] at gg
    obtain ⟨m3, m6, h6, h63⟩ := gg
    have k3 := keep .x3 (by decide)
    have k6 := keep .x6 (by decide)
    simp only [Qr]
    omega
  · -- 5788 → 5789
    rw [show regionOf 5788 = 10 by decide, show regionOf 5789 = 8 by decide]
    simp only [Qr]
    try split_ifs
    all_goals omega
  · -- 5794 → 5795: entering the cap loop with `t2 ≤ 255`
    rw [show regionOf 5795 = 11 by decide] at g'
    rw [show regionOf 5794 = 8 by decide, show regionOf 5795 = 11 by decide]
    have gg := g' (by decide)
    simp only [ghost] at gg
    obtain ⟨-, h1, h255⟩ := gg
    simp only [Qr, CAPQ]
    try split_ifs
    all_goals omega
  · -- 5795 → 5796
    rw [show regionOf 5795 = 11 by decide, show regionOf 5796 = 12 by decide]
    have k7 := keep .x7 (by decide)
    simp only [Qr]; omega
  · -- 5796 → 5797
    rw [show regionOf 5796 = 12 by decide, show regionOf 5797 = 13 by decide]
    have k7 := keep .x7 (by decide)
    simp only [Qr]; omega
  · -- 5796 → 5805
    rw [show regionOf 5796 = 12 by decide, show regionOf 5805 = 14 by decide]
    have k7 := keep .x7 (by decide)
    simp only [Qr]; omega
  · -- 5801 → 5802
    rw [show regionOf 5801 = 13 by decide, show regionOf 5802 = 14 by decide]
    have k7 := keep .x7 (by decide)
    simp only [Qr]; omega
  · -- 5805 → 5806
    rw [show regionOf 5805 = 14 by decide, show regionOf 5806 = 15 by decide]
    have k7 := keep .x7 (by decide)
    simp only [Qr]; omega
  · -- 5806 → 5807: the cap counter `t2` steps down by one
    rw [show regionOf 5806 = 15 by decide] at g
    rw [show regionOf 5807 = 16 by decide] at g'
    rw [show regionOf 5806 = 15 by decide, show regionOf 5807 = 16 by decide]
    have gg := g (by decide)
    have gg' := g' (by decide)
    simp only [ghost] at gg gg'
    obtain ⟨e67, h1, -⟩ := gg
    obtain ⟨e67', -⟩ := gg'
    have k6 := s5806 rfl
    simp only [Qr]
    omega
  · -- 5807 → 5795: the cap loop's back-edge
    rw [show regionOf 5795 = 11 by decide] at g'
    rw [show regionOf 5807 = 16 by decide, show regionOf 5795 = 11 by decide]
    have gg' := g' (by decide)
    simp only [ghost] at gg'
    obtain ⟨-, h1, -⟩ := gg'
    have k7 := keep .x7 (by decide)
    simp only [Qr]
    omega

/-! ### One step from the table region -/

theorem writeOracleAnswer_pc' (st : MachineState) (addr : Word) (input : PublicSpec.Domain)
    (answer : PublicSpec.Range input) : (writeOracleAnswer st addr input answer).pc = st.pc + 4 := by
  rcases input with q | q | q <;> rfl

theorem ghost_at {K k : Nat} {e : C6.Entry} {st : MachineState} (he : Data.tab[k]? = some e)
    (hinv : AInv K e st) : regionOf (base + k) ≠ 0 → ghost K (regionOf (base + k)) st := by
  intro h
  rw [← region_at he] at h ⊢
  exact (hinv.2.2 h).2.2

theorem x3_of {K k : Nat} {e : C6.Entry} {st : MachineState} (he : Data.tab[k]? = some e)
    (hinv : AInv K e st) : base + k = 5754 → reg st .x3 ≤ 2552 := by
  intro h
  have hk : k = 875 := by unfold base at h; omega
  subst hk
  exact x3_5754 he hinv.1

theorem not_ecall {k j : Nat} {i : Instr} (h : base + k = base + j) (hi : prog.getD (base + k) .ECALL = .ECALL)
    (hj : Data.progA.getD j .ECALL = i) (hne : i ≠ .ECALL) : False := by
  rw [h, instr_at hj] at hi
  exact hne hi

/-- **An ordinary step from the table region lowers the step potential.** -/
theorem tab_dec (K : Nat) (hK : K ≤ 16777216) {k : Nat} {e : C6.Entry} {st nxt : MachineState}
    (he : Data.tab[k]? = some e) (hpc : st.pc.toNat = 4096 + 4 * (base + k)) (hinv : AInv K e st)
    (hstep : ordinaryStep st (.base (prog.getD (base + k) .ECALL)) = some nxt) :
    SP K nxt < SP K st := by
  obtain ⟨k', e', he', hpc', hA', -⟩ := A_step K hK he hpc hinv hstep
  obtain ⟨q, e'', hb, he'', hq, -, rest⟩ :=
    step_sound (entry_ok he) hpc (tab_small he) hinv.1 hinv.2.1 hstep
  have hqk : q = base + k' := by omega
  subst hqk
  rw [Nat.add_sub_cancel_left, he'] at he''
  obtain rfl := Option.some.inj he''
  have tc := tchk_at he
  generalize hi : prog.getD (base + k) .ECALL = i at tc hstep
  unfold tchk at tc
  rw [Bool.and_eq_true] at tc
  obtain ⟨-, tc⟩ := tc
  split at tc
  · rename_i hE
    subst hE
    simp [ordinaryStep] at hstep
  split at tc
  · simp at tc
  rename_i s hs
  obtain ⟨q0, hq0, hnpc, hregs⟩ := absStep_shape hs hpc (tab_small he) hstep
  have hq0e : q0.1 = base + k' := by omega
  simp only [List.all_eq_true] at tc
  have tq := tc q0 hq0
  rw [hq0e] at tq
  have wlt := tab_word he
  have wlt' := tab_word he'
  rw [SP_tab hpc (by unfold base; omega), SP_tab hpc' (by unfold base; omega)]
  rcases rest with ⟨ov, a, hov, -, -⟩ | ⟨hov, -, h0 | ⟨hr, -, hfoot⟩⟩
  · simp only [hov, Option.isSome_some, Bool.or_true, Bool.true_and, Bool.not_true, Bool.false_or] at tq
    have keep : ∀ r ∈ needed (base + k), reg nxt r = reg st r := by
      intro r hr
      simp only [keepD, List.all_eq_true, decide_eq_true_eq] at tq
      exact reg_eq_of (hregs r (tq r hr))
    obtain ⟨m, hm, hs', hd', -⟩ := manualOv_mem hov
    refine manual_dec K hK ⟨m, hm, hs', hd'⟩ (ghost_at he hinv) (ghost_at he' hA') (x3_of he' hA') keep
      ?_ ?_ ?_
    · intro h
      have hii : i = .ADDI .x14 .x14 8#12 := by
        rw [← hi, show base + k = base + 868 by unfold base at h ⊢; omega]
        exact instr_at (by decide +kernel)
      subst hii
      have W := step_ADDI hstep
      show (nxt.getReg .x14).toNat = _
      rw [W.dest (by decide), sx8, BitVec.toNat_add, two_pow_64]
      rfl
    · intro h
      have hii : i = .ADDI .x6 .x6 8#12 := by
        rw [← hi, show base + k = base + 908 by unfold base at h ⊢; omega]
        exact instr_at (by decide +kernel)
      subst hii
      have W := step_ADDI hstep
      refine ⟨?_, reg_eq_of (W.other _ (by decide))⟩
      show (nxt.getReg .x6).toNat = _
      rw [W.dest (by decide), sx8, BitVec.toNat_add, two_pow_64]
      rfl
    · intro h
      have hii : i = .ADDI .x7 .x7 4095#12 := by
        rw [← hi, show base + k = base + 927 by unfold base at h ⊢; omega]
        exact instr_at (by decide +kernel)
      subst hii
      exact reg_eq_of ((step_ADDI hstep).other _ (by decide))
  · simp only [hov, Option.isSome_none, Bool.or_false, Bool.not_false, Bool.true_or, Bool.and_true,
      decide_eq_true_eq] at tq
    have r0 : regionOf (base + k') = 0 := by rw [← region_at he']; exact h0.2
    rw [r0]
    simp only [Qr]
    omega
  · simp only [hov, Option.isSome_none, Bool.or_false, Bool.not_false, Bool.true_or, Bool.and_true,
      decide_eq_true_eq] at tq
    have r1 := region_at he
    have r2 := region_at he'
    rw [← r2, hr, r1]
    have hle := Qr_frozen K (r := regionOf (base + k)) (by rw [← r1]; exact tab_region_le he) tq
      (st := st) (nxt := nxt) (by rw [← r1]; exact hfoot)
    omega

/-- **A public call from the table region lowers the step potential**, for every reply. -/
theorem call_dec (K : Nat) (hK : K ≤ 16777216) {k : Nat} {e : C6.Entry} {st : MachineState}
    (he : Data.tab[k]? = some e) (hpc : st.pc.toNat = 4096 + 4 * (base + k)) (hinv : AInv K e st)
    (hi : prog.getD (base + k) .ECALL = .ECALL) (hx5 : st.getReg .x5 = 0)
    (input : PublicSpec.Domain) (answer : PublicSpec.Range input) :
    SP K (writeOracleAnswer st (st.getReg .x12) input answer) < SP K st := by
  obtain ⟨k', e', he', hpc', hA', -⟩ := A_call K he hpc hinv hi hx5 input answer
  have hok := entry_ok he
  rw [hi] at hok
  obtain ⟨q, e'', hb, he'', hq, -, rest⟩ := call_sound hok hpc (tab_small he) hinv.1 hx5 input answer
  have hnp : (writeOracleAnswer st (st.getReg .x12) input answer).pc.toNat = 4096 + 4 * (base + k + 1) := by
    rw [writeOracleAnswer_pc']
    exact pc_next hpc (tab_small he)
  have hk' : k' = k + 1 := by omega
  subst hk'
  have hqk : q = base + (k + 1) := by omega
  subst hqk
  rw [Nat.add_sub_cancel_left, he'] at he''
  obtain rfl := Option.some.inj he''
  have allregs := writeOracleAnswer_getReg st (st.getReg .x12) input answer
  have wlt := tab_word he
  have wlt' := tab_word he'
  rw [SP_tab hpc (by unfold base; omega), SP_tab hpc' (by unfold base; omega)]
  rcases rest with ⟨ov, a, hov, -, -⟩ | ⟨hov, -, ⟨hc, -⟩ | ⟨hr, -, hfoot⟩⟩
  · obtain ⟨m, hm, hs', hd', -⟩ := manualOv_mem hov
    refine manual_dec K hK ⟨m, hm, hs', hd'⟩ (ghost_at he hinv) (ghost_at he' hA') (x3_of he' hA')
      (fun r _ => reg_eq_of (allregs r)) ?_ ?_ ?_
    · intro h
      exact (not_ecall (j := 868) (i := .ADDI .x14 .x14 8#12) (by unfold base at h ⊢; omega) hi (by decide +kernel) (by decide)).elim
    · intro h
      exact (not_ecall (j := 908) (i := .ADDI .x6 .x6 8#12) (by unfold base at h ⊢; omega) hi (by decide +kernel) (by decide)).elim
    · intro _
      exact reg_eq_of (allregs _)
  · exact absurd hc (by decide)
  · have r1 := region_at he
    have r2 := region_at he'
    rw [← r2, hr, r1]
    have hle := Qr_frozen K (r := regionOf (base + k)) (by rw [← r1]; exact tab_region_le he)
      (show base + k < base + (k + 1) by omega)
      (st := st) (nxt := writeOracleAnswer st (st.getReg .x12) input answer) (by rw [← r1]; exact hfoot)
    omega

/-! ### One step from the front -/

theorem FInv_word {K : Nat} {st : MachineState} (h : FInv K st) :
    ∃ w, w < 4879 ∧ st.pc.toNat = 4096 + 4 * w := by
  rcases h with ⟨w, hw, hpc, -⟩ | ⟨w, i, -, h2, hpc, -⟩ | ⟨n, j, h1, h2, hj, hpc, -⟩ | ⟨j, hj, hpc, -⟩ |
      ⟨b, j, hb, hj, hpc, -⟩
  · exact ⟨w, by omega, hpc⟩
  · exact ⟨w, by omega, hpc⟩
  · exact ⟨_, by omega, hpc⟩
  · exact ⟨_, by omega, hpc⟩
  · exact ⟨_, fs_word_lt hb hj, hpc⟩

theorem FInv_P {K w : Nat} {st : MachineState} (h : FInv K st) (hpc : st.pc.toNat = 4096 + 4 * w)
    (h1 : 13 ≤ w) (h2 : w ≤ 30) : ∃ i, PAt K w i st := by
  rcases h with ⟨w', hw, hpc', -⟩ | ⟨w', i, -, -, hpc', hP⟩ | ⟨n, j, h1', h2', hj, hpc', -⟩ |
      ⟨j, hj, hpc', -⟩ | ⟨b, j, hb, hj, hpc', -⟩
  · omega
  · obtain rfl : w' = w := by omega
    exact ⟨i, hP⟩
  · omega
  · omega
  · omega

theorem Arem_lo {K w : Nat} (st : MachineState) (h : w ≤ 13) : Arem K w st = K - 1 := by
  unfold Arem; rw [ite_eq_left h]

theorem Arem_mid {K w : Nat} (st : MachineState) (h1 : 14 ≤ w) (h2 : w ≤ 29) :
    Arem K w st = K - 1 - i6 st := by
  unfold Arem; rw [ite_eq_right (by omega), ite_eq_left h2]

theorem Arem_30 (K : Nat) (st : MachineState) : Arem K 30 st = K - i6 st := by
  unfold Arem; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

theorem Arem_hi {K w : Nat} (st : MachineState) (h : 31 ≤ w) : Arem K w st = 0 := by
  unfold Arem; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem Arem_le29 {K w : Nat} (st : MachineState) (h : w ≤ 29) : Arem K w st ≤ K - 1 := by
  unfold Arem; split_ifs <;> omega

theorem tab_entry_le (K q : Nat) (nxt : MachineState) (h : q = 4879 ∨ q = 5827) :
    Qr K (regionOf q) q nxt + (5830 - q) ≤ EK K := by
  rcases h with rfl | rfl
  · rw [show regionOf 4879 = 1 by decide]; simp only [Qr, EK]; omega
  · rw [show regionOf 5827 = 0 by decide]; simp only [Qr, EK]; omega

/-- **An ordinary step from the front lowers the step potential.** -/
theorem front_dec (K : Nat) (hK : K ≤ 16777216) {st nxt : MachineState} {instr : Instruction}
    (hF : FInv K st) (hf : fetch (GradedReferenceImage.submission.image .check) st = some instr)
    (hstep : ordinaryStep st instr = some nxt) (hI' : Inv K nxt) : SP K nxt < SP K st := by
  obtain ⟨w, hw, hpc⟩ := FInv_word hF
  rw [fetch_check st w (by omega) hpc] at hf
  rw [← Option.some.inj hf] at hstep
  have hc := fchk_at hw
  generalize hi : prog.getD w .ECALL = i at hc hstep
  unfold fchk at hc
  split at hc
  · rename_i hE
    subst hE
    simp [ordinaryStep] at hstep
  split at hc
  · simp at hc
  rename_i s hs
  obtain ⟨q, hq, hnpc, hregs⟩ := absStep_shape hs hpc (by omega) hstep
  simp only [Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨hall, hx6⟩ := hc
  have hq' := hall q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hq' hx6
  obtain ⟨⟨⟨fwd, rng⟩, lo⟩, mid⟩ := hq'
  have hIDX : IDX = 8187289632 := rfl
  rw [SP_front hpc hw]
  by_cases hqt : 4879 ≤ q.1
  · rw [SP_tab hnpc hqt]
    have := tab_entry_le K q.1 nxt (by omega)
    omega
  rw [SP_front hnpc (by omega)]
  rcases fwd with fwd | ⟨rfl, hq20⟩
  · by_cases h13 : w ≤ 13
    · have := Arem_le29 (K := K) nxt (show q.1 ≤ 29 by omega)
      rw [Arem_lo st h13]
      omega
    by_cases h28 : w ≤ 28
    · have hd6 : s.dest ≠ some .x6 := by
        intro hc
        simp [hc] at hx6
        omega
      have k6 : reg nxt .x6 = reg st .x6 := reg_eq_of (hregs .x6 hd6)
      rw [Arem_mid st (by omega) (by omega), Arem_mid nxt (by omega) (by omega)]
      unfold i6
      rw [k6]
      omega
    by_cases h29 : w = 29
    · subst h29
      by_cases h30 : q.1 = 30
      · obtain ⟨p, hP⟩ := FInv_P hF hpc (by norm_num) (by norm_num)
        have hii : i = .ADDI .x6 .x6 8#12 := by rw [← hi]; exact front_at (by norm_num) rfl
        subst hii
        have W := step_ADDI hstep
        have s6 : reg nxt .x6 = (reg st .x6 + 8) % 18446744073709551616 := by
          show (nxt.getReg .x6).toNat = _
          rw [W.dest (by decide), sx8, BitVec.toNat_add, two_pow_64]
          rfl
        have p6 := hP.x6 (by norm_num)
        have pk := hP.ik
        simp only [show (29 : Nat) ≠ 30 by norm_num, ite_false] at p6
        rw [h30, Arem_mid st (by norm_num) (by norm_num), Arem_30]
        unfold i6
        omega
      · rw [Arem_hi nxt (by omega)]
        omega
    · rw [Arem_hi nxt (by omega)]
      omega
  · -- the positions loop's back-edge 30 → 20
    obtain ⟨p, hP⟩ := FInv_P hF hpc (by norm_num) (by norm_num)
    rcases hI' with hF' | ⟨k', e', -, hpc', -⟩
    · obtain ⟨p', hP'⟩ := FInv_P hF' (hq20 ▸ hnpc) (by norm_num) (by norm_num)
      have hii : i = .BNE .x6 .x7 8152#13 := by rw [← hi]; exact front_at (by norm_num) rfl
      subst hii
      have k6 := reg_eq_of ((step_BNE hstep).regs .x6)
      have p6 := hP.x6 (by norm_num)
      have p6' := hP'.x6 (by norm_num)
      have pk := hP.ik
      have pk' := hP'.ik
      simp only [ite_true, show (20 : Nat) ≠ 30 by norm_num, ite_false] at p6 p6'
      rw [hq20, Arem_30, Arem_mid nxt (by norm_num) (by norm_num)]
      unfold i6
      omega
    · unfold base at hpc'
      omega

/-! ### The concrete step potential and `CheckTerminates` -/

/-- **The step potential of the frozen check image**: C6's invariant, with `SP` falling at every
ordinary step and at every public call, for every reply. -/
theorem stepPotential (K : Nat) (hK : K ≤ 16777216) :
    StepPotential (GradedReferenceImage.submission.image .check) (Inv K) (SP K) where
  ordinary st instr nxt hI hf hstep := by
    have hI' := ((potential K hK).ordinary st instr nxt hI hf hstep).1
    refine ⟨hI', ?_⟩
    rcases hI with hF | ⟨k, e, he, hpc, hA⟩
    · exact front_dec K hK hF hf hstep hI'
    · rw [fetch_check st (base + k) (tab_word he) hpc] at hf
      rw [← Option.some.inj hf] at hstep
      exact tab_dec K hK he hpc hA hstep
  call st input answer hI hf hx5 hq := by
    have hI' := ((potential K hK).call st input answer hI hf hx5 hq).1
    refine ⟨hI', ?_⟩
    rcases hI with hF | ⟨k, e, he, hpc, hA⟩
    · exact (F_noCall K hF hf hx5).elim
    · rw [fetch_check st (base + k) (tab_word he) hpc] at hf
      have hi : prog.getD (base + k) .ECALL = .ECALL := Instruction.base.inj (Option.some.inj hf)
      exact call_dec K hK he hpc hA hi hx5 input answer

theorem check_steps : GradedReferenceImage.submission.steps .check = 34628239360 := rfl

/-- The start potential `4879 + 11(K - 1) + 834K + 13,143` is below the check fuel for every
`K ≤ 2^24`. -/
theorem start_SP (input : CheckInput) :
    SP input.positions.card (GradedReferenceImage.submission.initialState .check input) <
      GradedReferenceImage.submission.steps .check := by
  have kb : input.positions.card ≤ 16777216 := C2.Rows.positions_card_le input
  rw [SP_front (w := 0) (by rw [init_pc]; rfl) (by norm_num), Arem_lo _ (by norm_num), check_steps]
  simp only [EK, AFTER]
  omega

/-- **`CheckTerminates` for the frozen check image**: every coin-free check execution, for every
oracle and every check input (malformed and oversized proofs included), ends with `success` or
`failure` within the official check fuel. -/
theorem checkTerminates : C8.CheckTerminates GradedReferenceImage.submission :=
  checkTerminates_of_potential GradedReferenceImage.submission (fun input => Inv input.positions.card)
    (fun input => SP input.positions.card)
    (fun input => stepPotential _ (C2.Rows.positions_card_le input)) initial start_SP

end GradedParent.C9
