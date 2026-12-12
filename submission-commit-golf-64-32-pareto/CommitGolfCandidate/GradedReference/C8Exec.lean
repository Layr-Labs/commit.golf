import CommitGolfCandidate.GradedReference.C7Run
import CommitGolfCandidate.GradedReference.C8Code
import CommitGolfCandidate.GradedReference.CompressionSampling
import CommitGolfCandidate.GradedReference.HidingDistribution

/-! # C8: the official execution as a deterministic run over answer streams

`execute` (official, unchanged) is an `OracleComp`: each public call is a query and each `RANDOM`
call a coin draw. `gexec img ans cs` is the same recursion with the `j`-th public answer read off the
stream `ans j` (and the `j`-th coin draw off `cs j`); its second component records whether a coin
was drawn. Two facts connect it to the official semantics:

* `support_gexec`: every execution in the support of `execute` is `gexec` for some streams;
* `fixed_gexec`: against a fixed oracle, a run that draws no coin is `pure` of `gexec` with the
  oracle's answers.

So a statement about `gexec` for *every* answer stream covers the support (`OpeningFacts.runs`),
and the same statement with the oracle's answers gives the fixed-oracle transcript. On top of that,
`GRun` composes steps with their exact cycle and call charges, and `orun_abs` runs straight code of
the opening image on the abstract machine of C7 (extended by `XORI`). -/

namespace GradedParent.C8
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open GradedParent.C7 (AS Sim MEq sim_step valid_of straight_ne straight_pc ordinary_straight
  arun AValid sim_set ea ea_sim)

set_option autoImplicit false

/-! ### Answer streams -/

/-- Answer streams: the `j`-th public call with query `q` is answered by `ans j q`, as a number. -/
abbrev Ans := Nat → PublicSpec.Domain → Nat

/-- Coin streams: the `j`-th coin draw. -/
abbrev Coins := Nat → Nat

def toRange : (q : PublicSpec.Domain) → Nat → PublicSpec.Range q
  | .inl _, n => BitVec.ofNat _ n
  | .inr (.inl _), n => BitVec.ofNat _ n
  | .inr (.inr _), n => BitVec.ofNat _ n

def ofRange : (q : PublicSpec.Domain) → PublicSpec.Range q → Nat
  | .inl _, a => BitVec.toNat (w := COMPRESSION_OUTPUT_LENGTH) a
  | .inr (.inl _), a => BitVec.toNat (w := PERMUTATION_WIDTH) a
  | .inr (.inr _), a => BitVec.toNat (w := PERMUTATION_WIDTH) a

theorem ofNat_toNat_self {w : Nat} (x : BitVec w) : BitVec.ofNat w x.toNat = x :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])

theorem toRange_ofRange : ∀ (q : PublicSpec.Domain) (a : PublicSpec.Range q), toRange q (ofRange q a) = a
  | .inl _, a => ofNat_toNat_self (w := COMPRESSION_OUTPUT_LENGTH) a
  | .inr (.inl _), a => ofNat_toNat_self (w := PERMUTATION_WIDTH) a
  | .inr (.inr _), a => ofNat_toNat_self (w := PERMUTATION_WIDTH) a

/-- The official execution with answers and coins read off streams; `.2` records a coin draw. -/
def gexec (img : Image) : Ans → Coins → Nat → MachineState → Bool → Execution × Bool
  | _, _, 0, st, _ => (⟨.unfinished, st, 0, 0⟩, false)
  | ans, cs, n + 1, st, b =>
    match fetch img st with
    | none => (⟨.failure, st, 0, 0⟩, false)
    | some (.base .ECALL) =>
      if st.getReg .x5 = 0 then
        match oracleInput st with
        | none => (⟨.failure, st, 1, 0⟩, false)
        | some q =>
          let r := gexec img (fun j => ans (j + 1)) cs n
            (writeOracleAnswer st (st.getReg .x12) q (toRange q (ans 0 q))) b
          (r.1.charge (oracleCycles q) 1, r.2)
      else if st.getReg .x5 = 1 then
        (⟨if st.getReg .x10 = 0 then .success else .failure, st, 1, 0⟩, false)
      else if b && st.getReg .x5 = 2 && randomArgumentsValid st then
        let r := gexec img ans (fun j => cs (j + 1)) n
          (writeBits st (st.getReg .x10) (BitVec.ofNat (8 * (st.getReg .x11).toNat) (cs 0))) b
        (r.1.charge (1 + ((st.getReg .x11).toNat + 7) / 8) 0, true)
      else (⟨.failure, st, 1, 0⟩, false)
    | some i =>
      match ordinaryStep st i with
      | none => (⟨.failure, st, 1, 0⟩, false)
      | some next =>
        let r := gexec img ans cs n next b
        (r.1.charge (instructionCycles i) 0, r.2)

/-- Prepend one answer. -/
def scons (x : PublicSpec.Domain → Nat) (f : Ans) : Ans
  | 0 => x
  | j + 1 => f j

def ccons (x : Nat) (f : Coins) : Coins
  | 0 => x
  | j + 1 => f j

/-- **Every execution in the support of the official `execute` is a stream run.** -/
theorem support_gexec (img : Image) : ∀ (n : Nat) (st : MachineState) (b : Bool) (r : Execution),
    r ∈ support (execute img n st b) → ∃ (ans : Ans) (cs : Coins), (gexec img ans cs n st b).1 = r := by
  intro n
  induction n with
  | zero =>
    intro st b r hr
    simp only [execute, support_pure, Set.mem_singleton_iff] at hr
    exact ⟨fun _ _ => 0, fun _ => 0, by rw [hr]; rfl⟩
  | succ n ih =>
    intro st b r hr
    rcases hf : fetch img st with _ | i
    · simp only [execute, hf, support_pure, Set.mem_singleton_iff] at hr
      exact ⟨fun _ _ => 0, fun _ => 0, by simp only [gexec, hf]; exact hr.symm⟩
    · by_cases hE : i = .base .ECALL
      · subst hE
        by_cases h5 : st.getReg .x5 = 0
        · rcases hq : oracleInput st with _ | q
          · simp only [execute, hf, h5, ite_true, hq, support_pure, Set.mem_singleton_iff] at hr
            exact ⟨fun _ _ => 0, fun _ => 0, by simp only [gexec, hf, h5, ite_true, hq]; exact hr.symm⟩
          · simp only [execute, hf, h5, ite_true, hq, mem_support_bind_iff, support_pure,
              Set.mem_singleton_iff] at hr
            obtain ⟨a, _, r', hr', rfl⟩ := hr
            obtain ⟨ans, cs, e⟩ := ih _ b r' hr'
            refine ⟨scons (fun _ => ofRange q a) ans, cs, ?_⟩
            simp only [gexec, hf, h5, ite_true, hq]
            change ((gexec img ans cs n (writeOracleAnswer st (st.getReg .x12) q
              (toRange q (ofRange q a))) b).1.charge (oracleCycles q) 1) = _
            rw [toRange_ofRange, e]
        · by_cases h1 : st.getReg .x5 = 1
          · simp only [execute, hf, eq_false h5, ite_false, eq_true h1, ite_true, support_pure,
              Set.mem_singleton_iff] at hr
            exact ⟨fun _ _ => 0, fun _ => 0, by
              simp only [gexec, hf, eq_false h5, ite_false, eq_true h1, ite_true]; exact hr.symm⟩
          · by_cases hc : (b && st.getReg .x5 = 2 && randomArgumentsValid st) = true
            · simp only [execute, hf, eq_false h5, ite_false, eq_false h1, hc, ite_true, mem_support_bind_iff,
                support_pure, Set.mem_singleton_iff] at hr
              obtain ⟨a, _, r', hr', rfl⟩ := hr
              obtain ⟨ans, cs, e⟩ := ih _ b r' hr'
              refine ⟨ans, ccons a.toNat cs, ?_⟩
              simp only [gexec, hf, eq_false h5, ite_false, eq_false h1, hc, ite_true]
              change ((gexec img ans cs n (writeBits st (st.getReg .x10)
                (BitVec.ofNat (8 * (st.getReg .x11).toNat) a.toNat)) b).1.charge _ 0) = _
              rw [ofNat_toNat_self, e]
            · simp only [execute, hf, eq_false h5, ite_false, eq_false h1, hc, Bool.false_eq_true, support_pure,
                Set.mem_singleton_iff] at hr
              exact ⟨fun _ _ => 0, fun _ => 0, by
                simp only [gexec, hf, eq_false h5, ite_false, eq_false h1, hc, Bool.false_eq_true]; exact hr.symm⟩
      · rcases ho : ordinaryStep st i with _ | nx
        · have hr' : r = ⟨.failure, st, 1, 0⟩ := by
            cases i with
            | base j =>
              cases j <;> first
                | exact absurd rfl hE
                | simp only [execute, hf, ho, support_pure, Set.mem_singleton_iff] at hr; exact hr
            | _ => simp only [execute, hf, ho, support_pure, Set.mem_singleton_iff] at hr; exact hr
          refine ⟨fun _ _ => 0, fun _ => 0, ?_⟩
          rw [hr']
          cases i with
          | base j => cases j <;> first | exact absurd rfl hE | simp only [gexec, hf, ho]
          | _ => simp only [gexec, hf, ho]
        · have hr' : r ∈ support (do let res ← execute img n nx b; return res.charge (instructionCycles i) 0) := by
            cases i with
            | base j => cases j <;> first | exact absurd rfl hE | simpa only [execute, hf, ho] using hr
            | _ => simpa only [execute, hf, ho] using hr
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr'
          obtain ⟨r', hr', rfl⟩ := hr'
          obtain ⟨ans, cs, e⟩ := ih nx b r' hr'
          refine ⟨ans, cs, ?_⟩
          have g : (gexec img ans cs (n + 1) st b).1 = (gexec img ans cs n nx b).1.charge (instructionCycles i) 0 := by
            cases i with
            | base j => cases j <;> first | exact absurd rfl hE | simp only [gexec, hf, ho]
            | _ => simp only [gexec, hf, ho]
          rw [g, e]

/-- The oracle's answers as a stream. -/
def oracleAns (oracle : Oracle) : Ans := fun _ q => ofRange q (oracle.answer (m := Id) q)

/-- **Against a fixed oracle, a run that draws no coin is `pure` of the stream run.** -/
theorem fixed_gexec (oracle : Oracle) (img : Image) : ∀ (n : Nat) (st : MachineState) (b : Bool) (cs : Coins),
    (gexec img (oracleAns oracle) cs n st b).2 = false →
    fixedOracleRun oracle (execute img n st b) = pure (gexec img (oracleAns oracle) cs n st b).1 := by
  intro n
  induction n with
  | zero => intro st b cs _; simp only [execute, gexec, fixed_oracle_run_pure]
  | succ n ih =>
    intro st b cs hc0
    rcases hf : fetch img st with _ | i
    · simp only [execute, gexec, hf, fixed_oracle_run_pure]
    · by_cases hE : i = .base .ECALL
      · subst hE
        by_cases h5 : st.getReg .x5 = 0
        · rcases hq : oracleInput st with _ | q
          · simp only [execute, gexec, hf, h5, ite_true, hq, fixed_oracle_run_pure]
          · have hc : (gexec img (oracleAns oracle) cs n (writeOracleAnswer st (st.getReg .x12) q
                (oracle.answer (m := Id) q)) b).2 = false := by
              simp only [gexec, hf, h5, ite_true, hq] at hc0
              rw [← toRange_ofRange q (oracle.answer (m := Id) q)]
              exact hc0
            simp only [execute, hf, h5, ite_true, hq]
            rw [fixed_oracle_run_public, fixed_oracle_run_bind, ih _ b cs hc, pure_bind, fixed_oracle_run_pure]
            simp only [gexec, hf, h5, ite_true, hq]
            change pure ((gexec img (oracleAns oracle) cs n (writeOracleAnswer st (st.getReg .x12) q
              (oracle.answer (m := Id) q)) b).1.charge (oracleCycles q) 1) = pure ((gexec img (oracleAns oracle) cs n
              (writeOracleAnswer st (st.getReg .x12) q (toRange q (ofRange q (oracle.answer (m := Id) q)))) b).1.charge
              (oracleCycles q) 1)
            rw [toRange_ofRange]
        · by_cases h1 : st.getReg .x5 = 1
          · simp only [execute, gexec, hf, eq_false h5, ite_false, eq_true h1, ite_true, fixed_oracle_run_pure]
          · by_cases hc : (b && st.getReg .x5 = 2 && randomArgumentsValid st) = true
            · simp only [gexec, hf, eq_false h5, ite_false, eq_false h1, hc, ite_true] at hc0
              exact absurd hc0 (by decide)
            · simp only [execute, gexec, hf, eq_false h5, ite_false, eq_false h1, hc, Bool.false_eq_true,
                fixed_oracle_run_pure]
      · rcases ho : ordinaryStep st i with _ | nx
        · cases i with
          | base j => cases j <;> first | exact absurd rfl hE | simp only [execute, gexec, hf, ho, fixed_oracle_run_pure]
          | _ => simp only [execute, gexec, hf, ho, fixed_oracle_run_pure]
        · have g : gexec img (oracleAns oracle) cs (n + 1) st b =
              ((gexec img (oracleAns oracle) cs n nx b).1.charge (instructionCycles i) 0,
                (gexec img (oracleAns oracle) cs n nx b).2) := by
            cases i with
            | base j => cases j <;> first | exact absurd rfl hE | simp only [gexec, hf, ho]
            | _ => simp only [gexec, hf, ho]
          have e : execute img (n + 1) st b =
              (do let res ← execute img n nx b; return res.charge (instructionCycles i) 0) := by
            cases i with
            | base j => cases j <;> first | exact absurd rfl hE | simp only [execute, hf, ho]
            | _ => simp only [execute, hf, ho]
          rw [g] at hc0 ⊢
          rw [e, fixed_oracle_run_bind, ih nx b cs hc0, pure_bind, fixed_oracle_run_pure]

/-! ### Steps with charges -/

/-- A configuration of a stream run. -/
structure GC where
  st : MachineState
  ans : Ans
  cs : Coins

/-- One step that neither halts, faults nor draws a coin, with its cycle and call charge. -/
def gstep (img : Image) (c : GC) : Option (GC × Nat × Nat) :=
  match fetch img c.st with
  | none => none
  | some (.base .ECALL) =>
    if c.st.getReg .x5 = 0 then
      match oracleInput c.st with
      | none => none
      | some q => some (⟨writeOracleAnswer c.st (c.st.getReg .x12) q (toRange q (c.ans 0 q)),
          fun j => c.ans (j + 1), c.cs⟩, oracleCycles q, 1)
    else none
  | some i => (ordinaryStep c.st i).map (fun s => (⟨s, c.ans, c.cs⟩, instructionCycles i, 0))

theorem gstep_ord {img : Image} {c : GC} {ins : Instruction} {nx : MachineState}
    (hf : fetch img c.st = some ins) (hE : ins ≠ .base .ECALL) (ho : ordinaryStep c.st ins = some nx) :
    gstep img c = some (⟨nx, c.ans, c.cs⟩, instructionCycles ins, 0) := by
  unfold gstep
  rw [hf]
  split
  · rename_i heq; exact absurd heq (by simp)
  · rename_i heq; exact absurd (Option.some.inj heq) hE
  · rename_i i _ heq
    cases Option.some.inj heq
    rw [ho]; rfl

theorem gexec_step {img : Image} {c c' : GC} {cy k : Nat} (h : gstep img c = some (c', cy, k)) (n : Nat) (b : Bool) :
    gexec img c.ans c.cs (n + 1) c.st b =
      ((gexec img c'.ans c'.cs n c'.st b).1.charge cy k, (gexec img c'.ans c'.cs n c'.st b).2) := by
  rcases hf : fetch img c.st with _ | i
  · simp [gstep, hf] at h
  · by_cases hE : i = .base .ECALL
    · subst hE
      by_cases h5 : c.st.getReg .x5 = 0
      · rcases hq : oracleInput c.st with _ | q
        · simp [gstep, hf, hq] at h
        · simp only [gstep, hf, eq_true h5, ite_true, hq, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          simp only [gexec, hf, eq_true h5, ite_true, hq]
      · simp [gstep, hf] at h; exact absurd h.1 h5
    · rcases ho : ordinaryStep c.st i with _ | nx
      · have : gstep img c = none := by
          unfold gstep
          rw [hf]
          split
          · rfl
          · rename_i heq; exact absurd (Option.some.inj heq) hE
          · rename_i j _ heq; cases Option.some.inj heq; rw [ho]; rfl
        rw [this] at h; exact absurd h (by simp)
      · rw [gstep_ord hf hE ho, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        cases i with
        | base j => cases j <;> first | exact absurd rfl hE | simp only [gexec, hf, ho]
        | _ => simp only [gexec, hf, ho]

/-- `m` steps from `c` to `c'` with total cycle charge `cy` and call charge `k`. -/
inductive GRun (img : Image) : Nat → GC → GC → Nat → Nat → Prop where
  | refl (c : GC) : GRun img 0 c c 0 0
  | step {c c₁ c' : GC} {m cy₁ k₁ cy k : Nat} : gstep img c = some (c₁, cy₁, k₁) → GRun img m c₁ c' cy k →
      GRun img (m + 1) c c' (cy₁ + cy) (k₁ + k)

theorem charge_charge (e : Execution) (a b c d : Nat) : (e.charge a b).charge c d = e.charge (c + a) (d + b) := by
  simp only [Execution.charge, Nat.add_assoc]

theorem charge_zero (e : Execution) : e.charge 0 0 = e := by
  cases e; simp only [Execution.charge, Nat.zero_add]

theorem gexec_run {img : Image} {m : Nat} {c c' : GC} {cy k : Nat} (h : GRun img m c c' cy k) (n : Nat) (b : Bool) :
    gexec img c.ans c.cs (m + n) c.st b =
      ((gexec img c'.ans c'.cs n c'.st b).1.charge cy k, (gexec img c'.ans c'.cs n c'.st b).2) := by
  induction h with
  | refl c => rw [Nat.zero_add, charge_zero]
  | @step c c₁ c' m cy₁ k₁ cy k hs _ ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega, gexec_step hs, ih, charge_charge]

theorem GRun.trans {img : Image} {m₁ m₂ : Nat} {c₁ c₂ c₃ : GC} {a₁ a₂ k₁ k₂ : Nat}
    (h₁ : GRun img m₁ c₁ c₂ a₁ k₁) (h₂ : GRun img m₂ c₂ c₃ a₂ k₂) :
    GRun img (m₁ + m₂) c₁ c₃ (a₁ + a₂) (k₁ + k₂) := by
  induction h₁ with
  | refl => simpa using h₂
  | @step c c₁ c' m cy₁ k₁ cy k hs _ ih =>
    have := GRun.step hs (ih h₂)
    rw [show m + 1 + m₂ = (m + m₂) + 1 by omega, show cy₁ + cy + a₂ = cy₁ + (cy + a₂) by omega,
      show k₁ + k + k₂ = k₁ + (k + k₂) by omega]
    exact this

theorem GRun.single {img : Image} {c c' : GC} {cy k : Nat} (h : gstep img c = some (c', cy, k)) :
    GRun img 1 c c' cy k := by
  have := GRun.step h (GRun.refl c')
  rwa [Nat.add_zero, Nat.add_zero] at this

/-- The halting `ECALL`. -/
theorem gexec_halt {img : Image} {ans : Ans} {cs : Coins} {st : MachineState} (n : Nat) (b : Bool)
    (hf : fetch img st = some (.base .ECALL)) (h1 : st.getReg .x5 = 1) :
    gexec img ans cs (n + 1) st b = (⟨if st.getReg .x10 = 0 then .success else .failure, st, 1, 0⟩, false) := by
  have h5 : st.getReg .x5 ≠ 0 := by rw [h1]; decide
  simp only [gexec, hf, eq_false h5, ite_false, eq_true h1, ite_true]

/-! ### One step of the opening image, read through the abstract machine -/

/-- `XORI`, which the opening image uses and C7's abstract machine omits. -/
def ostep (a : AS) : Instr → AS
  | .XORI rd rs imm => a.set rd (a.get rs ^^^ signExtend12 imm)
  | i => C7.astep a i

def OStraight (i : Instr) : Bool :=
  C7.Straight i || match i with | .XORI .. => true | _ => false

def ovalid (a : AS) (i : Instr) : Prop := C7.avalid a i

theorem ostep_straight {a : AS} {i : Instr} (h : C7.Straight i = true) : ostep a i = C7.astep a i := by
  cases i <;> first | rfl | exact absurd h (by simp [C7.Straight])

theorem ordinary_ostraight (st : MachineState) {i : Instr} (hS : OStraight i = true) :
    ordinaryStep st (.base i) = if memoryArgumentsValid st i then some (execInstrBr st i) else none := by
  cases i <;> first | rfl | exact absurd hS (by simp [OStraight, C7.Straight])

theorem ostraight_ne {i : Instr} (h : OStraight i = true) : Instruction.base i ≠ .base .ECALL := by
  intro e; cases Instruction.base.inj e; simp [OStraight, C7.Straight] at h

theorem ostraight_pc {i : Instr} (h : OStraight i = true) (st : MachineState) :
    (execInstrBr st i).pc = st.pc + 4 := by
  cases i <;> first | rfl | exact absurd h (by simp [OStraight, C7.Straight])

theorem ovalid_of {st : MachineState} {a : AS} (h : Sim st a) {i : Instr} (hs : OStraight i = true)
    (hv : ovalid a i) : memoryArgumentsValid st i = true := by
  by_cases hS : C7.Straight i = true
  · exact valid_of h hS hv
  · cases i <;> first | rfl | exact absurd hs (by simp_all [OStraight])

theorem ostraight_cases {i : Instr} (hs : OStraight i = true) :
    C7.Straight i = true ∨ ∃ rd rs imm, i = .XORI rd rs imm := by
  cases i <;> simp_all [OStraight, C7.Straight]

theorem osim_step {st : MachineState} {a : AS} (h : Sim st a) {i : Instr} (hs : OStraight i = true)
    (hv : ovalid a i) : Sim (execInstrBr st i) (ostep a i) := by
  rcases ostraight_cases hs with hS | ⟨rd, rs, imm, rfl⟩
  · rw [ostep_straight hS]; exact sim_step h hS hv
  · simp only [execInstrBr, ostep]; rw [h.1 rs]; exact sim_set h _ _ _

/-- `ops` sits at word `k` of the opening image. -/
def OCodeAt (k : Nat) (ops : List Instr) : Prop := ∀ i < ops.length, oprog.getD (k + i) .ECALL = ops.getD i .ECALL

theorem OCodeAt.left {k : Nat} {xs ys : List Instr} (h : OCodeAt k (xs ++ ys)) : OCodeAt k xs := fun i hi => by
  have := h i (by simp; omega)
  rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
    ← List.getD_eq_getElem?_getD] at this

theorem OCodeAt.right {k : Nat} {xs ys : List Instr} (h : OCodeAt k (xs ++ ys)) : OCodeAt (k + xs.length) ys :=
  fun i hi => by
    have := h (xs.length + i) (by simp; omega)
    rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      show xs.length + i - xs.length = i by omega, ← List.getD_eq_getElem?_getD, ← Nat.add_assoc] at this

def orun (a : AS) (ops : List Instr) : AS := ops.foldl ostep a

def OValid (a : AS) : List Instr → Prop
  | [] => True
  | i :: is => ovalid a i ∧ OValid (ostep a i) is

theorem orun_nil (a : AS) : orun a [] = a := rfl
theorem orun_cons (a : AS) (i : Instr) (is : List Instr) : orun a (i :: is) = orun (ostep a i) is := rfl

theorem orun_append (a : AS) (l₁ l₂ : List Instr) : orun a (l₁ ++ l₂) = orun (orun a l₁) l₂ :=
  List.foldl_append ..

theorem OValid.append : ∀ {a : AS} {xs ys : List Instr}, OValid a xs → OValid (orun a xs) ys → OValid a (xs ++ ys)
  | _, [], _, _, h => h
  | _, _ :: _, _, ⟨h1, h2⟩, h => ⟨h1, OValid.append h2 h⟩

/-- The cycle charge of straight code. -/
def ocost (ops : List Instr) : Nat := (ops.map (fun i => instructionCycles (.base i))).sum

theorem pc_next' {p : Word} {k : Nat} (h : p.toNat = 4096 + 4 * k) (hk : k < 5012) :
    (p + 4).toNat = 4096 + 4 * (k + 1) := by
  rw [BitVec.toNat_add, h, show (4 : Word).toNat = 4 from rfl]; omega

/-- One straight step of the opening image. -/
theorem ostep_g {st : MachineState} {a : AS} {ans : Ans} {cs : Coins} {k : Nat} {i : Instr}
    (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * k) (hk : k < 5012) (hi : oprog.getD k .ECALL = i)
    (hS : OStraight i = true) (hv : ovalid a i) :
    gstep oimg ⟨st, ans, cs⟩ = some (⟨execInstrBr st i, ans, cs⟩, instructionCycles (.base i), 0) := by
  have hf : fetch oimg st = some (.base i) := by rw [← hi]; exact fetch_open st k hk hpc
  have e : ordinaryStep st (.base i) = some (execInstrBr st i) := by
    rw [ordinary_ostraight st hS, ovalid_of hs hS hv]; rfl
  exact gstep_ord (c := ⟨st, ans, cs⟩) hf (ostraight_ne hS) e

/-- **Straight runs of the opening image** on the abstract machine. -/
theorem orun_abs : ∀ (ops : List Instr) (st : MachineState) (a : AS) (ans : Ans) (cs : Coins) (k : Nat),
    Sim st a → OValid a ops → ops.all OStraight = true → OCodeAt k ops → k + ops.length ≤ 5012 →
    st.pc.toNat = 4096 + 4 * k →
    ∃ st', GRun oimg ops.length ⟨st, ans, cs⟩ ⟨st', ans, cs⟩ (ocost ops) 0 ∧ Sim st' (orun a ops) ∧
      st'.pc.toNat = 4096 + 4 * (k + ops.length)
  | [], st, a, ans, cs, k, hs, _, _, _, _, hpc => ⟨st, GRun.refl _, hs, by simpa using hpc⟩
  | i :: is, st, a, ans, cs, k, hs, hv, hS, hc, hk, hpc => by
    have hS' : OStraight i = true ∧ is.all OStraight = true := by simpa using hS
    have hi : oprog.getD k .ECALL = i := by simpa using hc 0 (by simp)
    have hk' : k + 1 + is.length ≤ 5012 := by simp at hk; omega
    have h1 := ostep_g (ans := ans) (cs := cs) hs hpc (by omega) hi hS'.1 hv.1
    have hpc' : (execInstrBr st i).pc.toNat = 4096 + 4 * (k + 1) := by
      rw [ostraight_pc hS'.1]; exact pc_next' hpc (by omega)
    have hc' : OCodeAt (k + 1) is := fun j hj => by
      have := hc (j + 1) (by simp; omega)
      rw [show k + (j + 1) = k + 1 + j by omega] at this
      simpa using this
    obtain ⟨st', e, hs', hpc''⟩ := orun_abs is _ _ ans cs (k + 1) (osim_step hs hS'.1 hv.1) hv.2 hS'.2 hc' hk' hpc'
    refine ⟨st', ?_, hs', by rw [hpc'']; simp; omega⟩
    have := GRun.step h1 e
    simpa [ocost, Nat.add_comm] using this

end GradedParent.C8
