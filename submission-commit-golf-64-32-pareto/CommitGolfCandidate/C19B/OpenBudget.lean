import CommitGolfCandidate.C19B.OpenField

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! Prices in units of 1/64 cycle retain the exact amortized cost of a carry.
The frontier proof need not assume that the stored halfwords are canonical. -/
def Budget (s : MachineState) (units calls len : Nat) : Prop :=
  ∀ enable f, units ≤ 64*f → ∀ z ∈ support (execute im f s enable),
    z.exit = .success ∧ 64*z.cycles ≤ units ∧ z.oracleCalls = calls ∧ z.state.getReg .x11 = bv len

theorem before {s : MachineState} {c q cost calls len : Nat} {P : MachineState → Prop}
    (seg : Seg s c q P) (next : ∀ n, P n → Budget n cost calls len) :
    Budget s (64*c+cost) (q+calls) len := by
  intro enable f hf z hz
  obtain ⟨n,g,v,hn,hg,hv,rfl⟩ := seg enable f (by omega) z hz
  obtain ⟨e,a,b,d⟩ := next n hn enable g (by omega) v hv
  exact ⟨e,show 64*(c+v.cycles) ≤ _ by omega,congrArg (q+·) b,d⟩

theorem Budget.weaken {s : MachineState} {cost cost' q l : Nat} (h : Budget s cost q l)
    (le : cost ≤ cost') : Budget s cost' q l := by
  intro enable f hf z hz
  obtain ⟨e,a,b,d⟩ := h enable f (le.trans hf) z hz
  exact ⟨e,a.trans le,b,d⟩

theorem stop {s : MachineState} {len : Nat} (pc : At 4918 s) (tag : s.getReg .x5 = 1)
    (status : s.getReg .x10 = 0) (size : s.getReg .x11 = bv len) : Budget s 64 0 len := by
  have h := fetchO (i := .ECALL) pc rfl
  intro enable f hf z hz
  cases f with
  | zero => omega
  | succ f =>
    simp [execute,h,tag,status] at hz
    subst z; exact ⟨rfl,le_rfl,rfl,size⟩

def flush : List Instr := [
  .SD .x22 .x24 0, .ADDI .x11 .x25 0, .ADDI .x5 .x0 1,
  .ADDI .x10 .x0 0]
theorem flush_code : covers 4914 flush = true := by decide +kernel


theorem flush_run {s : MachineState} {len b : Nat} (pc : At 4914 s)
    (size : s.getReg .x25 = bv len) (slow : s.getReg .x22 = bv b)
    (win : Window b) : Budget s 320 0 len := by
  have ok := offset8 (i := 0) (x := 0) slow rfl (by have := win.2.1; omega) win.2.2 (by decide)
  have v : linearOK s flush := by
    simp only [flush,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,ok,
      pcSet,instructionCycles,↓reduceIte]; simp
  refine before (cost:=64) (calls:=0) (straight pc flush_code v) ?_
  rintro _ ⟨h,rfl⟩
  have eq : s.getReg .x25 + signExtend12 0 = bv len := by
    rw [size,show signExtend12 0=0#64 by decide,BitVec.add_zero]
  exact stop h rfl rfl eq

structure Edge (i r a b u len : Nat) (s : MachineState) : Prop where
  cursor : Cursor a b u s
  td : s.getReg .x9 = 8589934592
  start : s.getReg .x20 = bv i
  last : s.getReg .x21 = bv (i+2*r)
  report : s.getReg .x25 = bv len

theorem Edge.pc {s : MachineState} {i r a b u len : Nat} (e : Edge i r a b u len s)
    (x : Word) : Edge i r a b u len (s.setPC x) :=
  ⟨⟨e.cursor.fast,e.cursor.slow,e.cursor.used⟩,e.td,e.start,e.last,e.report⟩

def allowance (r u : Nat) := 576+1539*r+5*u

theorem front_empty {s : MachineState} {i a b u len : Nat}
    (pc : At 4863 s) (h : Edge i 0 a b u len s) (win : Window b) :
    Budget s (allowance 0 u) 0 len := by
  let n := s.setPC (s.pc + signExtend13 204)
  have eq : s.getReg .x20 = s.getReg .x21 := h.start.trans h.last.symm
  have branch : Seg s 1 0 (fun v => v=n) := ord (i := .BEQ .x20 .x21 204) pc rfl
    (by simp) (t := n) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,eq,
      beq_self_eq_true,↓reduceIte,n]) rfl (by decide) rfl
  have nxt : Budget n 320 0 len := flush_run (s := n)
    (pc_branch pc (signExtend13 204) rfl rfl) h.report h.cursor.slow win
  exact (before branch (fun _ he => he.symm ▸ nxt)).weaken (cost' := allowance 0 u) (by unfold allowance; omega)

end C19B.Op
