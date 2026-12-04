import CommitGolfCandidate.QuadOpeningImage
import CommitGolfCandidate.QOpeningMarkSweep
import CommitGolfCandidate.QOpeningFootprint

/-! The cap-parent sweep, five parents per iteration (opening words 787..809).

`x6` points at the mark word `markBase + 8 N` of the iteration's top parent `N = 5 r` and `x7` at
`markBase + 16 N - 2033`. Parent `N - k` (`k < 5`) reads its children at `(2033-16k)(x7)` and
`(2041-16k)(x7)` and stores their OR at `-8k(x6)`, in that order, so each iteration is exactly five
consecutive single-parent updates. The iteration ends with `addi x7 -80, addi x6 -40, bne x6 x26`. -/
namespace TwoPermutationPrototype.QuadOpening
set_option maxRecDepth 65536
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64 OracleComp

open QOpening (markBase machineMarks markParent markSweep)

attribute [local simp] QOpening.getReg_setReg QOpening.getReg_setMem

@[local simp] private theorem pc_setPC (state : MachineState) (pc : Word) :
    (state.setPC pc).pc = pc := rfl

@[local simp] private theorem zero_reg (state : MachineState) : state.getReg .x0 = 0#64 := rfl

def markLoopCode : List Instr :=
  [.LD .x28 .x7 2033, .LD .x29 .x7 2041, .OR .x28 .x28 .x29, .SD .x6 .x28 0,
   .LD .x28 .x7 2017, .LD .x29 .x7 2025, .OR .x28 .x28 .x29, .SD .x6 .x28 4088,
   .LD .x28 .x7 2001, .LD .x29 .x7 2009, .OR .x28 .x28 .x29, .SD .x6 .x28 4080,
   .LD .x28 .x7 1985, .LD .x29 .x7 1993, .OR .x28 .x28 .x29, .SD .x6 .x28 4072,
   .LD .x28 .x7 1969, .LD .x29 .x7 1977, .OR .x28 .x28 .x29, .SD .x6 .x28 4064,
   .ADDI .x7 .x7 4016, .ADDI .x6 .x6 4056, .BNE .x6 .x26 8104]

def markLoopPrefix (state : MachineState) (count : Nat) : MachineState :=
  (markLoopCode.take count).foldl execInstrBr state

private theorem loop_decode (i : Fin 23) :
    (openingImage.code[734 + i.val]?).bind QOpening.decodeBase =
      some (markLoopCode[i.val]?.getD .EBREAK) := by
  fin_cases i <;> rfl

private theorem loop_prefix_succ (state : MachineState) (i : Nat) (bounded : i < 23) :
    markLoopPrefix state (i+1) =
      execInstrBr (markLoopPrefix state i) (markLoopCode[i]?.getD .EBREAK) := by
  have inside : i < markLoopCode.length := bounded
  rw [markLoopPrefix, markLoopPrefix, List.take_succ_eq_append_getElem inside,
    List.foldl_append, List.getElem?_eq_getElem inside]
  rfl

private theorem loop_ordinary (state : MachineState) (i : Fin 23)
    (valid : memoryArgumentsValid state (markLoopCode[i.val]?.getD .EBREAK) = true) :
    ordinaryStep state (.base (markLoopCode[i.val]?.getD .EBREAK)) =
      some (execInstrBr state (markLoopCode[i.val]?.getD .EBREAK)) := by
  fin_cases i <;> simp [markLoopCode] at valid ⊢ <;> exact ite_eq_left valid

/-! ### One parent: a generic `ld, ld, or, sd` block -/

def subCode (a b c : BitVec 12) : List Instr :=
  [.LD .x28 .x7 a, .LD .x29 .x7 b, .OR .x28 .x28 .x29, .SD .x6 .x28 c]

def markSub (k : Nat) : List Instr := (markLoopCode.drop (4*k)).take 4

theorem prefix_sub (state : MachineState) (k : Nat) :
    markLoopPrefix state (4*k+4) = (markSub k).foldl execInstrBr (markLoopPrefix state (4*k)) := by
  unfold markLoopPrefix markSub
  rw [List.take_add, List.foldl_append]

theorem sub_facts (k : Nat) (small : k < 5) :
    ∃ a b c, markSub k = subCode a b c ∧ signExtend12 a = BitVec.ofNat 64 (2033-16*k) ∧
      signExtend12 b = BitVec.ofNat 64 (2041-16*k) ∧
      signExtend12 c = BitVec.ofNat 64 (18446744073709551616-8*k) := by
  interval_cases k <;> exact ⟨_, _, _, rfl, by decide, by decide, by decide⟩

@[local simp] private theorem mark_mem_setReg (s : MachineState) (r : Reg) (w : Word) :
    (s.setReg r w).mem = s.mem := by cases r <;> rfl

@[local simp] private theorem mark_mem_setPC (s : MachineState) (w : Word) :
    (s.setPC w).mem = s.mem := rfl

@[local simp] private theorem mark_mem_setMem (s : MachineState) (address value : Word) :
    (s.setMem address value).mem =
      fun atAddress => if atAddress = address then value else s.mem atAddress := by
  funext atAddress
  simp [MachineState.setMem]

theorem sub_post (s : MachineState) (a b c : BitVec 12) :
    let t := (subCode a b c).foldl execInstrBr s
    t.mem = (s.setMem (s.getReg .x6 + signExtend12 c)
      (s.getMem (s.getReg .x7 + signExtend12 a) ||| s.getMem (s.getReg .x7 + signExtend12 b))).mem ∧
    (∀ r, r ≠ .x28 → r ≠ .x29 → t.getReg r = s.getReg r) := by
  refine ⟨?_, ?_⟩
  · simp [subCode, execInstrBr]
  · intro r a' b'
    simp [subCode, execInstrBr, Ne.symm a', Ne.symm b']

private theorem observed_mark_update (before after : MachineState) (node other : Nat)
    (bounded : node < 256) (otherBound : other < 512)
    (memory : after.mem = (before.setMem (BitVec.ofNat 64 (markBase + 8 * node))
      (machineMarks before (2 * node) ||| machineMarks before (2 * node + 1))).mem) :
    machineMarks after other = markParent (machineMarks before) node other := by
  have point := congrFun memory (BitVec.ofNat 64 (markBase + 8 * other))
  unfold machineMarks at *
  refine point.trans ?_
  by_cases same : other = node
  · subst other
    simp [markParent, MachineState.setMem, MachineState.getMem]
  · have different : BitVec.ofNat 64 (markBase + 8 * other) ≠
        BitVec.ofNat 64 (markBase + 8 * node) := by
      intro equal
      unfold markBase at equal
      have := QOpening.nat_address_injective (by omega) (by omega) equal
      omega
    simp [markParent, same, MachineState.setMem, MachineState.getMem, different]

/-- The registers of the iteration: top parent `N`. -/
structure LoopRegs (state : MachineState) (N : Nat) : Prop where
  base : state.getReg .x26 = BitVec.ofNat 64 markBase
  parent : state.getReg .x6 = BitVec.ofNat 64 (markBase + 8 * N)
  children : state.getReg .x7 = BitVec.ofNat 64 (markBase + 16 * N - 2033)

theorem wrap_sub (X d : Nat) (h : d ≤ X) (hd : d ≤ 18446744073709551616) :
    BitVec.ofNat 64 X + BitVec.ofNat 64 (18446744073709551616 - d) = BitVec.ofNat 64 (X - d) := by
  rw [BitVec.ofNat_add_ofNat]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

theorem iter_regs (state : MachineState) (j : Nat) (small : j ≤ 5) (r : Reg) (a : r ≠ .x28) (b : r ≠ .x29) :
    (markLoopPrefix state (4*j)).getReg r = state.getReg r := by
  induction j with
  | zero => rfl
  | succ j ih =>
    obtain ⟨a', b', c', code, -, -, -⟩ := sub_facts j (by omega)
    rw [show 4*(j+1) = 4*j+4 by omega, prefix_sub, code]
    exact ((sub_post _ a' b' c').2 r a b).trans (ih (by omega))

/-- Five consecutive parent updates from `N` down. -/
def markRun (f : Nat → Word) (N : Nat) : Nat → Nat → Word
  | 0 => f
  | j+1 => markParent (markRun f N j) (N - j)

theorem iter_marks (state : MachineState) (N : Nat) (regs : LoopRegs state N) (low : 5 ≤ N) (high : N < 256)
    (j : Nat) (small : j ≤ 5) :
    ∀ other, other < 512 → machineMarks (markLoopPrefix state (4*j)) other = markRun (machineMarks state) N j other := by
  induction j with
  | zero => intro other _; rfl
  | succ j ih =>
    intro other inside
    obtain ⟨a, b, c, code, ea, eb, ec⟩ := sub_facts j (by omega)
    let s := markLoopPrefix state (4*j)
    have x6 : s.getReg .x6 = state.getReg .x6 := iter_regs state j (by omega) .x6 (by decide) (by decide)
    have x7 : s.getReg .x7 = state.getReg .x7 := iter_regs state j (by omega) .x7 (by decide) (by decide)
    have post := (sub_post s a b c).1
    have left : s.getReg .x7 + signExtend12 a = BitVec.ofNat 64 (markBase + 8 * (2 * (N - j))) := by
      rw [x7, regs.children, ea, BitVec.ofNat_add_ofNat]
      unfold markBase
      congr 1
      omega
    have right : s.getReg .x7 + signExtend12 b = BitVec.ofNat 64 (markBase + 8 * (2 * (N - j) + 1)) := by
      rw [x7, regs.children, eb, BitVec.ofNat_add_ofNat]
      unfold markBase
      congr 1
      omega
    have cell : s.getReg .x6 + signExtend12 c = BitVec.ofNat 64 (markBase + 8 * (N - j)) := by
      rw [x6, regs.parent, ec, wrap_sub _ _ (by unfold markBase; omega) (by omega)]
      unfold markBase
      congr 1
      omega
    rw [left, right, cell] at post
    rw [show 4*(j+1) = 4*j+4 by omega, prefix_sub, code]
    rw [observed_mark_update s _ (N - j) other (by omega) inside post]
    simp only [markRun, markParent]
    have below (m : Nat) (h : m < 512) : machineMarks s m = markRun (machineMarks state) N j m := ih (by omega) m h
    split
    · rw [below _ (by omega), below _ (by omega)]
    · exact below _ inside

theorem iter_frame (state : MachineState) (N : Nat) (regs : LoopRegs state N) (low : 5 ≤ N) (high : N < 256)
    (j : Nat) (small : j ≤ 5) (address : Nat) (above : QOpening.trapdoorBase ≤ address) (fit : address < 2^64) :
    (markLoopPrefix state (4*j)).getMem (BitVec.ofNat 64 address) = state.getMem (BitVec.ofNat 64 address) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    obtain ⟨a, b, c, code, -, -, ec⟩ := sub_facts j (by omega)
    let s := markLoopPrefix state (4*j)
    have x6 : s.getReg .x6 = state.getReg .x6 := iter_regs state j (by omega) .x6 (by decide) (by decide)
    have post := (sub_post s a b c).1
    have cell : s.getReg .x6 + signExtend12 c = BitVec.ofNat 64 (markBase + 8 * (N - j)) := by
      rw [x6, regs.parent, ec, wrap_sub _ _ (by unfold markBase; omega) (by omega)]
      unfold markBase
      congr 1
      omega
    rw [cell] at post
    rw [show 4*(j+1) = 4*j+4 by omega, prefix_sub, code]
    have different : BitVec.ofNat 64 address ≠ BitVec.ofNat 64 (markBase + 8 * (N - j)) := by
      intro same
      have below := QOpening.marks_before_trapdoor
      have eq := QOpening.nat_address_injective fit (by unfold markBase; omega) same
      omega
    have point := congrFun post (BitVec.ofNat 64 address)
    have earlier := ih (by omega)
    unfold MachineState.getMem at *
    rw [point]
    simpa [MachineState.setMem, different] using earlier

/-! ### The whole iteration -/

theorem sub_pc (s : MachineState) (a b c : BitVec 12) :
    ((subCode a b c).foldl execInstrBr s).pc = s.pc + 4#64 + 4#64 + 4#64 + 4#64 := by
  simp [subCode, execInstrBr]

theorem iter_pc (state : MachineState) (pc : state.pc = 0x1b78) (j : Nat) (small : j ≤ 5) :
    (markLoopPrefix state (4*j)).pc = BitVec.ofNat 64 (7032 + 16*j) := by
  induction j with
  | zero => exact pc
  | succ j ih =>
    obtain ⟨a, b, c, code, -, -, -⟩ := sub_facts j (by omega)
    rw [show 4*(j+1) = 4*j+4 by omega, prefix_sub, code, sub_pc, ih (by omega)]
    simp only [BitVec.ofNat_add_ofNat]
    congr 1

def markTail : List Instr := [.ADDI .x7 .x7 4016, .ADDI .x6 .x6 4056, .BNE .x6 .x26 8104]

theorem prefix_tail (state : MachineState) :
    markLoopPrefix state 23 = markTail.foldl execInstrBr (markLoopPrefix state (4*5)) := by
  unfold markLoopPrefix
  rw [show (23 : Nat) = 4*5 + 3 from rfl, List.take_add, List.foldl_append]
  rfl

theorem tail_post (s : MachineState) (pc : s.pc = 0x1bc8) :
    let t := markTail.foldl execInstrBr s
    t.mem = s.mem ∧ t.getReg .x7 = s.getReg .x7 + 18446744073709551536#64 ∧
      t.getReg .x6 = s.getReg .x6 + 18446744073709551576#64 ∧
      (∀ r, r ≠ .x6 → r ≠ .x7 → t.getReg r = s.getReg r) ∧
      t.pc = if s.getReg .x6 + 18446744073709551576#64 = s.getReg .x26 then 0x1bd4 else 0x1b78 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_cases done : s.getReg .x6 + 18446744073709551576#64 = s.getReg .x26 <;>
      simp [markTail, execInstrBr, signExtend12, signExtend13, done]
  · by_cases done : s.getReg .x6 + 18446744073709551576#64 = s.getReg .x26 <;>
      simp [markTail, execInstrBr, signExtend12, signExtend13, done]
  · by_cases done : s.getReg .x6 + 18446744073709551576#64 = s.getReg .x26 <;>
      simp [markTail, execInstrBr, signExtend12, signExtend13, done]
  · intro r a b
    by_cases done : s.getReg .x6 + 18446744073709551576#64 = s.getReg .x26 <;>
      simp [markTail, execInstrBr, signExtend12, signExtend13, done, Ne.symm a, Ne.symm b]
  · by_cases done : s.getReg .x6 + 18446744073709551576#64 = s.getReg .x26 <;>
      simp [markTail, execInstrBr, signExtend12, signExtend13, done, pc]

/-- Validity of the iteration's fifteen memory accesses. -/
structure BlockValid (state : MachineState) : Prop where
  l0 : accessValid (state.getReg .x7 + 2033#64) 8 = true
  r0 : accessValid (state.getReg .x7 + 2041#64) 8 = true
  l1 : accessValid (state.getReg .x7 + 2017#64) 8 = true
  r1 : accessValid (state.getReg .x7 + 2025#64) 8 = true
  l2 : accessValid (state.getReg .x7 + 2001#64) 8 = true
  r2 : accessValid (state.getReg .x7 + 2009#64) 8 = true
  l3 : accessValid (state.getReg .x7 + 1985#64) 8 = true
  r3 : accessValid (state.getReg .x7 + 1993#64) 8 = true
  l4 : accessValid (state.getReg .x7 + 1969#64) 8 = true
  r4 : accessValid (state.getReg .x7 + 1977#64) 8 = true
  p0 : accessValid (state.getReg .x6) 8 = true
  p1 : accessValid (state.getReg .x6 + 18446744073709551608#64) 8 = true
  p2 : accessValid (state.getReg .x6 + 18446744073709551600#64) 8 = true
  p3 : accessValid (state.getReg .x6 + 18446744073709551592#64) 8 = true
  p4 : accessValid (state.getReg .x6 + 18446744073709551584#64) 8 = true

/-- One iteration of the unrolled sweep takes 23 cycles. -/
theorem execute_mark_block (state : MachineState) (pc : state.pc = 0x1b78) (fuel : Nat)
    (allowCoins : Bool) (v : BlockValid state) :
    execute openingImage (23 + fuel) state allowCoins =
      (do let result ← execute openingImage fuel (markLoopPrefix state 23) allowCoins
          return result.charge 23 0) := by
  apply execute_unit_steps (states := markLoopPrefix state)
  intro i bounded
  refine ⟨.base (markLoopCode[i]?.getD .EBREAK), ?_, ?_, ?_⟩
  · apply packed_fetch_base _ (734 + i) _ (by omega) _ (loop_decode ⟨i, bounded⟩)
    interval_cases i <;> simp [markLoopPrefix, markLoopCode, execInstrBr, pc]
  · rw [loop_prefix_succ state i bounded]
    apply loop_ordinary _ ⟨i, bounded⟩
    have ⟨l0, r0, l1, r1, l2, r2, l3, r3, l4, r4, p0, p1, p2, p3, p4⟩ := v
    interval_cases i <;>
      simp [memoryArgumentsValid, memAccess, markLoopPrefix, markLoopCode,
        execInstrBr, signExtend12, l0, r0, l1, r1, l2, r2, l3, r3, l4, r4, p0, p1, p2, p3, p4]
  · interval_cases i <;> rfl

/-- The loop state with `r` iterations (parents `5r .. 1`) left. -/
structure LoopAt (state : MachineState) (r : Nat) : Prop where
  base : state.getReg .x26 = BitVec.ofNat 64 markBase
  parent : state.getReg .x6 = BitVec.ofNat 64 (markBase + 40 * r)
  children : state.getReg .x7 = BitVec.ofNat 64 (markBase + 80 * r - 2033)

theorem LoopAt.regs {state : MachineState} {r : Nat} (at_ : LoopAt state r) : LoopRegs state (5*r) :=
  ⟨at_.base, by rw [at_.parent, show 8*(5*r) = 40*r by omega],
    by rw [at_.children, show 16*(5*r) = 80*r by omega]⟩

private theorem mark_cell_access (node : Nat) (bounded : node < 512) :
    accessValid (BitVec.ofNat 64 (markBase + 8 * node)) 8 = true := by
  apply QOpening.aligned_access
  · unfold markBase
    omega
  · unfold markBase MEMORY_BYTES
    omega

private theorem cell_plus (X d node : Nat) (h : X + d = markBase + 8 * node) (bounded : node < 512) :
    accessValid (BitVec.ofNat 64 X + BitVec.ofNat 64 d) 8 = true := by
  rw [BitVec.ofNat_add_ofNat, h]
  exact mark_cell_access node bounded

private theorem cell_minus (X d node : Nat) (h : X - d = markBase + 8 * node) (le : d ≤ X) (small : d ≤ 32)
    (bounded : node < 512) :
    accessValid (BitVec.ofNat 64 X + BitVec.ofNat 64 (18446744073709551616 - d)) 8 = true := by
  rw [wrap_sub X d le (by omega), h]
  exact mark_cell_access node bounded

theorem block_valid (state : MachineState) (r : Nat) (at_ : LoopAt state (r+1)) (bounded : r < 51) :
    BlockValid state := by
  have c := at_.children
  have p := at_.parent
  refine ⟨?l0, ?r0, ?l1, ?r1, ?l2, ?r2, ?l3, ?r3, ?l4, ?r4, ?p0, ?p1, ?p2, ?p3, ?p4⟩
  case l0 => rw [c]; exact cell_plus _ _ (2*(5*(r+1)-0)) (by unfold markBase; omega) (by omega)
  case r0 => rw [c]; exact cell_plus _ _ (2*(5*(r+1)-0)+1) (by unfold markBase; omega) (by omega)
  case l1 => rw [c]; exact cell_plus _ _ (2*(5*(r+1)-1)) (by unfold markBase; omega) (by omega)
  case r1 => rw [c]; exact cell_plus _ _ (2*(5*(r+1)-1)+1) (by unfold markBase; omega) (by omega)
  case l2 => rw [c]; exact cell_plus _ _ (2*(5*(r+1)-2)) (by unfold markBase; omega) (by omega)
  case r2 => rw [c]; exact cell_plus _ _ (2*(5*(r+1)-2)+1) (by unfold markBase; omega) (by omega)
  case l3 => rw [c]; exact cell_plus _ _ (2*(5*(r+1)-3)) (by unfold markBase; omega) (by omega)
  case r3 => rw [c]; exact cell_plus _ _ (2*(5*(r+1)-3)+1) (by unfold markBase; omega) (by omega)
  case l4 => rw [c]; exact cell_plus _ _ (2*(5*(r+1)-4)) (by unfold markBase; omega) (by omega)
  case r4 => rw [c]; exact cell_plus _ _ (2*(5*(r+1)-4)+1) (by unfold markBase; omega) (by omega)
  case p0 =>
    rw [p, show markBase + 40*(r+1) = markBase + 8*(5*(r+1)) by omega]
    exact mark_cell_access _ (by omega)
  case p1 => rw [p]; exact cell_minus _ 8 (5*(r+1)-1) (by unfold markBase; omega) (by unfold markBase; omega) (by omega) (by omega)
  case p2 => rw [p]; exact cell_minus _ 16 (5*(r+1)-2) (by unfold markBase; omega) (by unfold markBase; omega) (by omega) (by omega)
  case p3 => rw [p]; exact cell_minus _ 24 (5*(r+1)-3) (by unfold markBase; omega) (by unfold markBase; omega) (by omega) (by omega)
  case p4 => rw [p]; exact cell_minus _ 32 (5*(r+1)-4) (by unfold markBase; omega) (by unfold markBase; omega) (by omega) (by omega)

theorem iter_mem (state : MachineState) : (markLoopPrefix state 23).mem = (markLoopPrefix state (4*5)).mem := by
  rw [prefix_tail]
  by_cases done : (markLoopPrefix state (4*5)).getReg .x6 + 18446744073709551576#64 =
      (markLoopPrefix state (4*5)).getReg .x26 <;>
    simp [markTail, execInstrBr, signExtend12, signExtend13, done]

theorem getMem_of_mem {A B : MachineState} (h : A.mem = B.mem) (address : Word) :
    A.getMem address = B.getMem address := by
  unfold MachineState.getMem
  rw [h]

theorem iter_getMem (state : MachineState) (address : Word) :
    (markLoopPrefix state 23).getMem address = (markLoopPrefix state (4*5)).getMem address :=
  getMem_of_mem (iter_mem state) address

theorem parent_zero (r : Nat) (bounded : r < 52) :
    BitVec.ofNat 64 (markBase + 40 * r) = BitVec.ofNat 64 markBase ↔ r = 0 := by
  constructor
  · intro h
    unfold markBase at h
    have := QOpening.nat_address_injective (left := 4096 + 40 * r) (right := 4096)
      (by omega) (by decide) h
    omega
  · rintro rfl
    rfl

theorem loop_next (state : MachineState) (r : Nat) (at_ : LoopAt state (r + 1)) (bounded : r < 51)
    (pc : state.pc = 0x1b78) :
    LoopAt (markLoopPrefix state 23) r ∧
      (markLoopPrefix state 23).pc = (if r = 0 then 0x1bd4 else 0x1b78) := by
  let s := markLoopPrefix state (4*5)
  have sPC : s.pc = 0x1bc8 := iter_pc state pc 5 (by decide)
  have post := tail_post s sPC
  rw [← prefix_tail] at post
  have keep (reg : Reg) (a : reg ≠ .x28) (b : reg ≠ .x29) : s.getReg reg = state.getReg reg :=
    iter_regs state 5 (by decide) reg a b
  have x6 : (markLoopPrefix state 23).getReg .x6 = BitVec.ofNat 64 (markBase + 40 * r) := by
    rw [post.2.2.1, keep .x6 (by decide) (by decide), at_.parent]
    exact (wrap_sub _ 40 (by unfold markBase; omega) (by omega)).trans (by congr 1 <;> omega)
  have x7 : (markLoopPrefix state 23).getReg .x7 = BitVec.ofNat 64 (markBase + 80 * r - 2033) := by
    rw [post.2.1, keep .x7 (by decide) (by decide), at_.children]
    exact (wrap_sub _ 80 (by unfold markBase; omega) (by omega)).trans (by congr 1 <;> (try unfold markBase) <;> omega)
  have x26 : (markLoopPrefix state 23).getReg .x26 = BitVec.ofNat 64 markBase := by
    rw [post.2.2.2.1 .x26 (by decide) (by decide), keep .x26 (by decide) (by decide), at_.base]
  refine ⟨⟨x26, x6, x7⟩, ?_⟩
  rw [post.2.2.2.2, ← post.2.2.1, x6, keep .x26 (by decide) (by decide), at_.base]
  have zero := parent_zero r (by omega)
  by_cases hr : r = 0
  · rw [ite_eq_left (zero.mpr hr), ite_eq_left hr]
  · rw [ite_eq_right (fun h => hr (zero.mp h)), ite_eq_right hr]

attribute [local irreducible] execute markLoopPrefix

def markLoopMachine (state : MachineState) : Nat → MachineState
  | 0 => state
  | remaining + 1 => markLoopMachine (markLoopPrefix state 23) remaining

theorem machine_succ (state : MachineState) (remaining : Nat) :
    markLoopMachine state (remaining+1) = markLoopMachine (markLoopPrefix state 23) remaining := by
  rw [markLoopMachine]

/-- Execute the entire descending sweep, accounting for every iteration. -/
theorem execute_mark_sweep (state : MachineState) (remaining fuel : Nat) (allowCoins : Bool)
    (bounded : remaining ≤ 51)
    (pc : state.pc = if remaining = 0 then 0x1bd4 else 0x1b78)
    (at_ : LoopAt state remaining) :
    execute openingImage (23 * remaining + fuel) state allowCoins =
      (do let result ← execute openingImage fuel (markLoopMachine state remaining) allowCoins
          return result.charge (23 * remaining) 0) := by
  induction remaining generalizing state with
  | zero => simp [markLoopMachine, Execution.charge]
  | succ remaining ih =>
    have headPC : state.pc = 0x1b78 := by simpa using pc
    have head := execute_mark_block state headPC (23 * remaining + fuel) allowCoins
      (block_valid state remaining at_ (by omega))
    have ⟨nextAt, nextPC⟩ := loop_next state remaining at_ (by omega) headPC
    rw [show 23 * (remaining + 1) + fuel = 23 + (23 * remaining + fuel) by omega, head,
      ih _ (by omega) nextPC nextAt]
    simp [markLoopMachine, Execution.charge, Nat.add_assoc, Nat.mul_succ, Nat.add_comm 23]

theorem mark_sweep_finished (state : MachineState) (remaining : Nat)
    (bounded : remaining ≤ 51)
    (pc : state.pc = if remaining = 0 then 0x1bd4 else 0x1b78)
    (at_ : LoopAt state remaining) :
    (markLoopMachine state remaining).pc = 0x1bd4 := by
  induction remaining generalizing state with
  | zero => simpa [markLoopMachine] using pc
  | succ remaining ih =>
    have incoming : state.pc = 0x1b78 := by simpa using pc
    have ⟨nextAt, nextPC⟩ := loop_next state remaining at_ (by omega) incoming
    exact ih _ (by omega) nextPC nextAt

theorem mark_block_register (state : MachineState) (reg : Reg)
    (a : reg ≠ .x6) (b : reg ≠ .x7) (c : reg ≠ .x28) (d : reg ≠ .x29) :
    (markLoopPrefix state 23).getReg reg = state.getReg reg := by
  rw [prefix_tail]
  have tail : (markTail.foldl execInstrBr (markLoopPrefix state (4*5))).getReg reg =
      (markLoopPrefix state (4*5)).getReg reg := by
    by_cases done : (markLoopPrefix state (4*5)).getReg .x6 + 18446744073709551576#64 =
        (markLoopPrefix state (4*5)).getReg .x26 <;>
      simp [markTail, execInstrBr, signExtend12, signExtend13, done, Ne.symm a, Ne.symm b]
  exact tail.trans (iter_regs state 5 (by decide) reg c d)

theorem mark_sweep_register (state : MachineState) (remaining : Nat) (reg : Reg)
    (a : reg ≠ .x6) (b : reg ≠ .x7) (c : reg ≠ .x28) (d : reg ≠ .x29) :
    (markLoopMachine state remaining).getReg reg = state.getReg reg := by
  induction remaining generalizing state with
  | zero => rfl
  | succ remaining ih =>
    rw [machine_succ]
    exact (ih _).trans (mark_block_register state reg a b c d)

theorem mark_sweep_frame (state : MachineState) (remaining address : Nat) (bounded : remaining ≤ 51)
    (above : QOpening.trapdoorBase ≤ address) (fit : address < 2^64)
    (pc : state.pc = if remaining = 0 then 0x1bd4 else 0x1b78)
    (at_ : LoopAt state remaining) :
    (markLoopMachine state remaining).getMem (BitVec.ofNat 64 address) =
      state.getMem (BitVec.ofNat 64 address) := by
  induction remaining generalizing state with
  | zero => rfl
  | succ remaining ih =>
    have headPC : state.pc = 0x1b78 := by simpa using pc
    have ⟨nextAt, nextPC⟩ := loop_next state remaining at_ (by omega) headPC
    have block : (markLoopPrefix state 23).getMem (BitVec.ofNat 64 address) =
        state.getMem (BitVec.ofNat 64 address) := by
      have stable := iter_frame state (5*(remaining+1)) at_.regs (by omega) (by omega) 5 (by decide)
        address above fit
      exact (iter_getMem state _).trans stable
    rw [machine_succ]
    exact (ih _ (by omega) nextPC nextAt).trans block

/-! ### The sweep computes `markSweep` -/

theorem sweep_run (f : Nat → Word) (n j : Nat) :
    markSweep f (n+j) = markSweep (markRun f (n+j) j) n := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [show n+(j+1) = (n+1)+j by omega, ih (n+1)]
    simp only [markRun]
    rw [show n+1+j-j = n+1 by omega]
    rfl

theorem sweep_congr (f g : Nat → Word) (n : Nat) (bounded : n < 256)
    (same : ∀ x, x < 512 → f x = g x) :
    ∀ x, x < 512 → markSweep f n x = markSweep g n x := by
  induction n generalizing f g with
  | zero => exact same
  | succ n ih =>
    apply ih _ _ (by omega)
    intro x inside
    simp only [markParent]
    split
    · rw [same _ (by omega), same _ (by omega)]
    · exact same x inside

theorem machine_sweep (state : MachineState) (remaining : Nat) (bounded : remaining ≤ 51)
    (pc : state.pc = if remaining = 0 then 0x1bd4 else 0x1b78)
    (at_ : LoopAt state remaining) :
    ∀ other, other < 512 →
      machineMarks (markLoopMachine state remaining) other = markSweep (machineMarks state) (5*remaining) other := by
  induction remaining generalizing state with
  | zero => intro other _; rfl
  | succ remaining ih =>
    intro other inside
    have headPC : state.pc = 0x1b78 := by simpa using pc
    have ⟨nextAt, nextPC⟩ := loop_next state remaining at_ (by omega) headPC
    have block : ∀ x, x < 512 → machineMarks (markLoopPrefix state 23) x =
        markRun (machineMarks state) (5*(remaining+1)) 5 x := by
      intro x below
      have marks := iter_marks state (5*(remaining+1)) at_.regs (by omega) (by omega) 5 (by decide) x below
      exact (iter_getMem state _).trans marks
    rw [machine_succ, ih _ (by omega) nextPC nextAt other inside,
      sweep_congr _ _ (5*remaining) (by omega) block other inside,
      show 5*(remaining+1) = 5*remaining+5 by omega, sweep_run]

end TwoPermutationPrototype.QuadOpening
