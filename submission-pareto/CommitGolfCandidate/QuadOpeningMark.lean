import CommitGolfCandidate.QuadOpeningImage
import CommitGolfCandidate.QOpeningMarkSweep
import CommitGolfCandidate.QOpeningFootprint

/-! The cap-parent sweep as a pointer walk (opening words 709..771).

`x6` points at the parent mark word `markBase + 8 n` and `x7` at `markBase + 16 n - 2033`, so the
two children are read at `2033(x7)` and `2041(x7)`. One iteration is seven instructions:
`ld, ld, or, sd, addi x7 -16, addi x6 -8, bne x6 x26`. -/
namespace TwoPermutationPrototype.QuadOpening
set_option maxRecDepth 65536
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64 OracleComp

open QOpening (markBase)

attribute [local simp] QOpening.getReg_setReg QOpening.getReg_setMem

@[local simp] private theorem pc_setPC (state : MachineState) (pc : Word) :
    (state.setPC pc).pc = pc := rfl

@[local simp] private theorem zero_reg (state : MachineState) : state.getReg .x0 = 0#64 := rfl

def markLoopCode : List Instr :=
  [.LD .x28 .x7 2033, .LD .x29 .x7 2041, .OR .x28 .x28 .x29, .SD .x6 .x28 0,
   .ADDI .x7 .x7 4080, .ADDI .x6 .x6 4088, .BNE .x6 .x26 8168]

def markLoopPrefix (state : MachineState) (count : Nat) : MachineState :=
  (markLoopCode.take count).foldl execInstrBr state

def loopLeft (state : MachineState) : Word := state.getReg .x7 + 2033#64

def loopRight (state : MachineState) : Word := state.getReg .x7 + 2041#64

private theorem loop_decode (i : Fin 7) :
    (openingImage.code[711 + i.val]?).bind QOpening.decodeBase =
      some (markLoopCode[i.val]?.getD .EBREAK) := by
  fin_cases i <;> rfl

private theorem loop_prefix_succ (state : MachineState) (i : Nat) (bounded : i < 7) :
    markLoopPrefix state (i+1) =
      execInstrBr (markLoopPrefix state i) (markLoopCode[i]?.getD .EBREAK) := by
  have inside : i < markLoopCode.length := bounded
  rw [markLoopPrefix, markLoopPrefix, List.take_succ_eq_append_getElem inside,
    List.foldl_append, List.getElem?_eq_getElem inside]
  rfl

private theorem loop_ordinary (state : MachineState) (i : Fin 7)
    (valid : memoryArgumentsValid state (markLoopCode[i.val]?.getD .EBREAK) = true) :
    ordinaryStep state (.base (markLoopCode[i.val]?.getD .EBREAK)) =
      some (execInstrBr state (markLoopCode[i.val]?.getD .EBREAK)) := by
  fin_cases i <;> simp [markLoopCode] at valid ⊢ <;> exact ite_eq_left valid

/-- One iteration of the descending cap-parent pointer loop takes seven cycles. -/
theorem execute_mark_parent (state : MachineState) (pc : state.pc = 0x1b1c) (fuel : Nat)
    (allowCoins : Bool) (left : accessValid (loopLeft state) 8 = true)
    (right : accessValid (loopRight state) 8 = true)
    (parent : accessValid (state.getReg .x6) 8 = true) :
    execute openingImage (7 + fuel) state allowCoins =
      (do let result ← execute openingImage fuel (markLoopPrefix state 7) allowCoins
          return result.charge 7 0) := by
  apply execute_unit_steps (states := markLoopPrefix state)
  intro i bounded
  refine ⟨.base (markLoopCode[i]?.getD .EBREAK), ?_, ?_, ?_⟩
  · apply packed_fetch_base _ (711 + i) _ (by omega) _ (loop_decode ⟨i, bounded⟩)
    interval_cases i <;> simp [markLoopPrefix, markLoopCode, execInstrBr, pc]
  · rw [loop_prefix_succ state i bounded]
    apply loop_ordinary _ ⟨i, bounded⟩
    simp only [loopLeft, loopRight] at left right
    interval_cases i <;>
      simp [memoryArgumentsValid, memAccess, markLoopPrefix, markLoopCode,
        execInstrBr, signExtend12, left, right, parent]
  · interval_cases i <;> rfl

@[local simp] private theorem mark_mem_setReg (s : MachineState) (r : Reg) (w : Word) :
    (s.setReg r w).mem = s.mem := by cases r <;> rfl

@[local simp] private theorem mark_mem_setPC (s : MachineState) (w : Word) :
    (s.setPC w).mem = s.mem := rfl

@[local simp] private theorem mark_mem_setMem (s : MachineState) (address value : Word) :
    (s.setMem address value).mem =
      fun atAddress => if atAddress = address then value else s.mem atAddress := by
  funext atAddress
  simp [MachineState.setMem]

private theorem loop_seven (state : MachineState) :
    markLoopPrefix state 7 = execInstrBr (markLoopPrefix state 6) (.BNE .x6 .x26 8168) :=
  loop_prefix_succ state 6 (by decide)

private theorem bne_mem (s : MachineState) : (execInstrBr s (.BNE .x6 .x26 8168)).mem = s.mem := by
  simp only [execInstrBr]
  split
  · exact mark_mem_setPC _ _
  · exact mark_mem_setPC _ _

private theorem bne_reg (s : MachineState) (r : Reg) :
    (execInstrBr s (.BNE .x6 .x26 8168)).getReg r = s.getReg r := by
  by_cases h : s.getReg .x6 = s.getReg .x26 <;> simp [execInstrBr, h]

/-- The loop body reads both children, ORs their marks, and changes only the parent word;
both pointers step down by one parent. -/
theorem mark_parent_post (state : MachineState) (pc : state.pc = 0x1b1c) :
    let after := markLoopPrefix state 7
    after.mem = (state.setMem (state.getReg .x6)
      (state.getMem (loopLeft state) ||| state.getMem (loopRight state))).mem ∧
    after.getReg .x26 = state.getReg .x26 ∧
    after.getReg .x6 = state.getReg .x6 + 18446744073709551608#64 ∧
    after.getReg .x7 = state.getReg .x7 + 18446744073709551600#64 ∧
    after.pc = if state.getReg .x6 + 18446744073709551608#64 = state.getReg .x26
      then 0x1b38 else 0x1b1c := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [loop_seven, bne_mem]
    simp [markLoopPrefix, markLoopCode, execInstrBr, loopLeft, loopRight, signExtend12, pc]
  · rw [loop_seven, bne_reg]
    simp [markLoopPrefix, markLoopCode, execInstrBr, signExtend12, pc]
  · rw [loop_seven, bne_reg]
    simp [markLoopPrefix, markLoopCode, execInstrBr, signExtend12, pc]
  · rw [loop_seven, bne_reg]
    simp [markLoopPrefix, markLoopCode, execInstrBr, signExtend12, pc]
  · by_cases done : state.getReg .x6 + 18446744073709551608#64 = state.getReg .x26 <;>
      simp [markLoopPrefix, markLoopCode, execInstrBr, signExtend12, signExtend13, pc, done]

/-- Every register other than `x6`, `x7`, `x28`, `x29` survives one loop iteration. -/
theorem mark_parent_register (state : MachineState) (reg : Reg)
    (a : reg ≠ .x6) (b : reg ≠ .x7) (c : reg ≠ .x28) (d : reg ≠ .x29) :
    (markLoopPrefix state 7).getReg reg = state.getReg reg := by
  rw [loop_seven, bne_reg]
  simp [markLoopPrefix, markLoopCode, execInstrBr, signExtend12,
    Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm d]

/-- The loop state of parent `n`: both pointers in place, at the loop head. -/
structure LoopAt (state : MachineState) (n : Nat) : Prop where
  base : state.getReg .x26 = BitVec.ofNat 64 markBase
  parent : state.getReg .x6 = BitVec.ofNat 64 (markBase + 8 * n)
  children : state.getReg .x7 = BitVec.ofNat 64 (markBase + 16 * n - 2033)

theorem neg8 (x : BitVec 64) : x + 18446744073709551608#64 = x - 8#64 := by
  simp [BitVec.sub_eq_add_neg]

theorem neg16 (x : BitVec 64) : x + 18446744073709551600#64 = x - 16#64 := by
  simp [BitVec.sub_eq_add_neg]

theorem loop_addresses (state : MachineState) (n : Nat) (at_ : LoopAt state n) (bounded : n < 256) :
    loopLeft state = BitVec.ofNat 64 (markBase + 8 * (2 * n)) ∧
    loopRight state = BitVec.ofNat 64 (markBase + 8 * (2 * n + 1)) ∧
    state.getReg .x6 = BitVec.ofNat 64 (markBase + 8 * n) := by
  refine ⟨?_, ?_, at_.parent⟩
  · rw [loopLeft, at_.children, show (2033#64 : BitVec 64) = BitVec.ofNat 64 2033 from rfl,
      BitVec.ofNat_add_ofNat]
    unfold markBase
    rw [show 4096 + 16 * n - 2033 + 2033 = 4096 + 8 * (2 * n) by omega]
  · rw [loopRight, at_.children, show (2041#64 : BitVec 64) = BitVec.ofNat 64 2041 from rfl,
      BitVec.ofNat_add_ofNat]
    unfold markBase
    rw [show 4096 + 16 * n - 2033 + 2041 = 4096 + 8 * (2 * n + 1) by omega]

theorem parent_step (n : Nat) :
    BitVec.ofNat 64 (markBase + 8 * (n + 1)) + 18446744073709551608#64 =
      BitVec.ofNat 64 (markBase + 8 * n) := by
  rw [neg8, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]
  unfold markBase
  rw [BitVec.ofNat_sub_ofNat_of_le (w := 64) _ _ (by decide) (by omega),
    show 4096 + 8 * (n + 1) - 8 = 4096 + 8 * n by omega]

theorem child_step (n : Nat) :
    BitVec.ofNat 64 (markBase + 16 * (n + 1) - 2033) + 18446744073709551600#64 =
      BitVec.ofNat 64 (markBase + 16 * n - 2033) := by
  rw [neg16, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl]
  unfold markBase
  rw [BitVec.ofNat_sub_ofNat_of_le (w := 64) _ _ (by decide) (by omega),
    show 4096 + 16 * (n + 1) - 2033 - 16 = 4096 + 16 * n - 2033 by omega]

theorem parent_zero (n : Nat) (bounded : n < 255) :
    BitVec.ofNat 64 (markBase + 8 * n) = BitVec.ofNat 64 markBase ↔ n = 0 := by
  constructor
  · intro h
    unfold markBase at h
    have := QOpening.nat_address_injective (left := 4096 + 8 * n) (right := 4096)
      (by omega) (by decide) h
    omega
  · rintro rfl
    rfl

theorem loop_next (state : MachineState) (n : Nat) (at_ : LoopAt state (n + 1)) (bounded : n < 255)
    (pc : state.pc = 0x1b1c) :
    LoopAt (markLoopPrefix state 7) n ∧
      (markLoopPrefix state 7).pc = (if n = 0 then 0x1b38 else 0x1b1c) := by
  have post := mark_parent_post state pc
  have parentNext : state.getReg .x6 + 18446744073709551608#64 = BitVec.ofNat 64 (markBase + 8 * n) := by
    rw [at_.parent]
    exact parent_step n
  have childNext : state.getReg .x7 + 18446744073709551600#64 =
      BitVec.ofNat 64 (markBase + 16 * n - 2033) := by
    rw [at_.children]
    exact child_step n
  have zero := parent_zero n bounded
  refine ⟨⟨post.2.1.trans at_.base, post.2.2.1.trans parentNext, post.2.2.2.1.trans childNext⟩, ?_⟩
  rw [post.2.2.2.2, parentNext, at_.base]
  by_cases hn : n = 0
  · rw [ite_eq_left (zero.mpr hn), ite_eq_left hn]
  · rw [ite_eq_right (fun h => hn (zero.mp h)), ite_eq_right hn]

attribute [local irreducible] execute markLoopPrefix

def markLoopMachine (state : MachineState) : Nat → MachineState
  | 0 => state
  | remaining + 1 => markLoopMachine (markLoopPrefix state 7) remaining

private theorem mark_cell_access (node : Nat) (bounded : node < 512) :
    accessValid (BitVec.ofNat 64 (markBase + 8 * node)) 8 = true := by
  apply QOpening.aligned_access
  · unfold markBase
    omega
  · unfold markBase MEMORY_BYTES
    omega

/-- Execute the entire descending sweep, accounting for every iteration. -/
theorem execute_mark_sweep (state : MachineState) (remaining fuel : Nat) (allowCoins : Bool)
    (bounded : remaining < 256)
    (pc : state.pc = if remaining = 0 then 0x1b38 else 0x1b1c)
    (at_ : LoopAt state remaining) :
    execute openingImage (7 * remaining + fuel) state allowCoins =
      (do let result ← execute openingImage fuel (markLoopMachine state remaining) allowCoins
          return result.charge (7 * remaining) 0) := by
  induction remaining generalizing state with
  | zero => simp [markLoopMachine, Execution.charge]
  | succ remaining ih =>
    have headPC : state.pc = 0x1b1c := by simpa using pc
    have ⟨left, right, parent⟩ := loop_addresses state (remaining + 1) at_ bounded
    have leftValid : accessValid (loopLeft state) 8 = true := by
      rw [left]
      exact mark_cell_access _ (by omega)
    have rightValid : accessValid (loopRight state) 8 = true := by
      rw [right]
      exact mark_cell_access _ (by omega)
    have parentValid : accessValid (state.getReg .x6) 8 = true := by
      rw [parent]
      exact mark_cell_access _ (by omega)
    have head := execute_mark_parent state headPC (7 * remaining + fuel) allowCoins
      leftValid rightValid parentValid
    have ⟨nextAt, nextPC⟩ := loop_next state remaining at_ (by omega) headPC
    rw [show 7 * (remaining + 1) + fuel = 7 + (7 * remaining + fuel) by omega, head,
      ih _ (by omega) nextPC nextAt]
    simp [markLoopMachine, Execution.charge, Nat.add_assoc, Nat.mul_succ, Nat.add_comm 7]

theorem mark_sweep_finished (state : MachineState) (remaining : Nat)
    (bounded : remaining < 256)
    (pc : state.pc = if remaining = 0 then 0x1b38 else 0x1b1c)
    (at_ : LoopAt state remaining) :
    (markLoopMachine state remaining).pc = 0x1b38 := by
  induction remaining generalizing state with
  | zero => simpa [markLoopMachine] using pc
  | succ remaining ih =>
    have incoming : state.pc = 0x1b1c := by simpa using pc
    have ⟨nextAt, nextPC⟩ := loop_next state remaining at_ (by omega) incoming
    exact ih _ (by omega) nextPC nextAt

theorem mark_sweep_register (state : MachineState) (remaining : Nat) (reg : Reg)
    (a : reg ≠ .x6) (b : reg ≠ .x7) (c : reg ≠ .x28) (d : reg ≠ .x29) :
    (markLoopMachine state remaining).getReg reg = state.getReg reg := by
  induction remaining generalizing state with
  | zero => rfl
  | succ remaining ih =>
    change (markLoopMachine (markLoopPrefix state 7) remaining).getReg reg = _
    exact (ih _).trans (mark_parent_register state reg a b c d)

end TwoPermutationPrototype.QuadOpening
