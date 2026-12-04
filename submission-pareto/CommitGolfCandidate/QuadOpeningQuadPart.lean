import CommitGolfCandidate.QuadOpeningLeafPart

/-! The quad-group part of one opening record (words 161..281, 121 unit cycles): with `x6`
holding the quad node `(LENGTH + index) / 4`, locate the quad group of the opened index, copy
the three other quad nodes of its quad group in rotation order `s+1, s+2, s+3 (mod 4)`,
`s = (index / 4) % 4`, into the record, and step `x6` to the level-2 node `(LENGTH + index) / 16`
where the level-2 group part (`QuadOpeningQuad2Part`) starts. The rotation code is literally the leaf rotation code: the quad node is
`2^22 + index / 4`, so its low two bits are `s`. -/

namespace TwoPermutationPrototype.QuadOpening
set_option maxRecDepth 8192
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64 OracleComp
open QOpening (trapdoorBase proofBase quadGroupBase)

@[local simp] private theorem mem_set_register (state : MachineState) (reg : Reg) (word : Word) :
    (state.setReg reg word).mem = state.mem := by cases reg <;> rfl

@[local simp] private theorem mem_set_pc (state : MachineState) (pc : Word) :
    (state.setPC pc).mem = state.mem := rfl

attribute [local simp] MachineState.getReg_setPC QOpening.getReg_setReg

@[local simp] private theorem pc_set (state : MachineState) (pc : Word) :
    (state.setPC pc).pc = pc := rfl

def quadGroupCode : List Instr :=
  [.SRLI .x30 .x6 2, .MUL .x10 .x30 .x1, .ADD .x30 .x28 .x10, .SLLI .x6 .x6 5]

def quadExitCode : List Instr := [.SRLI .x6 .x6 7]

def quadHeadStart (b : Nat) (j : Fin 3) : Nat := at43 quadHeadWords b j.val
def quadTailStart (b : Nat) (j : Fin 3) : Nat := at43 quadTailWords b j.val

def quadNext (b : Nat) (j : Fin 3) : Nat :=
  if j.val = 2 then at4 quadExitWord b else at43 quadHeadWords b (j.val+1)

/-- Trapdoor address of the `j`-th other quad node of the quad group (rotation order). -/
def quadAddress (index : Index) (j : Nat) : Nat :=
  quadGroupBase+368*(index.val/16)+32*((index.val/4+j+1)%4)

set_option maxRecDepth 100000 in
private theorem group_decode : ∀ (b : Fin 4) (i : Fin 4),
    (openingImage.code[at4 quadGroupWord b+i.val]?).bind QOpening.decodeBase =
      some (quadGroupCode[i.val]?.getD .EBREAK) := by
  decide

set_option maxRecDepth 100000 in
private theorem head_decode : ∀ (b : Fin 4) (j : Fin 3) (i : Fin 3),
    (openingImage.code[quadHeadStart b j+i.val]?).bind QOpening.decodeBase =
      some ((leafHeadCode j)[i.val]?.getD .EBREAK) := by
  decide

set_option maxRecDepth 100000 in
private theorem tail_decode : ∀ (b : Fin 4) (j : Fin 3),
    (openingImage.code[quadTailStart b j]?).bind QOpening.decodeBase = some (.ADDI .x21 .x21 32) := by
  decide

set_option maxRecDepth 100000 in
private theorem exit_decode : ∀ b : Fin 4,
    (openingImage.code[at4 quadExitWord b]?).bind QOpening.decodeBase = some (.SRLI .x6 .x6 7) := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem quad_body_code : ∀ (b : Fin 4) (j : Fin 3),
    BodyAt (quadHeadStart b j+3) true ((2*b.val+quadOffset j.val) % 8) := by decide

theorem quad_layout : ∀ (b : Fin 4) (j : Fin 3),
    quadHeadStart b j+3+bodyCost true (2*b.val+quadOffset j.val) = quadTailStart b j ∧
    quadTailStart b j+1 = quadNext b j ∧ quadNext b j+2 < 3086 ∧
    at4 quadGroupWord b+4 = quadHeadStart b 0 ∧ at4 quadExitWord b+1 = at4 quad2GroupWord b := by decide

private theorem pc_offset (start i : Nat) :
    BitVec.ofNat 64 (4096+4*start) + BitVec.ofNat 64 (4*i) = BitVec.ofNat 64 (4096+4*(start+i)) := by
  rw [← BitVec.ofNat_add]; congr 1; omega

theorem execute_quad_group (state : MachineState) (b : Fin 4)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*at4 quadGroupWord b)) :
    RunsSlack state (runCode quadGroupCode state 4) 7 := by
  refine ⟨3, fun fuel coins => ?_⟩
  have run := execute_costed_steps openingImage 4 (3+fuel) (runCode quadGroupCode state)
    (fun i => if i = 1 then 4 else 1) coins (by
      intro i inside
      refine ⟨.base (quadGroupCode[i]?.getD .EBREAK), ?_, ?_, ?_⟩
      · apply packed_fetch_base _ (at4 quadGroupWord b+i) _ (by have := quad_layout b 0; omega)
        · rw [← pc_offset]
          interval_cases i <;> simp [runCode, quadGroupCode, execInstrBr, pc, BitVec.add_assoc]
        · exact group_decode b ⟨i, inside⟩
      · interval_cases i <;> rfl
      · interval_cases i <;> rfl)
  rw [show 7+fuel = 4+(3+fuel) by omega]
  exact run

theorem execute_quad_head (state : MachineState) (b : Fin 4) (j : Fin 3)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*quadHeadStart b j)) (fuel : Nat) (coins : Bool) :
    execute openingImage (3+fuel) state coins =
      (do let result ← execute openingImage fuel (runCode (leafHeadCode j) state 3) coins
          return result.charge 3 0) := by
  apply execute_unit_steps (states := runCode (leafHeadCode j) state)
  intro i inside
  refine ⟨.base ((leafHeadCode j)[i]?.getD .EBREAK), ?_, ?_, ?_⟩
  · apply packed_fetch_base _ (quadHeadStart b j+i) _ (by have := quad_layout b j; omega)
    · rw [← pc_offset]
      interval_cases i <;> simp [runCode, leafHeadCode, execInstrBr, pc, BitVec.add_assoc]
    · exact head_decode b j ⟨i, inside⟩
  · interval_cases i <;> rfl
  · interval_cases i <;> rfl

theorem execute_quad_tail (state : MachineState) (b : Fin 4) (j : Fin 3)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*quadTailStart b j)) (fuel : Nat) (coins : Bool) :
    execute openingImage (1+fuel) state coins =
      (do let result ← execute openingImage fuel (runCode leafTailCode state 1) coins
          return result.charge 1 0) := by
  have fetched := packed_fetch_base state (quadTailStart b j) (.ADDI .x21 .x21 32)
    (by have := quad_layout b j; omega) pc (tail_decode b j)
  rw [Nat.add_comm 1 fuel, execute_ordinary_step _ _ _ _ _ _ fetched (show ordinaryStep state _ = _ from rfl)]
  rfl

theorem execute_quad_exit (state : MachineState) (b : Fin 4) (pc : state.pc = BitVec.ofNat 64 (4096+4*at4 quadExitWord b))
    (fuel : Nat) (coins : Bool) :
    execute openingImage (1+fuel) state coins =
      (do let result ← execute openingImage fuel (runCode quadExitCode state 1) coins
          return result.charge 1 0) := by
  have fetched := packed_fetch_base state (at4 quadExitWord b) (.SRLI .x6 .x6 7)
    (by have := quad_layout b 2; simp [quadNext] at this; omega) pc (exit_decode b)
  rw [Nat.add_comm 1 fuel, execute_ordinary_step _ _ _ _ _ _ fetched (show ordinaryStep state _ = _ from rfl)]
  rfl

private theorem ofNat_mask (n : Nat) : BitVec.ofNat 64 n &&& 3#64 = BitVec.ofNat 64 (n % 4) := by
  apply BitVec.eq_of_toNat_eq
  have mask (x : Nat) : x &&& 3 = x % 4 := Nat.and_two_pow_sub_one_eq_mod x 2
  have small : n % 4 < 2^64 := by omega
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  rw [show (3 : Nat) % 2^64 = 3 by decide, mask]
  omega

private theorem ofNat_shift (n k : Nat) (fit : n*2^k < 2^64) :
    BitVec.ofNat 64 n <<< k = BitVec.ofNat 64 (n*2^k) := by
  apply BitVec.eq_of_toNat_eq
  have nfit : n < 2^64 := by
    have : n ≤ n*2^k := Nat.le_mul_of_pos_right n (Nat.two_pow_pos k)
    omega
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt nfit,
    Nat.mod_eq_of_lt fit]

private theorem ofNat_shr (n k : Nat) (fit : n < 2^64) :
    BitVec.ofNat 64 n >>> k = BitVec.ofNat 64 (n/2^k) := by
  apply BitVec.eq_of_toNat_eq
  have qfit : n/2^k < 2^64 := lt_of_le_of_lt (Nat.div_le_self n _) fit
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt fit,
    Nat.mod_eq_of_lt qfit]

private theorem quad_group_value (index : Index) :
    BitVec.ofNat 64 quadBase +
      (BitVec.ofNat 64 (QOpening.lowerNode index 2) >>> 2) * 368#64 =
      BitVec.ofNat 64 (quadGroupBase+368*(index.val/16)) := by
  have bound := index.isLt
  have hL : LENGTH = 16777216 := rfl
  have hQ : quadBase = 4294971424 + 0x65004000 := rfl
  have hG : quadGroupBase = 4294971424 + 0x7C004000 := rfl
  have node : QOpening.lowerNode index 2 = (16777216+index.val)/4 := by
    unfold QOpening.lowerNode; rfl
  have k : (368#64).toNat = 368 := rfl
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, k, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, node]
  omega

theorem quad_group_post (state : MachineState) (index : Index)
    (quads : state.getReg .x28 = BitVec.ofNat 64 quadBase)
    (node : state.getReg .x6 = BitVec.ofNat 64 (QOpening.lowerNode index 2))
    (scale : state.getReg .x1 = 368) :
    let next := runCode quadGroupCode state 4
    next.pc = state.pc+16#64 ∧ next.mem = state.mem ∧
      next.getReg .x30 = BitVec.ofNat 64 (quadGroupBase+368*(index.val/16)) ∧
      next.getReg .x6 = BitVec.ofNat 64 (32*(QOpening.lowerNode index 2)) ∧
      ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x30 → reg ≠ .x6 → next.getReg reg = state.getReg reg := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [runCode, quadGroupCode, execInstrBr, BitVec.add_assoc, signExtend21] <;> rfl
  · simp [runCode, quadGroupCode, execInstrBr]
  · simp [runCode, quadGroupCode, execInstrBr, quads, node, scale]
    rw [← quad_group_value index]
  · simp [runCode, quadGroupCode, execInstrBr, node]
    exact shift_five _ (by have := node_fit index 2; omega)
  · intro reg a b c e
    simp [runCode, quadGroupCode, execInstrBr, Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm e]

private theorem quad_value (index : Index) (j : Fin 3) :
    BitVec.ofNat 64 (quadGroupBase+368*(index.val/16)) +
      ((BitVec.ofNat 64 (32*(QOpening.lowerNode index 2)) + BitVec.ofNat 64 (32*(j.val+1))) &&& 96#64) =
      BitVec.ofNat 64 (quadAddress index j.val) := by
  have r := Nat.mod_lt (QOpening.lowerNode index 2+(j.val+1)) (show 0 < 4 by decide)
  have fit := node_fit index 2
  rw [← BitVec.ofNat_add, show 32*(QOpening.lowerNode index 2)+32*(j.val+1) = 32*(QOpening.lowerNode index 2+(j.val+1)) by ring,
    bv96 _ (by omega), ← BitVec.ofNat_add]
  congr 1
  have hL : LENGTH = 16777216 := rfl
  have node : QOpening.lowerNode index 2 = (16777216+index.val)/4 := by
    unfold QOpening.lowerNode; rfl
  unfold quadAddress
  rw [node]
  omega

theorem quad_head_post (state : MachineState) (index : Index) (j : Fin 3)
    (group : state.getReg .x30 = BitVec.ofNat 64 (quadGroupBase+368*(index.val/16)))
    (node : state.getReg .x6 = BitVec.ofNat 64 (32*(QOpening.lowerNode index 2))) :
    let next := runCode (leafHeadCode j) state 3
    next.pc = state.pc+12#64 ∧ next.mem = state.mem ∧
      next.getReg .x7 = BitVec.ofNat 64 (quadAddress index j.val) ∧
      ∀ reg, reg ≠ .x7 → next.getReg reg = state.getReg reg := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [runCode, leafHeadCode, execInstrBr, BitVec.add_assoc]
  · simp [runCode, leafHeadCode, execInstrBr]
  · rw [← quad_value index j]
    fin_cases j <;> simp [runCode, leafHeadCode, execInstrBr, group, node, signExtend12] <;> rfl
  · intro reg a
    simp [runCode, leafHeadCode, execInstrBr, Ne.symm a]

theorem quad_exit_post (state : MachineState) (index : Index)
    (node : state.getReg .x6 = BitVec.ofNat 64 (32*(QOpening.lowerNode index 2))) :
    let next := runCode quadExitCode state 1
    next.pc = state.pc+4#64 ∧ next.mem = state.mem ∧
      next.getReg .x6 = BitVec.ofNat 64 (QOpening.lowerNode index 4) ∧
      ∀ reg, reg ≠ .x6 → next.getReg reg = state.getReg reg := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [runCode, quadExitCode, execInstrBr]
  · simp [runCode, quadExitCode, execInstrBr]
  · have bound := index.isLt
    have hL : LENGTH = 16777216 := rfl
    have value : BitVec.ofNat 64 (32*(QOpening.lowerNode index 2)) >>> 7 =
        BitVec.ofNat 64 (QOpening.lowerNode index 4) := by
      rw [ofNat_shr _ 7 (by have := node_fit index 2; omega)]
      congr 1
      unfold QOpening.lowerNode
      rw [shift_div]
    rw [← value, ← node]
    simp [runCode, quadExitCode, execInstrBr]
  · intro reg a
    simp [runCode, quadExitCode, execInstrBr, Ne.symm a]

/-! Geometry of the three quad copies. -/

theorem quad_offset_inside (j : Nat) (inside : j < 3) : quadOffset j+32 ≤ quad2Offset 0 := by
  unfold quadOffset quad2Offset; omega

theorem all_quad_copies_fit (index : Index) (ordinal j : Nat) (inside : ordinal < LENGTH) (valid : j < 3) :
    quadAddress index j % 2 = 0 ∧ quadDestination ordinal j % 2 = 0 ∧
      quadAddress index j+32 ≤ quadDestination ordinal j ∧
      quadDestination ordinal j+32 ≤ MEMORY_BYTES ∧
      quadAddress index j+32 ≤ proofBase ∧ trapdoorBase ≤ quadAddress index j := by
  have endRecord := all_record_ends_fit ordinal inside
  have bound := index.isLt
  have hL : LENGTH = 16777216 := rfl
  have hG : quadGroupBase = 4294971424 + 0x7C004000 := rfl
  have hT : trapdoorBase = 4294971424 := rfl
  have hP : proofBase = 4294971424 + 2466267136 + 8 * 16777216 + 64 + 256 * 16777216 := rfl
  have r := Nat.mod_lt (index.val/4+j+1) (show 0 < 4 by decide)
  refine ⟨?_, even_quad_destination ordinal j, ?_, ?_, ?_, ?_⟩
  all_goals simp only [quadAddress, quadDestination, quadOffset, recordBase, recordBytes] at * <;> omega

/-! One quad copy block: head, 16 halfword pairs, pointer bump. -/

def quadBlock (j : Fin 3) (state : MachineState) : MachineState :=
  runCode leafTailCode (bodyState true (runCode (leafHeadCode j) state 3)) 1

theorem quad_address_aligned (index : Index) (j : Nat) : quadAddress index j % 8 = 0 := by
  have base : quadGroupBase % 8 = 0 := by decide
  unfold quadAddress; omega

structure QuadStep (state : MachineState) (index : Index) (ordinal : Nat) (j : Fin 3) : Prop where
  run : RunsOpeningBlock state (quadBlock j state) (3+bodyCost true (quadDestination ordinal j.val)+1)
  pc : (quadBlock j state).pc = BitVec.ofNat 64 (4096+4*quadNext (chainClass ordinal) j)
  dest : (quadBlock j state).getReg .x21 = BitVec.ofNat 64 (quadDestination ordinal j.val+32)
  bytes : ByteCopy state (quadBlock j state) (quadAddress index j.val) (quadDestination ordinal j.val) 32
  register : ∀ reg, reg ≠ .x7 → reg ≠ .x21 → reg ≠ .x31 → reg ≠ .x10 → reg ≠ .x11 →
    (quadBlock j state).getReg reg = state.getReg reg
  input : ∀ address < proofBase,
    (quadBlock j state).getMem (BitVec.ofNat 64 address) = state.getMem (BitVec.ofNat 64 address)

theorem execute_quad (state : MachineState) (index : Index) (ordinal : Nat) (bounded : ordinal < LENGTH)
    (j : Fin 3) (pc : state.pc = BitVec.ofNat 64 (4096+4*quadHeadStart (chainClass ordinal) j))
    (group : state.getReg .x30 = BitVec.ofNat 64 (quadGroupBase+368*(index.val/16)))
    (node : state.getReg .x6 = BitVec.ofNat 64 (32*(QOpening.lowerNode index 2)))
    (dest : state.getReg .x21 = BitVec.ofNat 64 (quadDestination ordinal j.val))
    (path : state.getReg .x14 = BitVec.ofNat 64 (blockPtr (recordBase ordinal))) :
    QuadStep state index ordinal j := by
  let b := chainClass ordinal
  let prepared := runCode (leafHeadCode j) state 3
  let copied := bodyState true prepared
  have head := quad_head_post state index j group node
  have tail := leaf_tail_post copied
  have fit := all_quad_copies_fit index ordinal j.val bounded j.isLt
  have layout := quad_layout b j
  have before : prepared.pc = BitVec.ofNat 64 (4096+4*(quadHeadStart b j+3)) := by
    rw [head.1, pc]
    change BitVec.ofNat 64 _+BitVec.ofNat 64 12 = _
    rw [← BitVec.ofNat_add]
    congr 1
  have ram : MEMORY_BYTES < 2^64 := by decide
  have cls : (2*b.val+quadOffset j.val) % 8 = quadDestination ordinal j.val % 8 := record_class_mod ordinal _
  have code : BodyAt (quadHeadStart b j+3) true (quadDestination ordinal j.val % 8) := by
    rw [← cls]; exact quad_body_code b j
  have cost : quadHeadStart b j+3+bodyCost true (quadDestination ordinal j.val) = quadTailStart b j := by
    have e : bodyCost true (quadDestination ordinal j.val) = bodyCost true (2*b.val+quadOffset j.val) := by
      rw [← body_cost_mod, ← cls, body_cost_mod]
    rw [e]; exact layout.1
  have body := body_done true (quadHeadStart b j+3) prepared (quadAddress index j.val)
    (quadDestination ordinal j.val) (by omega) before head.2.2.1 ((head.2.2.2 .x21 (by decide)).trans dest)
    (quad_address_aligned index j.val) fit.2.1 (by omega) code
    (by simpa [bodySize] using fit.2.2.1) (by simpa [bodySize] using fit.2.2.2.1)
  have tailPC : copied.pc = BitVec.ofNat 64 (4096+4*quadTailStart b j) := by
    rw [body.pc, cost]
  have ranHead : RunsOpeningBlock state prepared 3 :=
    fun fuel coins => execute_quad_head state b j pc fuel coins
  have ranTail : RunsOpeningBlock copied (quadBlock j state) 1 :=
    fun fuel coins => execute_quad_tail copied b j tailPC fuel coins
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (ranHead.next body.run).next ranTail
  · change (runCode leafTailCode copied 1).pc = _
    rw [tail.1, tailPC]
    change BitVec.ofNat 64 _+BitVec.ofNat 64 4 = _
    rw [← BitVec.ofNat_add, ← layout.2.1]
    congr 1
  · change (runCode leafTailCode copied 1).getReg .x21 = _
    rw [tail.2.2.1, body.post.regs .x21 (by decide) (by decide), head.2.2.2 .x21 (by decide), dest,
      ← BitVec.ofNat_add]
  · change ByteCopy state (runCode leafTailCode copied 1) _ _ _
    simpa [bodySize] using body.post.bytes.move head.2.1.symm tail.2.1
  · intro reg a b' c d e'
    change (runCode leafTailCode copied 1).getReg reg = _
    rw [tail.2.2.2 reg b', body.post.regs reg c e', head.2.2.2 reg a]
  · intro address below
    have above : proofBase+16 ≤ quadDestination ordinal j.val := by
      unfold quadDestination recordBase quadOffset; omega
    have stable := body.post.below (BitVec.ofNat 64 address) (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have : proofBase < 2^64 := (by decide); omega)]
      have aligned : proofBase % 8 = 0 := by decide
      omega)
    have saved : (runCode leafTailCode copied 1).mem = copied.mem := tail.2.1
    have reads : prepared.mem = state.mem := head.2.1
    change (runCode leafTailCode copied 1).getMem _ = _
    simpa only [MachineState.getMem, saved, reads] using stable

/-! The whole quad-group part. -/

def quadPart (state : MachineState) : MachineState :=
  runCode quadExitCode (quadBlock 2 (quadBlock 1 (quadBlock 0 (runCode quadGroupCode state 4)))) 1

def quadPartCost (ordinal : Nat) : Nat :=
  7+(3+bodyCost true (quadDestination ordinal 0)+1)+(3+bodyCost true (quadDestination ordinal 1)+1)+
    (3+bodyCost true (quadDestination ordinal 2)+1)+1

/-- State at the start of the level-2 group part (word 282). -/
structure Quad2Entry (state : MachineState) (index : Index) (ordinal : Nat) : Prop where
  pc : state.pc = BitVec.ofNat 64 (4096+4*at4 quad2GroupWord (chainClass ordinal))
  heap : state.getReg .x9 = BitVec.ofNat 64 trapdoorBase
  quad2s : state.getReg .x29 = BitVec.ofNat 64 quad2Base
  node : state.getReg .x6 = BitVec.ofNat 64 (QOpening.lowerNode index 4)
  dest : state.getReg .x21 = BitVec.ofNat 64 (quad2Destination ordinal 0)
  path : state.getReg .x14 = BitVec.ofNat 64 (blockPtr (recordBase ordinal))
  scale : state.getReg .x1 = 368

structure QuadTrace (state : MachineState) (index : Index) (ordinal : Nat) : Prop where
  run : RunsSlack state (quadPart state) (quadPartCost ordinal)
  next : Quad2Entry (quadPart state) index ordinal
  quad : ∀ j < 3, ∀ byte < 32,
    (quadPart state).getByte (BitVec.ofNat 64 (quadDestination ordinal j+byte)) =
      state.getByte (BitVec.ofNat 64 (quadAddress index j+byte))
  frame : ∀ address < 2^64, address < quadDestination ordinal 0 ∨ quad2Destination ordinal 0 ≤ address →
    (quadPart state).getByte (BitVec.ofNat 64 address) = state.getByte (BitVec.ofNat 64 address)
  register : ∀ reg, reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x21 → reg ≠ .x30 →
    reg ≠ .x31 → (quadPart state).getReg reg = state.getReg reg
  input : ∀ address < proofBase,
    (quadPart state).getMem (BitVec.ofNat 64 address) = state.getMem (BitVec.ofNat 64 address)

private theorem byte_of_mem {one two : MachineState} (same : one.mem = two.mem) (address : Word) :
    one.getByte address = two.getByte address := by
  simp only [MachineState.getByte, MachineState.getMem, same]

private theorem quad_copy_outside {before after : MachineState} {source dest size : Nat}
    (copy : ByteCopy before after source dest size) (address : Nat)
    (fit : address < 2^64) (endFit : dest+size ≤ 2^64)
    (outside : address < dest ∨ dest+size ≤ address) :
    after.getByte (BitVec.ofNat 64 address) = before.getByte (BitVec.ofNat 64 address) := by
  apply copy.frame
  intro i inside equal
  have same := QOpening.nat_address_injective fit (by omega) equal
  omega

theorem execute_quad_part (state : MachineState) (index : Index) (ordinal : Nat) (bounded : ordinal < LENGTH)
    (entry : QuadEntry state index ordinal) : QuadTrace state index ordinal := by
  let s0 := runCode quadGroupCode state 4
  let s1 := quadBlock 0 s0
  let s2 := quadBlock 1 s1
  let s3 := quadBlock 2 s2
  have g := quad_group_post state index entry.quads entry.node entry.scale
  have g6 : s0.getReg .x6 = BitVec.ofNat 64 (32*(QOpening.lowerNode index 2)) := g.2.2.2.1
  have g21 : s0.getReg .x21 = BitVec.ofNat 64 (quadDestination ordinal 0) :=
    (g.2.2.2.2 .x21 (by decide) (by decide) (by decide) (by decide)).trans entry.dest
  have lay0 := quad_layout (chainClass ordinal) 0
  have pc0 : s0.pc = BitVec.ofNat 64 (4096+4*quadHeadStart (chainClass ordinal) 0) := by
    rw [g.1, entry.pc, ← lay0.2.2.2.1]
    change BitVec.ofNat 64 _+BitVec.ofNat 64 16 = _
    rw [← BitVec.ofNat_add]
    congr 1
  have p0 : s0.getReg .x14 = BitVec.ofNat 64 (blockPtr (recordBase ordinal)) :=
    (g.2.2.2.2 .x14 (by decide) (by decide) (by decide) (by decide)).trans entry.path
  have l0 := execute_quad s0 index ordinal bounded 0 pc0 g.2.2.1 g6 g21 p0
  have p1 := (l0.register .x14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans p0
  have l1 := execute_quad s1 index ordinal bounded 1 (by rw [l0.pc]; rfl)
    ((l0.register .x30 (by decide) (by decide) (by decide) (by decide) (by decide)).trans g.2.2.1)
    ((l0.register .x6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans g6) l0.dest p1
  have p2 := (l1.register .x14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans p1
  have l2 := execute_quad s2 index ordinal bounded 2 (by rw [l1.pc]; rfl)
    ((l1.register .x30 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((l0.register .x30 (by decide) (by decide) (by decide) (by decide) (by decide)).trans g.2.2.1))
    ((l1.register .x6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((l0.register .x6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans g6)) l1.dest p2
  have keep (reg : Reg) (a : reg ≠ .x7) (b : reg ≠ .x21) (c : reg ≠ .x31) (d : reg ≠ .x10) (e' : reg ≠ .x11) :
      s3.getReg reg = s0.getReg reg :=
    (l2.register reg a b c d e').trans ((l1.register reg a b c d e').trans (l0.register reg a b c d e'))
  have e := quad_exit_post s3 index ((keep .x6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans g6)
  have ram : MEMORY_BYTES < 2^64 := by decide
  have b0 : ByteCopy s0 s1 (quadAddress index 0) (quadDestination ordinal 0) 32 := l0.bytes
  have b1 : ByteCopy s1 s2 (quadAddress index 1) (quadDestination ordinal 1) 32 := l1.bytes
  have b2 : ByteCopy s2 s3 (quadAddress index 2) (quadDestination ordinal 2) 32 := l2.bytes
  have fits (j : Nat) (valid : j < 3) := all_quad_copies_fit index ordinal j bounded valid
  have destOrder (j : Nat) : quadDestination ordinal j = recordBase ordinal+112+32*j := by
    unfold quadDestination quadOffset; omega
  have recordFit := all_record_ends_fit ordinal bounded
  have endFit : quad2Destination ordinal 0 = recordBase ordinal+208 := rfl
  have recordWide : recordBase ordinal+208 ≤ recordBase (ordinal+1) := by
    unfold recordBase recordBytes; omega
  have m0 : s0.mem = state.mem := g.2.1
  have m4 : (quadPart state).mem = s3.mem := e.2.1
  have pathNext : (quadPart state).getReg .x14 = BitVec.ofNat 64 (blockPtr (recordBase ordinal)) := by
    change (runCode quadExitCode s3 1).getReg .x14 = _
    rw [e.2.2.2 .x14 (by decide), keep .x14 (by decide) (by decide) (by decide) (by decide) (by decide), p0]
  have scaleNext : (quadPart state).getReg .x1 = 368 := by
    change (runCode quadExitCode s3 1).getReg .x1 = _
    rw [e.2.2.2 .x1 (by decide), keep .x1 (by decide) (by decide) (by decide) (by decide) (by decide),
      g.2.2.2.2 .x1 (by decide) (by decide) (by decide) (by decide), entry.scale]
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, pathNext, scaleNext⟩, ?_, ?_, ?_, ?_⟩
  · have ranGroup : RunsSlack state s0 7 := execute_quad_group state (chainClass ordinal) entry.pc
    have pc3 : s3.pc = BitVec.ofNat 64 (4096+4*at4 quadExitWord (chainClass ordinal)) := l2.pc
    have ranExit : RunsOpeningBlock s3 (quadPart state) 1 :=
      fun fuel coins => execute_quad_exit s3 (chainClass ordinal) pc3 fuel coins
    exact (((ranGroup.nextExact l0.run).nextExact l1.run).nextExact l2.run).nextExact ranExit
  · change (runCode quadExitCode s3 1).pc = _
    have pc3 : s3.pc = BitVec.ofNat 64 (4096+4*at4 quadExitWord (chainClass ordinal)) := l2.pc
    have lay2 := (quad_layout (chainClass ordinal) 2).2.2.2.2
    rw [e.1, pc3, ← lay2]
    change BitVec.ofNat 64 _+BitVec.ofNat 64 4 = _
    rw [← BitVec.ofNat_add]
    congr 1
  · change (runCode quadExitCode s3 1).getReg .x9 = _
    rw [e.2.2.2 .x9 (by decide), keep .x9 (by decide) (by decide) (by decide) (by decide) (by decide),
      g.2.2.2.2 .x9 (by decide) (by decide) (by decide) (by decide), entry.heap]
  · change (runCode quadExitCode s3 1).getReg .x29 = _
    rw [e.2.2.2 .x29 (by decide), keep .x29 (by decide) (by decide) (by decide) (by decide) (by decide),
      g.2.2.2.2 .x29 (by decide) (by decide) (by decide) (by decide), entry.quad2s]
  · exact e.2.2.1
  · change (runCode quadExitCode s3 1).getReg .x21 = _
    rw [e.2.2.2 .x21 (by decide), l2.dest]
    congr 1
  · intro j valid byte inside
    have f0 := fits 0 (by decide)
    have f1 := fits 1 (by decide)
    have f2 := fits 2 (by decide)
    have d0 := destOrder 0
    have d1 := destOrder 1
    have d2 := destOrder 2
    have top : (quadPart state).getByte (BitVec.ofNat 64 (quadDestination ordinal j+byte)) =
        s3.getByte (BitVec.ofNat 64 (quadDestination ordinal j+byte)) := byte_of_mem m4 _
    have bottom : s0.getByte (BitVec.ofNat 64 (quadAddress index j+byte)) =
        state.getByte (BitVec.ofNat 64 (quadAddress index j+byte)) := byte_of_mem m0 _
    refine top.trans (Eq.trans ?_ bottom)
    have pr : proofBase ≤ recordBase ordinal := by unfold recordBase; omega
    interval_cases j
    · exact (quad_copy_outside b2 _ (by omega) (by omega) (Or.inl (by omega))).trans
        ((quad_copy_outside b1 _ (by omega) (by omega) (Or.inl (by omega))).trans
          (b0.copied byte inside))
    · exact (quad_copy_outside b2 _ (by omega) (by omega) (Or.inl (by omega))).trans
        ((b1.copied byte inside).trans
          (quad_copy_outside b0 _ (by omega) (by omega) (Or.inl (by omega))))
    · exact (b2.copied byte inside).trans
        ((quad_copy_outside b1 _ (by omega) (by omega) (Or.inl (by omega))).trans
          (quad_copy_outside b0 _ (by omega) (by omega) (Or.inl (by omega))))
  · intro address fit outside
    have f0 := fits 0 (by decide)
    have f1 := fits 1 (by decide)
    have f2 := fits 2 (by decide)
    have d0 := destOrder 0
    have d1 := destOrder 1
    have d2 := destOrder 2
    rw [endFit] at outside
    exact (byte_of_mem m4 _).trans
      ((quad_copy_outside b2 _ fit (by omega) (by omega)).trans
      ((quad_copy_outside b1 _ fit (by omega) (by omega)).trans
      ((quad_copy_outside b0 _ fit (by omega) (by omega)).trans
        (byte_of_mem m0 _))))
  · intro reg a b c d e' f h
    change (runCode quadExitCode s3 1).getReg reg = _
    rw [e.2.2.2 reg a, keep reg b e' h c d, g.2.2.2.2 reg c d f a]
  · intro address below
    have top : (quadPart state).getMem (BitVec.ofNat 64 address) = s3.getMem (BitVec.ofNat 64 address) := by
      simp only [MachineState.getMem, m4]
    have bottom : s0.getMem (BitVec.ofNat 64 address) = state.getMem (BitVec.ofNat 64 address) := by
      simp only [MachineState.getMem, m0]
    exact top.trans ((l2.input address below).trans ((l1.input address below).trans
      ((l0.input address below).trans bottom)))

end TwoPermutationPrototype.QuadOpening
