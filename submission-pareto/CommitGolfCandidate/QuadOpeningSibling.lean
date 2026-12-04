import CommitGolfCandidate.QuadOpeningImage
import CommitGolfCandidate.QuadOpeningChain
import CommitGolfCandidate.QuadOpeningSchedule

namespace TwoPermutationPrototype.QuadOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64 OracleComp

@[local simp] private theorem mem_set_register (state : MachineState) (reg : Reg) (word : Word) :
    (state.setReg reg word).mem = state.mem := by cases reg <;> rfl

@[local simp] private theorem mem_set_pc (state : MachineState) (pc : Word) :
    (state.setPC pc).mem = state.mem := rfl

attribute [local simp] MachineState.getReg_setPC QOpening.getReg_setReg

@[local simp] private theorem pc_set (state : MachineState) (pc : Word) :
    (state.setPC pc).pc = pc := rfl

/-! The twelve sibling levels run in one of four straight-line chains, chosen per record by the record
base's alignment `2b (mod 8)`: level `l` of chain `b` starts at word `chainHead b l` with
`xori/slli/add` (the source), copies the field inline, and ends with `addi x21; srli x6`.
`chainHead b 12` is the chain's closing `jal` back to the record tail (word 702). -/

def chainHeads : List (List Nat) :=
  [[1484, 1497, 1512, 1533, 1554, 1578, 1593, 1614, 1635, 1659, 1674, 1695, 1716],
   [1893, 1919, 1943, 1958, 1979, 2000, 2024, 2039, 2060, 2081, 2105, 2120, 2141],
   [2285, 2306, 2327, 2351, 2366, 2387, 2408, 2432, 2447, 2468, 2489, 2513, 2528],
   [2686, 2709, 2730, 2751, 2775, 2790, 2811, 2832, 2856, 2871, 2892, 2913, 2937]]

def chainHead (b level : Nat) : Nat := (chainHeads.getD b []).getD level 0

def chainTail (b level : Nat) : Nat := chainHead b (level+1) - 2

/-- Level `l`'s field is 32 bytes for `l = 0` and 30 bytes otherwise. -/
def siblingBig (level : Nat) : Bool := decide (level = 0)

theorem sibling_big_size (level : Nat) : bodySize (siblingBig level) = siblingWidth level := by
  unfold bodySize siblingBig siblingWidth; by_cases h : level = 0 <;> simp [h]

def headCode : List Instr :=
  [.XORI .x7 .x6 1, .SLLI .x7 .x7 5, .ADD .x7 .x9 .x7]

def tailCode (level : Fin 12) : List Instr :=
  [.ADDI .x21 .x21 (BitVec.ofNat 12 (siblingWidth level.val)), .SRLI .x6 .x6 1]

def headPrefix (state : MachineState) (count : Nat) : MachineState :=
  (headCode.take count).foldl execInstrBr state

def tailPrefix (state : MachineState) (level : Fin 12) (count : Nat) : MachineState :=
  ((tailCode level).take count).foldl execInstrBr state

set_option maxRecDepth 100000 in
private theorem head_decode :
    ∀ (b : Fin 4) (level : Fin 12) (i : Fin 3),
      (openingImage.code[chainHead b level+i.val]?).bind QOpening.decodeBase =
        some (headCode[i.val]?.getD .EBREAK) := by decide

set_option maxRecDepth 100000 in
private theorem tail_decode :
    ∀ (b : Fin 4) (level : Fin 12) (i : Fin 2),
      (openingImage.code[chainTail b level+i.val]?).bind QOpening.decodeBase =
        some ((tailCode level)[i.val]?.getD .EBREAK) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem chain_body_code :
    ∀ (b : Fin 4) (level : Fin 12),
      BodyAt (chainHead b level+3) (siblingBig level) ((2*b.val+siblingOffset level) % 8) := by decide

theorem chain_layout :
    ∀ (b : Fin 4) (level : Fin 12),
      chainHead b level+3+bodyCost (siblingBig level) (2*b.val+siblingOffset level) = chainTail b level ∧
      chainTail b level+2 = chainHead b (level.val+1) ∧ chainHead b (level.val+1) < 2938 := by decide

theorem execute_sibling_head (state : MachineState) (b : Fin 4) (level : Fin 12)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*chainHead b level)) (fuel : Nat) (coins : Bool) :
    execute openingImage (3+fuel) state coins =
      (do let result ← execute openingImage fuel (headPrefix state 3) coins
          return result.charge 3 0) := by
  have range := (chain_layout b level).2.2
  have order := (chain_layout b level).1
  have tailBefore := (chain_layout b level).2.1
  apply execute_unit_steps (states := headPrefix state)
  intro i inside
  refine ⟨.base (headCode[i]?.getD .EBREAK), ?_, ?_, ?_⟩
  · apply packed_fetch_base _ (chainHead b level+i) _ (by omega)
    · have offset : BitVec.ofNat 64 (4096+4*chainHead b level) + BitVec.ofNat 64 (4*i) =
          BitVec.ofNat 64 (4096+4*(chainHead b level+i)) := by rw [← BitVec.ofNat_add]; congr 1; omega
      rw [← offset]
      interval_cases i <;> simp [headPrefix, headCode, execInstrBr, pc, BitVec.add_assoc]
    · exact head_decode b level ⟨i,inside⟩
  · interval_cases i <;> rfl
  · interval_cases i <;> rfl

theorem execute_sibling_tail (state : MachineState) (b : Fin 4) (level : Fin 12)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*chainTail b level)) (fuel : Nat) (coins : Bool) :
    execute openingImage (2+fuel) state coins =
      (do let result ← execute openingImage fuel (tailPrefix state level 2) coins
          return result.charge 2 0) := by
  have range := (chain_layout b level).2.2
  have tailBefore := (chain_layout b level).2.1
  apply execute_unit_steps (states := tailPrefix state level)
  intro i inside
  refine ⟨.base ((tailCode level)[i]?.getD .EBREAK), ?_, ?_, ?_⟩
  · apply packed_fetch_base _ (chainTail b level+i) _ (by omega)
    · have offset : BitVec.ofNat 64 (4096+4*chainTail b level) + BitVec.ofNat 64 (4*i) =
          BitVec.ofNat 64 (4096+4*(chainTail b level+i)) := by rw [← BitVec.ofNat_add]; congr 1; omega
      rw [← offset]
      interval_cases i <;> simp [tailPrefix, tailCode, execInstrBr, pc, BitVec.add_assoc]
    · exact tail_decode b level ⟨i,inside⟩
  · interval_cases i <;> rfl
  · interval_cases i <;> rfl

theorem sibling_head_post (state : MachineState) :
    let next := headPrefix state 3
    next.pc = state.pc+12#64 ∧ next.mem = state.mem ∧
      next.getReg .x7 = state.getReg .x9+((state.getReg .x6 ^^^ 1#64) <<< 5) ∧
      ∀ reg, reg ≠ .x7 → next.getReg reg = state.getReg reg := by
  simp [headPrefix, headCode, execInstrBr, signExtend12, BitVec.add_assoc]
  intro reg distinct
  simp [Ne.symm distinct]

theorem sibling_tail_post (state : MachineState) (level : Fin 12) :
    let next := tailPrefix state level 2
    next.pc = state.pc+8#64 ∧ next.mem = state.mem ∧
      next.getReg .x21 = state.getReg .x21 + BitVec.ofNat 64 (siblingWidth level.val) ∧
      next.getReg .x6 = state.getReg .x6 >>> 1 ∧
      ∀ reg, reg ≠ .x21 → reg ≠ .x6 → next.getReg reg = state.getReg reg := by
  by_cases first : level.val = 0 <;>
    simp [tailPrefix, tailCode, execInstrBr, siblingWidth, first, signExtend12, BitVec.add_assoc] <;>
    intro reg a b <;> simp [Ne.symm a, Ne.symm b]

end TwoPermutationPrototype.QuadOpening
