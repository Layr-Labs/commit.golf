import CommitGolfCandidate.QuadOpeningChainMap
import CommitGolfCandidate.QOpeningBlocks

namespace TwoPermutationPrototype.QuadOpening
set_option maxRecDepth 4096
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64 OracleComp

@[local simp] private theorem mem_set_register (state : MachineState) (reg : Reg) (word : Word) :
    (state.setReg reg word).mem = state.mem := by cases reg <;> rfl

@[local simp] private theorem mem_set_pc (state : MachineState) (pc : Word) :
    (state.setPC pc).mem = state.mem := rfl

attribute [local simp] QOpening.getReg_setReg MachineState.getReg_setPC

@[local simp] private theorem pc_set (state : MachineState) (pc : Word) :
    (state.setPC pc).pc = pc := rfl

def nonceSetupCode : List Instr := [.LD .x6 .x8 0, .SLLI .x7 .x6 4, .ADD .x7 .x22 .x7]

private def execPrefix (code : List Instr) (state : MachineState) (count : Nat) : MachineState :=
  (code.take count).foldl execInstrBr state

def nonceSetup (state : MachineState) := execPrefix nonceSetupCode state 3

set_option maxRecDepth 100000 in
theorem nonce_setup_decode : ∀ (b : Fin 4) (i : Fin 3),
    (openingImage.code[at4 nonceWord b+i.val]?).bind QOpening.decodeBase =
      some (nonceSetupCode[i.val]?.getD .EBREAK) := by decide

theorem nonce_words_small : ∀ (b : Fin 4), at4 nonceWord b+3 < 3668 ∧ True := by decide

theorem execute_nonce_setup (state : MachineState) (b : Fin 4)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*at4 nonceWord b))
    (readable : accessValid (state.getReg .x8) 8 = true) (fuel : Nat) (coins : Bool) :
    execute openingImage (3+fuel) state coins =
      (do let result ← execute openingImage fuel (nonceSetup state) coins
          return result.charge 3 0) := by
  have small := (nonce_words_small b).1
  apply execute_unit_steps (states := execPrefix nonceSetupCode state)
  intro i inside
  refine ⟨.base (nonceSetupCode[i]?.getD .EBREAK), ?_, ?_, ?_⟩
  · apply packed_fetch_base _ (at4 nonceWord b+i) _ (by omega)
    · have offset : BitVec.ofNat 64 (4096+4*at4 nonceWord b) + BitVec.ofNat 64 (4*i) =
          BitVec.ofNat 64 (4096+4*(at4 nonceWord b+i)) := by rw [← BitVec.ofNat_add]; congr 1; omega
      rw [← offset]
      interval_cases i <;> simp [execPrefix, nonceSetupCode, execInstrBr, pc, BitVec.add_assoc]
    · exact nonce_setup_decode b ⟨i, inside⟩
  · interval_cases i <;>
      simp [execPrefix, nonceSetupCode, ordinaryStep, memoryArgumentsValid, memAccess, signExtend12, readable] <;> rfl
  · interval_cases i <;> rfl

theorem nonce_setup_post (state : MachineState) :
    let next := nonceSetup state
    next.pc = state.pc+12#64 ∧ next.mem = state.mem ∧
      next.getReg .x7 = QOpening.nonceSource state ∧ next.getReg .x6 = state.getMem (state.getReg .x8) ∧
      ∀ r, r ≠ .x6 → r ≠ .x7 → next.getReg r = state.getReg r := by
  simp [nonceSetup, execPrefix, nonceSetupCode, execInstrBr, signExtend12, QOpening.nonceSource, BitVec.add_assoc]
  intro r a b
  simp [Ne.symm a, Ne.symm b]

end TwoPermutationPrototype.QuadOpening
