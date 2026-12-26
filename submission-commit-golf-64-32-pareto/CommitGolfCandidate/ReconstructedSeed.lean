import CommitGolf.Artifact
import CommitGolfCandidate.Execution
import CommitGolfCandidate.ReconstructedFetch

namespace CommitGolfCandidate.Reconstruction
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp

set_option maxRecDepth 8192

/-! Lane Y prologue: word 0 jumps to word 8412, which draws the 2^28-byte salt table at
byte address 5,637,148,400 (`SaltTable.base*8`) with one RANDOM request (word 8418). -/

/-- Word index of the i-th seed instruction: word 0, then words 8412..8418. -/
def seedWord (i : Nat) : Nat := if i = 0 then 0 else 8411+i

def seedOps : List Instr :=
  [.JAL .x0 33648, .LUI .x8 0x54000, .ADDIW .x8 .x8 1468, .SLLI .x8 .x8 2, .ADDI .x5 .x0 2,
   .ADDI .x10 .x8 2048, .LUI .x11 0x10000, .ECALL]

def seedState (s : MachineState) (n : Nat) := (seedOps.take n).foldl execInstrBr s

def seedWords : List (BitVec 32) :=
  [0x3700806f, 0x54000437, 0x5bc4041b, 0x00241413, 0x00200293, 0x80040513, 0x100005b7, 0x00000073]

private theorem seedWord_lt (i : Fin 8) : seedWord i.val < 150132 := by
  have := i.isLt; unfold seedWord; split <;> omega

private theorem packed_word (i : Fin 8) :
    Artifact.commitCode.get 32 ⟨seedWord i.val, seedWord_lt i⟩ = seedWords[i.val]?.getD 0 := by
  fin_cases i <;> rfl

private theorem decoded (i : Fin 8) :
    decodeInstruction (Artifact.commitCode.get 32 ⟨seedWord i.val, seedWord_lt i⟩) =
      some (.base (seedOps[i.val]?.getD .EBREAK)) := by
  rw [packed_word]
  fin_cases i <;> rfl

attribute [local irreducible] ArtifactEncoding.decode

private theorem seed_fetch (i : Fin 8) (s : MachineState)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*seedWord i.val)) :
    fetch (Artifact.submission.image .commit) s = some (.base (seedOps[i.val]?.getD .EBREAK)) := by
  have inside := seedWord_lt i
  have fits : 4096 + 4*seedWord i.val < 2^64 := by omega
  have code : (Artifact.submission.image .commit).code = ArtifactEncoding.decode 32 Artifact.commitCode := by
    exact Eq.refl (ArtifactEncoding.decode 32 Artifact.commitCode)
  exact (@fetch_packed 150132 _ Artifact.commitCode code (seedWord i.val) inside fits s pc).trans (decoded i)


/-- Model: 9f1819fe `seed_setup` (same file); the fetch at step i is at word `seedWord i`
(two contiguous pieces: the jump at word 0, then words 8412..8417). -/
theorem seed_setup (s : MachineState) (pc : s.pc = 4096) (fuel : Nat) :
    execute (Artifact.submission.image .commit) (7+fuel) s true =
      (do let r ← execute (Artifact.submission.image .commit) fuel (seedState s 7) true
          return r.charge 7 0) := by
  apply execute_unit_steps (states := seedState s)
  intro i hi
  refine ⟨.base (seedOps[i]?.getD .EBREAK), ?_, ?_, ?_⟩
  · apply seed_fetch ⟨i, by omega⟩
    interval_cases i <;> simp [seedState, seedOps, seedWord, execInstrBr, pc, MachineState.setPC,
      signExtend21]
  · interval_cases i <;> rfl
  · interval_cases i <;> rfl

theorem seed_length (s : MachineState) : (seedState s 7).getReg .x11 = 268435456 := by
  simp [seedState, seedOps, execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.getReg]

theorem seed_destination (s : MachineState) : (seedState s 7).getReg .x10 = 5637148400 := by
  simp [seedState, seedOps, execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.getReg, signExtend12]

theorem generator_register (s : MachineState) : (seedState s 7).getReg .x8 = 5637150448 := by
  simp [seedState, seedOps, execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.getReg, signExtend12]

theorem seed_register_setup_memory (s : MachineState) : (seedState s 7).mem = s.mem := by
  simp [seedState, seedOps, execInstrBr, MachineState.setPC, MachineState.setReg]

theorem seed_syscall_pc (s : MachineState) (pc : s.pc = 4096) : (seedState s 7).pc = 4096+4*8418 := by
  simp [seedState, seedOps, execInstrBr, pc, MachineState.setPC, signExtend21]

/-- The table draw costs 33,554,440 cycles up to and including RANDOM
(jump 1, six ordinary instructions, RANDOM 1+2^28/8). -/
theorem actual_seed_prefix (s : MachineState) (pc : s.pc = 4096) (fuel : Nat) :
    execute (Artifact.submission.image .commit) (8+fuel) s true =
      (do let seed ← liftM ($ᵗ BitVec (8*((seedState s 7).getReg .x11).toNat) : ProbComp _)
          let r ← execute (Artifact.submission.image .commit) fuel
            (writeBits (seedState s 7) 5637148400 seed) true
          return r.charge 33554440 0) := by
  let ready := seedState s 7
  have loc : ready.pc = BitVec.ofNat 64 (4096+4*seedWord 7) := by
    simp [ready, seedState, seedOps, seedWord, execInstrBr, pc, MachineState.setPC, signExtend21]
  have f := seed_fetch 7 ready loc
  change fetch _ _ = some (.base .ECALL) at f
  have mode : ready.getReg .x5 = 2 := rfl
  have dst : ready.getReg .x10 = 5637148400 := seed_destination s
  have n : ready.getReg .x11 = 268435456 := seed_length s
  have valid : randomArgumentsValid ready = true := by
    simp only [randomArgumentsValid, dst, n, rangeValid, MEMORY_BYTES]
    decide
  rw [show 8+fuel = 7+(fuel+1) by omega, seed_setup s pc]
  change (do let r ← execute _ (fuel+1) ready true; pure (r.charge 7 0)) = _
  rw [execute, f]
  simp only [mode, valid, dst, n]
  simp [Execution.charge, ready, ← Nat.add_assoc]

end CommitGolfCandidate.Reconstruction
