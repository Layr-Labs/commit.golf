import CommitGolfCandidate.ChainedContinuationCode

/-! Word-aligned 238-bit child packing with the height above the right child. -/
namespace CommitGolfCandidate.Chained.Native
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64

/-- Seven words copy unchanged, the eighth carries the height at bit 46. The twelve no-ops keep the
routine at 31 steps, the length its callers account for. -/
def firstPackOps : List Instr := [
  .LD .x20 .x14 0,
  .LD .x21 .x14 8,
  .LD .x22 .x14 16,
  .LD .x23 .x14 24,
  .LD .x24 .x14 32,
  .LD .x25 .x14 40,
  .LD .x26 .x14 48,
  .LD .x27 .x14 56,
  .SD .x10 .x20 0,
  .SD .x10 .x21 8,
  .SD .x10 .x22 16,
  .SD .x10 .x23 24,
  .SD .x10 .x24 32,
  .SD .x10 .x25 40,
  .SD .x10 .x26 48,
  .ADDI .x0 .x0 0,
  .ADDI .x0 .x0 0,
  .ADDI .x0 .x0 0,
  .ADDI .x0 .x0 0,
  .ADDI .x0 .x0 0,
  .ADDI .x0 .x0 0,
  .ADDI .x0 .x0 0,
  .ADDI .x0 .x0 0,
  .ADDI .x0 .x0 0,
  .ADDI .x0 .x0 0,
  .ADDI .x0 .x0 0,
  .ADDI .x0 .x0 0,
  .SLLI .x29 .x17 46,
  .OR .x28 .x27 .x29,
  .SD .x10 .x28 56,
  .JALR .x0 .x1 0]

def firstPackWords : List (BitVec 32) := [
  0x00073a03,0x00873a83,0x01073b03,0x01873b83,0x02073c03,0x02873c83,0x03073d03,0x03873d83,0x01453023,0x01553423,0x01653823,0x01753c23,0x03853023,0x03953423,0x03a53823,0x00000013,0x00000013,0x00000013,0x00000013,0x00000013,0x00000013,0x00000013,0x00000013,0x00000013,0x00000013,0x00000013,0x00000013,0x02e89e93,0x01ddee33,0x03c53c23,0x00008067]

def firstPackImage : Image := ⟨firstPackWords,[]⟩
def firstPackOp (index : Nat) : Instr := (firstPackOps[index]?).getD .EBREAK
def firstPackPrefix (s : MachineState) (count : Nat) : MachineState :=
  (firstPackOps.take count).foldl execInstrBr s

theorem first_pack_decode : ∀ i : Fin 31,
    (firstPackWords[i.val]?).bind decodeInstruction = some (.base (firstPackOp i.val)) := by
  intro i
  fin_cases i <;> rfl

def FirstPackAt (image : Image) (base : Word) : Prop :=
  ∀ i : Fin 31, ∀ s : MachineState, s.pc = base+BitVec.ofNat 64 (4*i.val) →
    fetch image s = some (.base (firstPackOp i.val))

theorem first_pack_at : FirstPackAt firstPackImage 4096 := by
  intro i s pc
  apply cap_image_fetch firstPackImage s i.val _ (by have := i.isLt; omega)
  · change s.pc = BitVec.ofNat 64 4096+BitVec.ofNat 64 (4*i.val) at pc
    rw [← BitVec.ofNat_add] at pc
    exact pc
  · exact first_pack_decode i

end CommitGolfCandidate.Chained.Native
