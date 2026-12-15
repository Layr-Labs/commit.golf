import CommitGolfCandidate.TwoPermutationPackedCommitFetch

/-! Instruction words of the unrolled leaf-truncation pass (see `TwoPermutationPackedZeroLeaves`),
checked against the delivered commit image. -/
namespace TwoPermutationPrototype.RV64
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

def zeroJump : Instr := .JAL .x0 1916728
def zeroStart : Instr := .SUB .x29 .x21 .x19
def stepSet : Instr := .ADDI .x31 .x0 2048
def zeroBias : Instr := .SUB .x29 .x29 .x31
def zeroWide : Instr := .LUI .x31 0xfffff
def maskStore (u : Nat) : Instr := .SB .x29 .x0 (BitVec.ofNat 12 (32*u+31+2048))
def zeroAdvance : Instr := .SUB .x29 .x29 .x31
def zeroLatch : Instr := .BEQ .x29 .x28 8
def zeroLoopJal : Instr := .JAL .x0 1965052
def zeroSource : Instr := .ADDI .x10 .x21 4032
def zeroBack : Instr := .JAL .x0 48304

/-- Word `u` of a 129-word block: 128 masked stores, then the cursor advance. -/
def blockOp (u : Nat) : Instr := if u < 128 then maskStore u else zeroAdvance

def StoreTile (t : Nat) : Prop :=
  ∀ b : Fin 8, ∀ u : Fin 129,
    Manifest.decodeBase (packed_wideCodeWord (26+129*(8*t+b.val)+u.val)) = some (blockOp u.val)

theorem storeTile0 : StoreTile 0 := by unfold StoreTile; decide +kernel
theorem storeTile1 : StoreTile 1 := by unfold StoreTile; decide +kernel
theorem storeTile2 : StoreTile 2 := by unfold StoreTile; decide +kernel
theorem storeTile3 : StoreTile 3 := by unfold StoreTile; decide +kernel
theorem storeTile4 : StoreTile 4 := by unfold StoreTile; decide +kernel
theorem storeTile5 : StoreTile 5 := by unfold StoreTile; decide +kernel
theorem storeTile6 : StoreTile 6 := by unfold StoreTile; decide +kernel
theorem storeTile7 : StoreTile 7 := by unfold StoreTile; decide +kernel
theorem storeTile8 : StoreTile 8 := by unfold StoreTile; decide +kernel
theorem storeTile9 : StoreTile 9 := by unfold StoreTile; decide +kernel
theorem storeTile10 : StoreTile 10 := by unfold StoreTile; decide +kernel
theorem storeTile11 : StoreTile 11 := by unfold StoreTile; decide +kernel
theorem storeTile12 : StoreTile 12 := by unfold StoreTile; decide +kernel
theorem storeTile13 : StoreTile 13 := by unfold StoreTile; decide +kernel
theorem storeTile14 : StoreTile 14 := by unfold StoreTile; decide +kernel
theorem storeTile15 : StoreTile 15 := by unfold StoreTile; decide +kernel
theorem storeTile16 : StoreTile 16 := by unfold StoreTile; decide +kernel
theorem storeTile17 : StoreTile 17 := by unfold StoreTile; decide +kernel
theorem storeTile18 : StoreTile 18 := by unfold StoreTile; decide +kernel
theorem storeTile19 : StoreTile 19 := by unfold StoreTile; decide +kernel
theorem storeTile20 : StoreTile 20 := by unfold StoreTile; decide +kernel
theorem storeTile21 : StoreTile 21 := by unfold StoreTile; decide +kernel
theorem storeTile22 : StoreTile 22 := by unfold StoreTile; decide +kernel
theorem storeTile23 : StoreTile 23 := by unfold StoreTile; decide +kernel
theorem storeTile24 : StoreTile 24 := by unfold StoreTile; decide +kernel
theorem storeTile25 : StoreTile 25 := by unfold StoreTile; decide +kernel
theorem storeTile26 : StoreTile 26 := by unfold StoreTile; decide +kernel
theorem storeTile27 : StoreTile 27 := by unfold StoreTile; decide +kernel
theorem storeTile28 : StoreTile 28 := by unfold StoreTile; decide +kernel
theorem storeTile29 : StoreTile 29 := by unfold StoreTile; decide +kernel
theorem storeTile30 : StoreTile 30 := by unfold StoreTile; decide +kernel
theorem storeTile31 : StoreTile 31 := by unfold StoreTile; decide +kernel

theorem store_tiles : ∀ t : Fin 32, StoreTile t.val
  | ⟨0, _⟩ => storeTile0
  | ⟨1, _⟩ => storeTile1
  | ⟨2, _⟩ => storeTile2
  | ⟨3, _⟩ => storeTile3
  | ⟨4, _⟩ => storeTile4
  | ⟨5, _⟩ => storeTile5
  | ⟨6, _⟩ => storeTile6
  | ⟨7, _⟩ => storeTile7
  | ⟨8, _⟩ => storeTile8
  | ⟨9, _⟩ => storeTile9
  | ⟨10, _⟩ => storeTile10
  | ⟨11, _⟩ => storeTile11
  | ⟨12, _⟩ => storeTile12
  | ⟨13, _⟩ => storeTile13
  | ⟨14, _⟩ => storeTile14
  | ⟨15, _⟩ => storeTile15
  | ⟨16, _⟩ => storeTile16
  | ⟨17, _⟩ => storeTile17
  | ⟨18, _⟩ => storeTile18
  | ⟨19, _⟩ => storeTile19
  | ⟨20, _⟩ => storeTile20
  | ⟨21, _⟩ => storeTile21
  | ⟨22, _⟩ => storeTile22
  | ⟨23, _⟩ => storeTile23
  | ⟨24, _⟩ => storeTile24
  | ⟨25, _⟩ => storeTile25
  | ⟨26, _⟩ => storeTile26
  | ⟨27, _⟩ => storeTile27
  | ⟨28, _⟩ => storeTile28
  | ⟨29, _⟩ => storeTile29
  | ⟨30, _⟩ => storeTile30
  | ⟨31, _⟩ => storeTile31
  | ⟨n+32, h⟩ => absurd h (by omega)

theorem zero_decode_block (b u : Nat) (hb : b < 256) (hu : u < 129) :
    Manifest.decodeBase (packed_wideCodeWord (26+129*b+u)) = some (blockOp u) := by
  have tile := store_tiles ⟨b/8, by omega⟩ ⟨b%8, by omega⟩ ⟨u, hu⟩
  dsimp only at tile
  rwa [show 8*(b/8)+b%8 = b by omega] at tile

theorem zero_decode_store (b u : Nat) (hb : b < 256) (hu : u < 128) :
    Manifest.decodeBase (packed_wideCodeWord (26+129*b+u)) = some (maskStore u) := by
  rw [zero_decode_block b u hb (by omega)]
  simp only [blockOp, if_pos hu]

theorem zero_decode_advance (b : Nat) (hb : b < 256) :
    Manifest.decodeBase (packed_wideCodeWord (26+129*b+128)) = some zeroAdvance := by
  rw [zero_decode_block b 128 hb (by omega)]
  simp only [blockOp]
  decide

theorem zero_decode_jump : Manifest.decodeBase (packed_wideCodeWord 45128) = some zeroJump := by decide +kernel
theorem zero_decode_start : Manifest.decodeBase (packed_wideCodeWord 22) = some zeroStart := by decide +kernel
theorem zero_decode_ones : Manifest.decodeBase (packed_wideCodeWord 23) = some stepSet := by decide +kernel
theorem zero_decode_bias : Manifest.decodeBase (packed_wideCodeWord 24) = some zeroBias := by decide +kernel
theorem zero_decode_wide : Manifest.decodeBase (packed_wideCodeWord 25) = some zeroWide := by decide +kernel
theorem zero_decode_latch : Manifest.decodeBase (packed_wideCodeWord 33050) = some zeroLatch := by decide +kernel
theorem zero_decode_loop_jal : Manifest.decodeBase (packed_wideCodeWord 33051) = some zeroLoopJal := by decide +kernel
theorem zero_decode_source : Manifest.decodeBase (packed_wideCodeWord 33052) = some zeroSource := by decide +kernel
theorem zero_decode_back : Manifest.decodeBase (packed_wideCodeWord 33053) = some zeroBack := by decide +kernel

end TwoPermutationPrototype.RV64
