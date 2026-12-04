import CommitGolfCandidate.QuadOpeningFields
import CommitGolfCandidate.QuadByteMarks

/-! # The cap cursor code

The stackless cap walk visits nodes in pre-order. This module only fixes the code layout; the
semantics are proved in `QuadOpeningCapEmit`.

* **Lookup chain.** Nine copies `C₀..C₈` at words `1339 + 4k`. Copy `k` runs
  `lbu x28,2040(x6); beq x28,x0,EMIT_k; slli x6,x6,1; bgeu x6,x27,PAIR_k`: an unmarked node is
  emitted, a marked node above height one descends to its left child by falling into `C_{k+1}`, and
  a marked node of height one goes to the leaf-pair handler. `C₀` is only entered with an odd node
  (the root, or a right child) and the other copies only with even nodes (left children), so each
  copy's emission returns straight to the right finishing code:
* **Finishing a node.** A finished odd node waits at the climb loop (`SHIFT`, word 763), a finished
  even node at the right step (`RIGHT`, word 1338):
  - `RIGHT`: `addi x6,x6,1`, falling into `C₀` with the right sibling;
  - `SHIFT`: `srli x6,x6,1; andi x7,x6,1; bne x7,x0,SHIFT; bne x6,x0,RIGHT; jal EXIT` climbs to the
    parent, which is again finished; node 0 (above the root) leaves.
* **Emission.** `EMIT_k` (words 760 for odd nodes, 1335 for even nodes) is
  `slli x7,x6,5; add x7,x25,x7; jalr x10,0(x14)`: `x14` always points at the emission block of the
  destination's alignment class; it copies the 30-byte digest, bumps `x21` by 30, moves `x14` to
  the next class's block and returns to `EMIT_k + 3`, which is `SHIFT` resp. `RIGHT`.
* **Leaf pairs.** `PAIR_k` (words 708 for odd parents, 1307 for even parents) reads both leaf marks
  with one `lhu` and either finishes the parent (both marked) or emits the unmarked leaf through
  `EMIT_k + 1`. -/

namespace TwoPermutationPrototype.QuadOpening
set_option maxRecDepth 4096
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64

def chainWord (k : Nat) : Nat := 1339 + 4*k

def chainPC (k : Nat) : Word := BitVec.ofNat 64 (4096+4*chainWord k)

def shiftWord : Nat := 763
def rightWord : Nat := 1338
def exitWord : Nat := 769

def emitWord (k : Nat) : Nat := if k = 0 then 760 else 1335
def pairWord (k : Nat) : Nat := if k = 0 then 708 else 1307

/-- Where a node handled by copy `k` is finished: `SHIFT` for odd nodes (`k = 0`), else `RIGHT`. -/
def finWord (k : Nat) : Nat := if k = 0 then shiftWord else rightWord

def off13 (source target : Nat) : BitVec 13 := BitVec.ofNat 13 (8192+4*target-4*source)
def off21 (source target : Nat) : BitVec 21 := BitVec.ofNat 21 (2^21+4*target-4*source)

def visitCode (k : Nat) : List Instr :=
  [.LBU .x28 .x6 2040, .BEQ .x28 .x0 (off13 (chainWord k+1) (emitWord k)),
   .SLLI .x6 .x6 1, .BGEU .x6 .x27 (off13 (chainWord k+3) (pairWord k))]

def emitCode : List Instr := [.SLLI .x7 .x6 5, .ADD .x7 .x25 .x7, .JALR .x10 .x14 0]

def shiftCode : List Instr :=
  [.SRLI .x6 .x6 1, .ANDI .x7 .x6 1, .BNE .x7 .x0 (off13 765 763), .BNE .x6 .x0 (off13 766 1338),
   .JAL .x0 (off21 767 769)]

def pairCode (k : Nat) : List Instr :=
  [.LHU .x28 .x6 2040, .BLTU .x28 .x27 16, .BEQ .x28 .x27 16, .SRLI .x6 .x6 1,
   .JAL .x0 (off21 (pairWord k+4) (finWord k)), .ADDI .x6 .x6 1, .SLLI .x7 .x6 5, .SRLI .x6 .x6 1,
   .JAL .x0 (off21 (pairWord k+8) (emitWord k+1))]

/-- Word of the `t`-th emission block (destinations `≡ 2t (mod 8)`). -/
def blockWord' (t : Nat) : Nat := 890+64*t

/-- The `x14` step from block `2t` to block `(2t+6) % 8`. -/
def blockStep (t : Nat) : BitVec 12 := BitVec.ofNat 12 (4096+128*((2*t+6)%8)-128*(2*t))

def blockTail (t : Nat) : List Instr := [.ADDI .x21 .x21 30, .ADDI .x14 .x14 (blockStep t), .JALR .x0 .x10 0]

def cursorMarkAddress (state : MachineState) : Word :=
  state.getReg .x6 + 2040#64

def CodeAt (word : Nat) (instruction : Instr) : Prop :=
  (openingImage.code[word]?).bind QOpening.decodeBase = some instruction

instance (word : Nat) (instruction : Instr) : Decidable (CodeAt word instruction) := by
  unfold CodeAt; infer_instance

set_option maxRecDepth 100000 in
theorem chain_code : ∀ (k : Fin 9) (i : Fin 4),
    CodeAt (chainWord k.val + i.val) ((visitCode k.val)[i.val]?.getD .EBREAK) := by decide

set_option maxRecDepth 100000 in
theorem emit_code : ∀ (k : Fin 9) (i : Fin 3),
    CodeAt (emitWord k.val + i.val) (emitCode[i.val]?.getD .EBREAK) := by decide

set_option maxRecDepth 100000 in
theorem shift_code : ∀ (i : Fin 5), CodeAt (shiftWord + i.val) (shiftCode[i.val]?.getD .EBREAK) := by decide

set_option maxRecDepth 100000 in
theorem pair_code : ∀ (k : Fin 9) (i : Fin 9),
    CodeAt (pairWord k.val + i.val) ((pairCode k.val)[i.val]?.getD .EBREAK) := by decide

theorem right_code : CodeAt rightWord (.ADDI .x6 .x6 1) := by decide

set_option maxRecDepth 100000 in
theorem block_tail_code : ∀ (t : Fin 4) (i : Fin 3),
    CodeAt (blockWord' t.val + (if t.val = 0 then 10 else if t.val = 2 then 16 else if t.val = 1 then 19 else 16) + i.val)
      ((blockTail t.val)[i.val]?.getD .EBREAK) := by decide

end TwoPermutationPrototype.QuadOpening
