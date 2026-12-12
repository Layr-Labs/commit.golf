import CommitGolfCandidate.F64Boundary
import CommitGolfCandidate.F64BOpenRegion

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
namespace CommitGolfCandidate.F64.OpenProgram
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 TwoPermutationPrototype.RV64

def idxReg : Rung → Reg | .B => .x8 | .C => .x9
def heapReg : Rung → Reg | .B => .x9 | .C => .x8

/-- Rung B: x17 is the end pointer x14 + 8*count (the loop compares the index cursor with it) and x31 is built from
the trapdoor base in x9. Rung C keeps the counter form. -/
def header : Rung → List Instr
  | .B => [.ADDI .x14 .x8 0,.SLLI .x17 .x16 3,.ADD .x17 .x17 .x14,.ADDI .x5 .x0 0,.ADDI .x13 .x0 0,
     .ADDI .x11 .x0 64,.ADDI .x30 .x0 200,.LUI .x31 131072,.ADDI .x31 .x31 736,.ADD .x31 .x31 .x9]
  | .C => [.ADDI .x14 .x9 0,.ADDI .x17 .x16 0,.ADDI .x5 .x0 0,.ADDI .x13 .x0 0,
     .ADDI .x11 .x0 64,.ADDI .x30 .x0 200,.LUI .x31 288,.ADDI .x31 .x31 1,
     .SLLI .x31 .x31 12,.ADDI .x31 .x31 768]

def coords : List Instr :=
  [.LD .x6 .x14 0,.ANDI .x6 .x6 4032,.MUL .x7 .x6 .x30,.ADD .x7 .x31 .x7,
   .SLLI .x28 .x6 5,.LUI .x29 131072,.ADD .x28 .x28 .x29]

def mask (g : Rung) (h : Nat) : List Instr :=
  if h=1 then [] else if h=2 ∧ g=.C then [.SB .x12 .x0 31] else [.SH .x12 .x0 30]

def row (g : Rung) (h j : Nat) : List Instr :=
  let advance := if h=1 ∧ j>0 ∧ j%6=0 then [.ADDI .x7 .x7 2000,.ADDI .x7 .x7 400] else []
  let displacement := if h=1 then BitVec.ofNat 12 (400*(j%6))-400 else BitVec.ofNat 12 (64*j)
  advance ++ [.ADDI .x10 .x7 displacement,.ADDI .x12 .x29 (BitVec.ofNat 12 (32*j)),.ECALL] ++ mask g h

def level (g : Rung) (h : Nat) : List Instr :=
  [.SRLI .x28 .x28 1,.ADD .x29 (heapReg g) .x28] ++
  (List.range (2^(6-h))).flatMap (row g h) ++ [.ADDI .x7 .x29 0]

/-- The last level without its trailing `ADDI x7,x29,0`: x7 is reloaded by `coords` before any read. -/
def levelLast (g : Rung) (h : Nat) : List Instr :=
  [.SRLI .x28 .x28 1,.ADD .x29 (heapReg g) .x28] ++ (List.range (2^(6-h))).flatMap (row g h)

/-- Rung B: levels 1–4, the last level without its dead copy, and the latch `ADDI x14,x14,8; BNE x14,x17,top`. -/
def batchBody : Rung → List Instr
  | .B => coords ++ [1,2,3,4].flatMap (level .B) ++ levelLast .B 5 ++
      [.ADDI .x14 .x14 8,.BNE .x14 .x17 (BitVec.ofInt 13 (-992))]
  | .C => coords ++ [1,2,3,4,5].flatMap (level .C) ++
      [.ADDI .x14 .x14 8,.ADDI .x17 .x17 4095,.BEQ .x17 .x0 8,.JAL .x0 (BitVec.ofInt 21 (-1004))]

def exitIndex : Rung → Nat | .B => 259 | .C => 262

def ops (g : Rung) : List Instr :=
  header g ++ batchBody g ++ [.JAL .x0 (BitVec.ofInt 21 (4*((g.inverseStart : Int)-(g.rebuildStart+exitIndex g : Nat))))]

theorem layout :
    (header .B).length=10 ∧ (batchBody .B).length=249 ∧ (ops .B).length=260 := by decide

def expected (g : Rung) (k : Nat) := ((ops g)[k]?).getD .EBREAK

private theorem code : ∀ k : Fin 260, Manifest.decodeBase (BOpen.newWord (12697+k.val))=some (expected .B k.val) :=
  by decide +kernel

theorem bFetch (i : Nat) (hi : i<260) (s : MachineState) (ip : s.pc=pc (12697+i)) :
    fetch (F64BImage.submission.image .opening) s=some (.base (expected .B i)) := by
  rw [BOpen.fetchedNew (n:=12697+i) (by omega) ip]
  have h:=code ⟨i,hi⟩
  unfold Manifest.decodeBase at h
  cases e : decodeInstruction (BOpen.newWord (12697+i)) with
  | none => simp [e] at h
  | some k => cases k <;> simp_all

end CommitGolfCandidate.F64.OpenProgram
