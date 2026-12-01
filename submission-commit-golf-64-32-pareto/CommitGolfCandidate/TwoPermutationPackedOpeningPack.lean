import CommitGolfCandidate.TwoPermutationPackedOpeningImage
import CommitGolfCandidate.TwoPermutationOpeningCapImage
import CommitGolfCandidate.WriteMemory
import CommitGolfCandidate.ProofCodec
import CommitGolfCandidate.RegisterPreservation

/-! Fast single-pass unrolled two-pointer RV64IM proof packer: the common exit block jumps to code
appended at word 1435 that rewrites the unpacked proof buffer in place into `ProofCodec.pack`
without per-byte division or multiplication. -/
namespace TwoPermutationPrototype.PackedOpening.Pack
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64 OracleComp
set_option maxRecDepth 8192

def packCode : List Instr := [
  .ADDI .x24 .x0 498, .MUL .x24 .x16 .x24, .SUB .x8 .x11 .x24, .ADDI .x24 .x0 30, .DIVU .x8 .x8 .x24, .ADDI .x24 .x0 15,
  .MUL .x24 .x16 .x24, .ADD .x19 .x24 .x8, .ADDI .x19 .x19 3, .SRLI .x19 .x19 2, .SLLI .x19 .x19 2, .ADDI .x18 .x0 1,
  .SLLI .x18 .x18 33, .ADD .x18 .x18 .x20, .ADDI .x21 .x20 0, .ADDI .x22 .x20 0, .ADDI .x26 .x18 0, .ADDI .x7 .x0 0,
  .ADDI .x28 .x0 1, .ADDI .x30 .x0 15, .BEQ .x7 .x16 676, .LBU .x23 .x21 0, .SB .x22 .x23 0, .LBU .x23 .x21 1,
  .SB .x22 .x23 1, .LBU .x23 .x21 2, .SB .x22 .x23 2, .LBU .x23 .x21 3, .SB .x22 .x23 3, .LBU .x23 .x21 4,
  .SB .x22 .x23 4, .LBU .x23 .x21 5, .SB .x22 .x23 5, .LBU .x23 .x21 6, .SB .x22 .x23 6, .LBU .x23 .x21 7,
  .SB .x22 .x23 7, .LBU .x23 .x21 8, .SB .x22 .x23 8, .LBU .x23 .x21 9, .SB .x22 .x23 9, .LBU .x23 .x21 10,
  .SB .x22 .x23 10, .LBU .x23 .x21 11, .SB .x22 .x23 11, .LBU .x23 .x21 12, .SB .x22 .x23 12, .LBU .x23 .x21 13,
  .SB .x22 .x23 13, .LBU .x23 .x21 14, .SB .x22 .x23 14, .LBU .x23 .x21 15, .SB .x22 .x23 15, .LBU .x23 .x21 16,
  .SB .x22 .x23 16, .LBU .x23 .x21 17, .SB .x22 .x23 17, .LBU .x23 .x21 18, .SB .x22 .x23 18, .LBU .x23 .x21 19,
  .SB .x22 .x23 19, .LBU .x23 .x21 20, .SB .x22 .x23 20, .LBU .x23 .x21 21, .SB .x22 .x23 21, .LBU .x23 .x21 22,
  .SB .x22 .x23 22, .LBU .x23 .x21 23, .SB .x22 .x23 23, .LBU .x23 .x21 24, .SB .x22 .x23 24, .LBU .x23 .x21 25,
  .SB .x22 .x23 25, .LBU .x23 .x21 26, .SB .x22 .x23 26, .LBU .x23 .x21 27, .SB .x22 .x23 27, .LBU .x23 .x21 28,
  .SB .x22 .x23 28, .LBU .x23 .x21 29, .SB .x22 .x23 29, .LBU .x23 .x21 30, .SB .x22 .x23 30, .LBU .x23 .x21 31,
  .SB .x22 .x23 31, .LBU .x23 .x21 32, .SB .x22 .x23 32, .LBU .x23 .x21 33, .SB .x22 .x23 33, .LBU .x23 .x21 34,
  .SB .x22 .x23 34, .LBU .x23 .x21 35, .SB .x22 .x23 35, .LBU .x23 .x21 36, .SB .x22 .x23 36, .LBU .x23 .x21 37,
  .SB .x22 .x23 37, .LBU .x23 .x21 38, .SB .x22 .x23 38, .LBU .x23 .x21 39, .SB .x22 .x23 39, .LBU .x23 .x21 40,
  .SB .x22 .x23 40, .LBU .x23 .x21 41, .SB .x22 .x23 41, .LBU .x23 .x21 42, .SB .x22 .x23 42, .LBU .x23 .x21 43,
  .SB .x22 .x23 43, .LBU .x23 .x21 44, .SB .x22 .x23 44, .LBU .x23 .x21 45, .SB .x22 .x23 45, .LBU .x23 .x21 46,
  .SB .x22 .x23 46, .LBU .x23 .x21 47, .SB .x22 .x23 47, .ADDI .x21 .x21 48, .ADDI .x22 .x22 48, .ADDI .x9 .x0 0,
  .ADDI .x7 .x7 1, .LBU .x23 .x21 0, .SB .x22 .x23 0, .LBU .x23 .x21 1, .SB .x22 .x23 1, .LBU .x23 .x21 2,
  .SB .x22 .x23 2, .LBU .x23 .x21 3, .SB .x22 .x23 3, .LBU .x23 .x21 4, .SB .x22 .x23 4, .LBU .x23 .x21 5,
  .SB .x22 .x23 5, .LBU .x23 .x21 6, .SB .x22 .x23 6, .LBU .x23 .x21 7, .SB .x22 .x23 7, .LBU .x23 .x21 8,
  .SB .x22 .x23 8, .LBU .x23 .x21 9, .SB .x22 .x23 9, .LBU .x23 .x21 10, .SB .x22 .x23 10, .LBU .x23 .x21 11,
  .SB .x22 .x23 11, .LBU .x23 .x21 12, .SB .x22 .x23 12, .LBU .x23 .x21 13, .SB .x22 .x23 13, .LBU .x23 .x21 14,
  .SB .x22 .x23 14, .LBU .x23 .x21 15, .SB .x22 .x23 15, .LBU .x23 .x21 16, .SB .x22 .x23 16, .LBU .x23 .x21 17,
  .SB .x22 .x23 17, .LBU .x23 .x21 18, .SB .x22 .x23 18, .LBU .x23 .x21 19, .SB .x22 .x23 19, .LBU .x23 .x21 20,
  .SB .x22 .x23 20, .LBU .x23 .x21 21, .SB .x22 .x23 21, .LBU .x23 .x21 22, .SB .x22 .x23 22, .LBU .x23 .x21 23,
  .SB .x22 .x23 23, .LBU .x23 .x21 24, .SB .x22 .x23 24, .LBU .x23 .x21 25, .SB .x22 .x23 25, .LBU .x23 .x21 26,
  .SB .x22 .x23 26, .LBU .x23 .x21 27, .SB .x22 .x23 27, .LBU .x23 .x21 28, .SB .x22 .x23 28, .LBU .x23 .x21 29,
  .ANDI .x23 .x23 63, .SB .x26 .x23 0, .ADDI .x21 .x21 30, .ADDI .x22 .x22 29, .ADDI .x26 .x26 1, .ADDI .x9 .x9 1,
  .BNE .x9 .x30 7932, .BNE .x28 .x0 7524, .JAL .x0 24, .ADDI .x28 .x0 0, .BEQ .x8 .x0 16, .ADDI .x30 .x8 0,
  .ADDI .x9 .x0 0, .JAL .x0 2096864, .ADD .x25 .x18 .x19, .BEQ .x26 .x25 16, .SB .x26 .x0 0, .ADDI .x26 .x26 1,
  .JAL .x0 2097140, .SUB .x27 .x22 .x20, .ADDI .x26 .x22 0, .ADDI .x22 .x0 0, .BEQ .x22 .x19 80, .ADD .x25 .x18 .x22,
  .LBU .x23 .x25 0, .LBU .x24 .x25 1, .SLLI .x24 .x24 6, .OR .x23 .x23 .x24, .LBU .x24 .x25 2, .SLLI .x24 .x24 12,
  .OR .x23 .x23 .x24, .LBU .x24 .x25 3, .SLLI .x24 .x24 18, .OR .x23 .x23 .x24, .SB .x26 .x23 0, .SRLI .x23 .x23 8,
  .SB .x26 .x23 1, .SRLI .x23 .x23 8, .SB .x26 .x23 2, .ADDI .x26 .x26 3, .ADDI .x22 .x22 4, .JAL .x0 2097076,
  .SRLI .x24 .x19 2, .ADD .x23 .x24 .x24, .ADD .x24 .x23 .x24, .ADD .x11 .x27 .x24, .ECALL]

theorem pack_code_length : packCode.length = 227 := rfl

set_option maxHeartbeats 2500000 in
private theorem table :
    (openingImage.code.drop 1435).map Opening.decodeBase = packCode.map some := by decide

/-- Program counter of packer word `t`. -/
def pcOf (t : Nat) : Word := BitVec.ofNat 64 (4096 + 4 * (1435 + t))

theorem fetch_pack (s : MachineState) (t : Nat) (ht : t < 227) (pc : s.pc = pcOf t) :
    fetch openingImage s = some (.base (packCode.getD t .NOP)) := by
  have atWord := congrArg (fun xs : List (Option Instr) => xs[t]?) table
  simp only [List.getElem?_map, List.getElem?_drop] at atWord
  have hp : packCode[t]? = some (packCode.getD t .NOP) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [pack_code_length]; exact ht)]
    rfl
  rw [hp] at atWord
  apply packed_fetch_raw s (1435 + t) _ (by omega) pc
  cases hw : openingImage.code[1435 + t]? with
  | none => simp [hw] at atWord
  | some w =>
    simp only [hw, Option.map_some, Option.some.injEq] at atWord
    cases hi : decodeInstruction w with
    | none => simp [Opening.decodeBase, hi] at atWord
    | some op =>
      cases op <;> simp [Opening.decodeBase, hi] at atWord <;> simp [hi, atWord]

/-- Fuel `steps`, cost `cycles`, no oracle calls. -/
def Runs (a b : MachineState) (steps cycles : Nat) : Prop :=
  ∀ fuel coins, execute openingImage (steps + fuel) a coins =
    (do let result ← execute openingImage fuel b coins
        return result.charge cycles 0)

theorem Runs.refl (s : MachineState) : Runs s s 0 0 := by
  intro fuel coins
  simp [Execution.charge]

theorem Runs.trans {a b c : MachineState} {s1 c1 s2 c2 : Nat}
    (first : Runs a b s1 c1) (second : Runs b c s2 c2) : Runs a c (s1 + s2) (c1 + c2) := by
  intro fuel coins
  rw [Nat.add_assoc, first (s2 + fuel) coins, second fuel coins]
  simp [Execution.charge, ← Nat.add_assoc, Nat.add_comm c1 c2]

theorem Runs.cast {a b : MachineState} {s1 c1 s2 c2 : Nat} (run : Runs a b s1 c1)
    (hs : s1 = s2) (hc : c1 = c2) : Runs a b s2 c2 := hs ▸ hc ▸ run

def ordinaryInstr : Instr → Bool
  | .ECALL | .EBREAK | .CSRS _ _ | .LI _ _ | .MV _ _ | .NOP => false
  | _ => true

theorem ordinary_step_eq (s : MachineState) (i : Instr) (ord : ordinaryInstr i = true)
    (valid : memoryArgumentsValid s i = true) :
    ordinaryStep s (.base i) = some (execInstrBr s i) := by
  cases i <;> simp_all [ordinaryStep, ordinaryInstr]

def instrAt (t : Nat) : Instr := packCode.getD t .NOP

@[simp] theorem instrAt_0 : instrAt 0 = .ADDI .x24 .x0 498 := rfl
@[simp] theorem instrAt_1 : instrAt 1 = .MUL .x24 .x16 .x24 := rfl
@[simp] theorem instrAt_2 : instrAt 2 = .SUB .x8 .x11 .x24 := rfl
@[simp] theorem instrAt_3 : instrAt 3 = .ADDI .x24 .x0 30 := rfl
@[simp] theorem instrAt_4 : instrAt 4 = .DIVU .x8 .x8 .x24 := rfl
@[simp] theorem instrAt_5 : instrAt 5 = .ADDI .x24 .x0 15 := rfl
@[simp] theorem instrAt_6 : instrAt 6 = .MUL .x24 .x16 .x24 := rfl
@[simp] theorem instrAt_7 : instrAt 7 = .ADD .x19 .x24 .x8 := rfl
@[simp] theorem instrAt_8 : instrAt 8 = .ADDI .x19 .x19 3 := rfl
@[simp] theorem instrAt_9 : instrAt 9 = .SRLI .x19 .x19 2 := rfl
@[simp] theorem instrAt_10 : instrAt 10 = .SLLI .x19 .x19 2 := rfl
@[simp] theorem instrAt_11 : instrAt 11 = .ADDI .x18 .x0 1 := rfl
@[simp] theorem instrAt_12 : instrAt 12 = .SLLI .x18 .x18 33 := rfl
@[simp] theorem instrAt_13 : instrAt 13 = .ADD .x18 .x18 .x20 := rfl
@[simp] theorem instrAt_14 : instrAt 14 = .ADDI .x21 .x20 0 := rfl
@[simp] theorem instrAt_15 : instrAt 15 = .ADDI .x22 .x20 0 := rfl
@[simp] theorem instrAt_16 : instrAt 16 = .ADDI .x26 .x18 0 := rfl
@[simp] theorem instrAt_17 : instrAt 17 = .ADDI .x7 .x0 0 := rfl
@[simp] theorem instrAt_18 : instrAt 18 = .ADDI .x28 .x0 1 := rfl
@[simp] theorem instrAt_19 : instrAt 19 = .ADDI .x30 .x0 15 := rfl
@[simp] theorem instrAt_20 : instrAt 20 = .BEQ .x7 .x16 676 := rfl
@[simp] theorem instrAt_117 : instrAt 117 = .ADDI .x21 .x21 48 := rfl
@[simp] theorem instrAt_118 : instrAt 118 = .ADDI .x22 .x22 48 := rfl
@[simp] theorem instrAt_119 : instrAt 119 = .ADDI .x9 .x0 0 := rfl
@[simp] theorem instrAt_120 : instrAt 120 = .ADDI .x7 .x7 1 := rfl
@[simp] theorem instrAt_179 : instrAt 179 = .LBU .x23 .x21 29 := rfl
@[simp] theorem instrAt_180 : instrAt 180 = .ANDI .x23 .x23 63 := rfl
@[simp] theorem instrAt_181 : instrAt 181 = .SB .x26 .x23 0 := rfl
@[simp] theorem instrAt_182 : instrAt 182 = .ADDI .x21 .x21 30 := rfl
@[simp] theorem instrAt_183 : instrAt 183 = .ADDI .x22 .x22 29 := rfl
@[simp] theorem instrAt_184 : instrAt 184 = .ADDI .x26 .x26 1 := rfl
@[simp] theorem instrAt_185 : instrAt 185 = .ADDI .x9 .x9 1 := rfl
@[simp] theorem instrAt_186 : instrAt 186 = .BNE .x9 .x30 7932 := rfl
@[simp] theorem instrAt_187 : instrAt 187 = .BNE .x28 .x0 7524 := rfl
@[simp] theorem instrAt_188 : instrAt 188 = .JAL .x0 24 := rfl
@[simp] theorem instrAt_189 : instrAt 189 = .ADDI .x28 .x0 0 := rfl
@[simp] theorem instrAt_190 : instrAt 190 = .BEQ .x8 .x0 16 := rfl
@[simp] theorem instrAt_191 : instrAt 191 = .ADDI .x30 .x8 0 := rfl
@[simp] theorem instrAt_192 : instrAt 192 = .ADDI .x9 .x0 0 := rfl
@[simp] theorem instrAt_193 : instrAt 193 = .JAL .x0 2096864 := rfl
@[simp] theorem instrAt_194 : instrAt 194 = .ADD .x25 .x18 .x19 := rfl
@[simp] theorem instrAt_195 : instrAt 195 = .BEQ .x26 .x25 16 := rfl
@[simp] theorem instrAt_196 : instrAt 196 = .SB .x26 .x0 0 := rfl
@[simp] theorem instrAt_197 : instrAt 197 = .ADDI .x26 .x26 1 := rfl
@[simp] theorem instrAt_198 : instrAt 198 = .JAL .x0 2097140 := rfl
@[simp] theorem instrAt_199 : instrAt 199 = .SUB .x27 .x22 .x20 := rfl
@[simp] theorem instrAt_200 : instrAt 200 = .ADDI .x26 .x22 0 := rfl
@[simp] theorem instrAt_201 : instrAt 201 = .ADDI .x22 .x0 0 := rfl
@[simp] theorem instrAt_202 : instrAt 202 = .BEQ .x22 .x19 80 := rfl
@[simp] theorem instrAt_203 : instrAt 203 = .ADD .x25 .x18 .x22 := rfl
@[simp] theorem instrAt_204 : instrAt 204 = .LBU .x23 .x25 0 := rfl
@[simp] theorem instrAt_205 : instrAt 205 = .LBU .x24 .x25 1 := rfl
@[simp] theorem instrAt_206 : instrAt 206 = .SLLI .x24 .x24 6 := rfl
@[simp] theorem instrAt_207 : instrAt 207 = .OR .x23 .x23 .x24 := rfl
@[simp] theorem instrAt_208 : instrAt 208 = .LBU .x24 .x25 2 := rfl
@[simp] theorem instrAt_209 : instrAt 209 = .SLLI .x24 .x24 12 := rfl
@[simp] theorem instrAt_210 : instrAt 210 = .OR .x23 .x23 .x24 := rfl
@[simp] theorem instrAt_211 : instrAt 211 = .LBU .x24 .x25 3 := rfl
@[simp] theorem instrAt_212 : instrAt 212 = .SLLI .x24 .x24 18 := rfl
@[simp] theorem instrAt_213 : instrAt 213 = .OR .x23 .x23 .x24 := rfl
@[simp] theorem instrAt_214 : instrAt 214 = .SB .x26 .x23 0 := rfl
@[simp] theorem instrAt_215 : instrAt 215 = .SRLI .x23 .x23 8 := rfl
@[simp] theorem instrAt_216 : instrAt 216 = .SB .x26 .x23 1 := rfl
@[simp] theorem instrAt_217 : instrAt 217 = .SRLI .x23 .x23 8 := rfl
@[simp] theorem instrAt_218 : instrAt 218 = .SB .x26 .x23 2 := rfl
@[simp] theorem instrAt_219 : instrAt 219 = .ADDI .x26 .x26 3 := rfl
@[simp] theorem instrAt_220 : instrAt 220 = .ADDI .x22 .x22 4 := rfl
@[simp] theorem instrAt_221 : instrAt 221 = .JAL .x0 2097076 := rfl
@[simp] theorem instrAt_222 : instrAt 222 = .SRLI .x24 .x19 2 := rfl
@[simp] theorem instrAt_223 : instrAt 223 = .ADD .x23 .x24 .x24 := rfl
@[simp] theorem instrAt_224 : instrAt 224 = .ADD .x24 .x23 .x24 := rfl
@[simp] theorem instrAt_225 : instrAt 225 = .ADD .x11 .x27 .x24 := rfl
@[simp] theorem instrAt_226 : instrAt 226 = .ECALL := rfl

def copyPair (start i : Nat) : Prop :=
  instrAt (start + 2*i) = .LBU .x23 .x21 (BitVec.ofNat 12 i) ∧
  instrAt (start + 2*i + 1) = .SB .x22 .x23 (BitVec.ofNat 12 i)

private instance (start i : Nat) : Decidable (copyPair start i) := by
  unfold copyPair; infer_instance

theorem head_copy_pairs (i : Nat) (hi : i < 48) : copyPair 21 i :=
  (show ∀ j : Fin 48, copyPair 21 j.val by decide) ⟨i, hi⟩

theorem digest_copy_pairs (i : Nat) (hi : i < 29) : copyPair 121 i :=
  (show ∀ j : Fin 29, copyPair 121 j.val by decide) ⟨i, hi⟩

def cost (t : Nat) : Nat := instructionCycles (.base (instrAt t))

theorem runs_step (s : MachineState) (t : Nat) (ht : t < 227) (pc : s.pc = pcOf t)
    (ord : ordinaryInstr (instrAt t) = true) (valid : memoryArgumentsValid s (instrAt t) = true) :
    Runs s (execInstrBr s (instrAt t)) 1 (cost t) := by
  intro fuel coins
  rw [Nat.add_comm 1 fuel]
  exact execute_ordinary_step _ _ _ _ _ _ (fetch_pack s t ht pc) (ordinary_step_eq s _ ord valid)

/-- Run packer words `ts` in order. -/
def run (s : MachineState) (ts : List Nat) : MachineState :=
  ts.foldl (fun state t => execInstrBr state (instrAt t)) s

def PathOK : MachineState → List Nat → Prop
  | _, [] => True
  | s, t :: ts => t < 227 ∧ s.pc = pcOf t ∧ ordinaryInstr (instrAt t) = true ∧
      memoryArgumentsValid s (instrAt t) = true ∧ PathOK (execInstrBr s (instrAt t)) ts

def pathCycles (ts : List Nat) : Nat := (ts.map cost).sum

theorem runs_path : ∀ (ts : List Nat) (s : MachineState), PathOK s ts →
    Runs s (run s ts) ts.length (pathCycles ts)
  | [], s, _ => by simpa [run, pathCycles] using Runs.refl s
  | t :: ts, s, ⟨ht, pc, ord, valid, rest⟩ => by
    have tail := runs_path ts _ rest
    have both := (runs_step s t ht pc ord valid).trans tail
    simpa [run, pathCycles, Nat.add_comm] using both

/-! Word arithmetic in `toNat` form. -/

theorem divu_toNat (a b : Word) :
    (rv64_divu a b).toNat = if b.toNat = 0 then 2^64 - 1 else a.toNat / b.toNat := by
  unfold rv64_divu
  by_cases h : b = 0#64
  · subst h; simp
  · have : b.toNat ≠ 0 := by
      intro z; apply h; exact BitVec.eq_of_toNat_eq (by simpa using z)
    simp [h, this, BitVec.toNat_udiv]

@[simp] theorem se12_0 : signExtend12 0#12 = 0#64 := by decide
@[simp] theorem se12_1 : signExtend12 1#12 = 1#64 := by decide
@[simp] theorem se12_2 : signExtend12 2#12 = 2#64 := by decide
@[simp] theorem se12_3 : signExtend12 3#12 = 3#64 := by decide
@[simp] theorem se12_4 : signExtend12 4#12 = 4#64 := by decide
@[simp] theorem se12_15 : signExtend12 15#12 = 15#64 := by decide
@[simp] theorem se12_29 : signExtend12 29#12 = 29#64 := by decide
@[simp] theorem se12_30 : signExtend12 30#12 = 30#64 := by decide
@[simp] theorem se12_48 : signExtend12 48#12 = 48#64 := by decide
@[simp] theorem se12_63 : signExtend12 63#12 = 63#64 := by decide
@[simp] theorem se12_498 : signExtend12 498#12 = 498#64 := by decide

theorem se12_small (i : Nat) (hi : i < 48) :
    signExtend12 (BitVec.ofNat 12 i) = BitVec.ofNat 64 i :=
  (show ∀ j : Fin 48, signExtend12 (BitVec.ofNat 12 j.val) = BitVec.ofNat 64 j.val by decide) ⟨i, hi⟩

/-! Program counter arithmetic. -/

@[simp] theorem pcOf_succ (t : Nat) : pcOf t + 4#64 = pcOf (t + 1) := by
  unfold pcOf
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  simp
  omega

@[simp] theorem br_20 : pcOf 20 + signExtend13 676#13 = pcOf 189 := by decide
@[simp] theorem br_186 : pcOf 186 + signExtend13 7932#13 = pcOf 121 := by decide
@[simp] theorem br_187 : pcOf 187 + signExtend13 7524#13 = pcOf 20 := by decide
@[simp] theorem jal_188 : pcOf 188 + signExtend21 24#21 = pcOf 194 := by decide
@[simp] theorem br_190 : pcOf 190 + signExtend13 16#13 = pcOf 194 := by decide
@[simp] theorem jal_193 : pcOf 193 + signExtend21 2096864#21 = pcOf 121 := by decide
@[simp] theorem br_195 : pcOf 195 + signExtend13 16#13 = pcOf 199 := by decide
@[simp] theorem jal_198 : pcOf 198 + signExtend21 2097140#21 = pcOf 195 := by decide
@[simp] theorem br_202 : pcOf 202 + signExtend13 80#13 = pcOf 222 := by decide
@[simp] theorem jal_221 : pcOf 221 + signExtend21 2097076#21 = pcOf 202 := by decide

/-! Machine-state bookkeeping. -/

@[simp] theorem getReg_x0 (s : MachineState) : s.getReg .x0 = 0 := rfl
@[simp] theorem getByte_setPC (s : MachineState) (p a : Word) : (s.setPC p).getByte a = s.getByte a := by
  cases s; exact Eq.refl _
@[simp] theorem getByte_setReg (s : MachineState) (r : Reg) (v a : Word) :
    (s.setReg r v).getByte a = s.getByte a := by cases r <;> rfl
@[simp] theorem pc_setPC' (s : MachineState) (p : Word) : (s.setPC p).pc = p := rfl

attribute [local simp] Opening.getReg_setReg set_byte_read

@[simp] theorem getReg_setByte (s : MachineState) (a : Word) (v : Byte) (r : Reg) :
    (s.setByte a v).getReg r = s.getReg r := by
  simp [MachineState.setByte, Opening.getReg_setMem]

theorem truncate_w (v : Nat) : (BitVec.ofNat 64 v).setWidth 8 = BitVec.ofNat 8 v := by
  apply BitVec.eq_of_toNat_eq; simp

theorem setWidth_setWidth_byte (b : Byte) : (b.setWidth 64).setWidth 8 = b := by
  apply BitVec.eq_of_toNat_eq
  have := b.isLt
  simp [Nat.mod_eq_of_lt this]

theorem run_append (s : MachineState) (a b : List Nat) : run s (a ++ b) = run (run s a) b := by
  simp [run, List.foldl_append]

theorem path_append (s : MachineState) : ∀ (a b : List Nat),
    PathOK s (a ++ b) ↔ PathOK s a ∧ PathOK (run s a) b
  | [], b => by simp [PathOK, run]
  | t :: a, b => by
    simp only [List.cons_append, PathOK]
    rw [path_append _ a b]
    simp [run, and_assoc]

/-! Registers and memory a path does not touch. -/

theorem exec_keeps (s : MachineState) (i : Instr) (r : Reg) (h : writesReg (.base i) r = false) :
    (execInstrBr s i).getReg r = s.getReg r := by
  cases i <;> simp only [writesReg, beq_eq_false_iff_ne, ne_eq, Bool.false_eq_true] at h <;>
    simp only [execInstrBr] <;> (try split) <;>
    simp [Opening.getReg_setReg, Opening.getReg_setMem, h, MachineState.setByte, MachineState.setHalfword,
      MachineState.setWord32]

def writesAny (ts : List Nat) (r : Reg) : Bool := ts.any fun t => writesReg (.base (instrAt t)) r

theorem run_keeps (r : Reg) : ∀ (ts : List Nat) (s : MachineState), writesAny ts r = false →
    (run s ts).getReg r = s.getReg r
  | [], s, _ => rfl
  | t :: ts, s, h => by
    simp only [writesAny, List.any_cons, Bool.or_eq_false_iff] at h
    simp only [run, List.foldl_cons]
    exact (run_keeps r ts _ h.2).trans (exec_keeps s _ r h.1)

/-- No store. -/
def loadsOnly : Instr → Bool
  | .SD .. | .SW .. | .SH .. | .SB .. | .CSRS .. => false
  | _ => true

theorem mem_setReg' (s : MachineState) (r : Reg) (v : Word) : (s.setReg r v).mem = s.mem := by
  cases r <;> rfl

theorem exec_mem (s : MachineState) (i : Instr) (h : loadsOnly i = true) :
    (execInstrBr s i).mem = s.mem := by
  cases i <;> simp only [loadsOnly] at h <;> simp only [execInstrBr] <;> (try split) <;>
    simp [mem_setReg', MachineState.setPC] at *

theorem run_mem : ∀ (ts : List Nat) (s : MachineState), (ts.all fun t => loadsOnly (instrAt t)) = true →
    (run s ts).mem = s.mem
  | [], s, _ => rfl
  | t :: ts, s, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [run, List.foldl_cons]
    exact (run_mem ts _ h.2).trans (exec_mem s _ h.1)

theorem getByte_of_mem {s t : MachineState} (h : s.mem = t.mem) (a : Word) : s.getByte a = t.getByte a := by
  simp only [MachineState.getByte, MachineState.getMem, h]

/-! Word arithmetic on `BitVec.ofNat` values. -/

theorem accessValid_of (a : Word) (h : a.toNat + 1 ≤ 68719476736) : accessValid a 1 = true := by
  simp [accessValid, rangeValid, MEMORY_BYTES, Nat.mod_one]
  omega

theorem w_add (a c : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 c = BitVec.ofNat 64 (a + c) := by
  apply BitVec.eq_of_toNat_eq; simp
theorem w_mul (a c : Nat) : BitVec.ofNat 64 a * BitVec.ofNat 64 c = BitVec.ofNat 64 (a * c) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mul_mod]
theorem w_sub (a c : Nat) (h : c ≤ a) (ha : a < 2^64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 c = BitVec.ofNat 64 (a - c) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
theorem w_divu (a c : Nat) (hc : 0 < c) (ha : a < 2^64) (hc' : c < 2^64) :
    rv64_divu (BitVec.ofNat 64 a) (BitVec.ofNat 64 c) = BitVec.ofNat 64 (a / c) := by
  apply BitVec.eq_of_toNat_eq
  rw [divu_toNat]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc']
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self a c) ha)]
theorem w_shl (a c : Nat) : BitVec.ofNat 64 a <<< c = BitVec.ofNat 64 (a * 2^c) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq, Nat.mul_mod]
theorem w_shr (a c : Nat) (ha : a < 2^64) : BitVec.ofNat 64 a >>> c = BitVec.ofNat 64 (a / 2^c) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : a % 18446744073709551616 = a := Nat.mod_eq_of_lt ha
  have h2 : a / 2 ^ c % 18446744073709551616 = a / 2 ^ c :=
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) ha)
  simp [Nat.shiftRight_eq_div_pow, h1, h2]
theorem toNat_w (a : Nat) (ha : a < 2^64) : (BitVec.ofNat 64 a).toNat = a := by
  simp; omega
theorem w_inj (a c : Nat) (ha : a < 2^64) (hc : c < 2^64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 c ↔ a = c := by
  constructor
  · intro e; have := congrArg BitVec.toNat e; rwa [toNat_w a ha, toNat_w c hc] at this
  · intro e; rw [e]

theorem byte_and63 (x : Byte) : x.setWidth 64 &&& 63#64 = BitVec.ofNat 64 (x.toNat % 64) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_and]
  have := x.isLt
  have h : (63 : Nat) = 2^6 - 1 := rfl
  rw [h, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem extend_fn (F G : Word → Byte) (lo i : Nat) (f : Nat → Byte) (old : Word → Byte)
    (v : Byte) (fit : lo + i < 2^64)
    (hs : ∀ a, G a = if lo ≤ a.toNat ∧ a.toNat < lo + i then f (a.toNat - lo) else old a)
    (hs' : ∀ a, F a = if a = BitVec.ofNat 64 (lo + i) then v else G a)
    (hv : v = f i) :
    ∀ a, F a = if lo ≤ a.toNat ∧ a.toNat < lo + (i + 1) then f (a.toNat - lo) else old a := by
  intro a
  rw [hs', hs]
  by_cases e : a = BitVec.ofNat 64 (lo + i)
  · have : a.toNat = lo + i := by rw [e, toNat_w _ fit]
    rw [if_pos e, if_pos (by omega), hv, show a.toNat - lo = i by omega]
  · have : a.toNat ≠ lo + i := by
      intro h; apply e; apply BitVec.eq_of_toNat_eq; rw [h, toNat_w _ fit]
    rw [if_neg e]
    by_cases r : lo ≤ a.toNat ∧ a.toNat < lo + i
    · rw [if_pos r, if_pos (by omega)]
    · rw [if_neg r, if_neg (by omega)]

theorem runs_loop (Inv : Nat → MachineState → Prop) (N : Nat) (st cy : Nat → Nat)
    (body : ∀ j < N, ∀ s, Inv j s → ∃ s', Inv (j + 1) s' ∧ Runs s s' (st j) (cy j)) (d : Nat) :
    ∀ j s, j + d = N → Inv j s →
      ∃ s', Inv N s' ∧ Runs s s' (∑ i ∈ Finset.Ico j N, st i) (∑ i ∈ Finset.Ico j N, cy i) := by
  induction d with
  | zero =>
    intro j s h inv
    subst h
    exact ⟨s, inv, by simpa using Runs.refl s⟩
  | succ d ih =>
    intro j s h inv
    obtain ⟨s1, inv1, run1⟩ := body j (by omega) s inv
    obtain ⟨s2, inv2, run2⟩ := ih (j + 1) s1 (by omega) inv1
    refine ⟨s2, inv2, ?_⟩
    have hlt : j < N := by omega
    rw [Finset.sum_eq_sum_Ico_succ_bot hlt st, Finset.sum_eq_sum_Ico_succ_bot hlt cy]
    exact run1.trans run2

/-! The proof buffer and the scratch area. -/

def scratch (base : Nat) : Nat := base + 8589934592
/-- Unpacked proof capacity: 498 * 2^24 + 30 * 256. -/
def capacityBytes : Nat := 8355061248
def count (k b : Nat) : Nat := 15*k + b
def rounded (k b : Nat) : Nat := 4 * ((count k b + 3) / 4)
def bodyLen (k b : Nat) : Nat := 48*k + 29*count k b

/-- Scratch byte `i` after gathering and zero-padding. -/
def gathered (P : List Byte) (k b i : Nat) : Byte :=
  if i < count k b then BitVec.ofNat 8 (ProofCodec.remainderBits P k i) else 0

/-- The unpacked proof bytes. -/
def Source (k b base : Nat) (P : List Byte) (s0 : MachineState) : Prop :=
  ∀ a : Word, base ≤ a.toNat → a.toNat < base + (498*k + 30*b) → s0.getByte a = P.getD (a.toNat - base) 0

structure Common (k base : Nat) (s : MachineState) : Prop where
  x5 : s.getReg .x5 = 1
  x10 : s.getReg .x10 = 0
  x16 : s.getReg .x16 = BitVec.ofNat 64 k
  x20 : s.getReg .x20 = BitVec.ofNat 64 base

structure CopyRegs (k b base : Nat) (s : MachineState) : Prop extends Common k base s where
  x8 : s.getReg .x8 = BitVec.ofNat 64 b
  x18 : s.getReg .x18 = BitVec.ofNat 64 (scratch base)
  x19 : s.getReg .x19 = BitVec.ofNat 64 (rounded k b)

theorem CopyRegs.keep {k b base : Nat} {s : MachineState} (regs : CopyRegs k b base s)
    (ts : List Nat) (h : ([.x5, .x10, .x16, .x20, .x8, .x18, .x19] : List Reg).all
      (fun r => !writesAny ts r) = true) : CopyRegs k b base (run s ts) := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h5, h10, h16, h20, h8, h18, h19⟩ := h
  exact ⟨⟨(run_keeps _ ts s h5).trans regs.x5, (run_keeps _ ts s h10).trans regs.x10,
    (run_keeps _ ts s h16).trans regs.x16, (run_keeps _ ts s h20).trans regs.x20⟩,
    (run_keeps _ ts s h8).trans regs.x8, (run_keeps _ ts s h18).trans regs.x18,
    (run_keeps _ ts s h19).trans regs.x19⟩

/-- Combined memory invariant during the single-pass copy and zero-padding phases. -/
def MemState (k b base : Nat) (P : List Byte) (s0 : MachineState) (dstLen scrLen : Nat)
    (s : MachineState) : Prop :=
  ∀ a : Word, s.getByte a =
    if base ≤ a.toNat ∧ a.toNat < base + dstLen then
      ProofCodec.packedByte P k (count k b) (a.toNat - base)
    else if scratch base ≤ a.toNat ∧ a.toNat < scratch base + scrLen then
      gathered P k b (a.toNat - scratch base)
    else s0.getByte a

theorem MemState.read_src {k b base dstLen scrLen : Nat} {P : List Byte} {s0 s : MachineState}
    (mem : MemState k b base P s0 dstLen scrLen s) (src : Source k b base P s0)
    (fits : 498*k + 30*b ≤ capacityBytes) (off : Nat) (hlo : dstLen ≤ off)
    (hhi : off < 498*k + 30*b) (fit : base + off < 2^64) :
    s.getByte (BitVec.ofNat 64 (base + off)) = P.getD off 0 := by
  rw [mem, toNat_w _ fit, if_neg (by omega),
    if_neg (by unfold scratch capacityBytes at *; omega),
    src _ (by rw [toNat_w _ fit]; omega) (by rw [toNat_w _ fit]; omega),
    toNat_w _ fit, Nat.add_sub_cancel_left]

theorem extend_scr {k b base dstLen scrLen : Nat} {P : List Byte} {s0 s s' : MachineState}
    (v : Byte) (hdst : base + dstLen ≤ scratch base) (fit : scratch base + scrLen < 2^64)
    (hs : MemState k b base P s0 dstLen scrLen s)
    (hs' : ∀ a, s'.getByte a = if a = BitVec.ofNat 64 (scratch base + scrLen) then v else s.getByte a)
    (hv : v = gathered P k b scrLen) :
    MemState k b base P s0 dstLen (scrLen + 1) s' := by
  intro a
  rw [hs', hs]
  by_cases e : a = BitVec.ofNat 64 (scratch base + scrLen)
  · have ha : a.toNat = scratch base + scrLen := by rw [e, toNat_w _ fit]
    rw [if_pos e, if_neg (by omega), if_pos (by omega), hv, show a.toNat - scratch base = scrLen by omega]
  · have hne : a.toNat ≠ scratch base + scrLen := by
      intro h; apply e; apply BitVec.eq_of_toNat_eq; rw [h, toNat_w _ fit]
    rw [if_neg e]
    by_cases h1 : base ≤ a.toNat ∧ a.toNat < base + dstLen
    · rw [if_pos h1, if_pos h1]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : scratch base ≤ a.toNat ∧ a.toNat < scratch base + scrLen
      · rw [if_pos h2, if_pos (by omega)]
      · rw [if_neg h2, if_neg (by omega)]

/-! ### Codec index arithmetic for the three copy regions. -/

theorem packed_head_byte (P : List Byte) (k b r i : Nat) (hr : r < k) (hi : i < 48) :
    ProofCodec.packedByte P k (count k b) (483*r + i) = P.getD (498*r + i) 0 := by
  unfold ProofCodec.packedByte ProofCodec.bodyLength ProofCodec.packedSource count
  rw [if_pos (by omega), if_pos (by omega)]
  have hdiv : (483*r + i) / 483 = r := by omega
  have hmod : (483*r + i) % 483 = i := by omega
  rw [hdiv, hmod, if_pos hi]

theorem packed_rec_digest_byte (P : List Byte) (k b r d i : Nat)
    (hr : r < k) (hd : d < 15) (hi : i < 29) :
    ProofCodec.packedByte P k (count k b) (483*r + 48 + 29*d + i) =
      P.getD (498*r + 48 + 30*d + i) 0 := by
  unfold ProofCodec.packedByte ProofCodec.bodyLength ProofCodec.packedSource count
  rw [if_pos (by omega), if_pos (by omega)]
  have hdiv : (483*r + 48 + 29*d + i) / 483 = r := by omega
  have hmod : (483*r + 48 + 29*d + i) % 483 = 48 + 29*d + i := by omega
  rw [hdiv, hmod, if_neg (by omega)]
  have hd1 : (48 + 29*d + i - 48) / 29 = d := by omega
  have hm1 : (48 + 29*d + i - 48) % 29 = i := by omega
  rw [hd1, hm1]

theorem packed_foot_digest_byte (P : List Byte) (k b f i : Nat) (hf : f < b) (hi : i < 29) :
    ProofCodec.packedByte P k (count k b) (483*k + 29*f + i) = P.getD (498*k + 30*f + i) 0 := by
  unfold ProofCodec.packedByte ProofCodec.bodyLength ProofCodec.packedSource count
  rw [if_pos (by omega), if_neg (by omega)]
  have hd1 : (483*k + 29*f + i - 483*k) / 29 = f := by omega
  have hm1 : (483*k + 29*f + i - 483*k) % 29 = i := by omega
  rw [hd1, hm1]

theorem gathered_rec_rem (P : List Byte) (k b r d : Nat) (hr : r < k) (hd : d < 15) :
    gathered P k b (15*r + d) = BitVec.ofNat 8 ((P.getD (498*r + 48 + 30*d + 29) 0).toNat % 64) := by
  unfold gathered ProofCodec.remainderBits ProofCodec.unpackedDigest count
  rw [if_pos (by omega), if_pos (by omega)]
  have h1 : (15*r + d) / 15 = r := by omega
  have h2 : (15*r + d) % 15 = d := by omega
  rw [h1, h2]

theorem gathered_foot_rem (P : List Byte) (k b f : Nat) (hf : f < b) :
    gathered P k b (15*k + f) = BitVec.ofNat 8 ((P.getD (498*k + 30*f + 29) 0).toNat % 64) := by
  unfold gathered ProofCodec.remainderBits ProofCodec.unpackedDigest count
  rw [if_pos (by omega), if_neg (by omega)]
  rw [show 15*k + f - 15*k = f by omega]

/-! ### Generic unrolled byte-copy runner (shared by 48-byte head and 29-byte digest). -/

theorem copy_pair_step (k b base start srcOff dstOff scrLen i : Nat) (P : List Byte)
    (s0 s : MachineState) (hi : i < 48) (hbound : start + 2*i + 1 < 227)
    (hpair : copyPair start i) (pc : s.pc = pcOf (start + 2*i))
    (x21 : s.getReg .x21 = BitVec.ofNat 64 (base + srcOff))
    (x22 : s.getReg .x22 = BitVec.ofNat 64 (base + dstOff))
    (hord : dstOff ≤ srcOff) (hsrc : srcOff + i < 498*k + 30*b)
    (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36)
    (src : Source k b base P s0)
    (mem : MemState k b base P s0 (dstOff + i) scrLen s)
    (hval : ProofCodec.packedByte P k (count k b) (dstOff + i) = P.getD (srcOff + i) 0) :
    ∃ s', Runs s s' 2 2 ∧ s'.pc = pcOf (start + 2*(i + 1)) ∧
      (∀ r, r ≠ .x23 → s'.getReg r = s.getReg r) ∧
      MemState k b base P s0 (dstOff + (i + 1)) scrLen s' := by
  have fits' := fits
  unfold capacityBytes at fits'
  have h1 := hpair.1
  have h2 := hpair.2
  have hse := se12_small i hi
  have hsrcAddr : s.getReg .x21 + signExtend12 (BitVec.ofNat 12 i) =
      BitVec.ofNat 64 (base + (srcOff + i)) := by
    rw [x21, hse, w_add, Nat.add_assoc]
  have hdstAddr : s.getReg .x22 + signExtend12 (BitVec.ofNat 12 i) =
      BitVec.ofNat 64 (base + (dstOff + i)) := by
    rw [x22, hse, w_add, Nat.add_assoc]
  have hr1 : Runs s (execInstrBr s (instrAt (start + 2*i))) 1 1 := by
    have r := runs_step s (start + 2*i) (by omega) pc (by rw [h1]; rfl) (by
      rw [h1]; simp only [memoryArgumentsValid, memAccess, hsrcAddr]
      apply accessValid_of; rw [toNat_w _ (by omega)]; omega)
    exact r.cast rfl (by unfold cost; rw [h1]; rfl)
  let s1 := execInstrBr s (instrAt (start + 2*i))
  have hrd : s.getByte (BitVec.ofNat 64 (base + (srcOff + i))) = P.getD (srcOff + i) 0 :=
    mem.read_src src fits (srcOff + i) (by omega) hsrc (by omega)
  have hs1pc : s1.pc = pcOf (start + 2*i + 1) := by
    simp [s1, h1, execInstrBr, pc]
  have hs1x22 : s1.getReg .x22 = BitVec.ofNat 64 (base + dstOff) := by
    simp [s1, h1, execInstrBr, x22]
  have hs1x23 : s1.getReg .x23 = (P.getD (srcOff + i) 0).setWidth 64 := by
    simp [s1, h1, execInstrBr, hsrcAddr, hrd]
  have hs1mem : s1.mem = s.mem := by
    simp [s1, h1, execInstrBr, mem_setReg', MachineState.setPC]
  have hs1dstAddr : s1.getReg .x22 + signExtend12 (BitVec.ofNat 12 i) =
      BitVec.ofNat 64 (base + (dstOff + i)) := by
    rw [hs1x22, hse, w_add, Nat.add_assoc]
  have hr2 : Runs s1 (execInstrBr s1 (instrAt (start + 2*i + 1))) 1 1 := by
    have r := runs_step s1 (start + 2*i + 1) hbound hs1pc (by rw [h2]; rfl) (by
      rw [h2]; simp only [memoryArgumentsValid, memAccess, hs1dstAddr]
      apply accessValid_of; rw [toNat_w _ (by omega)]; omega)
    exact r.cast rfl (by unfold cost; rw [h2]; rfl)
  let s2 := execInstrBr s1 (instrAt (start + 2*i + 1))
  refine ⟨s2, hr1.trans hr2, ?_, ?_, ?_⟩
  · simp [s2, h2, execInstrBr, hs1pc]; exact congrArg pcOf (by omega)
  · intro r hr
    have k2 : s2.getReg r = s1.getReg r := by simp [s2, h2, execInstrBr]
    have k1 : s1.getReg r = s.getReg r := by
      simp [s1, h1, execInstrBr, Ne.symm hr]
    exact k2.trans k1
  · have hmem1 : ∀ a, s1.getByte a =
        if base ≤ a.toNat ∧ a.toNat < base + (dstOff + i) then
          ProofCodec.packedByte P k (count k b) (a.toNat - base)
        else if scratch base ≤ a.toNat ∧ a.toNat < scratch base + scrLen then
          gathered P k b (a.toNat - scratch base)
        else s0.getByte a := fun a => (getByte_of_mem hs1mem a).trans (mem a)
    have hmem2 := extend_fn s2.getByte s1.getByte base (dstOff + i)
      (fun p => ProofCodec.packedByte P k (count k b) p)
      (fun a => if scratch base ≤ a.toNat ∧ a.toNat < scratch base + scrLen then
        gathered P k b (a.toNat - scratch base) else s0.getByte a)
      (P.getD (srcOff + i) 0) (by omega) hmem1 (by
        intro a
        simp [s2, h2, execInstrBr, hs1dstAddr, hs1x23, setWidth_setWidth_byte]) hval.symm
    intro a
    simpa [Nat.add_assoc] using hmem2 a

theorem copy_bytes_run (k b base start srcOff dstOff scrLen m : Nat) (P : List Byte)
    (s0 s : MachineState) (hm : m ≤ 48) (hbound : start + 2*m ≤ 227)
    (hpairs : ∀ i < m, copyPair start i) (pc : s.pc = pcOf start)
    (x21 : s.getReg .x21 = BitVec.ofNat 64 (base + srcOff))
    (x22 : s.getReg .x22 = BitVec.ofNat 64 (base + dstOff))
    (hord : dstOff ≤ srcOff) (hsrc : srcOff + m ≤ 498*k + 30*b)
    (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36)
    (src : Source k b base P s0)
    (mem : MemState k b base P s0 dstOff scrLen s)
    (hvals : ∀ i < m, ProofCodec.packedByte P k (count k b) (dstOff + i) = P.getD (srcOff + i) 0) :
    ∃ s', Runs s s' (2*m) (2*m) ∧ s'.pc = pcOf (start + 2*m) ∧
      (∀ r, r ≠ .x23 → s'.getReg r = s.getReg r) ∧
      MemState k b base P s0 (dstOff + m) scrLen s' := by
  let Inv : Nat → MachineState → Prop := fun i u =>
    u.pc = pcOf (start + 2*i) ∧
    (∀ r, r ≠ .x23 → u.getReg r = s.getReg r) ∧
    MemState k b base P s0 (dstOff + i) scrLen u
  obtain ⟨s', inv', ran⟩ := runs_loop Inv m (fun _ => 2) (fun _ => 2) (by
    intro i hi u ⟨upc, uregs, umem⟩
    obtain ⟨u', r', pc', regs', mem'⟩ := copy_pair_step k b base start srcOff dstOff scrLen i P s0 u
      (by omega) (by omega) (hpairs i hi) upc
      ((uregs .x21 (by decide)).trans x21) ((uregs .x22 (by decide)).trans x22)
      hord (by omega) fits room src umem (hvals i hi)
    exact ⟨u', ⟨pc', fun r hr => (regs' r hr).trans (uregs r hr), mem'⟩, r'⟩)
    m 0 s (by omega) ⟨by simpa using pc, fun _ _ => rfl, by simpa using mem⟩
  refine ⟨s', ran.cast ?_ ?_, inv'.1, inv'.2.1, inv'.2.2⟩ <;> simp [Nat.mul_comm]

/-! ### Shared digest loop (used for both 15 record digests and `b` footer digests). -/

structure DigestInv (k b base : Nat) (P : List Byte) (s0 : MachineState)
    (srcBase dstBase scrBase lim inRec rVal : Nat) (d : Nat) (s : MachineState) : Prop where
  regs : CopyRegs k b base s
  pc : s.pc = if d < lim then pcOf 121 else pcOf 187
  x7 : s.getReg .x7 = BitVec.ofNat 64 rVal
  x9 : s.getReg .x9 = BitVec.ofNat 64 d
  x21 : s.getReg .x21 = BitVec.ofNat 64 (base + (srcBase + 30*d))
  x22 : s.getReg .x22 = BitVec.ofNat 64 (base + (dstBase + 29*d))
  x26 : s.getReg .x26 = BitVec.ofNat 64 (scratch base + (scrBase + d))
  x28 : s.getReg .x28 = BitVec.ofNat 64 inRec
  x30 : s.getReg .x30 = BitVec.ofNat 64 lim
  mem : MemState k b base P s0 (dstBase + 29*d) (scrBase + d) s

def digestBody : List Nat := [179, 180, 181, 182, 183, 184, 185]

set_option maxHeartbeats 800000 in
theorem digest_iter (k b base : Nat) (P : List Byte) (s0 s : MachineState)
    (srcBase dstBase scrBase lim inRec rVal d : Nat)
    (inv : DigestInv k b base P s0 srcBase dstBase scrBase lim inRec rVal d s)
    (hd : d < lim) (hord : dstBase + 29*d ≤ srcBase + 30*d)
    (hsrc : srcBase + 30*(d + 1) ≤ 498*k + 30*b)
    (hscr : scrBase + lim ≤ count k b)
    (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36)
    (src : Source k b base P s0)
    (hbody : ∀ i < 29, ProofCodec.packedByte P k (count k b) (dstBase + 29*d + i) =
      P.getD (srcBase + 30*d + i) 0)
    (hrem : gathered P k b (scrBase + d) =
      BitVec.ofNat 8 ((P.getD (srcBase + 30*d + 29) 0).toNat % 64)) :
    ∃ s', DigestInv k b base P s0 srcBase dstBase scrBase lim inRec rVal (d + 1) s' ∧
      Runs s s' 66 66 := by
  have fits' := fits
  unfold capacityBytes at fits'
  unfold count at hscr
  have hpc : s.pc = pcOf 121 := by rw [inv.pc, if_pos hd]
  obtain ⟨u, rCopy, upc, ukeep, umem⟩ := copy_bytes_run k b base 121 (srcBase + 30*d) (dstBase + 29*d)
    (scrBase + d) 29 P s0 s (by omega) (by decide) digest_copy_pairs hpc inv.x21 inv.x22
    hord (by omega) fits room src inv.mem hbody
  have upc' : u.pc = pcOf 179 := by simpa using upc
  have ux7 : u.getReg .x7 = BitVec.ofNat 64 rVal := (ukeep .x7 (by decide)).trans inv.x7
  have ux9 : u.getReg .x9 = BitVec.ofNat 64 d := (ukeep .x9 (by decide)).trans inv.x9
  have ux21 : u.getReg .x21 = BitVec.ofNat 64 (base + (srcBase + 30*d)) :=
    (ukeep .x21 (by decide)).trans inv.x21
  have ux22 : u.getReg .x22 = BitVec.ofNat 64 (base + (dstBase + 29*d)) :=
    (ukeep .x22 (by decide)).trans inv.x22
  have ux26 : u.getReg .x26 = BitVec.ofNat 64 (scratch base + (scrBase + d)) :=
    (ukeep .x26 (by decide)).trans inv.x26
  have ux28 : u.getReg .x28 = BitVec.ofNat 64 inRec := (ukeep .x28 (by decide)).trans inv.x28
  have ux30 : u.getReg .x30 = BitVec.ofNat 64 lim := (ukeep .x30 (by decide)).trans inv.x30
  have uregs : CopyRegs k b base u := ⟨⟨(ukeep .x5 (by decide)).trans inv.regs.x5,
    (ukeep .x10 (by decide)).trans inv.regs.x10, (ukeep .x16 (by decide)).trans inv.regs.x16,
    (ukeep .x20 (by decide)).trans inv.regs.x20⟩, (ukeep .x8 (by decide)).trans inv.regs.x8,
    (ukeep .x18 (by decide)).trans inv.regs.x18, (ukeep .x19 (by decide)).trans inv.regs.x19⟩
  have hbyte29 : u.getByte (BitVec.ofNat 64 (base + (srcBase + 30*d) + 29)) =
      P.getD (srcBase + 30*d + 29) 0 := by
    rw [Nat.add_assoc]
    exact umem.read_src src fits (srcBase + 30*d + 29) (by omega) (by omega) (by omega)
  have hokB : PathOK u digestBody := by
    simp (disch := omega) [PathOK, digestBody, execInstrBr, upc', ux21, ux26,
      ordinaryInstr, memoryArgumentsValid, memAccess, w_add]
    refine ⟨?_, ?_⟩
    · apply accessValid_of; rw [toNat_w _ (by omega)]; omega
    · apply accessValid_of; rw [toNat_w _ (by unfold scratch; omega)]; unfold scratch; omega
  have rB : Runs u (run u digestBody) 7 7 := (runs_path digestBody u hokB).cast rfl (by decide)
  let v := run u digestBody
  have vpc : v.pc = pcOf 186 := by simp [v, run, digestBody, execInstrBr, upc']
  have vx9 : v.getReg .x9 = BitVec.ofNat 64 (d + 1) := by simp [v, run, digestBody, execInstrBr, ux9, w_add]
  have vx21 : v.getReg .x21 = BitVec.ofNat 64 (base + (srcBase + 30*(d + 1))) := by
    simp [v, run, digestBody, execInstrBr, ux21, w_add]; exact congrArg _ (by omega)
  have vx22 : v.getReg .x22 = BitVec.ofNat 64 (base + (dstBase + 29*(d + 1))) := by
    simp [v, run, digestBody, execInstrBr, ux22, w_add]; exact congrArg _ (by omega)
  have vx26 : v.getReg .x26 = BitVec.ofNat 64 (scratch base + (scrBase + (d + 1))) := by
    simp [v, run, digestBody, execInstrBr, ux26, w_add]; exact congrArg _ (by omega)
  have vx30 : v.getReg .x30 = BitVec.ofNat 64 lim := (run_keeps .x30 digestBody u (by decide)).trans ux30
  have vregs : CopyRegs k b base v := uregs.keep digestBody (by decide)
  have hokBr : PathOK v [186] := by
    simp [PathOK, execInstrBr, vpc, ordinaryInstr, memoryArgumentsValid, memAccess]
  have rBr : Runs v (run v [186]) 1 1 := (runs_path [186] v hokBr).cast rfl (by decide)
  let w := run v [186]
  refine ⟨w, ⟨vregs.keep [186] (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ((rCopy.trans rB).trans rBr).cast (by omega) (by omega)⟩
  · by_cases hlt : d + 1 < lim
    · have hne : BitVec.ofNat 64 (d + 1) ≠ BitVec.ofNat 64 lim := by
        rw [Ne, w_inj _ _ (by omega) (by omega)]; omega
      rw [if_pos hlt]
      simp [w, run, execInstrBr, vpc, vx9, vx30, hne]
    · have heq : d + 1 = lim := by omega
      rw [if_neg hlt]
      simp [w, run, execInstrBr, vpc, vx9, vx30, heq]
  · exact (run_keeps .x7 [186] v (by decide)).trans ((run_keeps .x7 digestBody u (by decide)).trans ux7)
  · exact (run_keeps .x9 [186] v (by decide)).trans vx9
  · exact (run_keeps .x21 [186] v (by decide)).trans vx21
  · exact (run_keeps .x22 [186] v (by decide)).trans vx22
  · exact (run_keeps .x26 [186] v (by decide)).trans vx26
  · exact (run_keeps .x28 [186] v (by decide)).trans ((run_keeps .x28 digestBody u (by decide)).trans ux28)
  · exact (run_keeps .x30 [186] v (by decide)).trans vx30
  · have hmemV := extend_scr (k := k) (b := b) (base := base) (dstLen := dstBase + 29*d + 29)
      (scrLen := scrBase + d) (P := P) (s0 := s0) (s := u) (s' := v)
      (BitVec.ofNat 8 ((P.getD (srcBase + 30*d + 29) 0).toNat % 64))
      (by unfold scratch; omega) (by unfold scratch; omega) umem (by
        intro a
        simp [v, run, digestBody, execInstrBr, ux21, ux26, w_add, hbyte29, byte_and63, truncate_w]) hrem.symm
    intro a
    rw [getByte_of_mem (run_mem [186] v (by decide))]
    simpa [show dstBase + 29*(d + 1) = dstBase + 29*d + 29 by omega,
      show scrBase + (d + 1) = scrBase + d + 1 by omega] using hmemV a

theorem digest_loop (k b base : Nat) (P : List Byte) (s0 s : MachineState)
    (srcBase dstBase scrBase lim inRec rVal : Nat)
    (inv : DigestInv k b base P s0 srcBase dstBase scrBase lim inRec rVal 0 s)
    (hord : dstBase ≤ srcBase) (hsrc : srcBase + 30*lim ≤ 498*k + 30*b)
    (hscr : scrBase + lim ≤ count k b)
    (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36)
    (src : Source k b base P s0)
    (hbody : ∀ d < lim, ∀ i < 29, ProofCodec.packedByte P k (count k b) (dstBase + 29*d + i) =
      P.getD (srcBase + 30*d + i) 0)
    (hrem : ∀ d < lim, gathered P k b (scrBase + d) =
      BitVec.ofNat 8 ((P.getD (srcBase + 30*d + 29) 0).toNat % 64)) :
    ∃ s', DigestInv k b base P s0 srcBase dstBase scrBase lim inRec rVal lim s' ∧
      Runs s s' (66 * lim) (66 * lim) := by
  obtain ⟨s', inv', ran⟩ := runs_loop
    (fun d u => DigestInv k b base P s0 srcBase dstBase scrBase lim inRec rVal d u)
    lim (fun _ => 66) (fun _ => 66)
    (fun d hd u hu => digest_iter k b base P s0 u srcBase dstBase scrBase lim inRec rVal d hu
      hd (by omega) (by omega) hscr fits room src (hbody d hd) (hrem d hd))
    lim 0 s (by omega) inv
  refine ⟨s', inv', ran.cast ?_ ?_⟩ <;> simp [Nat.mul_comm]

/-! ### Record loop: `k` records, each copying a 48-byte head and 15 digests. -/

structure RecordInv (k b base : Nat) (P : List Byte) (s0 : MachineState) (r : Nat) (s : MachineState) : Prop where
  regs : CopyRegs k b base s
  pc : s.pc = pcOf 20
  x7 : s.getReg .x7 = BitVec.ofNat 64 r
  x21 : s.getReg .x21 = BitVec.ofNat 64 (base + 498*r)
  x22 : s.getReg .x22 = BitVec.ofNat 64 (base + 483*r)
  x26 : s.getReg .x26 = BitVec.ofNat 64 (scratch base + 15*r)
  x28 : s.getReg .x28 = 1#64
  x30 : s.getReg .x30 = 15#64
  bound : r ≤ k
  mem : MemState k b base P s0 (483*r) (15*r) s

def headAfter : List Nat := [117, 118, 119, 120]

set_option maxHeartbeats 800000 in
theorem record_iter (k b base : Nat) (P : List Byte) (s0 s : MachineState) (r : Nat)
    (inv : RecordInv k b base P s0 r s) (hr : r < k)
    (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36)
    (src : Source k b base P s0) :
    ∃ s', RecordInv k b base P s0 (r + 1) s' ∧ Runs s s' 1092 1092 := by
  have fits' := fits
  unfold capacityBytes at fits'
  have hne : BitVec.ofNat 64 r ≠ BitVec.ofNat 64 k := by
    rw [Ne, w_inj _ _ (by omega) (by omega)]; omega
  -- Step 1: BEQ x7 x16 not taken (1 step)
  have hok0 : PathOK s [20] := by
    simp [PathOK, execInstrBr, inv.pc, inv.x7, inv.regs.x16, hne, ordinaryInstr,
      memoryArgumentsValid, memAccess]
  have r0 : Runs s (run s [20]) 1 1 := (runs_path [20] s hok0).cast rfl (by decide)
  let s1 := run s [20]
  have hs1pc : s1.pc = pcOf 21 := by simp [s1, run, execInstrBr, inv.pc, inv.x7, inv.regs.x16, hne]
  have hs1x21 : s1.getReg .x21 = BitVec.ofNat 64 (base + 498*r) :=
    (run_keeps .x21 [20] s (by decide)).trans inv.x21
  have hs1x22 : s1.getReg .x22 = BitVec.ofNat 64 (base + 483*r) :=
    (run_keeps .x22 [20] s (by decide)).trans inv.x22
  have hs1mem : MemState k b base P s0 (483*r) (15*r) s1 :=
    fun a => (getByte_of_mem (run_mem [20] s (by decide)) a).trans (inv.mem a)
  -- Step 2: Unrolled 48-byte head copy (96 steps)
  obtain ⟨s2, rHead, hs2pc, hs2keep, hs2mem⟩ := copy_bytes_run k b base 21 (498*r) (483*r) (15*r) 48
    P s0 s1 (by omega) (by decide) head_copy_pairs hs1pc hs1x21 hs1x22
    (by omega) (by omega) fits room src hs1mem (fun i hi => packed_head_byte P k b r i hr hi)
  have hs2pc' : s2.pc = pcOf 117 := by simpa using hs2pc
  have hs2regs : CopyRegs k b base s2 := ⟨⟨
    (hs2keep .x5 (by decide)).trans ((run_keeps .x5 [20] s (by decide)).trans inv.regs.x5),
    (hs2keep .x10 (by decide)).trans ((run_keeps .x10 [20] s (by decide)).trans inv.regs.x10),
    (hs2keep .x16 (by decide)).trans ((run_keeps .x16 [20] s (by decide)).trans inv.regs.x16),
    (hs2keep .x20 (by decide)).trans ((run_keeps .x20 [20] s (by decide)).trans inv.regs.x20)⟩,
    (hs2keep .x8 (by decide)).trans ((run_keeps .x8 [20] s (by decide)).trans inv.regs.x8),
    (hs2keep .x18 (by decide)).trans ((run_keeps .x18 [20] s (by decide)).trans inv.regs.x18),
    (hs2keep .x19 (by decide)).trans ((run_keeps .x19 [20] s (by decide)).trans inv.regs.x19)⟩
  have hs2x7 : s2.getReg .x7 = BitVec.ofNat 64 r :=
    (hs2keep .x7 (by decide)).trans ((run_keeps .x7 [20] s (by decide)).trans inv.x7)
  have hs2x21 : s2.getReg .x21 = BitVec.ofNat 64 (base + 498*r) := (hs2keep .x21 (by decide)).trans hs1x21
  have hs2x22 : s2.getReg .x22 = BitVec.ofNat 64 (base + 483*r) := (hs2keep .x22 (by decide)).trans hs1x22
  have hs2x26 : s2.getReg .x26 = BitVec.ofNat 64 (scratch base + 15*r) :=
    (hs2keep .x26 (by decide)).trans ((run_keeps .x26 [20] s (by decide)).trans inv.x26)
  have hs2x28 : s2.getReg .x28 = 1#64 :=
    (hs2keep .x28 (by decide)).trans ((run_keeps .x28 [20] s (by decide)).trans inv.x28)
  have hs2x30 : s2.getReg .x30 = 15#64 :=
    (hs2keep .x30 (by decide)).trans ((run_keeps .x30 [20] s (by decide)).trans inv.x30)
  -- Step 3: Advance pointers after head (4 steps)
  have hok3 : PathOK s2 headAfter := by
    simp [PathOK, headAfter, execInstrBr, hs2pc', ordinaryInstr, memoryArgumentsValid, memAccess]
  have r3 : Runs s2 (run s2 headAfter) 4 4 := (runs_path headAfter s2 hok3).cast rfl (by decide)
  let s3 := run s2 headAfter
  have hdig0 : DigestInv k b base P s0 (498*r + 48) (483*r + 48) (15*r) 15 1 (r + 1) 0 s3 := by
    refine ⟨hs2regs.keep headAfter (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [s3, run, headAfter, execInstrBr, hs2pc']
    · simp [s3, run, headAfter, execInstrBr, hs2x7, w_add]
    · simp [s3, run, headAfter, execInstrBr]
    · simp [s3, run, headAfter, execInstrBr, hs2x21, w_add, Nat.add_assoc]
    · simp [s3, run, headAfter, execInstrBr, hs2x22, w_add, Nat.add_assoc]
    · simpa using (run_keeps .x26 headAfter s2 (by decide)).trans hs2x26
    · exact (run_keeps .x28 headAfter s2 (by decide)).trans hs2x28
    · exact (run_keeps .x30 headAfter s2 (by decide)).trans hs2x30
    · intro a
      simpa using (getByte_of_mem (run_mem headAfter s2 (by decide)) a).trans (hs2mem a)
  -- Step 4: 15 digests (990 steps)
  obtain ⟨s4, hs4, rDig⟩ := digest_loop k b base P s0 s3 (498*r + 48) (483*r + 48) (15*r) 15 1 (r + 1)
    hdig0 (by omega) (by omega) (by unfold count; omega) fits room src
    (fun d hd i hi => packed_rec_digest_byte P k b r d i hr hd hi)
    (fun d hd => gathered_rec_rem P k b r d hr hd)
  -- Step 5: BNE x28 x0 taken back to recLoop (1 step)
  have hs4pc : s4.pc = pcOf 187 := by simpa using hs4.pc
  have hok5 : PathOK s4 [187] := by
    simp [PathOK, execInstrBr, hs4pc, hs4.x28, ordinaryInstr, memoryArgumentsValid, memAccess]
  have r5 : Runs s4 (run s4 [187]) 1 1 := (runs_path [187] s4 hok5).cast rfl (by decide)
  let s5 := run s4 [187]
  refine ⟨s5, ⟨hs4.regs.keep [187] (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_⟩,
    ((((r0.trans rHead).trans r3).trans rDig).trans r5).cast (by omega) (by omega)⟩
  · simp [s5, run, execInstrBr, hs4pc, hs4.x28]
  · exact (run_keeps .x7 [187] s4 (by decide)).trans hs4.x7
  · rw [run_keeps .x21 [187] s4 (by decide), hs4.x21]; exact congrArg _ (by omega)
  · rw [run_keeps .x22 [187] s4 (by decide), hs4.x22]; exact congrArg _ (by omega)
  · rw [run_keeps .x26 [187] s4 (by decide), hs4.x26]; exact congrArg _ (by omega)
  · exact (run_keeps .x28 [187] s4 (by decide)).trans hs4.x28
  · exact (run_keeps .x30 [187] s4 (by decide)).trans hs4.x30
  · intro a
    simpa [show 483*(r + 1) = 483*r + 48 + 29*15 by omega,
      show 15*(r + 1) = 15*r + 15 by omega] using
      (getByte_of_mem (run_mem [187] s4 (by decide)) a).trans (hs4.mem a)

theorem record_loop (k b base : Nat) (P : List Byte) (s0 s : MachineState)
    (inv : RecordInv k b base P s0 0 s)
    (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36)
    (src : Source k b base P s0) :
    ∃ s', RecordInv k b base P s0 k s' ∧ Runs s s' (1092 * k) (1092 * k) := by
  obtain ⟨s', inv', ran⟩ := runs_loop (fun r u => RecordInv k b base P s0 r u) k
    (fun _ => 1092) (fun _ => 1092)
    (fun r hr u hu => record_iter k b base P s0 u r hu hr fits room src)
    k 0 s (by omega) inv
  refine ⟨s', inv', ran.cast ?_ ?_⟩ <;> simp [Nat.mul_comm]

/-! ### Footer phase and scratch zero-padding phase. -/

structure PadInv (k b base : Nat) (P : List Byte) (s0 : MachineState) (j : Nat) (s : MachineState) : Prop where
  regs : CopyRegs k b base s
  pc : s.pc = pcOf 195
  x22 : s.getReg .x22 = BitVec.ofNat 64 (base + bodyLen k b)
  x25 : s.getReg .x25 = BitVec.ofNat 64 (scratch base + rounded k b)
  x26 : s.getReg .x26 = BitVec.ofNat 64 (scratch base + j)
  lo : count k b ≤ j
  hi : j ≤ rounded k b
  mem : MemState k b base P s0 (bodyLen k b) j s

def footerSteps (b : Nat) : Nat := if b = 0 then 4 else 66*b + 9

set_option maxHeartbeats 800000 in
theorem footer_phase (k b base : Nat) (P : List Byte) (s0 s : MachineState)
    (inv : RecordInv k b base P s0 k s)
    (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36)
    (src : Source k b base P s0) :
    ∃ s', PadInv k b base P s0 (count k b) s' ∧ Runs s s' (footerSteps b) (footerSteps b) := by
  have fits' := fits
  unfold capacityBytes at fits'
  by_cases hb : b = 0
  · subst hb
    let p0 : List Nat := [20, 189, 190, 194]
    have hok : PathOK s p0 := by
      simp [PathOK, p0, execInstrBr, inv.pc, inv.x7, inv.regs.x16, inv.regs.x8,
        ordinaryInstr, memoryArgumentsValid, memAccess]
    have ran : Runs s (run s p0) 4 4 := (runs_path p0 s hok).cast rfl (by decide)
    refine ⟨run s p0, ⟨inv.regs.keep p0 (by decide), ?_, ?_, ?_, ?_, by omega, by unfold rounded count; omega, ?_⟩,
      ran.cast (by simp [footerSteps]) (by simp [footerSteps])⟩
    · simp [run, p0, execInstrBr, inv.pc, inv.x7, inv.regs.x16, inv.regs.x8]
    · rw [run_keeps .x22 p0 s (by decide), inv.x22]; exact congrArg _ (by unfold bodyLen count; omega)
    · simp [run, p0, execInstrBr, inv.pc, inv.x7, inv.regs.x16, inv.regs.x8, inv.regs.x18, inv.regs.x19, w_add]
    · rw [run_keeps .x26 p0 s (by decide), inv.x26]; exact congrArg _ (by unfold count; omega)
    · intro a
      simpa [show bodyLen k 0 = 483*k by unfold bodyLen count; omega,
        show count k 0 = 15*k by unfold count; omega] using
        (getByte_of_mem (run_mem p0 s (by decide)) a).trans (inv.mem a)
  · have hne : BitVec.ofNat 64 b ≠ 0#64 := by
      rw [Ne, show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, w_inj _ _ (by omega) (by decide)]
      exact hb
    let pEnter : List Nat := [20, 189, 190, 191, 192, 193]
    have hok1 : PathOK s pEnter := by
      simp [PathOK, pEnter, execInstrBr, inv.pc, inv.x7, inv.regs.x16, inv.regs.x8, hne,
        ordinaryInstr, memoryArgumentsValid, memAccess]
    have r1 : Runs s (run s pEnter) 6 6 := (runs_path pEnter s hok1).cast rfl (by decide)
    let s1 := run s pEnter
    have hdig0 : DigestInv k b base P s0 (498*k) (483*k) (15*k) b 0 k 0 s1 := by
      refine ⟨inv.regs.keep pEnter (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [if_pos (by omega)]
        simp [s1, run, pEnter, execInstrBr, inv.pc, inv.x7, inv.regs.x16, inv.regs.x8, hne]
      · exact (run_keeps .x7 pEnter s (by decide)).trans inv.x7
      · simp [s1, run, pEnter, execInstrBr, inv.x7, inv.regs.x16, inv.regs.x8, hne]
      · simpa using (run_keeps .x21 pEnter s (by decide)).trans inv.x21
      · simpa using (run_keeps .x22 pEnter s (by decide)).trans inv.x22
      · simpa using (run_keeps .x26 pEnter s (by decide)).trans inv.x26
      · simp [s1, run, pEnter, execInstrBr, inv.x7, inv.regs.x16, inv.regs.x8, hne]
      · simp [s1, run, pEnter, execInstrBr, inv.x7, inv.regs.x16, inv.regs.x8, hne]
      · intro a
        simpa using (getByte_of_mem (run_mem pEnter s (by decide)) a).trans (inv.mem a)
    obtain ⟨s2, hs2, rDig⟩ := digest_loop k b base P s0 s1 (498*k) (483*k) (15*k) b 0 k
      hdig0 (by omega) (by omega) (by unfold count; omega) fits room src
      (fun f hf i hi => packed_foot_digest_byte P k b f i hf hi)
      (fun f hf => gathered_foot_rem P k b f hf)
    have hs2pc : s2.pc = pcOf 187 := by simpa using hs2.pc
    let pExit : List Nat := [187, 188, 194]
    have hok3 : PathOK s2 pExit := by
      simp [PathOK, pExit, execInstrBr, hs2pc, hs2.x28, ordinaryInstr, memoryArgumentsValid, memAccess]
    have r3 : Runs s2 (run s2 pExit) 3 3 := (runs_path pExit s2 hok3).cast rfl (by decide)
    let s3 := run s2 pExit
    refine ⟨s3, ⟨hs2.regs.keep pExit (by decide), ?_, ?_, ?_, ?_, by omega, by unfold rounded count; omega, ?_⟩,
      ((r1.trans rDig).trans r3).cast (by simp [footerSteps, hb]; omega) (by simp [footerSteps, hb]; omega)⟩
    · simp [s3, run, pExit, execInstrBr, hs2pc, hs2.x28]
    · rw [run_keeps .x22 pExit s2 (by decide), hs2.x22]; exact congrArg _ (by unfold bodyLen count; omega)
    · simp [s3, run, pExit, execInstrBr, hs2pc, hs2.x28, hs2.regs.x18, hs2.regs.x19, w_add]
    · rw [run_keeps .x26 pExit s2 (by decide), hs2.x26]; exact congrArg _ (by unfold count; omega)
    · intro a
      simpa [show bodyLen k b = 483*k + 29*b by unfold bodyLen count; omega,
        show count k b = 15*k + b by unfold count; omega] using
        (getByte_of_mem (run_mem pExit s2 (by decide)) a).trans (hs2.mem a)

def padBody : List Nat := [195, 196, 197, 198]

set_option maxHeartbeats 800000 in
theorem pad_iter (k b base : Nat) (P : List Byte) (s0 s : MachineState) (j : Nat)
    (inv : PadInv k b base P s0 j s) (hj : j < rounded k b)
    (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36) :
    ∃ s', PadInv k b base P s0 (j + 1) s' ∧ Runs s s' 4 4 := by
  have fits' := fits
  unfold capacityBytes at fits'
  have hj' := hj
  unfold rounded count at hj'
  have hne : BitVec.ofNat 64 (scratch base + j) ≠ BitVec.ofNat 64 (scratch base + rounded k b) := by
    rw [Ne, w_inj _ _ (by unfold scratch; omega) (by unfold scratch rounded count; omega)]; omega
  have hok : PathOK s padBody := by
    simp [PathOK, padBody, execInstrBr, inv.pc, inv.x26, inv.x25, hne,
      ordinaryInstr, memoryArgumentsValid, memAccess]
    apply accessValid_of; rw [toNat_w _ (by unfold scratch; omega)]; unfold scratch; omega
  have ran : Runs s (run s padBody) 4 4 := (runs_path padBody s hok).cast rfl (by decide)
  refine ⟨run s padBody, ⟨inv.regs.keep padBody (by decide), ?_, ?_, ?_, ?_, by have := inv.lo; omega, by omega, ?_⟩, ran⟩
  · simp [run, padBody, execInstrBr, inv.pc, inv.x26, inv.x25, hne]
  · exact (run_keeps .x22 padBody s (by decide)).trans inv.x22
  · exact (run_keeps .x25 padBody s (by decide)).trans inv.x25
  · simp [run, padBody, execInstrBr, inv.pc, inv.x26, inv.x25, hne, w_add, Nat.add_assoc]
  · have hgat : gathered P k b j = 0#8 := by
      unfold gathered; rw [if_neg (by have := inv.lo; omega)]; rfl
    exact extend_scr (k := k) (b := b) (base := base) (dstLen := bodyLen k b) (scrLen := j)
      (P := P) (s0 := s0) (s := s) (s' := run s padBody) 0#8
      (by unfold bodyLen count scratch; omega) (by unfold scratch; omega) inv.mem (by
        intro a
        simp [run, padBody, execInstrBr, inv.pc, inv.x26, inv.x25, hne, w_add, truncate_w]) hgat.symm

theorem pad_loop (k b base : Nat) (P : List Byte) (s0 s : MachineState)
    (inv : PadInv k b base P s0 (count k b) s)
    (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36) :
    ∃ s', PadInv k b base P s0 (rounded k b) s' ∧
      Runs s s' (4 * (rounded k b - count k b)) (4 * (rounded k b - count k b)) := by
  obtain ⟨s', inv', ran⟩ := runs_loop (fun j u => PadInv k b base P s0 j u) (rounded k b)
    (fun _ => 4) (fun _ => 4)
    (fun j hj u hu => pad_iter k b base P s0 u j hu hj fits room)
    (rounded k b - count k b) (count k b) s (by unfold rounded; omega) inv
  refine ⟨s', inv', ran.cast ?_ ?_⟩ <;> simp [Nat.mul_comm]

/-! ### Remainder loop: four six-bit remainders become three bytes. -/

def gbits (P : List Byte) (k b j : Nat) : Nat :=
  if j < count k b then ProofCodec.remainderBits P k j else 0

theorem gbits_lt (P : List Byte) (k b j : Nat) : gbits P k b j < 64 := by
  unfold gbits ProofCodec.remainderBits; split_ifs <;> omega

theorem gathered_setWidth (P : List Byte) (k b j : Nat) :
    (gathered P k b j).setWidth 64 = BitVec.ofNat 64 (gbits P k b j) := by
  apply BitVec.eq_of_toNat_eq
  have := gbits_lt P k b j
  unfold gathered gbits at *
  split_ifs at * <;> simp <;> omega

theorem w_or_mul (a c p : Nat) (s : Nat) (hp : p = 2^s) (ha : a < p) (h1 : a < 2^64) (h2 : c * p < 2^64)
    (h3 : a + c * p < 2^64) :
    BitVec.ofNat 64 a ||| BitVec.ofNat 64 (c * p) = BitVec.ofNat 64 (a + c * p) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, toNat_w _ h1, toNat_w _ h2, toNat_w _ h3]
  subst hp
  rw [Nat.add_comm, Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt ha, Nat.or_comm]

theorem w_or6 (a c : Nat) (ha : a < 64) (h2 : c < 2^58) :
    BitVec.ofNat 64 a ||| BitVec.ofNat 64 (c * 64) = BitVec.ofNat 64 (a + c * 64) :=
  w_or_mul a c 64 6 rfl ha (by omega) (by omega) (by omega)
theorem w_or12 (a c : Nat) (ha : a < 4096) (h2 : c < 2^52) :
    BitVec.ofNat 64 a ||| BitVec.ofNat 64 (c * 4096) = BitVec.ofNat 64 (a + c * 4096) :=
  w_or_mul a c 4096 12 rfl ha (by omega) (by omega) (by omega)
theorem w_or18 (a c : Nat) (ha : a < 262144) (h2 : c < 2^46) :
    BitVec.ofNat 64 a ||| BitVec.ofNat 64 (c * 262144) = BitVec.ofNat 64 (a + c * 262144) :=
  w_or_mul a c 262144 18 rfl ha (by omega) (by omega) (by omega)

structure RemRegs (k b base : Nat) (s : MachineState) : Prop extends CopyRegs k b base s where
  x27 : s.getReg .x27 = BitVec.ofNat 64 (bodyLen k b)

theorem RemRegs.keep {k b base : Nat} {s : MachineState} (regs : RemRegs k b base s)
    (ts : List Nat) (h : ([.x5, .x10, .x16, .x20, .x8, .x18, .x19, .x27] : List Reg).all
      (fun r => !writesAny ts r) = true) : RemRegs k b base (run s ts) := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h5, h10, h16, h20, h8, h18, h19, h27⟩ := h
  exact ⟨⟨⟨(run_keeps _ ts s h5).trans regs.x5, (run_keeps _ ts s h10).trans regs.x10,
    (run_keeps _ ts s h16).trans regs.x16, (run_keeps _ ts s h20).trans regs.x20⟩,
    (run_keeps _ ts s h8).trans regs.x8, (run_keeps _ ts s h18).trans regs.x18,
    (run_keeps _ ts s h19).trans regs.x19⟩, (run_keeps _ ts s h27).trans regs.x27⟩

structure Remainder (k b base : Nat) (P : List Byte) (s0 : MachineState) (g : Nat) (s : MachineState) : Prop where
  regs : RemRegs k b base s
  pc : s.pc = pcOf 202
  x22 : s.getReg .x22 = BitVec.ofNat 64 (4*g)
  x26 : s.getReg .x26 = BitVec.ofNat 64 (base + (bodyLen k b + 3*g))
  bound : 4*g ≤ rounded k b
  mem : MemState k b base P s0 (bodyLen k b + 3*g) (rounded k b) s

def padExit : List Nat := [195, 199, 200, 201]

set_option maxHeartbeats 800000 in
theorem pad_exit (k b base : Nat) (P : List Byte) (s0 s : MachineState)
    (inv : PadInv k b base P s0 (rounded k b) s)
    (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36) :
    PathOK s padExit ∧ Remainder k b base P s0 0 (run s padExit) := by
  have fits' := fits
  unfold capacityBytes at fits'
  have hbodyFit : base + bodyLen k b < 2^64 := by unfold bodyLen count; omega
  constructor
  · simp [PathOK, padExit, execInstrBr, inv.pc, inv.x26, inv.x25,
      ordinaryInstr, memoryArgumentsValid, memAccess]
  · refine ⟨⟨inv.regs.keep padExit (by decide), ?_⟩, ?_, ?_, ?_, by omega, ?_⟩
    · simp (disch := omega) [run, padExit, execInstrBr, inv.pc, inv.x26, inv.x25, inv.x22,
        inv.regs.x20, w_sub, Nat.add_sub_cancel_left]
    · simp [run, padExit, execInstrBr, inv.pc, inv.x26, inv.x25]
    · simp [run, padExit, execInstrBr, inv.pc, inv.x26, inv.x25]
    · simp [run, padExit, execInstrBr, inv.pc, inv.x26, inv.x25, inv.x22]
    · intro a
      simpa using (getByte_of_mem (run_mem padExit s (by decide)) a).trans (inv.mem a)

def remA : List Nat := [202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213]

set_option maxHeartbeats 800000 in
theorem rem_word (k b base : Nat) (P : List Byte) (s0 s : MachineState) (g : Nat)
    (inv : Remainder k b base P s0 g s) (hg : 4*g < rounded k b)
    (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36) :
    PathOK s remA ∧ (run s remA).pc = pcOf 214 ∧
      (run s remA).getReg .x23 = BitVec.ofNat 64 (ProofCodec.remainderWord P k (count k b) g) := by
  have hg' := hg
  have fits' := fits
  unfold rounded count at hg'
  unfold capacityBytes at fits'
  have regs := inv.regs
  have ne1 : BitVec.ofNat 64 (4*g) ≠ BitVec.ofNat 64 (rounded k b) := by
    rw [Ne, w_inj _ _ (by omega) (by unfold rounded count; omega)]; omega
  have rd (m : Nat) (hm : m < 4) : s.getByte (BitVec.ofNat 64 (scratch base + 4*g + m)) =
      gathered P k b (4*g + m) := by
    have e : scratch base + 4*g + m < 2^64 := by unfold scratch; omega
    rw [inv.mem, toNat_w _ e, if_neg (by unfold bodyLen scratch count; omega),
      if_pos (by unfold scratch rounded count; omega),
      show scratch base + 4*g + m - scratch base = 4*g + m by omega]
  have rd0 := rd 0 (by omega)
  have rd1 := rd 1 (by omega)
  have rd2 := rd 2 (by omega)
  have rd3 := rd 3 (by omega)
  simp only [Nat.add_zero] at rd0
  refine ⟨?_, ?_, ?_⟩
  · simp (disch := omega) [PathOK, remA, execInstrBr, inv.pc, inv.x22, regs.x19, regs.x18, ne1,
      ordinaryInstr, memoryArgumentsValid, memAccess, w_add]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply accessValid_of <;> rw [toNat_w _ (by unfold scratch; omega)] <;>
      unfold scratch <;> omega
  · simp [run, remA, execInstrBr, inv.pc, inv.x22, regs.x19, ne1]
  · simp (disch := omega) [run, remA, execInstrBr, inv.pc, inv.x22, regs.x19, regs.x18, ne1, w_add,
      rd0, rd1, rd2, rd3, gathered_setWidth, w_shl]
    have h0 := gbits_lt P k b (4*g)
    have h1 := gbits_lt P k b (4*g+1)
    have h2 := gbits_lt P k b (4*g+2)
    have h3 := gbits_lt P k b (4*g+3)
    rw [w_or6 _ _ h0 (by omega), w_or12 _ _ (by omega) (by omega), w_or18 _ _ (by omega) (by omega)]
    congr 1
    simp only [ProofCodec.remainderWord, Finset.sum_range_succ, Finset.sum_range_zero, gbits, Nat.add_zero]
    split_ifs <;> simp <;> omega

theorem packed_rem_byte (P : List Byte) (k b g m : Nat) (hm : m < 3) :
    ProofCodec.packedByte P k (count k b) (bodyLen k b + 3*g + m) =
      BitVec.ofNat 8 (ProofCodec.remainderWord P k (count k b) g / 256^m) := by
  unfold ProofCodec.packedByte
  have e : bodyLen k b = ProofCodec.bodyLength k (count k b) := rfl
  rw [← e, if_neg (by omega), show (bodyLen k b + 3*g + m - bodyLen k b) / 3 = g by omega,
    show (bodyLen k b + 3*g + m - bodyLen k b) % 3 = m by omega]

def remB : List Nat := [214, 215, 216, 217, 218, 219, 220, 221]

set_option maxHeartbeats 800000 in
theorem rem_store (k b base : Nat) (P : List Byte) (s0 u : MachineState) (g W : Nat)
    (regs : RemRegs k b base u) (pc : u.pc = pcOf 214)
    (x22 : u.getReg .x22 = BitVec.ofNat 64 (4*g))
    (x26 : u.getReg .x26 = BitVec.ofNat 64 (base + (bodyLen k b + 3*g)))
    (x23 : u.getReg .x23 = BitVec.ofNat 64 W) (hW : W = ProofCodec.remainderWord P k (count k b) g)
    (hg : 4*g < rounded k b)
    (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36)
    (mem : MemState k b base P s0 (bodyLen k b + 3*g) (rounded k b) u) :
    PathOK u remB ∧ Remainder k b base P s0 (g + 1) (run u remB) := by
  have hg' := hg
  have fits' := fits
  unfold rounded count at hg'
  unfold capacityBytes at fits'
  have hB : bodyLen k b = 48*k + 29*(15*k+b) := rfl
  have hW' : W < 2^24 := by
    rw [hW]
    exact (ProofCodec.remainderWord_digits P k (count k b) g 0 (by omega) (by unfold count; omega)).1
  have fit : base + (bodyLen k b + 3*g) + 3 < 2^64 := by omega
  constructor
  · simp [PathOK, remB, execInstrBr, pc, ordinaryInstr, memoryArgumentsValid, memAccess, x26, w_add]
    refine ⟨?_, ?_, ?_⟩ <;> apply accessValid_of <;> rw [toNat_w _ (by omega)] <;> omega
  · refine ⟨regs.keep _ (by decide), ?_, ?_, ?_, by unfold rounded count; omega, ?_⟩
    · simp [run, remB, execInstrBr, pc]
    · simp [run, remB, execInstrBr, x22, w_add]; exact congrArg _ (by ring)
    · simp [run, remB, execInstrBr, x26, w_add]; exact congrArg _ (by ring)
    · let old : Word → Byte := fun a =>
        if scratch base ≤ a.toNat ∧ a.toNat < scratch base + rounded k b then
          gathered P k b (a.toNat - scratch base)
        else s0.getByte a
      let F0 : Word → Byte := fun a => if a = BitVec.ofNat 64 (base + (bodyLen k b + 3*g)) then
          BitVec.ofNat 8 W else u.getByte a
      let F1 : Word → Byte := fun a => if a = BitVec.ofNat 64 (base + (bodyLen k b + 3*g + 1)) then
          BitVec.ofNat 8 (W / 256) else F0 a
      let F2 : Word → Byte := fun a => if a = BitVec.ofNat 64 (base + (bodyLen k b + 3*g + 2)) then
          BitVec.ofNat 8 (W / 256 / 256) else F1 a
      have m0 := extend_fn F0 u.getByte base (bodyLen k b + 3*g)
        (fun p => ProofCodec.packedByte P k (count k b) p) old (BitVec.ofNat 8 W) (by omega) mem
        (fun a => rfl) (by
          rw [show bodyLen k b + 3*g = bodyLen k b + 3*g + 0 from rfl, packed_rem_byte P k b g 0 (by omega), hW]
          simp)
      have m1 := extend_fn F1 F0 base (bodyLen k b + 3*g + 1)
        (fun p => ProofCodec.packedByte P k (count k b) p) old (BitVec.ofNat 8 (W / 256)) (by omega) m0
        (fun a => rfl) (by
          rw [packed_rem_byte P k b g 1 (by omega), hW]
          simp)
      have m2 := extend_fn F2 F1 base (bodyLen k b + 3*g + 2)
        (fun p => ProofCodec.packedByte P k (count k b) p) old (BitVec.ofNat 8 (W / 256 / 256)) (by omega) m1
        (fun a => rfl) (by
          rw [packed_rem_byte P k b g 2 (by omega), hW, Nat.div_div_eq_div_mul]
          simp)
      intro a
      rw [show bodyLen k b + 3 * (g + 1) = bodyLen k b + 3*g + 2 + 1 by omega, ← m2 a]
      simp (disch := omega) [run, remB, execInstrBr, x26, x23, w_add, w_shr, truncate_w, F2, F1, F0,
        Nat.add_assoc, Nat.div_div_eq_div_mul]

theorem rem_iter (k b base : Nat) (P : List Byte) (s0 s : MachineState) (g : Nat)
    (inv : Remainder k b base P s0 g s) (hg : 4*g < rounded k b)
    (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36) :
    ∃ s', Remainder k b base P s0 (g + 1) s' ∧ Runs s s' 20 20 := by
  obtain ⟨ok, pc, x23⟩ := rem_word k b base P s0 s g inv hg fits room
  have st := rem_store k b base P s0 (run s remA) g _ (inv.regs.keep remA (by decide)) pc
    ((run_keeps _ remA s (by decide)).trans inv.x22) ((run_keeps _ remA s (by decide)).trans inv.x26)
    x23 rfl hg fits room (fun a => (getByte_of_mem (run_mem remA s (by decide)) a).trans (inv.mem a))
  rw [← run_append] at st
  have okAll : PathOK s (remA ++ remB) := (path_append _ _ _).2 ⟨ok, st.1⟩
  exact ⟨_, st.2, (runs_path _ s okAll).cast rfl (by decide)⟩

theorem rem_loop (k b base : Nat) (P : List Byte) (s0 s : MachineState)
    (inv : Remainder k b base P s0 0 s)
    (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36) :
    ∃ s', Remainder k b base P s0 (rounded k b / 4) s' ∧
      Runs s s' (20 * (rounded k b / 4)) (20 * (rounded k b / 4)) := by
  obtain ⟨s', inv', run⟩ := runs_loop (fun g s => Remainder k b base P s0 g s) (rounded k b / 4)
    (fun _ => 20) (fun _ => 20)
    (fun g hg s inv => rem_iter k b base P s0 s g inv (by unfold rounded at *; omega) fits room)
    (rounded k b / 4) 0 s (by omega) inv
  refine ⟨s', inv', run.cast ?_ ?_⟩ <;> simp [Nat.mul_comm]

/-! ### Entry, prelude, exit, and full postpass. -/

theorem runs_word (s : MachineState) (idx : Nat) (i : Instr) (hidx : idx < 1662)
    (pc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (dec : (openingImage.code[idx]?).bind decodeInstruction = some (.base i))
    (ord : ordinaryInstr i = true) (valid : memoryArgumentsValid s i = true) :
    Runs s (execInstrBr s i) 1 (instructionCycles (.base i)) := by
  intro fuel coins
  rw [Nat.add_comm 1 fuel]
  exact execute_ordinary_step _ _ _ _ _ _ (packed_fetch_raw s idx i hidx pc dec) (ordinary_step_eq s _ ord valid)

def exitWords : List Instr := [.SUB .x11 .x21 .x20, .ADDI .x5 .x0 1, .ADDI .x10 .x0 0, .JAL .x0 3076]

def enterPack (s : MachineState) : MachineState := exitWords.foldl execInstrBr s

theorem runs_enter (s : MachineState) (pc : s.pc = 0x1a5c) : Runs s (enterPack s) 4 4 := by
  have p1 : (execInstrBr s (.SUB .x11 .x21 .x20)).pc = BitVec.ofNat 64 (4096 + 4 * 664) := by
    simp [execInstrBr, pc]
  have p2 : (execInstrBr (execInstrBr s (.SUB .x11 .x21 .x20)) (.ADDI .x5 .x0 1)).pc =
      BitVec.ofNat 64 (4096 + 4 * 665) := by
    simp [execInstrBr, pc]
  have p3 : (execInstrBr (execInstrBr (execInstrBr s (.SUB .x11 .x21 .x20)) (.ADDI .x5 .x0 1))
      (.ADDI .x10 .x0 0)).pc = BitVec.ofNat 64 (4096 + 4 * 666) := by
    simp [execInstrBr, pc]
  have r := (((runs_word s 663 (.SUB .x11 .x21 .x20) (by decide) (by rw [pc]; decide) rfl rfl rfl).trans
    (runs_word _ 664 (.ADDI .x5 .x0 1) (by decide) p1 rfl rfl rfl)).trans
    (runs_word _ 665 (.ADDI .x10 .x0 0) (by decide) p2 rfl rfl rfl)).trans
    (runs_word _ 666 (.JAL .x0 3076) (by decide) p3 rfl rfl rfl)
  exact r

theorem enter_facts (s : MachineState) (pc : s.pc = 0x1a5c) :
    (enterPack s).pc = pcOf 0 ∧ (enterPack s).getReg .x5 = 1 ∧ (enterPack s).getReg .x10 = 0 ∧
    (enterPack s).getReg .x11 = s.getReg .x21 - s.getReg .x20 ∧
    (∀ r, r ≠ .x11 → r ≠ .x5 → r ≠ .x10 → (enterPack s).getReg r = s.getReg r) ∧
    (enterPack s).mem = s.mem := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [enterPack, exitWords, execInstrBr, pc]
    decide
  · simp [enterPack, exitWords, execInstrBr]
  · simp [enterPack, exitWords, execInstrBr]
  · simp [enterPack, exitWords, execInstrBr]
  · intro r h1 h2 h3
    simp [enterPack, exitWords, execInstrBr, Ne.symm h1, Ne.symm h2, Ne.symm h3]
  · simp [enterPack, exitWords, execInstrBr, mem_setReg', MachineState.setPC]

def prelude : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]

set_option maxHeartbeats 1200000 in
theorem prelude_run (k b base : Nat) (P : List Byte) (s0 e : MachineState)
    (pc : e.pc = pcOf 0) (x5 : e.getReg .x5 = 1) (x10 : e.getReg .x10 = 0)
    (x16 : e.getReg .x16 = BitVec.ofNat 64 k) (x20 : e.getReg .x20 = BitVec.ofNat 64 base)
    (x11 : e.getReg .x11 = BitVec.ofNat 64 (498*k + 30*b)) (mem : e.mem = s0.mem)
    (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36) :
    PathOK e prelude ∧ RecordInv k b base P s0 0 (run e prelude) := by
  have fits' := fits
  unfold capacityBytes at fits'
  constructor
  · simp [PathOK, prelude, execInstrBr, pc, ordinaryInstr, memoryArgumentsValid, memAccess]
  · refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_⟩
    · simp [run, prelude, execInstrBr, x5]
    · simp [run, prelude, execInstrBr, x10]
    · simp [run, prelude, execInstrBr, x16]
    · simp [run, prelude, execInstrBr, x20]
    · simp (disch := omega) [run, prelude, execInstrBr, x16, x11, w_mul, w_sub, w_divu]
      exact congrArg _ (by omega)
    · simp (disch := omega) [run, prelude, execInstrBr, x20, w_add, w_shl]
      exact congrArg _ (by unfold scratch; omega)
    · simp (disch := omega) [run, prelude, execInstrBr, x16, x11, w_mul, w_sub, w_divu, w_add, w_shl, w_shr]
      exact congrArg _ (by unfold rounded count; omega)
    · simp [run, prelude, execInstrBr, pc]
    · simp [run, prelude, execInstrBr]
    · simp [run, prelude, execInstrBr, x20]
    · simp [run, prelude, execInstrBr, x20]
    · simp (disch := omega) [run, prelude, execInstrBr, x20, w_add, w_shl]
      exact congrArg _ (by unfold scratch; omega)
    · simp [run, prelude, execInstrBr]
    · simp [run, prelude, execInstrBr]
    · intro a
      rw [getByte_of_mem ((run_mem prelude e (by decide)).trans mem), if_neg (by omega), if_neg (by omega)]

def remExit : List Nat := [202, 222, 223, 224, 225]

set_option maxHeartbeats 800000 in
theorem rem_exit (k b base : Nat) (P : List Byte) (s0 s : MachineState)
    (inv : Remainder k b base P s0 (rounded k b / 4) s) (fits : 498*k + 30*b ≤ capacityBytes) :
    PathOK s remExit ∧ (run s remExit).pc = pcOf 226 ∧
      (run s remExit).getReg .x11 = BitVec.ofNat 64 (ProofCodec.packedLength k (count k b)) ∧
      (run s remExit).getReg .x5 = 1 ∧ (run s remExit).getReg .x10 = 0 ∧
      (run s remExit).mem = s.mem := by
  have regs := inv.regs
  have fits' := fits
  unfold capacityBytes at fits'
  have e : 4 * (rounded k b / 4) = rounded k b := by unfold rounded; omega
  have hr : rounded k b < 2^64 := by unfold rounded count; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, run_mem _ _ (by decide)⟩
  · simp [PathOK, remExit, execInstrBr, inv.pc, inv.x22, regs.x19, e, ordinaryInstr, memoryArgumentsValid,
      memAccess]
  · simp [run, remExit, execInstrBr, inv.pc, inv.x22, regs.x19, e]
  · simp (disch := omega) [run, remExit, execInstrBr, inv.x22, regs.x19, regs.x27, e, w_add, w_shr]
    congr 1
    unfold ProofCodec.packedLength ProofCodec.bodyLength bodyLen rounded count; omega
  · simp [run, remExit, execInstrBr, inv.x22, regs.x19, e, regs.x5]
  · simp [run, remExit, execInstrBr, inv.x22, regs.x19, e, regs.x10]

theorem halt_run (f : MachineState) (pc : f.pc = pcOf 226) (x5 : f.getReg .x5 = 1)
    (x10 : f.getReg .x10 = 0) (fuel : Nat) (coins : Bool) :
    execute openingImage (1 + fuel) f coins = pure ⟨.success, f, 1, 0⟩ := by
  have fetched := fetch_pack f 226 (by decide) pc
  rw [show packCode.getD 226 .NOP = .ECALL from rfl] at fetched
  rw [Nat.add_comm]
  simp [execute, fetched, x5, x10]

/-! ### The whole postpass. -/

/-- Fuel from the exit block at `0x1a5c` through the packer's final `ECALL`. -/
def exitSteps (k b : Nat) : Nat :=
  38 + 1092*k + (if b = 0 then 0 else 66*b + 5) + 4*(rounded k b - count k b) + 5*rounded k b

/-- Cycles from the exit block at `0x1a5c` through the packer's final `ECALL`. -/
def exitCycles (k b : Nat) : Nat :=
  exitSteps k b + 9

theorem execute_pack (k b base : Nat) (P : List Byte) (s : MachineState) (pc : s.pc = 0x1a5c)
    (x16 : s.getReg .x16 = BitVec.ofNat 64 k) (x20 : s.getReg .x20 = BitVec.ofNat 64 base)
    (len : s.getReg .x21 - s.getReg .x20 = BitVec.ofNat 64 (498*k + 30*b))
    (fits : 498*k + 30*b ≤ capacityBytes) (room : base + 2^34 ≤ 2^36)
    (src : Source k b base P s) :
    ∃ final : MachineState,
      (∀ fuel coins, execute openingImage (exitSteps k b + fuel) s coins =
        pure ⟨.success, final, exitCycles k b, 0⟩) ∧
      final.getReg .x11 = BitVec.ofNat 64 (ProofCodec.packedLength k (count k b)) ∧
      ∀ a : Word, final.getByte a =
        if base ≤ a.toNat ∧ a.toNat < base + ProofCodec.packedLength k (count k b) then
          ProofCodec.packedByte P k (count k b) (a.toNat - base)
        else if scratch base ≤ a.toNat ∧ a.toNat < scratch base + rounded k b then
          gathered P k b (a.toNat - scratch base)
        else s.getByte a := by
  -- exit block
  have r0 := runs_enter s pc
  obtain ⟨epc, e5, e10, e11, ekeep, emem⟩ := enter_facts s pc
  let e := enterPack s
  -- prelude (20 steps, 29 cycles)
  have pre := prelude_run k b base P s e epc e5 e10
    ((ekeep .x16 (by decide) (by decide) (by decide)).trans x16)
    ((ekeep .x20 (by decide) (by decide) (by decide)).trans x20) (e11.trans len) emem fits room
  have r1 := (runs_path _ e pre.1).cast (s2 := 20) (c2 := 29) rfl (by decide)
  -- record loop (1092*k steps/cycles)
  obtain ⟨s1, rec1, r2⟩ := record_loop k b base P s (run e prelude) pre.2 fits room src
  -- footer phase
  obtain ⟨s2, pad0, r3⟩ := footer_phase k b base P s s1 rec1 fits room src
  -- scratch zero-padding loop
  obtain ⟨s3, pad1, r4⟩ := pad_loop k b base P s s2 pad0 fits room
  -- pad exit -> remainder loop start
  have pe := pad_exit k b base P s s3 pad1 fits room
  have r5 := (runs_path _ s3 pe.1).cast (s2 := 4) (c2 := 4) rfl (by decide)
  -- remainder loop
  obtain ⟨s4, rem1, r6⟩ := rem_loop k b base P s _ pe.2 fits room
  -- remainder exit
  obtain ⟨ok, fpc, f11, f5, f10, fmem⟩ := rem_exit k b base P s s4 rem1 fits
  have r7 := (runs_path _ s4 ok).cast (s2 := 5) (c2 := 5) rfl (by decide)
  have all := (((((((r0.trans r1).trans r2).trans r3).trans r4).trans r5).trans r6).trans r7)
  refine ⟨run s4 remExit, ?_, f11, ?_⟩
  · intro fuel coins
    have h := all (1 + fuel) coins
    rw [halt_run _ fpc f5 f10] at h
    rw [show exitSteps k b + fuel = 4 + 20 + 1092*k + footerSteps b +
      4*(rounded k b - count k b) + 4 + 20*(rounded k b / 4) + 5 + (1 + fuel) by
        unfold exitSteps footerSteps rounded; split_ifs <;> omega, h]
    simp only [pure_bind, Execution.charge]
    congr 2
    unfold exitCycles exitSteps footerSteps rounded; split_ifs <;> omega
  · intro a
    rw [getByte_of_mem fmem, rem1.mem]
    have e1 : bodyLen k b + 3 * (rounded k b / 4) = ProofCodec.packedLength k (count k b) := by
      unfold bodyLen ProofCodec.packedLength ProofCodec.bodyLength rounded; omega
    rw [e1]

theorem exit_cycles_le (k b : Nat) (hk : k ≤ 128) (hb : b ≤ 128) : exitCycles k b ≤ 158516 := by
  unfold exitCycles exitSteps rounded count
  generalize hm : (15*k + b + 3) / 4 = m
  have h1 : 4*m ≤ 15*k + b + 3 := by omega
  have h2 : 15*k + b ≤ 4*m := by omega
  have h3 : m ≤ 512 := by omega
  split_ifs <;> omega

theorem exit_cycles_max : exitCycles 128 128 = 158516 := by decide

theorem exit_steps_le (k b : Nat) (hk : k ≤ 128) (hb : b ≤ 128) : exitSteps k b ≤ 158507 := by
  unfold exitSteps rounded count
  generalize hm : (15*k + b + 3) / 4 = m
  have h1 : 4*m ≤ 15*k + b + 3 := by omega
  have h2 : 15*k + b ≤ 4*m := by omega
  have h3 : m ≤ 512 := by omega
  split_ifs <;> omega

theorem exit_steps_le_cardinality (k b : Nat) (hk : k ≤ 16777216) (hb : b ≤ 128) :
    exitSteps k b ≤ 218338762402 := by
  unfold exitSteps rounded count
  generalize hm : (15*k + b + 3) / 4 = m
  have h1 : 4*m ≤ 15*k + b + 3 := by omega
  have h2 : 15*k + b ≤ 4*m := by omega
  have h3 : m ≤ 62914592 := by omega
  split_ifs <;> omega

theorem exit_steps_le_cycles (k b : Nat) : exitSteps k b ≤ exitCycles k b := by
  unfold exitCycles; omega

/-- `execute_pack` in terms of `ProofCodec.pack`, for a proof list of the unpacked length. -/
theorem packed_bytes (k b : Nat) (P : List Byte) (hlen : P.length = 498*k + 30*b) (p : Nat)
    (hp : p < ProofCodec.packedLength k (count k b)) :
    ProofCodec.packedByte P k (count k b) p = (ProofCodec.pack k P).getD p 0 := by
  have hc : ProofCodec.unpackedCount k P.length = count k b := by
    rw [hlen, ProofCodec.unpackedCount, count]; omega
  rw [ProofCodec.getD_pack k P p (by rw [hc]; exact hp), hc]

end TwoPermutationPrototype.PackedOpening.Pack
