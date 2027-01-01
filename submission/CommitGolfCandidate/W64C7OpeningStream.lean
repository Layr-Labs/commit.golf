import CommitGolf.Artifact
import CommitGolfCandidate.W64C7Format
import CommitGolfCandidate.W64C7CommonCode
import CommitGolfCandidate.W64UpperRun
import CommitGolfCandidate.W64Segments

/-! # Bitstream engine & patched opening code proofs for `W64-C7+d14+d8`

Covers every patched instruction of `Artifact.submission.image .opening`:
- `op[4098]`: `JAL x0, 1208` → `4400`
- `op[4235]`: `JAL x0, 700` → `4410`
- `op[4400..4410)`: `init_stream` (10 words → `4100`)
- `op[4410..4620)`: `bandB` (210 words, 8 tails `[46,46,43,43,41,39,38,38]`, loop back to `4100`)
- `op[4620..4631)`: `prop_loop` (`mark[256..511]` → `mark[2..255]`)
- `op[4631..4702)`: `cap_d8` (`n=256..511`, `229` bits each)
- `op[4702..4773)`: `cap_hi` (`n=2..255`, `238` bits each)
- `op[4773..4785)`: `flush_loop` + exit (`proofLen = x20 - x15`, `exit = .success`)
-/
namespace CommitGolfCandidate.W64C7.OpenStream
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Grouped
open CommitGolfCandidate.W64C7.Format

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
attribute [local irreducible] ArtifactEncoding.decode execute readBuffer writeBits

abbrev img : Image := Artifact.submission.image .opening

/-! ### Exact instruction listings & kernel decode check -/

def word (j : Nat) : BitVec 32 :=
  if h : j < 29696 then Artifact.openingCode.get 32 ⟨j, h⟩ else 0

def checkDec : List (BitVec 32) → List Instr → Bool
  | [], [] => true
  | w :: ws, op :: ops =>
    match Manifest.decodeBase w with
    | some op' => decide (op' = op) && checkDec ws ops
    | none => false
  | _, _ => false

def sliceEq (start : Nat) (ws : List (BitVec 32)) : Bool :=
  (List.range ws.length).all fun j => word (start + j) == ws.getD j 0

theorem checkDec_length {ws : List (BitVec 32)} {ops : List Instr} (h : checkDec ws ops = true) :
    ws.length = ops.length := by
  induction ws generalizing ops with
  | nil => cases ops <;> simp [checkDec] at h ⊢
  | cons w ws ih =>
    cases ops with
    | nil => simp [checkDec] at h
    | cons op ops =>
      simp only [checkDec] at h
      cases hd : Manifest.decodeBase w with
      | none => simp [hd] at h
      | some op' =>
        simp only [hd, Bool.and_eq_true, decide_eq_true_eq] at h
        simp [ih h.2]

theorem fetch_from_slice (start : Nat) (ops : List Instr)
    (hfit : start + ops.length ≤ 29696)
    (hdec : checkDec ((List.range ops.length).map (fun j => word (start + j))) ops = true)
    (j : Nat) (hj : j < ops.length) (s : MachineState) (pc : s.pc = wordPC (start + j)) :
    fetch img s = some (.base (ops.getD j .EBREAK)) := by
  have hb : start + j < 29696 := by omega
  rw [W64C7.Code.fetched img Artifact.openingCode rfl s (start + j) hb (by omega) pc]
  have aux : ∀ (ws : List (BitVec 32)) (os : List Instr) (k : Nat),
      checkDec ws os = true → k < os.length →
      Manifest.decodeBase (ws.getD k 0) = some (os.getD k .EBREAK) := by
    intro ws os k h hk
    induction ws generalizing os k with
    | nil => cases os <;> simp [checkDec] at h hk
    | cons w ws ih =>
      cases os with
      | nil => simp [checkDec] at h
      | cons op os =>
        simp only [checkDec] at h
        cases hd : Manifest.decodeBase w with
        | none => simp [hd] at h
        | some op' =>
          simp only [hd, Bool.and_eq_true, decide_eq_true_eq] at h
          cases k with
          | zero => simpa [h.1] using hd
          | succ k => exact ih os k h.2 (by simpa using hk)
  have hbase := aux _ _ j hdec hj
  have hget : ((List.range ops.length).map (fun t => word (start + t))).getD j 0 =
      Artifact.openingCode.get 32 ⟨start + j, hb⟩ := by
    rw [List.getD_eq_getElem _ _ (by simp [hj])]
    simp [word, hb]
  rw [hget] at hbase
  unfold Manifest.decodeBase at hbase
  cases eq : decodeInstruction (Artifact.openingCode.get 32 ⟨start + j, hb⟩) with
  | none => simp [eq] at hbase
  | some op => cases op <;> simp_all

/-- Fixed-width (`w < 64`) push with six non-flush and nine flush cycles.
The flush path falls through; two unreachable padding words retain the thirteen-word layout. -/
def pushBitsFixedTail (w : Nat) : List Instr :=
  [.SLL .x28 .x31 .x1, .OR .x4 .x4 .x28, .ADDI .x28 .x0 (BitVec.ofNat 12 (64 - w)),
   .BGEU .x1 .x28 20, .ADDI .x1 .x1 (BitVec.ofNat 12 w), .JAL .x0 32,
   .ADDI .x0 .x0 0, .ADDI .x0 .x0 0,
   .SD .x20 .x4 0, .ADDI .x20 .x20 8, .SUB .x30 .x0 .x1, .SRL .x4 .x31 .x30,
   .ADDI .x1 .x1 (BitVec.ofNat 12 (4096 - (64 - w)))]


/-- `emit_push_bits` sequence for `1 ≤ w ≤ 64` (13 words if `w = 64`, 15 words if `w < 64`). -/
def pushBitsInstrs (w : Nat) : List Instr :=
  (if w < 64 then [.SLLI .x31 .x31 (BitVec.ofNat 6 (64 - w)), .SRLI .x31 .x31 (BitVec.ofNat 6 (64 - w))] else []) ++
  (if w < 64 then pushBitsFixedTail w else
   [.SLL .x28 .x31 .x1, .OR .x4 .x4 .x28, .ADDI .x30 .x1 (BitVec.ofNat 12 w), .ADDI .x28 .x0 64,
    .BLTU .x30 .x28 32, .SD .x20 .x4 0, .ADDI .x20 .x20 8, .BNE .x1 .x0 12,
    .ADDI .x4 .x0 0, .JAL .x0 12, .SUB .x28 .x28 .x1, .SRL .x4 .x31 .x28, .ANDI .x1 .x30 63])

/-- Full-word push specialized for `w = 64`. Four words execute at zero residue and seven otherwise; the three
padding words are unreachable and preserve the original thirteen-word layout. -/
def pushBits64Instrs : List Instr :=
  [.BNE .x1 .x0 28, .SD .x20 .x31 0, .ADDI .x20 .x20 8, .JAL .x0 40,
   .ADDI .x0 .x0 0, .ADDI .x0 .x0 0, .ADDI .x0 .x0 0,
   .SUB .x30 .x0 .x1, .SLL .x28 .x31 .x1, .OR .x4 .x4 .x28,
   .SD .x20 .x4 0, .ADDI .x20 .x20 8, .SRL .x4 .x31 .x30]

/-- Reuse `x30 = -r` computed by the first full-word push: the SUB at word 7 is
unreachable, so nonzero residue takes six cycles while zero residue still takes four. -/
def pushBits64SavedInstrs : List Instr :=
  [.BNE .x1 .x0 32, .SD .x20 .x31 0, .ADDI .x20 .x20 8, .JAL .x0 40,
   .ADDI .x0 .x0 0, .ADDI .x0 .x0 0, .ADDI .x0 .x0 0,
   .SUB .x30 .x0 .x1, .SLL .x28 .x31 .x1, .OR .x4 .x4 .x28,
   .SD .x20 .x4 0, .ADDI .x20 .x20 8, .SRL .x4 .x31 .x30]

def initStreamInstrs : List Instr :=
  [.ADDI .x25 .x9 0, .XOR .x9 .x9 .x26, .ADDI .x1 .x0 0, .ADDI .x4 .x0 0,
   .SUB .x20 .x17 .x8, .SRLI .x20 .x20 3, .ADDI .x7 .x0 488, .MUL .x20 .x20 .x7,
   .ADD .x20 .x15 .x20, .JAL .x0 2095916]

def bandBStepInstrs (j : Nat) : List Instr :=
  let evenOff : BitVec 12 := if j % 2 == 0 then 2016 else 4000
  let bodyOff := 296 + 24 * j
  let w := tailW.getD j 0
  [.SRLI .x6 .x6 1] ++
  (if j % 2 == 1 then [.ADDI .x6 .x6 99] else []) ++
  [.SLLI .x7 .x6 5, .XOR .x7 .x7 .x9,
   .LD .x31 .x7 evenOff, .SD .x21 .x31 (BitVec.ofNat 12 bodyOff),
   .LD .x31 .x7 (evenOff + 8), .SD .x21 .x31 (BitVec.ofNat 12 (bodyOff + 8)),
   .LD .x31 .x7 (evenOff + 16), .SD .x21 .x31 (BitVec.ofNat 12 (bodyOff + 16)),
   .LD .x31 .x7 (evenOff + 24)] ++
  pushBitsInstrs w

def bandBInstrs : List Instr :=
  (List.range 8).flatMap bandBStepInstrs ++
  [.ADDI .x21 .x21 488, .SRLI .x6 .x6 1, .ADD .x7 .x26 .x6,
   .SB .x7 .x23 4030, .ADDI .x8 .x8 8, .BNE .x8 .x17 6116]

def propInstrs : List Instr :=
  [.ADDI .x7 .x26 508, .ADDI .x30 .x26 255,
   .LBU .x31 .x7 2, .LBU .x28 .x7 3, .OR .x31 .x31 .x28, .SB .x30 .x31 0,
   .LBU .x31 .x7 0, .LBU .x28 .x7 1, .OR .x31 .x31 .x28, .SB .x30 .x31 4095,
   .ADDI .x7 .x7 4092, .ADDI .x30 .x30 4094, .BNE .x7 .x26 8152]

def capInstrs (lo hi tailW : Nat) : List Instr :=
  [.ADDI .x6 .x0 (BitVec.ofNat 12 lo), .ADDI .x18 .x0 (BitVec.ofNat 12 hi),
   .ADD .x7 .x26 .x6, .LBU .x31 .x7 0, .BNE .x31 .x0 256,
   .XORI .x7 .x7 1, .LBU .x31 .x7 0, .BEQ .x31 .x0 244,
   .SLLI .x7 .x6 5, .ADD .x7 .x25 .x7,
   .LD .x31 .x7 0] ++ pushBits64Instrs ++
  [.LD .x31 .x7 8] ++ pushBits64SavedInstrs ++
  [.LD .x31 .x7 16] ++ pushBits64SavedInstrs ++
  [.LD .x31 .x7 24] ++ pushBitsInstrs tailW ++
  [.ADDI .x6 .x6 1, .BNE .x6 .x18 7924]

def flushInstrs : List Instr :=
  [.BEQ .x1 .x0 32, .SB .x20 .x4 0, .SRLI .x4 .x4 8, .ADDI .x20 .x20 1,
   .ADDI .x28 .x0 8, .BLTU .x1 .x28 12, .ADDI .x1 .x1 4088, .JAL .x0 2097124,
   .SUB .x11 .x20 .x15, .ADDI .x5 .x0 1, .ADDI .x10 .x0 0, .ECALL]

def allPatchInstrs : List Instr :=
  initStreamInstrs ++ bandBInstrs ++ propInstrs ++
    capInstrs 256 512 37 ++ capInstrs 2 256 46 ++ flushInstrs

theorem allPatch_len : allPatchInstrs.length = 385 := by decide
theorem init_len : initStreamInstrs.length = 10 := by decide
theorem bandB_len : bandBInstrs.length = 210 := by decide
theorem prop_len : propInstrs.length = 13 := by decide
theorem capD8_len : (capInstrs 256 512 37).length = 70 := by decide
theorem capHi_len : (capInstrs 2 256 46).length = 70 := by decide
theorem flush_len : flushInstrs.length = 12 := by decide

theorem patch_4098_dec : Manifest.decodeBase (word 4098) = some (.JAL .x0 1208) := by decide +kernel
theorem patch_4235_dec : Manifest.decodeBase (word 4235) = some (.JAL .x0 700) := by decide +kernel
theorem allPatch_dec :
    checkDec ((List.range 385).map (fun j => word (4400 + j))) allPatchInstrs = true := by decide +kernel

theorem fetch_4098 (s : MachineState) (pc : s.pc = wordPC 4098) :
    fetch img s = some (.base (.JAL .x0 1208)) := by
  have hb : 4098 < 29696 := by decide
  rw [W64C7.Code.fetched img Artifact.openingCode rfl s 4098 hb (by decide) pc]
  have h := patch_4098_dec
  dsimp only [word] at h; rw [dif_pos hb] at h; unfold Manifest.decodeBase at h
  cases eq : decodeInstruction (Artifact.openingCode.get 32 ⟨4098, hb⟩) with
  | none => rw [eq] at h; cases h
  | some op => cases op <;> simp_all

theorem fetch_4235 (s : MachineState) (pc : s.pc = wordPC 4235) :
    fetch img s = some (.base (.JAL .x0 700)) := by
  have hb : 4235 < 29696 := by decide
  rw [W64C7.Code.fetched img Artifact.openingCode rfl s 4235 hb (by decide) pc]
  have h := patch_4235_dec
  dsimp only [word] at h; rw [dif_pos hb] at h; unfold Manifest.decodeBase at h
  cases eq : decodeInstruction (Artifact.openingCode.get 32 ⟨4235, hb⟩) with
  | none => rw [eq] at h; cases h
  | some op => cases op <;> simp_all

theorem fetch_patch (j : Nat) (hj : j < 385) (s : MachineState) (pc : s.pc = wordPC (4400 + j)) :
    fetch img s = some (.base (allPatchInstrs.getD j .EBREAK)) :=
  fetch_from_slice 4400 allPatchInstrs (by rw [allPatch_len]; decide)
    (by rw [allPatch_len]; exact allPatch_dec) j (by rw [allPatch_len]; exact hj) s pc

/-! ### Bit-packing lemmas connecting 64-bit accumulator to `Format.packBitsLE` -/

def pack64Nat (bs : List Bool) : Nat :=
  (List.range bs.length).foldl
    (fun acc i => if bs.getD i false then acc ||| (1 <<< i) else acc) 0

def pack64 (bs : List Bool) : Word := BitVec.ofNat 64 (pack64Nat bs)

theorem pack64Nat_testBit (bs : List Bool) (i : Nat) :
    (pack64Nat bs).testBit i = if i < bs.length then bs.getD i false else false := by
  suffices aux : ∀ n (hn : n ≤ bs.length) (acc : Nat),
      Nat.testBit ((List.range n).foldl
        (fun a k => if bs.getD k false then a ||| (1 <<< k) else a) acc) i =
        if i < n then (acc.testBit i || bs.getD i false) else acc.testBit i by
    have h := aux bs.length (le_refl _) 0
    simpa [pack64Nat] using h
  intro n hn acc
  induction n generalizing acc with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases hb : bs.getD n false <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · rw [ih (by omega)]
      by_cases h1 : i < n
      · simp [h1, show i < n + 1 by omega]
      · by_cases h2 : i = n
        · subst h2; simp only [lt_irrefl, ite_false, show i < i + 1 by omega, ite_true, hb, Bool.or_false]
        · simp [h1, show ¬ i < n + 1 by omega]
    · rw [Nat.testBit_or, Nat.testBit_shiftLeft, ih (by omega)]
      by_cases h1 : i < n
      · simp [h1, show i < n + 1 by omega, show ¬ n ≤ i by omega]
      · by_cases h2 : i = n
        · subst h2; simp only [lt_irrefl, ite_false, show i < i + 1 by omega, ite_true, hb, Bool.or_true, le_refl, decide_true, Bool.true_and, Nat.sub_self, Nat.testBit_one_zero]
        · have hbit : (decide (n ≤ i) && (1 : Nat).testBit (i - n)) = false := by
            by_cases hle : n ≤ i
            · rw [decide_eq_true hle, Bool.true_and]
              exact Nat.testBit_lt_two_pow (by
                have := Nat.one_lt_pow (show i - n ≠ 0 by omega) (by norm_num : 1 < 2); omega)
            · simp [hle]
          simp [h1, show ¬ i < n + 1 by omega, hbit]

theorem pack64Nat_lt (bs : List Bool) : pack64Nat bs < 2 ^ bs.length := by
  by_contra h
  push_neg at h
  have hlog : bs.length ≤ Nat.log2 (pack64Nat bs) := by
    have := Nat.log2_self_le (show pack64Nat bs ≠ 0 by have := Nat.two_pow_pos bs.length; omega)
    by_contra hlt
    have h1 := Nat.lt_log2_self (n := pack64Nat bs)
    have h2 : 2 ^ (Nat.log2 (pack64Nat bs) + 1) ≤ 2 ^ bs.length :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have ht := pack64Nat_testBit bs (Nat.log2 (pack64Nat bs))
  rw [if_neg (by omega)] at ht
  have hne := Nat.testBit_log2 (show pack64Nat bs ≠ 0 by have := Nat.two_pow_pos bs.length; omega)
  rw [hne] at ht; contradiction

theorem pack64_getLsbD (bs : List Bool) (i : Nat) (hi : i < 64) :
    (pack64 bs).getLsbD i = if i < bs.length then bs.getD i false else false := by
  rw [pack64, BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and, pack64Nat_testBit]

theorem pack64_append (a b : List Bool) (hle : a.length + b.length ≤ 64) :
    pack64 (a ++ b) = pack64 a ||| (pack64 b <<< a.length) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [pack64_getLsbD _ i hi, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    List.length_append, show i < 64 from hi, decide_true, Bool.true_and]
  by_cases ha : i < a.length
  · simp only [ha, ite_true, show i < a.length + b.length by omega, decide_true, Bool.not_true, Bool.false_and, Bool.or_false]
    rw [List.getD_eq_getElem _ _ (by simp [List.length_append]; omega), List.getElem_append_left ha,
        List.getD_eq_getElem _ _ ha]
  · simp only [ha, ite_false, Bool.false_or, show ¬ i < a.length by omega,
      decide_eq_true (show a.length ≤ i by omega), Bool.true_and, decide_false, Bool.not_false]
    rw [pack64_getLsbD b (i - a.length) (by omega)]
    by_cases hb : i - a.length < b.length
    · simp only [show i < a.length + b.length by omega, hb, ite_true]
      rw [List.getD_eq_getElem _ _ (by simp [List.length_append]; omega), List.getElem_append_right (by omega),
          List.getD_eq_getElem _ _ hb]
    · simp [show ¬ i < a.length + b.length by omega, hb]

theorem pack64_append_lo64 (a b : List Bool) (ha : a.length < 64) (hge : 64 ≤ a.length + b.length) :
    pack64 (a ++ b.take (64 - a.length)) = pack64 a ||| (pack64 b <<< a.length) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [pack64_getLsbD _ i hi, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    List.length_append, List.length_take, show i < 64 from hi, decide_true, Bool.true_and]
  have hlen : a.length + min (64 - a.length) b.length = 64 := by omega
  rw [hlen, if_pos hi]
  by_cases hia : i < a.length
  · simp only [hia, ite_true, decide_true, Bool.not_true, Bool.false_and, Bool.or_false]
    rw [List.getD_eq_getElem _ _ (by simp [List.length_append, List.length_take]; omega),
        List.getElem_append_left hia, List.getD_eq_getElem _ _ hia]
  · have hib : i - a.length < b.length := by omega
    have hit : i - a.length < (b.take (64 - a.length)).length := by rw [List.length_take]; omega
    simp only [hia, ite_false, Bool.false_or, show ¬ i < a.length by omega,
      decide_eq_true (show a.length ≤ i by omega), Bool.true_and, decide_false, Bool.not_false]
    rw [pack64_getLsbD b (i - a.length) (by omega), if_pos hib,
        List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_take]; omega),
        List.getElem_append_right (by omega), List.getElem_take,
        List.getD_eq_getElem _ _ hib]

theorem pack64_append_hi (a b : List Bool) (ha0 : 0 < a.length) (ha : a.length < 64)
    (hb : b.length ≤ 64) :
    pack64 (b.drop (64 - a.length)) = pack64 b >>> (64 - a.length) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [pack64_getLsbD _ i hi, BitVec.getLsbD_ushiftRight]
  by_cases hlt : 64 - a.length + i < 64
  · rw [pack64_getLsbD b (64 - a.length + i) hlt]
    rw [List.length_drop]
    by_cases hmem : i < b.length - (64 - a.length)
    · rw [if_pos hmem, if_pos (by omega),
          List.getD_eq_getElem _ _ (by rw [List.length_drop]; omega), List.getElem_drop,
          List.getD_eq_getElem _ _ (by omega)]
    · rw [if_neg hmem, if_neg (by omega)]
  · rw [List.length_drop, if_neg (by omega)]
    symm
    exact BitVec.getLsbD_of_ge _ _ (by omega)

theorem pack64_bitsOfNat (w x : Nat) (hw : w ≤ 64) :
    pack64 (bitsOfNat w x) = BitVec.ofNat 64 (x % 2^w) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [pack64_getLsbD _ i hi, bitsOfNat_length, BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and,
      Nat.testBit_mod_two_pow]
  by_cases h : i < w
  · rw [if_pos h, decide_eq_true h, Bool.true_and,
        List.getD_eq_getElem _ _ (by simp [bitsOfNat_length, h])]
    simp [bitsOfNat]
  · rw [if_neg h, decide_eq_false h, Bool.false_and]

theorem pack64_byte (bs : List Bool) (k : Nat) (hk : k < 8) :
    BitVec.ofNat 8 ((pack64 bs).toNat >>> (8 * k)) =
      (packBitsLE bs).getD k 0 := by
  by_cases hlen : bs.length ≤ 8 * k
  · have hpack_len : (packBitsLE bs).length ≤ k := by rw [packBitsLE_length]; omega
    rw [List.getD_eq_default _ _ hpack_len]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and,
        show (0 : BitVec 8) = 0#8 from rfl, BitVec.getLsbD_zero, Nat.testBit_shiftRight]
    have hlt : 8 * k + i < 64 := by omega
    have hbit := pack64_getLsbD bs (8 * k + i) hlt
    rw [if_neg (by omega)] at hbit
    rw [BitVec.testBit_toNat, hbit]
  · push Not at hlen
    have hpack_lt : k < (packBitsLE bs).length := by rw [packBitsLE_length]; omega
    have hmem : ∀ (l : List Bool) (j : Nat), j < (packBitsLE l).length →
        (packBitsLE l).getD j 0 = BitVec.ofNat 8 (pack64Nat ((l.drop (8 * j)).take 8)) := by
      intro l
      suffices ∀ n (hn : l.length ≤ n) (j : Nat), j < (packBitsLE l).length →
          (packBitsLE l).getD j 0 = BitVec.ofNat 8 (pack64Nat ((l.drop (8 * j)).take 8)) from
        this l.length (le_refl _)
      intro n
      induction n generalizing l with
      | zero => intro hn j hj; cases l with | nil => simp [packBitsLE] at hj | cons _ _ => simp at hn
      | succ n ih =>
        intro hn j hj
        cases l with
        | nil => simp [packBitsLE] at hj
        | cons b rest =>
          unfold packBitsLE; dsimp only
          cases j with
          | zero => simp [pack64Nat]
          | succ j =>
            change (packBitsLE ((b :: rest).drop 8)).getD j 0 = _
            rw [ih ((b :: rest).drop 8) (by simp at hn ⊢; omega) j (by
              rw [packBitsLE_length] at hj ⊢; simp at hj ⊢; omega)]
            rw [List.drop_drop, show 8 + 8 * j = 8 * (j + 1) by omega]
    rw [hmem bs k hpack_lt]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and,
        Nat.testBit_shiftRight, pack64Nat_testBit]
    have hlt64 : 8 * k + i < 64 := by omega
    rw [BitVec.testBit_toNat, pack64_getLsbD bs (8 * k + i) hlt64]
    rw [List.length_take, List.length_drop]
    by_cases hin : 8 * k + i < bs.length
    · rw [if_pos hin, if_pos (by omega),
          List.getD_eq_getElem bs false hin,
          List.getD_eq_getElem ((bs.drop (8 * k)).take 8) false (by rw [List.length_take, List.length_drop]; omega),
          List.getElem_take, List.getElem_drop]
    · rw [if_neg hin, if_neg (by omega)]

/-- Stream accumulator invariant for `(x20, x4, x1)` and memory `[base ..)`. -/
structure BitBuf (s : MachineState) (base : Nat) (bs : List Bool) : Prop where
  aligned : base % 8 = 0
  fit : base + 8 * ((bs.length + 63) / 64) + 64 ≤ MEMORY_BYTES
  x20 : s.getReg .x20 = BitVec.ofNat 64 (base + 8 * (bs.length / 64))
  x1  : s.getReg .x1  = BitVec.ofNat 64 (bs.length % 64)
  x4  : s.getReg .x4  = pack64 (bs.drop (64 * (bs.length / 64)))
  mem : ∀ k < bs.length / 64,
    s.getMem (BitVec.ofNat 64 (base + 8 * k)) = pack64 ((bs.drop (64 * k)).take 64)

theorem BitBuf.mem_byte {s : MachineState} {base : Nat} {bs : List Bool}
    (hb : BitBuf s base bs) (j : Nat) (hj : j < 8 * (bs.length / 64)) :
    s.getByte (BitVec.ofNat 64 (base + j)) = (packBitsLE bs).getD j 0 := by
  have al : alignToDword (BitVec.ofNat 64 (base + j)) = BitVec.ofNat 64 (base + 8 * (j / 8)) := by
    have := hb.aligned; have := hb.fit
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 64 (base + j) &&& BitVec.ofNat 64 (2^64 - 8)).toNat = _
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hmod1 : (base + j) % 2^64 = base + j := Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at *; omega)
    have hmod2 : (base + 8 * (j / 8)) % 2^64 = base + 8 * (j / 8) := Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at *; omega)
    rw [hmod1, hmod2]
    apply Nat.eq_of_testBit_eq; intro t
    rw [Nat.testBit_and]
    by_cases ht : t < 3
    · have h0 : ((2^64 - 8) % 2^64).testBit t = false := by interval_cases t <;> decide
      have h1 : (base + 8 * (j / 8)).testBit t = false := by
        rw [show base + 8 * (j / 8) = 8 * (base / 8 + j / 8) by omega]
        interval_cases t <;> simp [Nat.testBit, Nat.shiftRight_eq_div_pow] <;> omega
      rw [h0, h1, Bool.and_false]
    · by_cases h64 : t < 64
      · have h1 : ((2^64 - 8) % 2^64).testBit t = true := by
          rw [show (2^64 - 8) % 2^64 = (2^61 - 1) * 2^3 by decide, Nat.testBit_mul_two_pow,
              decide_eq_true (show 3 ≤ t by omega), Bool.true_and,
              Nat.testBit_two_pow_sub_one, decide_eq_true (by omega)]
        rw [h1, Bool.and_true]
        rw [show base + j = 8 * (base / 8 + j / 8) + j % 8 by omega,
            show base + 8 * (j / 8) = 8 * (base / 8 + j / 8) by omega]
        have hdiv : (8 * (base / 8 + j / 8) + j % 8) / 2^t = (8 * (base / 8 + j / 8)) / 2^t := by
          have hpow : 2^t = 8 * 2^(t - 3) := by
            conv_lhs => rw [show t = 3 + (t - 3) by omega, Nat.pow_add]
          rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
              show (8 * (base / 8 + j / 8) + j % 8) / 8 = base / 8 + j / 8 by omega,
              show (8 * (base / 8 + j / 8)) / 8 = base / 8 + j / 8 by omega]
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      · have h0 : ((2^64 - 8) % 2^64).testBit t = false := Nat.testBit_lt_two_pow (by
          have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 64 ≤ t by omega); omega)
        have h1 : (base + 8 * (j / 8)).testBit t = false := Nat.testBit_lt_two_pow (by
          have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 64 ≤ t by omega)
          unfold MEMORY_BYTES at *; omega)
        rw [h0, h1, Bool.and_false]
  unfold MachineState.getByte
  rw [al, hb.mem (j / 8) (by omega)]
  have hbyteOff : byteOffset (BitVec.ofNat 64 (base + j)) = j % 8 := by
    have ha := hb.aligned; have hf := hb.fit
    have hj' : j < 8 * ((bs.length + 63) / 64) := by omega
    have hlt : base + j < 2^64 := by unfold MEMORY_BYTES at hf; omega
    have hmod : (BitVec.ofNat 64 (base + j)).toNat % 8 = j % 8 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
    rw [byteOffset, BitVec.toNat_and, show (7#64).toNat = 2^3 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, hmod]
  have hext : ∀ (v : Word) (r : Nat), r < 8 → extractByte v r = BitVec.ofNat 8 (v.toNat >>> (8 * r)) := by
    intro v r hr; interval_cases r <;> (unfold extractByte; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat, hi])
  rw [hbyteOff, hext _ (j % 8) (by omega), pack64_byte _ (j % 8) (by omega)]
  -- match `(packBitsLE ((bs.drop (64*(j/8))).take 64)).getD (j%8) 0` with `(packBitsLE bs).getD j 0`
  have aux : ∀ (l : List Bool) (q r : Nat), q < l.length / 64 → r < 8 →
      (packBitsLE ((l.drop (64 * q)).take 64)).getD r 0 = (packBitsLE l).getD (8 * q + r) 0 := by
    intro l q r hq hr
    have hsplit : ∀ (m : Nat) (ll : List Bool), m ≤ ll.length / 64 →
        (packBitsLE ll).getD (8 * m + r) 0 = (packBitsLE (ll.drop (64 * m))).getD r 0 := by
      intro m
      induction m with
      | zero => intro ll _; simp
      | succ m ih =>
        intro ll hm
        have hdrop8 : ∀ k (xs : List Bool), k * 8 ≤ xs.length →
            (packBitsLE xs).drop k = packBitsLE (xs.drop (8 * k)) := by
          intro k; induction k with
          | zero => intro xs _; simp
          | succ k ihk =>
            intro xs hxs
            cases xs with
            | nil => simp at hxs
            | cons b rest =>
              conv_lhs => unfold packBitsLE
              dsimp only
              change (packBitsLE ((b :: rest).drop 8)).drop k = _
              rw [ihk _ (by simp at hxs ⊢; omega), List.drop_drop,
                  show 8 + 8 * k = 8 * (k + 1) by omega]
        have h8 := hdrop8 8 ll (by omega)
        have hget : (packBitsLE ll).getD (8 * (m + 1) + r) 0 =
            ((packBitsLE ll).drop 8).getD (8 * m + r) 0 := by
          rw [show 8 * (m + 1) + r = 8 + (8 * m + r) by omega]
          by_cases hin : 8 + (8 * m + r) < (packBitsLE ll).length
          · rw [List.getD_eq_getElem _ _ hin, List.getD_eq_getElem _ _ (by rw [List.length_drop]; omega), List.getElem_drop]
          · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by rw [List.length_drop]; omega)]
        rw [hget, h8, ih (ll.drop 64) (by rw [List.length_drop]; omega), List.drop_drop]
        rw [show 64 + 64 * m = 64 * (m + 1) by omega]
    have h1 := hsplit q l (by omega)
    rw [h1]
    have htake : ∀ (xs : List Bool), 64 ≤ xs.length → r < 8 →
        (packBitsLE (xs.take 64)).getD r 0 = (packBitsLE xs).getD r 0 := by
      intro xs hxs hr
      have hlen : 8 * r + 8 ≤ (xs.take 64).length := by rw [List.length_take]; omega
      have hpref : ∀ (k : Nat) (as : List Bool), 8 * k ≤ as.length →
          (packBitsLE as).take k = packBitsLE (as.take (8 * k)) := by
        intro k; induction k with
        | zero => intro as _; simp [packBitsLE]
        | succ k ihk =>
          intro as has
          cases as with
          | nil => simp at has
          | cons b rest =>
            have hcons : (b :: rest).take (8 * (k + 1)) =
                (b :: rest).take 8 ++ ((b :: rest).drop 8).take (8 * k) := by
              rw [show 8 * (k + 1) = 8 + 8 * k by omega, List.take_add]
            have hne : (b :: rest).take (8 * (k + 1)) ≠ [] := by rw [hcons]; simp
            obtain ⟨c, cs, hcc⟩ := List.exists_cons_of_ne_nil hne
            rw [hcc]
            conv_lhs => unfold packBitsLE
            conv_rhs => unfold packBitsLE
            dsimp only
            have hlen8 : ((b :: rest).take 8).length = 8 := by rw [List.length_take]; simp at has ⊢; omega
            have h1eq : (c :: cs).take 8 = (b :: rest).take 8 := by
              rw [← hcc, hcons, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
            have h2eq : (c :: cs).drop 8 = ((b :: rest).drop 8).take (8 * k) := by
              rw [← hcc, hcons, List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
            rw [h1eq, h2eq, List.take_succ_cons, ihk ((b :: rest).drop 8) (by simp at has ⊢; omega)]
      have h8 := hpref 8 xs (by omega)
      rw [← h8]
      by_cases hin : r < (packBitsLE xs).length
      · rw [List.getD_eq_getElem _ _ (by rw [List.length_take]; omega), List.getElem_take, List.getD_eq_getElem _ _ hin]
      · rw [List.getD_eq_default _ _ (by rw [List.length_take]; omega), List.getD_eq_default _ _ (by omega)]
    exact htake (l.drop (64 * q)) (by rw [List.length_drop]; omega) hr
  simpa [show 8 * (j / 8) + j % 8 = j by omega] using aux bs (j / 8) (j % 8) (by omega) (by omega)

end CommitGolfCandidate.W64C7.OpenStream
