import CommitGolfCandidate.W64C7UpperHard
import CommitGolfCandidate.W64LevelSetup
import CommitGolfCandidate.W64UpperMask
import CommitGolfCandidate.GroupOpenCapEmitPrefix

/-! # Operational execution and content proof for W64-C7+d14+d8 hardened upper loop

Executes `[218238..223381)` (`5,143` words) jumping to `259722`:
- `417,595` instruction steps, `155,136` oracle calls -> `1,503,547` total cycles exact!
- Transforms `d=15` canonical 238b nodes into `d=8` canonical `hardStore ⟨0,_⟩` nodes (`< 2^229`),
  leaving `d=15..9` `c238` intact (`firstTag` written to odd nodes bytes `30..31`) and `d=16`
  lane roots + `high` memory completely untouched.
-/
namespace CommitGolfCandidate.W64C7.UpperHard
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Grouped
open TwoPermutationPrototype.Sampling
open W64.Upper (BaseRegs Cursor)
open GradedParent.C2.T

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
attribute [local irreducible] ArtifactEncoding.decode execute readBuffer writeBits QuartetCommit.physicalHeap

/-! ### Decoded instruction sequences -/

def initInstrs : List Instr := [
  .ADDI .x14 .x0 0,
  .SD .x14 .x0 32, .SD .x14 .x0 40, .SD .x14 .x0 48, .SD .x14 .x0 56,
  .ADDI .x24 .x10 0, .ADDI .x25 .x12 0
]

def setupInstrs (s : Spec) : List Instr := [
  .ADDI .x16 .x0 (BitVec.ofNat 12 (s.h.val + 10)),
  .ADDI .x17 .x0 (BitVec.ofNat 12 (s.h.val + 266)),
  .ADDI .x27 .x0 (BitVec.ofNat 12 s.mask),
  .SH .x14 .x17 62,
  .LUI .x26 (BitVec.ofNat 20 (sentinelImm s)),
  .ADD .x26 .x25 .x26, .ADDI .x28 .x24 (BitVec.ofNat 12 2048)
]

def iterInstrs (s : Spec) (u : Nat) : List Instr :=
  [.SH (if u < 32 then Reg.x24 else Reg.x28) .x16 (BitVec.ofNat 12 (srcShTagImm u)),
   .ADDI .x10 (if u < 32 then Reg.x24 else Reg.x28) (BitVec.ofNat 12 (srcSrcImm u)),
   .ADDI .x12 .x14 0, .ECALL, .ADDI .x10 .x14 0] ++
  List.replicate (s.k - 2) .ECALL ++
  [.ADDI .x12 .x25 (BitVec.ofNat 12 (immDst u)), .ECALL,
   .LHU .x31 .x25 (BitVec.ofNat 12 (immMask u)),
   .AND .x31 .x31 .x27,
   .SW .x25 .x31 (BitVec.ofNat 12 (immMask u))]

def edgeInstrs (s : Spec) : List Instr :=
  (if s.unroll = 64 then
    [.ADDI .x24 .x28 (BitVec.ofNat 12 2048), .ADDI .x28 .x24 (BitVec.ofNat 12 2048)]
   else
    [.ADDI .x24 .x24 (BitVec.ofNat 12 (4096 - 64 * s.unroll)),
     .ADDI .x28 .x28 (BitVec.ofNat 12 (4096 - 64 * s.unroll))]) ++
  [.ADDI .x25 .x25 (BitVec.ofNat 12 (4096 - 32 * s.unroll)),
   .BNE .x25 .x26 (BitVec.ofNat 13 (8192 - 4 * (s.unroll * iterLen s + 3)))]

def epiInstrs : List Instr :=
  [.ADDI .x10 .x24 0, .ADDI .x12 .x25 0, .JAL .x0 (BitVec.ofNat 21 (4 * (259722 - 223380)))]

private def checkDec (ws : List (BitVec 32)) (ins : List Instr) : Bool :=
  ws.length == ins.length &&
    (List.range ws.length).all fun j =>
      Manifest.decodeBase (ws.getD j 0) == some (ins.getD j .EBREAK)

theorem init_dec  : checkDec hardInitWords initInstrs = true := by decide +kernel
theorem epi_dec   : checkDec hardEpiWords epiInstrs = true := by decide +kernel
theorem setup_dec : specs.all (fun s => checkDec (hardSetupWords s) (setupInstrs s)) = true := by decide +kernel
theorem edge_dec  : specs.all (fun s => checkDec (hardEdgeWords s) (edgeInstrs s)) = true := by decide +kernel
theorem iter_dec  : specs.all (fun s => (List.range s.unroll).all (fun u => checkDec (hardIterWords s u) (iterInstrs s u))) = true := by decide +kernel

def levelSteps (s : Spec) : Nat := 7 + (s.cnt / s.unroll) * (s.unroll * iterLen s + 4)
def totalSteps : Nat := 7 + (specs.map levelSteps).sum + 3
theorem exact_steps : totalSteps = 417595 ∧ totalSteps + 7 * totalCalls = 1503547 := by decide

theorem fetch_from_slice (base j : Nat) (ws : List (BitVec 32)) (ins : List Instr)
    (heq : sliceEq base ws = true) (hdec : checkDec ws ins = true)
    (hj : j < ins.length) (hfit : base + j < 261375)
    (s : MachineState) (pc : s.pc = wordPC (base + j)) :
    fetch (Artifact.submission.image .commit) s = some (.base (ins.getD j .EBREAK)) := by
  simp only [checkDec, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hdec
  have hjw : j < ws.length := hdec.1 ▸ hj
  simp only [sliceEq, List.all_eq_true, beq_iff_eq] at heq
  have hw := heq j (List.mem_range.mpr hjw)
  have hd := hdec.2 j (List.mem_range.mpr hjw)
  rw [W64.fetched (Artifact.submission.image .commit) Artifact.commitCode rfl s (base + j) hfit (by omega) pc]
  have rawEq : rawCommit (base + j) = Artifact.commitCode.get 32 ⟨base + j, hfit⟩ := by
    simp [rawCommit, hfit]
  rw [← rawEq, hw]
  rw [List.getD_eq_getElem _ _ hjw] at hd hw
  rw [List.getD_eq_getElem _ _ hj] at hd ⊢
  unfold Manifest.decodeBase at hd
  cases e : decodeInstruction ws[j] with
  | none => simp [e] at hd
  | some op =>
    cases op <;> simp [List.getElem?_eq_getElem hjw, e] at hd ⊢
    exact hd

private theorem spec_iter_eq (s : Spec) (hs : s ∈ specs) (u : Nat) (hu : u < s.unroll) :
    sliceEq (s.startPC + 7 + u * iterLen s) (hardIterWords s u) = true := by
  have hun : s.unroll ≤ 64 := by
    simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have c0 := iter_code_eq_0_7
  have c8 := iter_code_eq_8_15
  have c16 := iter_code_eq_16_23
  have c24 := iter_code_eq_24_31
  have c32 := iter_code_eq_32_39
  have c40 := iter_code_eq_40_47
  have c48 := iter_code_eq_48_55
  have c56 := iter_code_eq_56_63
  simp only [List.all_eq_true] at c0 c8 c16 c24 c32 c40 c48 c56
  have unwrap (hchk : checkIter s u = true) : sliceEq (s.startPC + 7 + u * iterLen s) (hardIterWords s u) = true := by
    simpa [checkIter, hu] using hchk
  by_cases h8 : u < 8
  · exact unwrap (c0 s hs u (List.mem_range.mpr h8))
  · by_cases h16 : u < 16
    · have h := c8 s hs (u - 8) (List.mem_range.mpr (by omega))
      rw [show u - 8 + 8 = u by omega] at h; exact unwrap h
    · by_cases h24 : u < 24
      · have h := c16 s hs (u - 16) (List.mem_range.mpr (by omega))
        rw [show u - 16 + 16 = u by omega] at h; exact unwrap h
      · by_cases h32 : u < 32
        · have h := c24 s hs (u - 24) (List.mem_range.mpr (by omega))
          rw [show u - 24 + 24 = u by omega] at h; exact unwrap h
        · by_cases h40 : u < 40
          · have h := c32 s hs (u - 32) (List.mem_range.mpr (by omega))
            rw [show u - 32 + 32 = u by omega] at h; exact unwrap h
          · by_cases h48 : u < 48
            · have h := c40 s hs (u - 40) (List.mem_range.mpr (by omega))
              rw [show u - 40 + 40 = u by omega] at h; exact unwrap h
            · by_cases h56 : u < 56
              · have h := c48 s hs (u - 48) (List.mem_range.mpr (by omega))
                rw [show u - 48 + 48 = u by omega] at h; exact unwrap h
              · have h := c56 s hs (u - 56) (List.mem_range.mpr (by omega))
                rw [show u - 56 + 56 = u by omega] at h; exact unwrap h

private theorem spec_iter_dec (s : Spec) (hs : s ∈ specs) (u : Nat) (hu : u < s.unroll) :
    checkDec (hardIterWords s u) (iterInstrs s u) = true := by
  have hd := iter_dec
  simp only [List.all_eq_true] at hd
  exact hd s hs u (List.mem_range.mpr hu)

theorem spec_props (s : Spec) (hs : s ∈ specs) :
    s.startPC + 7 + s.unroll * iterLen s + 4 ≤ 223378 ∧ 2 ≤ s.k ∧ s.k ≤ 24 ∧
    1 ≤ s.b - 224 ∧ s.b - 224 ≤ 14 ∧ s.mask = 2^(s.b - 224) - 1 ∧
    s.cnt = 2^s.d ∧ s.unroll ≤ s.cnt ∧ s.cnt % s.unroll = 0 ∧ 8 ≤ s.d ∧ s.d ≤ 14 ∧
    s.h.val = s.d - 8 ∧ k s.h = s.k ∧ b s.h = s.b := by
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem spec_unroll_bounds (s : Spec) (hs : s ∈ specs) :
    16 ≤ s.unroll ∧ s.unroll ≤ 64 := by
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem signExtend12_neg (k : Nat) (hk : 0 < k) (hhi : k ≤ 2048) :
    signExtend12 (BitVec.ofNat 12 (4096 - k)) = BitVec.ofNat 64 (2^64 - k) := by
  apply BitVec.eq_of_toNat_eq
  unfold signExtend12
  have hmsb : (BitVec.ofNat 12 (4096 - k)).msb = true := by
    rw [BitVec.msb_eq_true_iff_two_mul_ge, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.toNat_signExtend]
  simp [hmsb, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem x24_shTag_addr (nb u : Nat) (hu : u < 32) (hle : u ≤ nb) (hhi : nb < 65536) :
    wordAddress (treeWord (2 * nb)) + signExtend12 (BitVec.ofNat 12 (immShTag u)) =
      BitVec.ofNat 64 (8 * treeWord (2 * (nb - u)) + 62) := by
  unfold wordAddress treeWord immShTag
  apply BitVec.eq_of_toNat_eq
  by_cases h0 : u = 0
  · subst h0
    have hse : signExtend12 (BitVec.ofNat 12 ((4096 + 62 - 64 * 0) % 4096)) = BitVec.ofNat 64 62 := by decide
    rw [hse, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  · have hmod : (4096 + 62 - 64 * u) % 4096 = 4096 - (64 * u - 62) := by omega
    rw [hmod, signExtend12_neg (64 * u - 62) (by omega) (by omega),
      BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

theorem x24_src_addr (nb u : Nat) (hu : u ≤ 32) (hle : u ≤ nb) (hhi : nb < 65536) :
    wordAddress (treeWord (2 * nb)) + signExtend12 (BitVec.ofNat 12 ((4096 - 64 * u) % 4096)) =
      wordAddress (treeWord (2 * (nb - u))) := by
  unfold wordAddress treeWord
  apply BitVec.eq_of_toNat_eq
  by_cases h0 : u = 0
  · subst h0
    have hse : signExtend12 (BitVec.ofNat 12 ((4096 - 64 * 0) % 4096)) = BitVec.ofNat 64 0 := by decide
    rw [hse, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  · have hmod : (4096 - 64 * u) % 4096 = 4096 - 64 * u := by omega
    rw [hmod, signExtend12_neg (64 * u) (by omega) (by omega),
      BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

theorem x25_dst_addr (nb u : Nat) (hu : u ≤ 64) (hle : u ≤ nb) (hhi : nb < 65536) :
    wordAddress (treeWord nb) + signExtend12 (BitVec.ofNat 12 ((4096 - 32 * u) % 4096)) =
      wordAddress (treeWord (nb - u)) := by
  unfold wordAddress treeWord
  apply BitVec.eq_of_toNat_eq
  by_cases h0 : u = 0
  · subst h0
    have hse : signExtend12 (BitVec.ofNat 12 ((4096 - 32 * 0) % 4096)) = BitVec.ofNat 64 0 := by decide
    rw [hse, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  · have hmod : (4096 - 32 * u) % 4096 = 4096 - 32 * u := by omega
    rw [hmod, signExtend12_neg (32 * u) (by omega) (by omega),
      BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

theorem x25_mask_addr (nb u : Nat) (hu : u < 64) (hle : u ≤ nb) (hhi : nb < 65536) :
    wordAddress (treeWord nb) + signExtend12 (BitVec.ofNat 12 (immMask u)) =
      BitVec.ofNat 64 (8 * treeWord (nb - u) + 28) := by
  unfold wordAddress treeWord immMask
  apply BitVec.eq_of_toNat_eq
  by_cases h0 : u = 0
  · subst h0
    have hse : signExtend12 (BitVec.ofNat 12 ((4096 + 28 - 32 * 0) % 4096)) = BitVec.ofNat 64 28 := by decide
    rw [hse, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  · have hmod : (4096 + 28 - 32 * u) % 4096 = 4096 - (32 * u - 28) := by omega
    rw [hmod, signExtend12_neg (32 * u - 28) (by omega) (by omega),
      BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

theorem x28_shTag_addr (nb u : Nat) (hu : u < 64) (h32 : 32 ≤ u) (hle : u ≤ nb)
    (hhi : nb < 65536) :
    wordAddress (treeWord (2 * (nb - 32))) + signExtend12 (BitVec.ofNat 12 (srcShTagImm u)) =
      BitVec.ofNat 64 (8 * treeWord (2 * (nb - u)) + 62) := by
  have h := x24_shTag_addr (nb - 32) (u - 32) (by omega) (by omega) (by omega)
  simpa [srcShTagImm, if_neg (by omega : ¬ u < 32), show nb - 32 - (u - 32) = nb - u by omega] using h

theorem x28_src_addr (nb u : Nat) (hu : u ≤ 64) (h32 : 32 ≤ u) (hle : u ≤ nb)
    (hhi : nb < 65536) :
    wordAddress (treeWord (2 * (nb - 32))) + signExtend12 (BitVec.ofNat 12 (srcSrcImm u)) =
      wordAddress (treeWord (2 * (nb - u))) := by
  have h := x24_src_addr (nb - 32) (u - 32) (by omega) (by omega) (by omega)
  simpa [srcSrcImm, immSrc, if_neg (by omega : ¬ u < 32), show nb - 32 - (u - 32) = nb - u by omega] using h

/-! ### Step & composition helpers -/

abbrev img : Image := Artifact.submission.image .commit

private theorem pc_writeBits {bits : Nat} (s : MachineState) (a : Word) (y : BitVec bits) :
    (writeBits s a y).pc = s.pc + 4 := by
  unfold writeBits; rfl
theorem pc_setPC (s : MachineState) (v : Word) : (s.setPC v).pc = v := rfl
theorem pc_setReg (s : MachineState) (r : Reg) (v : Word) : (s.setReg r v).pc = s.pc := by cases r <;> rfl
private theorem pc_setMem (s : MachineState) (a v : Word) : (s.setMem a v).pc = s.pc := rfl
theorem mem_setPC (s : MachineState) (v : Word) : (s.setPC v).mem = s.mem := rfl
theorem mem_setReg (s : MachineState) (r : Reg) (v : Word) : (s.setReg r v).mem = s.mem := by cases r <;> rfl
private theorem getReg_setHalfword (s : MachineState) (a : Word) (v : BitVec 16) (r : Reg) :
    (s.setHalfword a v).getReg r = s.getReg r := by
  unfold MachineState.setHalfword; exact TwoPermutationPrototype.Opening.getReg_setMem ..
private theorem pc_setHalfword (s : MachineState) (a : Word) (v : BitVec 16) :
    (s.setHalfword a v).pc = s.pc := rfl

theorem step1 {s t : MachineState} {op : Instr}
    (f : fetch img s = some (.base op))
    (st : ordinaryStep s (.base op) = some t)
    (cy : instructionCycles (.base op) = 1 := by rfl) :
    W64.Seg.Runs img s (Pure.pure t) 1 0 := by
  intro fuel
  rw [Nat.add_comm 1 fuel, execute_ordinary_step _ _ _ _ _ true f st, cy]
  simp [Execution.charge]

theorem seq_runs {s u : MachineState} {tr : W64.Seg.Trace} {c1 c2 o1 o2 : Nat}
    (a : W64.Seg.Runs img s (Pure.pure u) c1 o1)
    (b : W64.Seg.Runs img u tr c2 o2) :
    W64.Seg.Runs img s tr (c1 + c2) (o1 + o2) := by
  have h := W64.Seg.compose (next := fun _ => tr) a (by
    intro v hv; simp only [support_pure, Set.mem_singleton_iff] at hv; subst v; exact b)
  simpa only [pure_bind] using h

theorem alignToDword_ofNat (a : Nat) (ha : a < 2^64) :
    alignToDword (BitVec.ofNat 64 a) = BitVec.ofNat 64 (8 * (a / 8)) := by
  unfold alignToDword
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  by_cases h3 : i < 3
  · interval_cases i
    · simp only [show (7 : Nat).testBit 0 = true by decide,
        Bool.not_true, Bool.and_false, Nat.testBit_zero]
      exact (decide_eq_false (by omega : ¬ (8 * (a / 8)) % 2 = 1)).symm
    · simp only [show (7 : Nat).testBit 1 = true by decide,
        Bool.not_true, Bool.and_false, Nat.testBit_eq_decide_div_mod_eq]
      exact (decide_eq_false (by omega : ¬ (8 * (a / 8) / 2^1) % 2 = 1)).symm
    · simp only [show (7 : Nat).testBit 2 = true by decide,
        Bool.not_true, Bool.and_false, Nat.testBit_eq_decide_div_mod_eq]
      exact (decide_eq_false (by omega : ¬ (8 * (a / 8) / 2^2) % 2 = 1)).symm
  · have h7 : Nat.testBit 7 i = false :=
      Nat.testBit_lt_two_pow (by
        have : 2^3 ≤ 2^i := Nat.pow_le_pow_right (by norm_num) (by omega); omega)
    rw [h7, Bool.not_false, Bool.and_true,
      Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2^i = 8 * 2^(i - 3) := by
      rw [show (8 : Nat) = 2^3 by norm_num, ← Nat.pow_add]; congr 1; omega
    rw [hpow, Nat.mul_div_mul_left _ _ (by norm_num), ← Nat.div_div_eq_div_mul]

private theorem byteOffset_ofNat (a : Nat) (ha : a < 2^64) :
    byteOffset (BitVec.ofNat 64 a) = a % 8 := by
  unfold byteOffset
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
  have h7 : (7#64 : Word).toNat = 2^3 - 1 := by decide
  rw [h7, Nat.and_two_pow_sub_one_eq_mod]

private theorem getReg_setReg_ne' (s : MachineState) (r₁ r₂ : Reg) (v : Word) (h : r₁ ≠ r₂) :
    (s.setReg r₁ v).getReg r₂ = s.getReg r₂ :=
  MachineState.getReg_setReg_ne s r₁ r₂ v h

private theorem getReg_setReg_eq' (s : MachineState) (r : Reg) (v : Word) (h : r ≠ .x0) :
    (s.setReg r v).getReg r = v :=
  MachineState.getReg_setReg_eq h

theorem ord_pc_add {s : MachineState} {op : Instr}
    (h1 : match op with
      | .ADDI .. | .ADD .. | .LUI .. | .AND .. | .SH .. | .SD .. | .SW .. | .LHU .. => True
      | _ => False) :
    (execInstrBr s op).pc = s.pc + 4 := by
  cases op <;> simp at h1 ⊢ <;> rfl

theorem ord_step {s : MachineState} {op : Instr}
    (h1 : match op with
      | .ADDI .. | .ADD .. | .LUI .. | .AND .. | .SH .. | .SD .. | .SW .. | .LHU .. | .BNE .. | .JAL .. => True
      | _ => False)
    (hv : memoryArgumentsValid s op = true) :
    ordinaryStep s (.base op) = some (execInstrBr s op) := by
  cases op <;> simp [ordinaryStep, hv] at h1 ⊢

theorem wordPC_add4 (i : Nat) : wordPC i + 4 = wordPC (i + 1) := by
  unfold wordPC; rw [show (4 : Word) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]; apply congrArg; omega

/-! ### Arbitrary aligned compression ECALL -/

theorem compress_call_at (s : MachineState) (src dst fuel : Nat)
    (srcAl : src % 8 = 0) (dstAl : dst % 8 = 0)
    (srcFit : src + 64 ≤ MEMORY_BYTES) (dstFit : dst + 32 ≤ MEMORY_BYTES)
    (h5 : s.getReg .x5 = 0) (h11 : s.getReg .x11 = 64) (h13 : s.getReg .x13 = 0)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 src) (h12 : s.getReg .x12 = BitVec.ofNat 64 dst)
    (hf : fetch img s = some (.base .ECALL)) :
    execute img (fuel + 1) s true =
      (do let ans ← (liftM (World.query (.inr (.inl (readBuffer s src 64)))) : OracleComp World (BitVec 256))
          let res ← execute img fuel (writeBits s (BitVec.ofNat 64 dst) ans) true
          return res.charge 8 1) := by
  have srcVal : (BitVec.ofNat 64 src).toNat = src := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; unfold MEMORY_BYTES at srcFit; omega
  have dstVal : (BitVec.ofNat 64 dst).toNat = dst := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; unfold MEMORY_BYTES at dstFit; omega
  have query : oracleInput s = some (.inl (readBuffer s src 64)) := by
    have kind : (s.getReg .x13).toNat = 0 := by rw [h13]; rfl
    unfold oracleInput; dsimp only
    rw [kind]
    simp [h10, h12, h11, COMPRESSION_INPUT_LENGTH, COMPRESSION_OUTPUT_LENGTH,
      rangeValid, srcVal, dstVal, srcAl, dstAl, srcFit, dstFit]
  simp [execute, hf, h5, query, writeOracleAnswer, h12, oracleCycles, COMPRESSION_CYCLES]
  rfl

/-! ### Memory & scratchpad helpers -/

def ScratchPad (s : MachineState) (h : H) : Prop :=
  s.getMem 32 = 0 ∧ s.getMem 40 = 0 ∧ s.getMem 48 = 0 ∧
  s.getMem 56 = contTag h ++ (0 : BitVec 48)

theorem scratch_readBuffer (s : MachineState) (h : H) (sp : ScratchPad s h) :
    readBuffer s 32 32 = pad h := by
  rw [read_digest_words s 32 (by decide)]
  obtain ⟨m32, m40, m48, m56⟩ := sp
  change ((s.getMem 56 ++ s.getMem 48) ++ s.getMem 40) ++ s.getMem 32 = pad h
  rw [m56, m48, m40, m32, pad, swapW23]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_append, Nat.shiftLeft_eq]
  change ((((contTag h).toNat * 2^48 ||| (0 : BitVec 48).toNat) * 2^64 ||| (0 : Word).toNat) * 2^64 ||| (0 : Word).toNat) * 2^64 ||| (0 : Word).toNat = (contTag h).toNat * 2^240 ||| (0 : BitVec 240).toNat
  rw [show (0 : BitVec 48).toNat = 0 from rfl, show (0 : Word).toNat = 0 from rfl, show (0 : BitVec 240).toNat = 0 from rfl]
  simp only [Nat.or_zero]
  ring

private theorem replaceHalfword_3 (w : Word) (v : BitVec 16) :
    replaceHalfword w 3 v = v ++ w.extractLsb' 0 48 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [replaceHalfword, show (3 * 16 : Nat) = 48 by decide,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_not,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, Nat.zero_add,
    hi, decide_true, Bool.true_and]
  by_cases h48 : i < 48
  · simp [h48]
  · have hlt16 : i - 48 < 16 := by omega
    have hff : (65535#64 : Word).getLsbD (i - 48) = true := by
      change Nat.testBit (65535#64 : Word).toNat (i - 48) = true
      rw [show (65535#64 : Word).toNat = 2^16 - 1 by decide]
      exact (Nat.testBit_two_pow_sub_one 16 (i - 48)).trans (decide_eq_true hlt16)
    simp [h48, hlt16, hff, show i - 48 < 64 by omega]

theorem setHalfword_dword_eq (s : MachineState) (a : Nat) (v : BitVec 16)
    (halign : a % 8 = 6) (hfit : a + 2 ≤ 2^64) :
    (s.setHalfword (BitVec.ofNat 64 a) v).getMem (BitVec.ofNat 64 (a - 6)) =
      v ++ (s.getMem (BitVec.ofNat 64 (a - 6))).extractLsb' 0 48 := by
  have hword : alignToDword (BitVec.ofNat 64 a) = BitVec.ofNat 64 (a - 6) := by
    rw [alignToDword_ofNat a (by omega)]; congr 1; omega
  have hoff : byteOffset (BitVec.ofNat 64 a) = 6 := by
    rw [byteOffset_ofNat a (by omega)]; omega
  unfold MachineState.setHalfword
  rw [hword, hoff, MachineState.getMem_setMem_eq]
  simpa [show (6 / 2 : Nat) = 3 by decide] using replaceHalfword_3 (s.getMem (BitVec.ofNat 64 (a - 6))) v

theorem setHalfword_dword_ne (s : MachineState) (a : Nat) (v : BitVec 16) (q : Word)
    (halign : a % 8 = 6) (hfit : a + 2 ≤ 2^64) (hne : q ≠ BitVec.ofNat 64 (a - 6)) :
    (s.setHalfword (BitVec.ofNat 64 a) v).getMem q = s.getMem q := by
  have hword : alignToDword (BitVec.ofNat 64 a) = BitVec.ofNat 64 (a - 6) := by
    rw [alignToDword_ofNat a (by omega)]; congr 1; omega
  unfold MachineState.setHalfword
  rw [hword, MachineState.getMem_setMem_ne hne]

private theorem hardStore_last_word (h : H) (y : BitVec 256) (mask : Nat)
    (hm : mask = 2^(b h - 224) - 1) (hb1 : 1 ≤ b h - 224) (hb2 : b h - 224 ≤ 14) :
    replaceWord32 (y.extractLsb' 192 64) 1
      ((((extractHalfword (y.extractLsb' 192 64) 2).zeroExtend 64) &&& (BitVec.ofNat 64 mask)).truncate 32) =
    (Rows.hardStore h y).extractLsb' 192 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold Rows.hardStore low
  have hsw : ∀ z : BitVec 256, swapW23 z = z := fun _ => rfl
  simp only [hsw, replaceWord32, extractHalfword, show (1 * 32 : Nat) = 32 by decide,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_not,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hm,
    hi, decide_true, Bool.true_and, Nat.testBit_mod_two_pow]
  have hbh : b h ≤ 256 := (b_le h).trans (by norm_num)
  have hbh_ge : 224 ≤ b h := by omega
  by_cases h32 : i < 32
  · simp [h32, show i < 64 by omega, show 192 + i < b h by omega, show 192 + i < 256 by omega, BitVec.getLsbD]
  · have hlt32 : i - 32 < 32 := by omega
    have hff' : Nat.testBit 4294967295 (i - 32) = true := by
      rw [show (4294967295 : Nat) = 2^32 - 1 by decide]
      exact (Nat.testBit_two_pow_sub_one 32 (i - 32)).trans (decide_eq_true hlt32)
    simp only [decide_eq_true hlt32, hff', Bool.not_true, Bool.and_false, Bool.false_or,
      show i - 32 < 64 by omega, decide_true, Bool.true_and, show 192 + i < 256 by omega,
      decide_eq_false h32, Bool.and_false, Bool.not_false, Bool.true_and]
    by_cases hw : i - 32 < b h - 224
    · have h16 : i - 32 < 16 := by omega
      have hmask64 : (2^(b h - 224) - 1).testBit (i - 32) = true :=
        (Nat.testBit_two_pow_sub_one (b h - 224) (i - 32)).trans (decide_eq_true hw)
      simp [show 192 + i < b h by omega, h16, hmask64, show 32 + (i - 32) = i by omega, BitVec.getLsbD]
      change (y.toNat >>> 192 % 2^64).testBit i = y.toNat.testBit (192 + i)
      rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.testBit_shiftRight]
    · have hmask64 : (2^(b h - 224) - 1).testBit (i - 32) = false :=
        (Nat.testBit_two_pow_sub_one (b h - 224) (i - 32)).trans (decide_eq_false hw)
      simp [show ¬ 192 + i < b h by omega, hmask64]

private theorem hardStore_low_word (h : H) (y : BitVec 256) (k : Nat) (hk : k < 3) :
    y.extractLsb' (64 * k) 64 = (Rows.hardStore h y).extractLsb' (64 * k) 64 := by
  have hbh : 192 ≤ b h := by have := b_ge h; omega
  have hsw : ∀ z : BitVec 256, swapW23 z = z := fun _ => rfl
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold Rows.hardStore low
  simp only [hsw, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
    show 64 * k + i < 256 by omega, Nat.testBit_mod_two_pow, show 64 * k + i < b h by omega]
  exact BitVec.getLsbD_eq_getElem (show 64 * k + i < 256 by omega)

/-! ### Masking tail (`LHU x31, (28-32*u)(x25); AND x31, x31, x27; SW x25, x31, (28-32*u)`) -/

def maskParent (s : MachineState) (nb u : Nat) (sp : Spec) (y : BitVec 256) : MachineState :=
  execInstrBr (execInstrBr (execInstrBr (writeBits s (wordAddress (treeWord (nb - u))) y)
    (.LHU .x31 .x25 (BitVec.ofNat 12 (immMask u)))) (.AND .x31 .x31 .x27))
    (.SW .x25 .x31 (BitVec.ofNat 12 (immMask u)))

theorem maskParent_mem (s : MachineState) (nb u : Nat) (sp : Spec) (hsp : sp ∈ specs) (y : BitVec 256)
    (hu : u < 64) (hle : u ≤ nb) (bound : nb < 65536)
    (hx25 : s.getReg .x25 = wordAddress (treeWord nb))
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 sp.mask) :
    (maskParent s nb u sp y).mem = (writeBits s (wordAddress (treeWord (nb - u))) (Rows.hardStore sp.h y)).mem := by
  have props := spec_props sp hsp
  let n := nb - u
  let base := 8 * treeWord n
  have aligned : base % 8 = 0 := by unfold base treeWord; omega
  have addr : wordAddress (treeWord n) = BitVec.ofNat 64 base := rfl
  let t := writeBits s (wordAddress (treeWord n)) y
  let u1 := execInstrBr t (.LHU .x31 .x25 (BitVec.ofNat 12 (immMask u)))
  let v := execInstrBr u1 (.AND .x31 .x31 .x27)
  have tx25 : t.getReg .x25 = wordAddress (treeWord nb) := by
    simp only [t, writeBits_register, hx25]
  have tx27 : t.getReg .x27 = BitVec.ofNat 64 sp.mask := by
    simp only [t, writeBits_register, hx27]
  have address : wordAddress (treeWord nb) + signExtend12 (BitVec.ofNat 12 (immMask u)) = BitVec.ofNat 64 (base + 28) := by
    simpa only [base, n] using x25_mask_addr nb u hu hle bound
  have dword : alignToDword (BitVec.ofNat 64 (base + 28)) = BitVec.ofNat 64 (base + 24) := by
    rw [alignToDword_ofNat (base + 28) (by unfold base n treeWord; omega)]; congr 1; omega
  have off2 : byteOffset (BitVec.ofNat 64 (base + 28)) / 2 = 2 := by
    rw [byteOffset_ofNat (base + 28) (by unfold base n treeWord; omega)]; omega
  have off4 : byteOffset (BitVec.ofNat 64 (base + 28)) / 4 = 1 := by
    rw [byteOffset_ofNat (base + 28) (by unfold base n treeWord; omega)]; omega
  have last : t.getMem (BitVec.ofNat 64 (base + 24)) = y.extractLsb' 192 64 := by
    have w := write_bits_digest (bits := 256) s base 0 y (by decide) (by decide)
    simp only [Nat.add_zero, Nat.mul_zero, BitVec.extractLsb'_eq_self] at w
    have ht' : t = writeBits s (BitVec.ofNat 64 base) y := rfl
    rw [← read_digest_word t base 3 aligned (by decide), ht', w]
  have ux25 : u1.getReg .x25 = wordAddress (treeWord nb) := by
    simp only [u1, execInstrBr, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), tx25]
  have ux27 : u1.getReg .x27 = BitVec.ofNat 64 sp.mask := by
    simp only [u1, execInstrBr, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), tx27]
  have ux31 : u1.getReg .x31 = (t.getHalfword (BitVec.ofNat 64 (base + 28))).zeroExtend 64 := by
    simp only [u1, execInstrBr, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide), tx25, address]
  have vx25 : v.getReg .x25 = wordAddress (treeWord nb) := by
    simp only [v, execInstrBr, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), ux25]
  have vx31 : v.getReg .x31 = u1.getReg .x31 &&& u1.getReg .x27 := by
    simp only [v, execInstrBr, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq (by decide)
  have vmem (a : Word) : v.getMem a = t.getMem a := by
    simp only [v, u1, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have val : (v.getReg .x31).truncate 32 =
      ((((extractHalfword (y.extractLsb' 192 64) 2).zeroExtend 64) &&& (BitVec.ofNat 64 sp.mask)).truncate 32) := by
    rw [vx31, ux31, ux27]; simp only [MachineState.getHalfword, dword, off2, last]
  funext q
  change (execInstrBr v (.SW .x25 .x31 (BitVec.ofNat 12 (immMask u)))).getMem q =
    (writeBits s (BitVec.ofNat 64 base) (Rows.hardStore sp.h y)).getMem q
  simp only [execInstrBr, MachineState.getMem_setPC, MachineState.setWord32, vx25, address, dword, off4, val]
  by_cases lq : q = BitVec.ofNat 64 (base + 24)
  · subst lq
    rw [MachineState.getMem_setMem_eq, vmem, last]
    have out3 := write_bits_digest (bits := 256) s base 0 (Rows.hardStore sp.h y) (by decide) (by decide)
    simp only [Nat.add_zero, Nat.mul_zero, BitVec.extractLsb'_eq_self] at out3
    rw [← read_digest_word _ base 3 aligned (by decide), out3]
    exact hardStore_last_word sp.h y sp.mask (by rw [props.2.2.2.2.2.1, props.2.2.2.2.2.2.2.2.2.2.2.2.2])
      (by have := props.2.2.2.2.2.2.2.2.2.2.2.2.2; have := props.2.2.2.1; omega)
      (by have := props.2.2.2.2.2.2.2.2.2.2.2.2.2; have := props.2.2.2.2.1; omega)
  · rw [MachineState.getMem_setMem_ne lq, vmem]
    by_cases sw : ∃ j < 4, q = BitVec.ofNat 64 (base + 8 * j)
    · obtain ⟨j, hj, rfl⟩ := sw
      have hj3 : j < 3 := by by_contra h; exact lq (by rw [show j = 3 by omega])
      have w1 := write_bits_digest (bits := 256) s base 0 y (by decide) (by decide)
      have w2 := write_bits_digest (bits := 256) s base 0 (Rows.hardStore sp.h y) (by decide) (by decide)
      simp only [Nat.add_zero, Nat.mul_zero, BitVec.extractLsb'_eq_self] at w1 w2
      rw [show t = writeBits s (BitVec.ofNat 64 base) y from rfl,
        ← read_digest_word _ base j aligned hj, w1,
        ← read_digest_word _ base j aligned hj, w2]
      exact hardStore_low_word sp.h y j hj3
    · have away : ∀ i < 32, q ≠ alignToDword (BitVec.ofNat 64 base + BitVec.ofNat 64 i) := by
        intro i hi eq; apply sw
        refine ⟨i / 8, by omega, eq.trans ?_⟩
        rw [← BitVec.ofNat_add, alignToDword_ofNat (base + i) (by unfold base n treeWord; omega)]; congr 1; omega
      exact (writeBits_memory_outside s _ q y away).trans
        (writeBits_memory_outside s _ q (Rows.hardStore sp.h y) away).symm

/-! ### Invariant bundles -/

structure HardBase (s : MachineState) : Prop extends BaseRegs s where
  x14 : s.getReg .x14 = 0

structure HardLvl (s : MachineState) (sp : Spec) (n rem : Nat) : Prop extends HardBase s where
  x24 : s.getReg .x24 = wordAddress (treeWord (2 * n))
  x25 : s.getReg .x25 = wordAddress (treeWord n)
  x28 : s.getReg .x28 = wordAddress (treeWord (2 * (n - 32)))
  x16 : s.getReg .x16 = BitVec.ofNat 64 (sp.h.val + 10)
  x17 : s.getReg .x17 = BitVec.ofNat 64 (sp.h.val + 266)
  x27 : s.getReg .x27 = BitVec.ofNat 64 sp.mask
  x26 : s.getReg .x26 = wordAddress (treeWord (sp.cnt - 1))
  shape : n = sp.unroll * rem + (sp.cnt - 1)
  pad : ScratchPad s sp.h

/-! ### `hard_init_run` (`7` steps, `0` calls) -/

def afterInit (s : MachineState) : MachineState := initInstrs.foldl execInstrBr s

private theorem signExtend12_ofNat_lt (k : Nat) (hk : k < 2048) :
    (signExtend12 (BitVec.ofNat 12 k)).toNat = k := by
  unfold signExtend12
  have hmsb : (BitVec.ofNat 12 k).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.toNat_signExtend]
  simp [hmsb, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

private theorem getReg_x0_eq (s : MachineState) : s.getReg .x0 = 0 := rfl

theorem getReg_setReg_any (s : MachineState) (r₁ r₂ : Reg) (v : Word) :
    (s.setReg r₁ v).getReg r₂ = if r₁ ≠ .x0 ∧ r₂ = r₁ then v else s.getReg r₂ := by
  by_cases h0 : r₁ = .x0
  · subst h0; simp [MachineState.setReg]
  · by_cases he : r₂ = r₁
    · subst he; simp [h0, MachineState.getReg_setReg_eq h0]
    · simp [h0, he, MachineState.getReg_setReg_ne s r₁ r₂ v (Ne.symm he)]

theorem afterInit_state (s : MachineState) (r : BaseRegs s) (cur : Cursor s 32767)
    (pc : s.pc = wordPC 218238) :
    HardBase (afterInit s) ∧
    (afterInit s).getReg .x24 = wordAddress (treeWord (2 * 32767)) ∧
    (afterInit s).getReg .x25 = wordAddress (treeWord 32767) ∧
    (afterInit s).getMem 32 = 0 ∧ (afterInit s).getMem 40 = 0 ∧
    (afterInit s).getMem 48 = 0 ∧ (afterInit s).getMem 56 = 0 ∧
    (∀ q : Word, q ≠ 32 → q ≠ 40 → q ≠ 48 → q ≠ 56 → (afterInit s).getMem q = s.getMem q) ∧
    (afterInit s).pc = wordPC 218245 := by
  unfold afterInit initInstrs
  simp only [List.foldl_cons, List.foldl_nil]
  set s1 := execInstrBr s (.ADDI .x14 .x0 0)
  set s2 := execInstrBr s1 (.SD .x14 .x0 32)
  set s3 := execInstrBr s2 (.SD .x14 .x0 40)
  set s4 := execInstrBr s3 (.SD .x14 .x0 48)
  set s5 := execInstrBr s4 (.SD .x14 .x0 56)
  set s6 := execInstrBr s5 (.ADDI .x24 .x10 0)
  set s7 := execInstrBr s6 (.ADDI .x25 .x12 0)
  have s1_x14 : s1.getReg .x14 = 0 := by
    simp [s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, getReg_x0_eq, signExtend12]
  have s1_reg (q : Reg) (hq : q ≠ .x14) : s1.getReg q = s.getReg q := by
    simp [s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hq]
  have s5_reg (q : Reg) : s5.getReg q = s1.getReg q := by
    simp [s5, s4, s3, s2, execInstrBr, MachineState.getReg_setPC, TwoPermutationPrototype.Opening.getReg_setMem]
  have reg_eq (q : Reg) (h14 : q ≠ .x14) (h24 : q ≠ .x24) (h25 : q ≠ .x25) : s7.getReg q = s.getReg q := by
    simp [s7, s6, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, h25, h24, s5_reg, s1_reg q h14]
  have hx14_after : s7.getReg .x14 = 0 := by
    simp [s7, s6, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, s5_reg, s1_x14]
  have hx24_after : s7.getReg .x24 = wordAddress (treeWord (2 * 32767)) := by
    simp [s7, s6, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, s5_reg, s1_reg .x10 (by decide), cur.source, signExtend12]
  have hx25_after : s7.getReg .x25 = wordAddress (treeWord 32767) := by
    simp [s7, s6, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, s5_reg, s1_reg .x12 (by decide), cur.target, signExtend12]
  have hm_all (q : Word) : s7.getMem q =
      if q = 56 then 0 else if q = 48 then 0 else if q = 40 then 0 else if q = 32 then 0 else s.getMem q := by
    have s2x14 : s2.getReg .x14 = 0 := by simp [s2, execInstrBr, TwoPermutationPrototype.Opening.getReg_setMem, s1_x14]
    have s3x14 : s3.getReg .x14 = 0 := by simp [s3, execInstrBr, TwoPermutationPrototype.Opening.getReg_setMem, s2x14]
    have s4x14 : s4.getReg .x14 = 0 := by simp [s4, execInstrBr, TwoPermutationPrototype.Opening.getReg_setMem, s3x14]
    have ha32 : signExtend12 32#12 = 32#64 := by decide
    have ha40 : signExtend12 40#12 = 40#64 := by decide
    have ha48 : signExtend12 48#12 = 48#64 := by decide
    have ha56 : signExtend12 56#12 = 56#64 := by decide
    have h75 : s7.getMem q = s5.getMem q := by simp [s7, s6, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    have h5e : s5.getMem q = (s4.setMem 56 0).getMem q := by
      simp [s5, execInstrBr, MachineState.getMem_setPC, s4x14, getReg_x0_eq, ha56]
    have h4e : s4.getMem q = (s3.setMem 48 0).getMem q := by
      simp [s4, execInstrBr, MachineState.getMem_setPC, s3x14, getReg_x0_eq, ha48]
    have h3e : s3.getMem q = (s2.setMem 40 0).getMem q := by
      simp [s3, execInstrBr, MachineState.getMem_setPC, s2x14, getReg_x0_eq, ha40]
    have h2e : s2.getMem q = (s1.setMem 32 0).getMem q := by
      simp [s2, execInstrBr, MachineState.getMem_setPC, s1_x14, getReg_x0_eq, ha32]
    have h10 : s1.getMem q = s.getMem q := by simp [s1, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    rw [h75, h5e]
    by_cases h56 : q = 56
    · subst h56; simp [MachineState.getMem_setMem_eq]
    · rw [ite_eq_right h56, MachineState.getMem_setMem_ne h56, h4e]
      by_cases h48 : q = 48
      · subst h48; simp [MachineState.getMem_setMem_eq]
      · rw [ite_eq_right h48, MachineState.getMem_setMem_ne h48, h3e]
        by_cases h40 : q = 40
        · subst h40; simp [MachineState.getMem_setMem_eq]
        · rw [ite_eq_right h40, MachineState.getMem_setMem_ne h40, h2e]
          by_cases h32 : q = 32
          · subst h32; simp [MachineState.getMem_setMem_eq]
          · rw [ite_eq_right h32, MachineState.getMem_setMem_ne h32, h10]
  refine ⟨⟨⟨(reg_eq .x5 (by decide) (by decide) (by decide)).trans r.h0,
            (reg_eq .x11 (by decide) (by decide) (by decide)).trans r.width,
            (reg_eq .x13 (by decide) (by decide) (by decide)).trans r.kind,
            (reg_eq .x9 (by decide) (by decide) (by decide)).trans r.heap,
            (reg_eq .x8 (by decide) (by decide) (by decide)).trans r.out,
            (reg_eq .x1 (by decide) (by decide) (by decide)).trans r.mask⟩,
           hx14_after⟩,
          hx24_after, hx25_after,
          by rw [hm_all 32]; simp, by rw [hm_all 40]; simp,
          by rw [hm_all 48]; simp, by rw [hm_all 56]; simp,
          fun q h32 h40 h48 h56 => by rw [hm_all q, ite_eq_right h56, ite_eq_right h48, ite_eq_right h40, ite_eq_right h32],
          ?_⟩
  simp only [s7, s6, s5, s4, s3, s2, s1, execInstrBr, pc_setPC, pc_setReg, pc_setMem, pc]
  simp only [wordPC_add4]

theorem hard_init_run (s : MachineState) (pc : s.pc = wordPC 218238) :
    W64.Seg.Runs img s (Pure.pure (afterInit s)) 7 0 := by
  unfold afterInit initInstrs
  simp only [List.foldl_cons, List.foldl_nil]
  have f (j : Nat) (hj : j < 7) (st : MachineState) (hpc : st.pc = wordPC (218238 + j)) :=
    fetch_from_slice 218238 j hardInitWords initInstrs init_code_eq init_dec hj (by omega) st hpc
  have r0 := step1 (by simpa [initInstrs] using f 0 (by decide) s (by simpa using pc)) (ord_step trivial rfl)
  set s1 := execInstrBr s (.ADDI .x14 .x0 0)
  have p1 : s1.pc = wordPC 218239 := by rw [ord_pc_add trivial, pc, wordPC_add4]
  have sx14 : s1.getReg .x14 = 0 := by
    simp [s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, getReg_x0_eq, signExtend12]
  have r1 := step1 (by simpa [initInstrs] using f 1 (by decide) s1 p1) (ord_step trivial (by simp [memoryArgumentsValid, memAccess, sx14, signExtend12]; decide))
  set s2 := execInstrBr s1 (.SD .x14 .x0 32)
  have p2 : s2.pc = wordPC 218240 := by rw [ord_pc_add trivial, p1, wordPC_add4]
  have s2x14 : s2.getReg .x14 = 0 := by simp [s2, execInstrBr, TwoPermutationPrototype.Opening.getReg_setMem, sx14]
  have r2 := step1 (by simpa [initInstrs] using f 2 (by decide) s2 p2) (ord_step trivial (by simp [memoryArgumentsValid, memAccess, s2x14, signExtend12]; decide))
  set s3 := execInstrBr s2 (.SD .x14 .x0 40)
  have p3 : s3.pc = wordPC 218241 := by rw [ord_pc_add trivial, p2, wordPC_add4]
  have s3x14 : s3.getReg .x14 = 0 := by simp [s3, execInstrBr, TwoPermutationPrototype.Opening.getReg_setMem, s2x14]
  have r3 := step1 (by simpa [initInstrs] using f 3 (by decide) s3 p3) (ord_step trivial (by simp [memoryArgumentsValid, memAccess, s3x14, signExtend12]; decide))
  set s4 := execInstrBr s3 (.SD .x14 .x0 48)
  have p4 : s4.pc = wordPC 218242 := by rw [ord_pc_add trivial, p3, wordPC_add4]
  have s4x14 : s4.getReg .x14 = 0 := by simp [s4, execInstrBr, TwoPermutationPrototype.Opening.getReg_setMem, s3x14]
  have r4 := step1 (by simpa [initInstrs] using f 4 (by decide) s4 p4) (ord_step trivial (by simp [memoryArgumentsValid, memAccess, s4x14, signExtend12]; decide))
  set s5 := execInstrBr s4 (.SD .x14 .x0 56)
  have p5 : s5.pc = wordPC 218243 := by rw [ord_pc_add trivial, p4, wordPC_add4]
  have r5 := step1 (by simpa [initInstrs] using f 5 (by decide) s5 p5) (ord_step trivial rfl)
  set s6 := execInstrBr s5 (.ADDI .x24 .x10 0)
  have p6 : s6.pc = wordPC 218244 := by rw [ord_pc_add trivial, p5, wordPC_add4]
  have r6 := step1 (by simpa [initInstrs] using f 6 (by decide) s6 p6) (ord_step trivial rfl)
  exact seq_runs r0 (seq_runs r1 (seq_runs r2 (seq_runs r3 (seq_runs r4 (seq_runs r5 r6)))))

/-! ### `hard_setup_run` (`7` steps, `0` calls) -/

def afterSetup (sp : Spec) (s : MachineState) : MachineState := (setupInstrs sp).foldl execInstrBr s

theorem hard_setup_run (sp : Spec) (hsp : sp ∈ specs) (s : MachineState) (n : Nat)
    (hn : n = 2 * sp.cnt - 1)
    (rb : HardBase s)
    (hx24 : s.getReg .x24 = wordAddress (treeWord (2 * n)))
    (hx25 : s.getReg .x25 = wordAddress (treeWord n))
    (hz : s.getMem 32 = 0 ∧ s.getMem 40 = 0 ∧ s.getMem 48 = 0 ∧
      ∃ t0 : BitVec 16, s.getMem 56 = t0 ++ (0 : BitVec 48))
    (pc : s.pc = wordPC sp.startPC) :
    W64.Seg.Runs img s (Pure.pure (afterSetup sp s)) 7 0 ∧
    HardLvl (afterSetup sp s) sp n (sp.cnt / sp.unroll) ∧
    (afterSetup sp s).pc = wordPC (sp.startPC + 7) ∧
    (∀ q : Word, q ≠ 56 → (afterSetup sp s).getMem q = s.getMem q) := by
  have props := spec_props sp hsp
  have hse := (List.all_eq_true.mp setup_code_eq) sp hsp
  have hsd := (List.all_eq_true.mp setup_dec) sp hsp
  have f (j : Nat) (hj : j < 7) (st : MachineState) (hpc : st.pc = wordPC (sp.startPC + j)) :=
    fetch_from_slice sp.startPC j (hardSetupWords sp) (setupInstrs sp) hse hsd hj (by omega) st hpc
  have r0 := step1 (by simpa [setupInstrs] using f 0 (by decide) s (by simpa using pc)) (ord_step trivial rfl)
  set s1 := execInstrBr s (.ADDI .x16 .x0 (BitVec.ofNat 12 (sp.h.val + 10)))
  have p1 : s1.pc = wordPC (sp.startPC + 1) := by rw [ord_pc_add trivial, pc, wordPC_add4]
  have r1 := step1 (by simpa [setupInstrs] using f 1 (by decide) s1 p1) (ord_step trivial rfl)
  set s2 := execInstrBr s1 (.ADDI .x17 .x0 (BitVec.ofNat 12 (sp.h.val + 266)))
  have p2 : s2.pc = wordPC (sp.startPC + 2) := by rw [ord_pc_add trivial, p1, wordPC_add4]
  have r2 := step1 (by simpa [setupInstrs] using f 2 (by decide) s2 p2) (ord_step trivial rfl)
  set s3 := execInstrBr s2 (.ADDI .x27 .x0 (BitVec.ofNat 12 sp.mask))
  have p3 : s3.pc = wordPC (sp.startPC + 3) := by rw [ord_pc_add trivial, p2, wordPC_add4]
  have s3x14 : s3.getReg .x14 = 0 := by
    simp [s3, s2, s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, rb.x14]
  have r3 := step1 (by simpa [setupInstrs] using f 3 (by decide) s3 p3) (ord_step trivial (by simp [memoryArgumentsValid, memAccess, s3x14, signExtend12]; decide))
  set s4 := execInstrBr s3 (.SH .x14 .x17 62)
  have p4 : s4.pc = wordPC (sp.startPC + 4) := by rw [ord_pc_add trivial, p3, wordPC_add4]
  have r4 := step1 (by simpa [setupInstrs] using f 4 (by decide) s4 p4) (ord_step trivial rfl)
  set s5 := execInstrBr s4 (.LUI .x26 (BitVec.ofNat 20 (sentinelImm sp)))
  have p5 : s5.pc = wordPC (sp.startPC + 5) := by rw [ord_pc_add trivial, p4, wordPC_add4]
  have r5 := step1 (by simpa [setupInstrs] using f 5 (by decide) s5 p5) (ord_step trivial rfl)
  set s6 := execInstrBr s5 (.ADD .x26 .x25 .x26)
  have p6 : s6.pc = wordPC (sp.startPC + 6) := by rw [ord_pc_add trivial, p5, wordPC_add4]
  have r6 := step1 (by simpa [setupInstrs] using f 6 (by decide) s6 p6) (ord_step trivial rfl)
  set s7 := execInstrBr s6 (.ADDI .x28 .x24 (BitVec.ofNat 12 2048))
  have hrun : W64.Seg.Runs img s (Pure.pure (afterSetup sp s)) 7 0 := by
    unfold afterSetup setupInstrs; simp only [List.foldl_cons, List.foldl_nil]
    exact seq_runs r0 (seq_runs r1 (seq_runs r2 (seq_runs r3 (seq_runs r4 (seq_runs r5 r6)))))
  obtain ⟨m32, m40, m48, t0, m56⟩ := hz
  have hh_lt : sp.h.val < 7 := sp.h.isLt
  have hmask_lt : sp.mask < 2048 := by
    rw [props.2.2.2.2.2.1]
    have h1 : sp.b - 224 ≤ 11 := by
      simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at hsp
      rcases hsp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have : 2^(sp.b - 224) ≤ 2^11 := Nat.pow_le_pow_right (by norm_num) h1
    omega
  have hs3_x17 : s3.getReg .x17 = BitVec.ofNat 64 (sp.h.val + 266) := by
    have : s3.getReg .x17 = signExtend12 (BitVec.ofNat 12 (sp.h.val + 266)) := by
      simp [s3, s2, s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, getReg_x0_eq]
    rw [this]; apply BitVec.eq_of_toNat_eq
    rw [signExtend12_ofNat_lt _ (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hs7_eq : afterSetup sp s = s7 := by unfold afterSetup setupInstrs; rfl
  have h56 : s7.getMem 56 = contTag sp.h ++ (0 : BitVec 48) := by
    simp only [s7, s6, s5, s4, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg, s3x14]
    have h62 : (0 : Word) + signExtend12 62 = BitVec.ofNat 64 62 := by decide
    rw [h62, show (56 : Word) = BitVec.ofNat 64 (62 - 6) from rfl, setHalfword_dword_eq _ 62 _ (by decide) (by decide)]
    have hprev : s3.getMem (BitVec.ofNat 64 (62 - 6)) = t0 ++ (0 : BitVec 48) := by
      simp [s3, s2, s1, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
      exact m56
    rw [hprev]
    have htr : (s3.getReg .x17).truncate 16 = contTag sp.h := by
      rw [hs3_x17, contTag]; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ofNat]
    rw [htr]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftLeft_eq]
    rw [show (0 : BitVec 48).toNat = 0 from rfl]; simp
  have hother (q : Word) (hq : q ≠ 56) : s7.getMem q = s.getMem q := by
    simp only [s7, s6, s5, s4, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg, s3x14]
    have h62 : (0 : Word) + signExtend12 62 = BitVec.ofNat 64 62 := by decide
    rw [h62, setHalfword_dword_ne _ 62 _ q (by decide) (by decide) hq]
    simp [s3, s2, s1, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hcnt_lt : sp.cnt / sp.unroll < 2048 := by
    simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at hsp
    rcases hsp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have s7_keep (q : Reg) (hq16 : q ≠ .x16) (hq17 : q ≠ .x17) (hq27 : q ≠ .x27) (hq26 : q ≠ .x26) (hq28 : q ≠ .x28) :
      s7.getReg q = s.getReg q := by
    simp [s7, s6, s5, s4, s3, s2, s1, execInstrBr, MachineState.getReg_setPC, TwoPermutationPrototype.Opening.getReg_setMem,
      getReg_setReg_any, hq16, hq17, hq27, hq26, hq28]
  rw [hs7_eq]
  have hx16 : s7.getReg .x16 = BitVec.ofNat 64 (sp.h.val + 10) := by
    have hx : s7.getReg .x16 = signExtend12 (BitVec.ofNat 12 (sp.h.val + 10)) := by
      simp [s7, s6, s5, s4, s3, s2, s1, execInstrBr, MachineState.getReg_setPC,
        TwoPermutationPrototype.Opening.getReg_setMem, getReg_setReg_any, getReg_x0_eq]
    rw [hx]
    apply BitVec.eq_of_toNat_eq
    rw [signExtend12_ofNat_lt _ (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hx17 : s7.getReg .x17 = BitVec.ofNat 64 (sp.h.val + 266) := by
    simp [s7, s6, s5, s4, execInstrBr, MachineState.getReg_setPC,
      TwoPermutationPrototype.Opening.getReg_setMem, getReg_setReg_any, hs3_x17]
  have hx27 : s7.getReg .x27 = BitVec.ofNat 64 sp.mask := by
    have hx : s7.getReg .x27 = signExtend12 (BitVec.ofNat 12 sp.mask) := by
      simp [s7, s6, s5, s4, s3, s2, s1, execInstrBr, MachineState.getReg_setPC,
        TwoPermutationPrototype.Opening.getReg_setMem, getReg_setReg_any, getReg_x0_eq]
    rw [hx]
    apply BitVec.eq_of_toNat_eq
    rw [signExtend12_ofNat_lt _ hmask_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hx26 : s7.getReg .x26 = wordAddress (treeWord (sp.cnt - 1)) := by
    subst n
    simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at hsp
    rcases hsp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [s7, s6, s5, s4, s3, s2, s1, execInstrBr, MachineState.getReg_setPC,
        TwoPermutationPrototype.Opening.getReg_setMem, getReg_setReg_any, hx25,
        sentinelImm, treeWord, wordAddress] <;> decide
  have hshape : n = sp.unroll * (sp.cnt / sp.unroll) + (sp.cnt - 1) := by
    subst n
    simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at hsp
    rcases hsp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hpad : ScratchPad s7 sp.h :=
    ⟨(hother 32 (by decide)).trans m32, (hother 40 (by decide)).trans m40,
      (hother 48 (by decide)).trans m48, h56⟩
  have hp : s7.pc = wordPC (sp.startPC + 7) := by
    simp only [s7, s6, s5, s4, s3, s2, s1, execInstrBr, pc_setPC, pc_setReg, pc_setMem, pc_setHalfword, pc, wordPC_add4]
  exact ⟨hrun, {
      toHardBase := ⟨⟨(s7_keep .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans rb.h0,
                  (s7_keep .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans rb.width,
                  (s7_keep .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans rb.kind,
                  (s7_keep .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans rb.heap,
                  (s7_keep .x8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans rb.out,
                  (s7_keep .x1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans rb.mask⟩,
                 (s7_keep .x14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans rb.x14⟩,
      x24 := (s7_keep .x24 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx24,
      x25 := (s7_keep .x25 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx25,
      x28 := by
        have hn32 : 32 ≤ n := by
          rw [hn]; simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at hsp
          rcases hsp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have hnhi : n < 65536 := by
          rw [hn]; simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at hsp
          rcases hsp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have h := x24_src_addr n 32 (by decide) hn32 hnhi
        have hk : s7.getReg .x28 = s.getReg .x24 + signExtend12 (BitVec.ofNat 12 2048) := by
          simp [s7, s6, s5, s4, s3, s2, s1, execInstrBr, MachineState.getReg_setPC,
            TwoPermutationPrototype.Opening.getReg_setMem, getReg_setReg_any]
        rw [hk, hx24]
        simpa [immSrc] using h,
      x16 := hx16, x17 := hx17, x27 := hx27, x26 := hx26, shape := hshape, pad := hpad }, hp, hother⟩

/-! ### Continuation ECALL loop (`s.k - 2` copies of `ECALL` at `x10=0, x12=0`) -/

def contCallsTrace (sp : Spec) : Nat → MachineState → W64.Seg.Trace
  | 0, s => Pure.pure s
  | m + 1, s => do
    let ans ← World.query (.inr (.inl (readBuffer s 0 64)))
    contCallsTrace sp m (writeBits s 0 ans)

def fixedContCalls (o : Oracle) : Nat → MachineState → MachineState
  | 0, s => s
  | m + 1, s => fixedContCalls o m (writeBits s 0 (o.compression (readBuffer s 0 64)))

theorem counted_contCalls (o : Oracle) (sp : Spec) (m : Nat) (s : MachineState) :
    o.run (contCallsTrace sp m s) = Pure.pure (fixedContCalls o m s, m) := by
  induction m generalizing s with
  | zero => exact oracle_run_pure ..
  | succ m ih =>
    simp only [contCallsTrace, fixedContCalls, oracle_run_public_bind, ih, pure_bind, Nat.add_comm 1]
    rfl

theorem cont_calls_run (sp : Spec) (hsp : sp ∈ specs) (u m off fuel : Nat)
    (hu : u < sp.unroll) (hm : off + m ≤ 5 + (sp.k - 2)) (hoff : 5 ≤ off)
    (s : MachineState) (rb : HardBase s)
    (h10 : s.getReg .x10 = 0) (h12 : s.getReg .x12 = 0)
    (pc : s.pc = wordPC (sp.startPC + 7 + u * iterLen sp + off)) :
    execute img (m + fuel) s true =
      (do let t ← contCallsTrace sp m s
          let z ← execute img fuel t true
          return z.charge (8 * m) m) := by
  have props := spec_props sp hsp
  have hsd := spec_iter_dec sp hsp u hu
  have hie := spec_iter_eq sp hsp u hu
  induction m generalizing off s with
  | zero => simp [contCallsTrace, Execution.charge]
  | succ m ih =>
    have hfit0 : sp.startPC + 7 + u * iterLen sp + off < 261375 := by
      have := props.1
      have : (u + 1) * iterLen sp ≤ sp.unroll * iterLen sp := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at this; unfold iterLen at *; omega
    have hj : off < (iterInstrs sp u).length := by simp [iterInstrs]; unfold iterLen at *; omega
    have hinstr : (iterInstrs sp u).getD off .EBREAK = .ECALL := by
      have hlen5 : ([.SH (if u < 32 then Reg.x24 else Reg.x28) .x16 (BitVec.ofNat 12 (srcShTagImm u)),
                     .ADDI .x10 (if u < 32 then Reg.x24 else Reg.x28) (BitVec.ofNat 12 (srcSrcImm u)),
                     .ADDI .x12 .x14 0, .ECALL, .ADDI .x10 .x14 0] : List Instr).length = 5 := rfl
      have hlenR : (List.replicate (sp.k - 2) Instr.ECALL).length = sp.k - 2 := List.length_replicate
      unfold iterInstrs List.getD
      rw [List.getElem?_append_left (by rw [List.length_append, hlen5, hlenR]; omega),
          List.getElem?_append_right (by rw [hlen5]; omega)]
      simp [hlen5, show off - 5 < sp.k - 2 by omega]
    have hf : fetch img s = some (.base .ECALL) := by
      have f0 := fetch_from_slice (sp.startPC + 7 + u * iterLen sp) off (hardIterWords sp u) (iterInstrs sp u) hie hsd hj hfit0 s pc
      rwa [hinstr] at f0
    rw [show m + 1 + fuel = (m + fuel) + 1 by omega,
      compress_call_at s 0 0 (m + fuel) (by decide) (by decide) (by unfold MEMORY_BYTES; decide) (by unfold MEMORY_BYTES; decide)
        rb.h0 rb.width rb.kind h10 h12 hf]
    simp only [contCallsTrace, bind_assoc]
    apply bind_congr; intro ans
    have hnextPC : (writeBits s 0 ans).pc = wordPC (sp.startPC + 7 + u * iterLen sp + (off + 1)) := by
      rw [pc_writeBits, pc, wordPC_add4]; congr 1
    have hnextBase : HardBase (writeBits s 0 ans) :=
      ⟨⟨by simp [writeBits_register, rb.h0], by simp [writeBits_register, rb.width],
        by simp [writeBits_register, rb.kind], by simp [writeBits_register, rb.heap],
        by simp [writeBits_register, rb.out], by simp [writeBits_register, rb.mask]⟩,
       by simp [writeBits_register, rb.x14]⟩
    have h0eq : BitVec.ofNat 64 0 = (0 : Word) := rfl
    rw [h0eq]
    rw [ih (off + 1) (by omega) (by omega) (writeBits s 0 ans) hnextBase
      (by simp [writeBits_register, h10]) (by simp [writeBits_register, h12]) hnextPC]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro t; apply bind_congr; intro z
    apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega

theorem cont_calls_post (sp : Spec) (m : Nat) (s t : MachineState)
    (hit : t ∈ support (contCallsTrace sp m s)) :
    (∀ q : Word, q ≠ 0 → q ≠ 8 → q ≠ 16 → q ≠ 24 → t.getMem q = s.getMem q) ∧
    (∀ r : Reg, t.getReg r = s.getReg r) ∧
    t.pc = s.pc + BitVec.ofNat 64 (4 * m) := by
  induction m generalizing s with
  | zero =>
    simp only [contCallsTrace, support_pure, Set.mem_singleton_iff] at hit; subst t
    exact ⟨fun _ _ _ _ _ => rfl, fun _ => rfl, by simp⟩
  | succ m ih =>
    rw [contCallsTrace, mem_support_bind_iff] at hit
    obtain ⟨ans, _, htail⟩ := hit
    obtain ⟨hm, hr, hp⟩ := ih (writeBits s 0 ans) htail
    refine ⟨?_, ?_, ?_⟩
    · intro q h0 h8 h16 h24
      rw [hm q h0 h8 h16 h24]
      exact writeBits_memory_outside s 0 q ans (by
        intro i hi eq
        have hi' : i < 32 := by unfold COMPRESSION_OUTPUT_LENGTH at hi; omega
        have hv : (alignToDword (0 + BitVec.ofNat 64 i)).toNat = 8 * (i / 8) := by
          rw [show (0 : Word) + BitVec.ofNat 64 i = BitVec.ofNat 64 i from BitVec.zero_add _,
            alignToDword_ofNat i (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 := by omega
        rcases this with c|c|c|c
        · rw [c] at hv; exact h0 (BitVec.eq_of_toNat_eq (by rw [congrArg BitVec.toNat eq, hv]; decide))
        · rw [c] at hv; exact h8 (BitVec.eq_of_toNat_eq (by rw [congrArg BitVec.toNat eq, hv]; decide))
        · rw [c] at hv; exact h16 (BitVec.eq_of_toNat_eq (by rw [congrArg BitVec.toNat eq, hv]; decide))
        · rw [c] at hv; exact h24 (BitVec.eq_of_toNat_eq (by rw [congrArg BitVec.toNat eq, hv]; decide)))
    · intro r; exact (hr r).trans (writeBits_register ..)
    · rw [hp, pc_writeBits, BitVec.add_assoc, show (4 : Word) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]; congr 2; omega

theorem cont_calls_chain (o : Oracle) (h : H) (m : Nat) (s : MachineState)
    (pad_ : ScratchPad s h) :
    readBuffer (fixedContCalls o m s) 0 32 =
      Nat.iterate (fun y => o.compression (cont h y)) m (readBuffer s 0 32) ∧
    ScratchPad (fixedContCalls o m s) h ∧
    (∀ q : Word, q ≠ 0 → q ≠ 8 → q ≠ 16 → q ≠ 24 → (fixedContCalls o m s).getMem q = s.getMem q) := by
  induction m generalizing s with
  | zero => exact ⟨rfl, pad_, fun _ _ _ _ _ => rfl⟩
  | succ m ih =>
    let y := o.compression (readBuffer s 0 64)
    have hread : readBuffer s 0 64 = cont h (readBuffer s 0 32) := by
      rw [read_compression_halves s 0 (by decide), scratch_readBuffer s h pad_, cont]
    have hwr : readBuffer (writeBits s 0 y) 0 32 = y := by
      have w := write_bits_digest (bits := 256) s 0 0 y (by decide) (by decide)
      simp only [Nat.add_zero, Nat.mul_zero] at w
      have h0 : readBuffer (writeBits s 0 y) 0 32 = readBuffer (writeBits s (0#64) y) 0 32 := by rfl
      refine h0.trans (w.trans (BitVec.eq_of_toNat_eq ?_))
      change (y.toNat >>> 0) % 2^256 = y.toNat
      rw [Nat.shiftRight_zero, Nat.mod_eq_of_lt (show y.toNat < 2^256 from y.isLt)]
    have hout (q : Word) (h0 : q ≠ 0) (h8 : q ≠ 8) (h16 : q ≠ 16) (h24 : q ≠ 24) :
        (writeBits s 0 y).getMem q = s.getMem q :=
      writeBits_memory_outside s 0 q y (by
        intro i hi eq
        have hi' : i < 32 := by unfold COMPRESSION_OUTPUT_LENGTH at hi; omega
        have hv : (alignToDword (0 + BitVec.ofNat 64 i)).toNat = 8 * (i / 8) := by
          rw [show (0 : Word) + BitVec.ofNat 64 i = BitVec.ofNat 64 i from BitVec.zero_add _,
            alignToDword_ofNat i (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 := by omega
        rcases this with c|c|c|c
        · rw [c] at hv; exact h0 (BitVec.eq_of_toNat_eq (by rw [congrArg BitVec.toNat eq, hv]; decide))
        · rw [c] at hv; exact h8 (BitVec.eq_of_toNat_eq (by rw [congrArg BitVec.toNat eq, hv]; decide))
        · rw [c] at hv; exact h16 (BitVec.eq_of_toNat_eq (by rw [congrArg BitVec.toNat eq, hv]; decide))
        · rw [c] at hv; exact h24 (BitVec.eq_of_toNat_eq (by rw [congrArg BitVec.toNat eq, hv]; decide)))
    have hpad' : ScratchPad (writeBits s 0 y) h :=
      ⟨(hout 32 (by decide) (by decide) (by decide) (by decide)).trans pad_.1,
       (hout 40 (by decide) (by decide) (by decide) (by decide)).trans pad_.2.1,
       (hout 48 (by decide) (by decide) (by decide) (by decide)).trans pad_.2.2.1,
       (hout 56 (by decide) (by decide) (by decide) (by decide)).trans pad_.2.2.2⟩
    obtain ⟨hc, hp, hm⟩ := ih (writeBits s 0 y) hpad'
    refine ⟨?_, hp, fun q h0 h8 h16 h24 => (hm q h0 h8 h16 h24).trans (hout q h0 h8 h16 h24)⟩
    rw [fixedContCalls, hc, hwr]
    have hy : y = o.compression (cont h (readBuffer s 0 32)) := congrArg o.compression hread
    have hsucc : ∀ (f : BitVec 256 → BitVec 256) (k : Nat) (x : BitVec 256),
        Nat.iterate f (k + 1) x = Nat.iterate f k (f x) := fun _ _ _ => rfl
    rw [hy]
    exact (hsucc (fun z => o.compression (cont h z)) m (readBuffer s 0 32)).symm

/-! ### `hard_iter_run` (`iterLen sp` steps, `sp.k` calls -> `iterCycles sp` cycles) -/

def iterTrace (sp : Spec) (u nb : Nat) (s : MachineState) : W64.Seg.Trace := do
  let s1 := execInstrBr (execInstrBr (execInstrBr s
    (.SH (if u < 32 then Reg.x24 else Reg.x28) .x16 (BitVec.ofNat 12 (srcShTagImm u))))
    (.ADDI .x10 (if u < 32 then Reg.x24 else Reg.x28) (BitVec.ofNat 12 (srcSrcImm u))))
    (.ADDI .x12 .x14 0)
  let y0 ← World.query (.inr (.inl (readBuffer s1 (8 * treeWord (2 * (nb - u))) 64)))
  let s2 := execInstrBr (writeBits s1 0 y0) (.ADDI .x10 .x14 0)
  let s3 ← contCallsTrace sp (sp.k - 2) s2
  let s4 := execInstrBr s3 (.ADDI .x12 .x25 (BitVec.ofNat 12 (immDst u)))
  let yLast ← World.query (.inr (.inl (readBuffer s4 0 64)))
  return maskParent s4 nb u sp yLast

def fixedIter (o : Oracle) (sp : Spec) (u nb : Nat) (s : MachineState) : MachineState :=
  let s1 := execInstrBr (execInstrBr (execInstrBr s
    (.SH (if u < 32 then Reg.x24 else Reg.x28) .x16 (BitVec.ofNat 12 (srcShTagImm u))))
    (.ADDI .x10 (if u < 32 then Reg.x24 else Reg.x28) (BitVec.ofNat 12 (srcSrcImm u))))
    (.ADDI .x12 .x14 0)
  let y0 := o.compression (readBuffer s1 (8 * treeWord (2 * (nb - u))) 64)
  let s2 := execInstrBr (writeBits s1 0 y0) (.ADDI .x10 .x14 0)
  let s3 := fixedContCalls o (sp.k - 2) s2
  let s4 := execInstrBr s3 (.ADDI .x12 .x25 (BitVec.ofNat 12 (immDst u)))
  let yLast := o.compression (readBuffer s4 0 64)
  maskParent s4 nb u sp yLast

theorem counted_iter (o : Oracle) (sp : Spec) (hsp : sp ∈ specs) (u nb : Nat) (s : MachineState) :
    o.run (iterTrace sp u nb s) = Pure.pure (fixedIter o sp u nb s, sp.k) := by
  have hk : 2 ≤ sp.k := (spec_props sp hsp).2.1
  unfold iterTrace fixedIter
  dsimp only
  rw [oracle_run_public_bind]; dsimp only
  rw [oracle_run_bind, counted_contCalls o sp (sp.k - 2)]; simp only [pure_bind, oracle_run_public_bind, oracle_run_pure]
  have hsum : 1 + ((sp.k - 2) + (1 + 0)) = sp.k := by omega
  apply congrArg Pure.pure
  apply Prod.ext
  · rfl
  · simpa only [Nat.add_assoc] using hsum

theorem hard_iter_run (sp : Spec) (hsp : sp ∈ specs) (u nb rem : Nat)
    (hu : u < sp.unroll) (hle : u < nb) (hhi : nb < 65536) (s : MachineState)
    (st : HardLvl s sp nb rem)
    (pc : s.pc = wordPC (sp.startPC + 7 + u * iterLen sp)) :
    W64.Seg.Runs img s (iterTrace sp u nb s) (iterLen sp) sp.k := by
  have props := spec_props sp hsp
  have hun := spec_unroll_bounds sp hsp
  have hu64 : u < 64 := by omega
  have hie := spec_iter_eq sp hsp u hu
  have hsd := spec_iter_dec sp hsp u hu
  let n := nb - u
  have hn_pos : 0 < n := by unfold n; omega
  have hn_hi : n < 65536 := by unfold n; omega
  let base := sp.startPC + 7 + u * iterLen sp
  have hfit : base + iterLen sp ≤ 223378 := by
    have := props.1; dsimp [base]
    have : (u + 1) * iterLen sp ≤ sp.unroll * iterLen sp := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at this; omega
  have hlen : (iterInstrs sp u).length = iterLen sp := by simp [iterInstrs, iterLen]; omega
  have f (j : Nat) (hj : j < iterLen sp) (x : MachineState) (hx : x.pc = wordPC (base + j)) :=
    fetch_from_slice base j (hardIterWords sp u) (iterInstrs sp u) hie hsd (by omega) (by omega) x hx
  have hval24 : accessValid (s.getReg (if u < 32 then Reg.x24 else Reg.x28) + signExtend12 (BitVec.ofNat 12 (srcShTagImm u))) 2 = true := by
    rw [show s.getReg (if u < 32 then Reg.x24 else Reg.x28) + signExtend12 (BitVec.ofNat 12 (srcShTagImm u)) =
      BitVec.ofNat 64 (8 * treeWord (2 * (nb - u)) + 62) by
    by_cases h32 : u < 32
    · simpa [h32, srcShTagImm] using st.x24 ▸ x24_shTag_addr nb u (by omega) (by omega) hhi
    · simpa [h32] using st.x28 ▸ x28_shTag_addr nb u hu64 (by omega) (by omega) hhi]
    rw [show 8 * treeWord (2 * (nb - u)) + 62 = 8 * treeWord (2 * n + 1) + 30 by unfold n treeWord; omega]
    exact node_valid (2 * n + 1) 30 2 (by omega) (by decide) (by decide) (Or.inl rfl)
  let preList : List Instr :=
    [.SH (if u < 32 then Reg.x24 else Reg.x28) .x16 (BitVec.ofNat 12 (srcShTagImm u)),
     .ADDI .x10 (if u < 32 then Reg.x24 else Reg.x28) (BitVec.ofNat 12 (srcSrcImm u)),
     .ADDI .x12 .x14 0, .ECALL, .ADDI .x10 .x14 0]
  have hfi_pre (j : Nat) (hj : j < 5) (x : MachineState) (hx : x.pc = wordPC (base + j)) :
      fetch img x = some (.base (preList.getD j .EBREAK)) := by
    have f0 := f j (by unfold iterLen; omega) x hx
    have heq : (iterInstrs sp u).getD j .EBREAK = preList.getD j .EBREAK := by
      have hlen5 : preList.length = 5 := rfl
      have hlenR : (List.replicate (sp.k - 2) Instr.ECALL).length = sp.k - 2 := List.length_replicate
      unfold iterInstrs List.getD
      change (preList ++ List.replicate (sp.k - 2) Instr.ECALL ++ _)[j]?.getD .EBREAK = _
      rw [List.getElem?_append_left (by rw [List.length_append, hlen5, hlenR]; omega),
          List.getElem?_append_left (by rw [hlen5]; omega)]
    rwa [heq] at f0
  have r0 := step1 (by simpa [preList] using hfi_pre 0 (by decide) s (by simpa using pc)) (ord_step trivial (by simpa [memoryArgumentsValid, memAccess] using hval24))
  set t0 := execInstrBr s (.SH (if u < 32 then Reg.x24 else Reg.x28) .x16 (BitVec.ofNat 12 (srcShTagImm u)))
  have pt0 : t0.pc = wordPC (base + 1) := by rw [ord_pc_add trivial, pc, wordPC_add4]
  have r1 := step1 (by simpa [preList] using hfi_pre 1 (by decide) t0 pt0) (ord_step trivial rfl)
  set t1 := execInstrBr t0 (.ADDI .x10 (if u < 32 then Reg.x24 else Reg.x28) (BitVec.ofNat 12 (srcSrcImm u)))
  have pt1 : t1.pc = wordPC (base + 2) := by rw [ord_pc_add trivial, pt0, wordPC_add4]
  have r2 := step1 (by simpa [preList] using hfi_pre 2 (by decide) t1 pt1) (ord_step trivial rfl)
  set s1 := execInstrBr t1 (.ADDI .x12 .x14 0)
  have ps1 : s1.pc = wordPC (base + 3) := by rw [ord_pc_add trivial, pt1, wordPC_add4]
  have s1_keep (q : Reg) (h10 : q ≠ .x10) (h12 : q ≠ .x12) : s1.getReg q = s.getReg q := by
    simp [s1, t1, t0, execInstrBr, MachineState.getReg_setPC, TwoPermutationPrototype.Opening.getReg_setMem,
      getReg_setReg_any, h10, h12]
  have hs1_5 : s1.getReg .x5 = 0 := (s1_keep .x5 (by decide) (by decide)).trans st.h0
  have hs1_11 : s1.getReg .x11 = 64 := (s1_keep .x11 (by decide) (by decide)).trans st.width
  have hs1_13 : s1.getReg .x13 = 0 := (s1_keep .x13 (by decide) (by decide)).trans st.kind
  have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (8 * treeWord (2 * n)) := by
    have : s1.getReg .x10 = t0.getReg (if u < 32 then Reg.x24 else Reg.x28) + signExtend12 (BitVec.ofNat 12 (srcSrcImm u)) := by
      simp [s1, t1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any]
    rw [this]; simp only [t0, execInstrBr, MachineState.getReg_setPC, getReg_setHalfword]
    by_cases h32 : u < 32
    · simpa [h32, srcSrcImm, immSrc, n, wordAddress, st.x24] using x24_src_addr nb u (by omega) (by omega) hhi
    · simpa [h32, n, wordAddress, st.x28] using x28_src_addr nb u (by omega) (by omega) (by omega) hhi
  have hs1_12 : s1.getReg .x12 = BitVec.ofNat 64 0 := by
    have : s1.getReg .x12 = t1.getReg .x14 + signExtend12 0 := by
      simp [s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any]
    rw [this]; simp [t1, t0, execInstrBr, MachineState.getReg_setPC, TwoPermutationPrototype.Opening.getReg_setMem,
      getReg_setReg_any, st.x14, signExtend12]
  have pre := seq_runs r0 (seq_runs r1 r2)
  intro fuel
  rw [show iterLen sp + fuel = (1 + (1 + 1)) + (1 + (1 + ((sp.k - 2) + (1 + (1 + (3 + fuel)))))) by unfold iterLen; omega]
  rw [pre (1 + (1 + ((sp.k - 2) + (1 + (1 + (3 + fuel))))))]
  simp only [pure_bind, show 1 + (1 + 1) + 7 * (0 + (0 + 0)) = 3 by decide, show 0 + (0 + 0) = 0 by decide]
  rw [show execInstrBr t1 (.ADDI .x12 .x14 0#12) = s1 from rfl]
  have hf3 : fetch img s1 = some (.base .ECALL) := by
    simpa [preList] using hfi_pre 3 (by decide) s1 ps1
  rw [show 1 + (1 + ((sp.k - 2) + (1 + (1 + (3 + fuel))))) = (1 + ((sp.k - 2) + (1 + (1 + (3 + fuel))))) + 1 by omega,
    compress_call_at s1 (8 * treeWord (2 * n)) 0 _ (by unfold treeWord; omega) (by decide)
      (by unfold treeWord MEMORY_BYTES; omega) (by unfold MEMORY_BYTES; decide)
      hs1_5 hs1_11 hs1_13 hs1_10 hs1_12 hf3]
  simp only [iterTrace, bind_assoc]
  apply bind_congr; intro y0
  set w0 := writeBits s1 0 y0
  have pw0 : w0.pc = wordPC (base + 4) := by rw [pc_writeBits, ps1, wordPC_add4]
  have r4 := step1 (by simpa [preList] using hfi_pre 4 (by decide) w0 pw0) (ord_step trivial rfl)
  rw [show writeBits s1 (0#64) y0 = w0 from rfl, r4 ((sp.k - 2) + (1 + (1 + (3 + fuel))))]
  simp only [pure_bind, show 7 * 0 = 0 by decide, show 1 + 0 = 1 by decide]
  set s2 := execInstrBr w0 (.ADDI .x10 .x14 0)
  have ps2 : s2.pc = wordPC (base + 5) := by rw [ord_pc_add trivial, pw0, wordPC_add4]
  have s2_keep (q : Reg) (h10 : q ≠ .x10) (h12 : q ≠ .x12) : s2.getReg q = s.getReg q := by
    simp [s2, w0, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, writeBits_register, h10, s1_keep q h10 h12]
  have hs2_base : HardBase s2 :=
    ⟨⟨(s2_keep .x5 (by decide) (by decide)).trans st.h0,
      (s2_keep .x11 (by decide) (by decide)).trans st.width,
      (s2_keep .x13 (by decide) (by decide)).trans st.kind,
      (s2_keep .x9 (by decide) (by decide)).trans st.heap,
      (s2_keep .x8 (by decide) (by decide)).trans st.out,
      (s2_keep .x1 (by decide) (by decide)).trans st.mask⟩,
     (s2_keep .x14 (by decide) (by decide)).trans st.x14⟩
  have hs2_10 : s2.getReg .x10 = 0 := by
    simp [s2, w0, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, writeBits_register,
      s1_keep .x14 (by decide) (by decide), st.x14, signExtend12]
  have hs2_12 : s2.getReg .x12 = 0 := by
    simp [s2, w0, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, writeBits_register, hs1_12]
  rw [show execInstrBr w0 (.ADDI .x10 .x14 0#12) = s2 from rfl,
    cont_calls_run sp hsp u (sp.k - 2) 5 (1 + (1 + (3 + fuel))) hu (by omega) (by omega) s2 hs2_base hs2_10 hs2_12 ps2]
  simp only [bind_assoc, pure_bind]
  apply bind_congr_of_forall_mem_support; intro s3 hs3
  obtain ⟨_, hr3, hp3⟩ := cont_calls_post sp (sp.k - 2) s2 s3 hs3
  have hps3 : s3.pc = wordPC (base + (5 + (sp.k - 2))) := by
    rw [hp3, ps2, wordPC, wordPC, ← BitVec.ofNat_add]; congr 1; omega
  let tailList : List Instr :=
    [.ADDI .x12 .x25 (BitVec.ofNat 12 (immDst u)), .ECALL,
     .LHU .x31 .x25 (BitVec.ofNat 12 (immMask u)),
     .AND .x31 .x31 .x27,
     .SW .x25 .x31 (BitVec.ofNat 12 (immMask u))]
  have hj_idx (d : Nat) (hd : d < 5) :
      (iterInstrs sp u).getD (5 + (sp.k - 2) + d) .EBREAK = tailList.getD d .EBREAK := by
    have hlen5 : preList.length = 5 := rfl
    have hlenR : (List.replicate (sp.k - 2) Instr.ECALL).length = sp.k - 2 := List.length_replicate
    unfold iterInstrs List.getD
    change (preList ++ List.replicate (sp.k - 2) Instr.ECALL ++ tailList)[5 + (sp.k - 2) + d]?.getD .EBREAK = _
    rw [List.getElem?_append_right (by rw [List.length_append, hlen5, hlenR]; omega)]
    rw [show 5 + (sp.k - 2) + d - (preList ++ List.replicate (sp.k - 2) Instr.ECALL).length = d by
      rw [List.length_append, hlen5, hlenR]; omega]
  have htail_f (d : Nat) (hd : d < 5) (x : MachineState) (hx : x.pc = wordPC (base + (5 + (sp.k - 2) + d))) :
      fetch img x = some (.base (tailList.getD d .EBREAK)) := by
    have f0 := f (5 + (sp.k - 2) + d) (by unfold iterLen; omega) x hx
    rwa [hj_idx d hd] at f0
  have ra := step1 (by simpa [tailList] using htail_f 0 (by decide) s3 (by simpa using hps3)) (ord_step trivial rfl)
  rw [ra (1 + (3 + fuel))]
  simp only [pure_bind]
  set s4 := execInstrBr s3 (.ADDI .x12 .x25 (BitVec.ofNat 12 (immDst u)))
  have ps4 : s4.pc = wordPC (base + (5 + (sp.k - 2) + 1)) := by rw [ord_pc_add trivial, hps3, wordPC_add4]; congr 1
  have hs4_x25 : s4.getReg .x25 = wordAddress (treeWord nb) := by
    simp [s4, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hr3, s2_keep .x25 (by decide) (by decide), st.x25]
  have hs4_x12 : s4.getReg .x12 = BitVec.ofNat 64 (8 * treeWord n) := by
    have : s4.getReg .x12 = s3.getReg .x25 + signExtend12 (BitVec.ofNat 12 (immDst u)) := by
      simp [s4, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any]
    rw [this, hr3 .x25, s2_keep .x25 (by decide) (by decide), st.x25]
    simpa only [immDst, n, wordAddress] using x25_dst_addr nb u (by omega) (by omega) hhi
  have hfe : fetch img s4 = some (.base .ECALL) := by simpa [tailList] using htail_f 1 (by decide) s4 ps4
  rw [show 1 + (3 + fuel) = (3 + fuel) + 1 by omega,
    compress_call_at s4 0 (8 * treeWord n) (3 + fuel) (by decide) (by unfold treeWord; omega)
      (by unfold MEMORY_BYTES; decide) (by unfold treeWord MEMORY_BYTES; omega)
      (by simp [s4, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hr3, hs2_base.h0])
      (by simp [s4, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hr3, hs2_base.width])
      (by simp [s4, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hr3, hs2_base.kind])
      (by simp [s4, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hr3, hs2_10])
      hs4_x12 hfe]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro yLast
  set wL := writeBits s4 (wordAddress (treeWord n)) yLast
  have pwL : wL.pc = wordPC (base + (5 + (sp.k - 2) + 2)) := by rw [pc_writeBits, ps4, wordPC_add4]; congr 1
  have hwL_x25 : wL.getReg .x25 = wordAddress (treeWord nb) := by simp [wL, writeBits_register, hs4_x25]
  have hval_lhu : accessValid (wL.getReg .x25 + signExtend12 (BitVec.ofNat 12 (immMask u))) 2 = true := by
    rw [hwL_x25, x25_mask_addr nb u hu64 (by omega) hhi]
    exact node_valid n 28 2 (by omega) (by decide) (by decide) (Or.inl rfl)
  have hval_sw : accessValid (wL.getReg .x25 + signExtend12 (BitVec.ofNat 12 (immMask u))) 4 = true := by
    rw [hwL_x25, x25_mask_addr nb u hu64 (by omega) hhi]
    exact node_valid n 28 4 (by omega) (by decide) (by decide) (Or.inr (Or.inl rfl))
  have rl := step1 (by simpa [tailList] using htail_f 2 (by decide) wL pwL) (ord_step trivial (by simpa [memoryArgumentsValid, memAccess] using hval_lhu))
  set u1 := execInstrBr wL (.LHU .x31 .x25 (BitVec.ofNat 12 (immMask u)))
  have pu1 : u1.pc = wordPC (base + (5 + (sp.k - 2) + 3)) := by rw [ord_pc_add trivial, pwL, wordPC_add4]; congr 1
  have rn := step1 (by simpa [tailList] using htail_f 3 (by decide) u1 pu1) (ord_step trivial rfl)
  set u2 := execInstrBr u1 (.AND .x31 .x31 .x27)
  have pu2 : u2.pc = wordPC (base + (5 + (sp.k - 2) + 4)) := by rw [ord_pc_add trivial, pu1, wordPC_add4]; congr 1
  have hu2_x25 : u2.getReg .x25 = wordAddress (treeWord nb) := by
    simp [u2, u1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hwL_x25]
  have rsw := step1 (by simpa [tailList] using htail_f 4 (by decide) u2 pu2) (ord_step trivial (by simpa [memoryArgumentsValid, memAccess, hu2_x25, hwL_x25] using hval_sw))
  have tail3 := (seq_runs rl (seq_runs rn rsw)) fuel
  simp only [Nat.reduceAdd, pure_bind] at tail3
  rw [show writeBits s4 (BitVec.ofNat 64 (8 * treeWord n)) yLast = wL from rfl, tail3]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro z
  apply congrArg Pure.pure; cases z; simp [Execution.charge]; unfold iterLen; omega

/-! ### `hard_iter_post` -/

theorem hard_iter_post (sp : Spec) (hsp : sp ∈ specs) (u nb rem : Nat)
    (hu : u < sp.unroll) (hle : u < nb) (hhi : nb < 65536) (s t : MachineState)
    (st : HardLvl s sp nb rem)
    (pc : s.pc = wordPC (sp.startPC + 7 + u * iterLen sp))
    (hit : t ∈ support (iterTrace sp u nb s)) :
    HardLvl t sp nb rem ∧
    t.pc = wordPC (sp.startPC + 7 + (u + 1) * iterLen sp) := by
  have props := spec_props sp hsp
  have hun := spec_unroll_bounds sp hsp
  have hu64 : u < 64 := by omega
  let n := nb - u
  have hn : 0 < n := by unfold n; omega
  simp only [iterTrace, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hit
  obtain ⟨y0, _, s3, hs3, yLast, _, rfl⟩ := hit
  obtain ⟨hm3, hr3, hp3⟩ := cont_calls_post sp (sp.k - 2) _ s3 hs3
  let s4 := execInstrBr s3 (.ADDI .x12 .x25 (BitVec.ofNat 12 (immDst u)))
  have hkeep_mem (q : Word) (hq : q = 32 ∨ q = 40 ∨ q = 48 ∨ q = 56) :
      (maskParent s4 nb u sp yLast).getMem q = s.getMem q := by
    have hs4x25 : s4.getReg .x25 = wordAddress (treeWord nb) := by
      simp [s4, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hr3, writeBits_register, TwoPermutationPrototype.Opening.getReg_setMem, st.x25]
    have hs4x27 : s4.getReg .x27 = BitVec.ofNat 64 sp.mask := by
      simp [s4, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hr3, writeBits_register, TwoPermutationPrototype.Opening.getReg_setMem, st.x27]
    rw [show (maskParent s4 nb u sp yLast).getMem q = (writeBits s4 (wordAddress (treeWord n)) (Rows.hardStore sp.h yLast)).getMem q from
      congrFun (maskParent_mem s4 nb u sp hsp yLast hu64 (by omega) hhi hs4x25 hs4x27) q]
    rw [writeBits_memory_outside _ _ q _ (by
      intro i hi eq
      have hi' : i < 32 := by omega
      have hv := congrArg BitVec.toNat eq
      have hqnat : q.toNat ≤ 56 := by rcases hq with rfl|rfl|rfl|rfl <;> decide
      have : (alignToDword (wordAddress (treeWord n) + BitVec.ofNat 64 i)).toNat = 8 * treeWord n + 8 * (i / 8) := by
        change (alignToDword (BitVec.ofNat 64 (8 * treeWord n) + BitVec.ofNat 64 i)).toNat = _
        rw [← BitVec.ofNat_add, alignToDword_ofNat _ (by unfold n treeWord; omega), BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold n treeWord; omega)]
        unfold n treeWord; omega
      rw [this] at hv; unfold n treeWord at hv; omega)]
    simp only [s4, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    rw [hm3 q (by rcases hq with rfl|rfl|rfl|rfl <;> decide)
              (by rcases hq with rfl|rfl|rfl|rfl <;> decide)
              (by rcases hq with rfl|rfl|rfl|rfl <;> decide)
              (by rcases hq with rfl|rfl|rfl|rfl <;> decide)]
    simp only [execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    rw [writeBits_memory_outside _ _ q y0 (by
      intro i hi eq
      have hv := congrArg BitVec.toNat eq
      have hqnat : q.toNat ≥ 32 := by rcases hq with rfl|rfl|rfl|rfl <;> decide
      have hi' : i < 32 := by unfold COMPRESSION_OUTPUT_LENGTH at hi; omega
      have : (alignToDword (0 + BitVec.ofNat 64 i)).toNat = 8 * (i / 8) := by
        rw [show (0 : Word) + BitVec.ofNat 64 i = BitVec.ofNat 64 i from BitVec.zero_add _,
          alignToDword_ofNat i (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega)]
    simp only [MachineState.getMem_setPC, MachineState.getMem_setReg]
    rw [show s.getReg (if u < 32 then Reg.x24 else Reg.x28) + signExtend12 (BitVec.ofNat 12 (srcShTagImm u)) =
      BitVec.ofNat 64 (8 * treeWord (2 * (nb - u)) + 62) by
    by_cases h32 : u < 32
    · simpa [h32, srcShTagImm] using st.x24 ▸ x24_shTag_addr nb u (by omega) (by omega) hhi
    · simpa [h32] using st.x28 ▸ x28_shTag_addr nb u hu64 (by omega) (by omega) hhi]
    exact setHalfword_dword_ne s (8 * treeWord (2 * n) + 62) _ q (by unfold n treeWord; omega)
      (by unfold n treeWord; omega) (by
        intro eq; have hv := congrArg BitVec.toNat eq
        have hqnat : q.toNat ≤ 56 := by rcases hq with rfl|rfl|rfl|rfl <;> decide
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold n treeWord; omega)] at hv
        unfold n treeWord at hv; omega)
  have hmp_reg (x : MachineState) (y : BitVec 256) (q : Reg) (hq : q ≠ .x31) :
      (maskParent x nb u sp y).getReg q = x.getReg q := by
    simp [maskParent, execInstrBr, MachineState.getReg_setPC, MachineState.setWord32,
      TwoPermutationPrototype.Opening.getReg_setMem, getReg_setReg_any, writeBits_register, hq]
  have hs4_keep (q : Reg) (h10 : q ≠ .x10) (h12 : q ≠ .x12) :
      s4.getReg q = s.getReg q := by
    simp [s4, execInstrBr, MachineState.getReg_setPC, TwoPermutationPrototype.Opening.getReg_setMem,
      getReg_setReg_any, hr3, writeBits_register, h10, h12]
  have hmp_pc (x : MachineState) (y : BitVec 256) :
      (maskParent x nb u sp y).pc = x.pc + BitVec.ofNat 64 16 := by
    dsimp only [maskParent]
    rw [ord_pc_add trivial, ord_pc_add trivial, ord_pc_add trivial, pc_writeBits]
    simp only [BitVec.add_assoc, show (4 : Word) = BitVec.ofNat 64 4 from rfl]
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  have hreg_post (q : Reg) (h10 : q ≠ .x10) (h12 : q ≠ .x12) (h31 : q ≠ .x31) :
      (maskParent s4 nb u sp yLast).getReg q = s.getReg q := by
    rw [hmp_reg s4 yLast q h31, hs4_keep q h10 h12]
  refine ⟨⟨⟨⟨(hreg_post .x5 (by decide) (by decide) (by decide)).trans st.h0,
             (hreg_post .x11 (by decide) (by decide) (by decide)).trans st.width,
             (hreg_post .x13 (by decide) (by decide) (by decide)).trans st.kind,
             (hreg_post .x9 (by decide) (by decide) (by decide)).trans st.heap,
             (hreg_post .x8 (by decide) (by decide) (by decide)).trans st.out,
             (hreg_post .x1 (by decide) (by decide) (by decide)).trans st.mask⟩,
            (hreg_post .x14 (by decide) (by decide) (by decide)).trans st.x14⟩,
           (hreg_post .x24 (by decide) (by decide) (by decide)).trans st.x24,
           (hreg_post .x25 (by decide) (by decide) (by decide)).trans st.x25,
           (hreg_post .x28 (by decide) (by decide) (by decide)).trans st.x28,
           (hreg_post .x16 (by decide) (by decide) (by decide)).trans st.x16,
           (hreg_post .x17 (by decide) (by decide) (by decide)).trans st.x17,
           (hreg_post .x27 (by decide) (by decide) (by decide)).trans st.x27,
           (hreg_post .x26 (by decide) (by decide) (by decide)).trans st.x26,
           st.shape,
           ⟨(hkeep_mem 32 (Or.inl rfl)).trans st.pad.1,
            (hkeep_mem 40 (Or.inr (Or.inl rfl))).trans st.pad.2.1,
            (hkeep_mem 48 (Or.inr (Or.inr (Or.inl rfl)))).trans st.pad.2.2.1,
            (hkeep_mem 56 (Or.inr (Or.inr (Or.inr rfl)))).trans st.pad.2.2.2⟩⟩, ?_⟩
  have hpc_s4 : s4.pc = wordPC (sp.startPC + 7 + u * iterLen sp + 6 + (sp.k - 2)) := by
    dsimp only [s4]
    rw [ord_pc_add trivial, hp3]
    have hpc_s2 : (execInstrBr (writeBits (execInstrBr (execInstrBr (execInstrBr s
        (.SH (if u < 32 then Reg.x24 else Reg.x28) .x16 (BitVec.ofNat 12 (srcShTagImm u))))
        (.ADDI .x10 (if u < 32 then Reg.x24 else Reg.x28) (BitVec.ofNat 12 (srcSrcImm u)))) (.ADDI .x12 .x14 0)) 0 y0) (.ADDI .x10 .x14 0)).pc =
        wordPC (sp.startPC + 7 + u * iterLen sp + 5) := by
      rw [ord_pc_add trivial, pc_writeBits, ord_pc_add trivial, ord_pc_add trivial, ord_pc_add trivial, pc]
      simp only [wordPC_add4]
    rw [hpc_s2]
    unfold wordPC; rw [← BitVec.ofNat_add, show (4 : Word) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
    congr 1; omega
  rw [hmp_pc s4 yLast, hpc_s4]
  unfold wordPC; rw [← BitVec.ofNat_add]
  congr 1; rw [Nat.add_mul, Nat.one_mul]; unfold iterLen; omega


end CommitGolfCandidate.W64C7.UpperHard
