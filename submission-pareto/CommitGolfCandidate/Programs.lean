import CommitGolf.Artifact
import CommitGolf.Statements
import CommitGolfCandidate.Execution

/-! Delivered submission wrapper, O(log N) packed-image fetch lemmas, admission proof,
and general multi-step execution composition (covering both 1-cycle and 4-cycle RV64IM ops). -/

namespace CommitGolfCandidate
open CommitGolf CommitGolf.Riscv CommitGolf.ArtifactEncoding RiscvZkvm.Rv64 OracleComp

def submission : CommitGolf.Submission := CommitGolf.Artifact.submission

def SCRATCH_IO : Nat := 0x400000000
def SCRATCH_IDX : Nat := 0x400001000
def SCRATCH_VAL : Nat := 0x410000000
def SCRATCH_SIB_LOW : Nat := 0x440000000
def SCRATCH_5BIT : Nat := 0x460000000
def SCRATCH_SIB_CAP : Nat := 0x470000000

/-! ### Packed Fetch Lemmas (Never Materialize the Full Code List) -/

private theorem fetch_of_packed {count : Nat} (packed : Packed count) (data : List Byte)
    (state : MachineState) (idx : Nat) (instr : Instruction)
    (hi : idx < count) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * idx))
    (hbound : 0x1000 + 4 * idx < 2 ^ 64)
    (hdec : decodeInstruction (packed.get 32 ⟨idx, hi⟩) = some instr) :
    fetch ⟨decode 32 packed, data⟩ state = some instr := by
  unfold fetch
  have hpcNat : state.pc.toNat = 0x1000 + 4 * idx := by
    rw [hpc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound]
  have hcond : 0x1000 ≤ state.pc.toNat ∧ state.pc.toNat % 4 = 0 := by omega
  have hdiv : (state.pc.toNat - 0x1000) / 4 = idx := by omega
  simp only [hcond, and_self, ↓reduceIte, hdiv]
  have hget : (decode 32 packed)[idx]? = some (packed.get 32 ⟨idx, hi⟩) := by
    rw [List.getElem?_eq_getElem (by simpa using hi)]
    simp [decode]
  rw [hget]
  exact hdec

theorem commit_fetch (state : MachineState) (idx : Nat) (instr : Instruction)
    (hi : idx < 298) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * idx))
    (hdec : decodeInstruction (CommitGolf.Artifact.commitCode.get 32 ⟨idx, hi⟩) = some instr) :
    fetch (submission.image .commit) state = some instr :=
  fetch_of_packed CommitGolf.Artifact.commitCode _ state idx instr hi hpc (by omega) hdec

theorem opening_fetch (state : MachineState) (idx : Nat) (instr : Instruction)
    (hi : idx < 474) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * idx))
    (hdec : decodeInstruction (CommitGolf.Artifact.openingCode.get 32 ⟨idx, hi⟩) = some instr) :
    fetch (submission.image .opening) state = some instr :=
  fetch_of_packed CommitGolf.Artifact.openingCode _ state idx instr hi hpc (by omega) hdec

theorem check_fetch (state : MachineState) (idx : Nat) (instr : Instruction)
    (hi : idx < 1099) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * idx))
    (hdec : decodeInstruction (CommitGolf.Artifact.checkCode.get 32 ⟨idx, hi⟩) = some instr) :
    fetch (submission.image .check) state = some instr :=
  fetch_of_packed CommitGolf.Artifact.checkCode _ state idx instr hi hpc (by omega) hdec

/-! ### Admission Certificate (`submission.Admission`) -/

private theorem image_byteSize_of_packed {c d : Nat} (code : Packed c) (data : Packed d) :
    Image.byteSize ⟨decode 32 code, decode 8 data⟩ = 4 * c + d := by
  simp [Image.byteSize]

private theorem dataBase_empty {c : Nat} (code : Packed c) (data : Packed 0) :
    dataBase ⟨decode 32 code, decode 8 data⟩ = MEMORY_BYTES := by
  simp [dataBase, MEMORY_BYTES]

theorem submission_admission : submission.Admission := by
  intro program
  have hlayout : ∀ {c : Nat} (code : Packed c) (data : Packed 0),
      LayoutValid (submission.layout.buffers submission.sizes) ⟨decode 32 code, decode 8 data⟩ := by
    intro c code data
    unfold LayoutValid Layout.buffers
    rw [dataBase_empty code data]
    simp only [submission, CommitGolf.Artifact.submission, LENGTH, LOG_LENGTH, LEAF_SIZE,
      DIGEST_BYTES, MEMORY_BYTES, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.pairwise_cons, List.Pairwise.nil, false_implies, forall_const, and_true,
      DisjointBuffers]
    norm_num
  cases program with
  | commit =>
    refine ⟨⟨?_, hlayout _ _⟩, by decide, by decide⟩
    change Image.byteSize ⟨decode 32 CommitGolf.Artifact.commitCode,
      decode 8 CommitGolf.Artifact.commitData⟩ < MAX_PROGRAM_BYTES
    rw [image_byteSize_of_packed]; decide
  | opening =>
    refine ⟨⟨?_, hlayout _ _⟩, by decide, by decide⟩
    change Image.byteSize ⟨decode 32 CommitGolf.Artifact.openingCode,
      decode 8 CommitGolf.Artifact.openingData⟩ < MAX_PROGRAM_BYTES
    rw [image_byteSize_of_packed]; decide
  | check =>
    refine ⟨⟨?_, hlayout _ _⟩, by decide, by decide⟩
    change Image.byteSize ⟨decode 32 CommitGolf.Artifact.checkCode,
      decode 8 CommitGolf.Artifact.checkData⟩ < MAX_PROGRAM_BYTES
    rw [image_byteSize_of_packed]; decide

/-! ### General Weighted-Step & Syscall Composition Helpers -/

/-- Compose a concrete trace of ordinary instructions with arbitrary cycle weights `costs i`. -/
theorem execute_steps (image : Image) (count fuel : Nat)
    (states : Nat → MachineState) (costs : Nat → Nat) (allowCoins : Bool)
    (trace : ∀ i < count, ∃ instruction,
      fetch image (states i) = some instruction ∧
      ordinaryStep (states i) instruction = some (states (i + 1)) ∧
      instructionCycles instruction = costs i) :
    execute image (count + fuel) (states 0) allowCoins =
      (do let result ← execute image fuel (states count) allowCoins
          return result.charge (∑ i ∈ Finset.range count, costs i) 0) := by
  induction count generalizing states costs with
  | zero => simp [Execution.charge]
  | succ count ih =>
    obtain ⟨instruction, fetched, stepped, cost⟩ := trace 0 (by omega)
    rw [Nat.succ_add, execute_ordinary_step image instruction _ _ _ _ fetched stepped, cost]
    have tail := ih (fun i => states (i + 1)) (fun i => costs (i + 1)) (fun i hi => trace (i + 1) (by omega))
    simp only [tail, bind_assoc, pure_bind]
    congr 1; funext res
    cases res
    simp only [Execution.charge, Nat.zero_add, Finset.sum_range_succ', Nat.add_assoc, Nat.add_left_comm]

/-- Execute one compression ECALL (`t0 = 0, a1 = 64, a3 = 0`) at a fetched `ECALL` instruction. -/
theorem execute_compress_ecall (image : Image) (state : MachineState) (fuel : Nat) (allowCoins : Bool)
    (hfetch : fetch image state = some (.base .ECALL))
    (ht0 : state.getReg .x5 = 0)
    (hkind : state.getReg .x13 = 0)
    (hlen : state.getReg .x11 = 64)
    (hsrc_al : (state.getReg .x10).toNat % 8 = 0)
    (hdst_al : (state.getReg .x12).toNat % 8 = 0)
    (hsrc_rg : (state.getReg .x10).toNat + 64 ≤ MEMORY_BYTES)
    (hdst_rg : (state.getReg .x12).toNat + 32 ≤ MEMORY_BYTES) :
    execute image (fuel + 1) state allowCoins =
      (do let answer ← World.query (.inr (.inl (readBuffer state (state.getReg .x10).toNat 64)))
          let result ← execute image fuel (writeBits state (state.getReg .x12) answer) allowCoins
          return result.charge 8 1) := by
  have hinput : oracleInput state = some (.inl (readBuffer state (state.getReg .x10).toNat 64)) := by
    unfold oracleInput
    have hk : (state.getReg .x13).toNat = 0 := by rw [hkind]; rfl
    have hl : (state.getReg .x11).toNat = 64 := by rw [hlen]; rfl
    have hr1 : rangeValid (state.getReg .x10) 64 = true := by
      unfold rangeValid; exact decide_eq_true hsrc_rg
    have hr2 : rangeValid (state.getReg .x12) 32 = true := by
      unfold rangeValid; exact decide_eq_true hdst_rg
    simp only [hk, hl, COMPRESSION_INPUT_LENGTH, COMPRESSION_OUTPUT_LENGTH,
      ↓reduceIte, hsrc_al, hdst_al, hr1, hr2, Nat.zero_le, and_self]
    have hlen64 : (((if (state.getReg .x13).toNat = 0 then 512 else PERMUTATION_WIDTH) + 7) / 8) = 64 := by
      rw [hk]; decide
    rw [hlen64]
    generalize readBuffer state (state.getReg .x10).toNat 64 = v
    have hv : BitVec.ofNat 512 v.toNat = v := by
      rw [BitVec.ofNat_toNat]; exact BitVec.setWidth_eq v
    exact congrArg (fun x => some (Sum.inl x : PublicSpec.Domain)) hv
  rw [execute, hfetch]
  simp only [ht0, ↓reduceIte, hinput]
  rfl

/-- Execute one forward permutation ECALL (`t0 = 0, a1 = 200, a3 = 1`) at a fetched `ECALL` instruction. -/
theorem execute_perm_ecall (image : Image) (state : MachineState) (fuel : Nat) (allowCoins : Bool)
    (hfetch : fetch image state = some (.base .ECALL))
    (ht0 : state.getReg .x5 = 0)
    (hkind : state.getReg .x13 = 1)
    (hlen : state.getReg .x11 = 200)
    (hsrc_al : (state.getReg .x10).toNat % 8 = 0)
    (hdst_al : (state.getReg .x12).toNat % 8 = 0)
    (hsrc_rg : (state.getReg .x10).toNat + 200 ≤ MEMORY_BYTES)
    (hdst_rg : (state.getReg .x12).toNat + 200 ≤ MEMORY_BYTES) :
    execute image (fuel + 1) state allowCoins =
      (do let answer ← World.query (.inr (.inr (.inl (readBuffer state (state.getReg .x10).toNat 200))))
          let result ← execute image fuel (writeBits state (state.getReg .x12) answer) allowCoins
          return result.charge 8 1) := by
  have hinput : oracleInput state = some (.inr (.inl (readBuffer state (state.getReg .x10).toNat 200))) := by
    unfold oracleInput
    have hk : (state.getReg .x13).toNat = 1 := by rw [hkind]; rfl
    have hl : (state.getReg .x11).toNat = 200 := by rw [hlen]; rfl
    have hr1 : rangeValid (state.getReg .x10) 200 = true := by
      unfold rangeValid; exact decide_eq_true hsrc_rg
    have hr2 : rangeValid (state.getReg .x12) 200 = true := by
      unfold rangeValid; exact decide_eq_true hdst_rg
    simp only [hk, hl, PERMUTATION_WIDTH, COMPRESSION_INPUT_LENGTH, COMPRESSION_OUTPUT_LENGTH,
      show ¬ (1 = 0) by decide, ↓reduceIte, hsrc_al, hdst_al, hr1, hr2, show 1 ≤ 2 by decide, and_self]
    have hlen200 : (((if (state.getReg .x13).toNat = 0 then 512 else 1600) + 7) / 8) = 200 := by
      rw [hk]; decide
    rw [hlen200]
    generalize readBuffer state (state.getReg .x10).toNat 200 = v
    have hv : BitVec.ofNat 1600 v.toNat = v := by
      rw [BitVec.ofNat_toNat]; exact BitVec.setWidth_eq v
    exact congrArg (fun x => some (Sum.inr (Sum.inl x) : PublicSpec.Domain)) hv
  rw [execute, hfetch]
  simp only [ht0, ↓reduceIte, hinput]
  rfl

/-- Execute one HALT ECALL (`t0 = 1`). -/
theorem execute_halt_ecall (image : Image) (state : MachineState) (fuel : Nat) (allowCoins : Bool)
    (hfetch : fetch image state = some (.base .ECALL))
    (ht0 : state.getReg .x5 = 1) :
    execute image (fuel + 1) state allowCoins =
      pure { exit := if state.getReg .x10 = 0 then .success else .failure,
             state := state, cycles := 1, oracleCalls := 0 } := by
  rw [execute, hfetch]
  have h10 : (1 : Word) ≠ 0 := by decide
  simp only [ht0, h10, ↓reduceIte]

end CommitGolfCandidate
