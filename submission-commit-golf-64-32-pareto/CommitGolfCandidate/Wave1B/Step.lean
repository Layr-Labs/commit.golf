import CommitGolfCandidate.C20A.Store
import CommitGolfCandidate.Wave1B.Semantics
import CommitGolfCandidate.GradedReference.TwoPermutationCheckerRecording
import CommitGolfCandidate.GradedReference.TwoPermutationCheckerReplay

/-! # Wave 1B single-step, trace, and initial-memory primitives

Provides shared stepping rules for `execute` (`support`), `evalExec`, and `traceExec`,
memory `view`/`put`/`rd` preservation and byte-extraction lemmas, and ABI initial-state
readout lemmas for `Artifact.submission` `.opening` and `.check`. -/

namespace Wave1B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open GradedParent GradedTwoPermutation.Checker GradedTwoPermutation.Sampling
open GradedTwoPermutation.Sampling.C18 GradedTwoPermutation.Sampling.Wave1B
open C19B C20A

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

/-! ### Deterministic evaluators & trace bridge -/

def evalExec (o : Oracle) (im : Image) (fuel : Nat) (s : MachineState) : Execution :=
  (checkEvaluation o (execute im fuel s false)).1

def traceExec (o : Oracle) (im : Image) (fuel : Nat) (s : MachineState) :
    (Execution × List PublicRow) × Nat :=
  checkEvaluation o (recordRows (execute im fuel s false))

theorem evalExec_eq_traceExec_fst (o : Oracle) (im : Image) (fuel : Nat) (s : MachineState) :
    evalExec o im fuel s = (traceExec o im fuel s).1.1 :=
  congrArg Prod.fst (check_record_erase o (execute im fuel s false)).symm

theorem evalExec_mem_support (o : Oracle) (im : Image) (fuel : Nat) (s : MachineState) :
    evalExec o im fuel s ∈ support (execute im fuel s false) :=
  check_evaluation_support o _

theorem checkObservation_eq_traceExec (cand : CommitGolf.Submission) (o : Oracle) (x : CheckInput)
    (valid : x.proof.length ≤ cand.sizes.proof) :
    checkObservation cand o x =
      traceExec o (cand.image .check) (cand.steps .check) (cand.initialState .check x) := by
  unfold checkObservation traceExec
  have run : cand.run .check x =
      execute (cand.image .check) (cand.steps .check) (cand.initialState .check x) false := by
    simp only [Submission.run, valid, decide_true, ite_true]
    rfl
  rw [run]

theorem checkObservation_oversized (cand : CommitGolf.Submission) (o : Oracle) (x : CheckInput)
    (invalid : ¬ x.proof.length ≤ cand.sizes.proof) :
    checkObservation cand o x = ((⟨.failure, Riscv.initialMachine, 0, 0⟩, []), 0) := by
  unfold checkObservation
  have run : cand.run .check x = pure ⟨.failure, Riscv.initialMachine, 0, 0⟩ := by
    simp only [Submission.run, invalid, decide_false, Bool.false_eq_true, ite_false]
  rw [run, record_rows_pure, check_evaluation_pure]

/-! ### Program-counter and code-table helpers -/

def packedWord {n : Nat} (p : ArtifactEncoding.Packed n) (i : Nat) : BitVec 32 :=
  if h : i < n then p.get 32 ⟨i, h⟩ else 0

theorem fetch_packed {im : Image} {n : Nat} (p : ArtifactEncoding.Packed n)
    (hcode : im.code = ArtifactEncoding.decode 32 p)
    {s : MachineState} {pc : Nat} (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc))
    (hlt : pc < n) (hn : n ≤ 1000000000) {ins : Instr}
    (hdec : decodeInstruction (packedWord p pc) = some (.base ins)) :
    fetch im s = some (.base ins) := by
  have look : im.code[pc]? = some (packedWord p pc) := by
    rw [hcode]
    simp only [ArtifactEncoding.decode, List.getElem?_ofFn, hlt, ↓reduceDIte, packedWord]
  have hpcNat : s.pc.toNat = 4096 + 4 * pc := by
    rw [hpc, BitVec.toNat_ofNat, two_pow_64]
    exact Nat.mod_eq_of_lt (by omega)
  have bounds : 0x1000 ≤ s.pc.toNat ∧ s.pc.toNat % 4 = 0 := by omega
  have idx : (s.pc.toNat - 0x1000) / 4 = pc := by omega
  simp only [fetch, bounds, and_self, ↓reduceIte, idx, look, hdec]

/-! ### Nondeterministic (`support`) and deterministic (`traceExec`) step lemmas -/

theorem supp_ord {im : Image} {f : Nat} {s t : MachineState} {ins : Instr}
    (hf : fetch im s = some (.base ins)) (hne : ins ≠ .ECALL)
    (hstep : ordinaryStep s (.base ins) = some t)
    {e : Execution} :
    e ∈ support (execute im (f + 1) s false) ↔
      ∃ e' ∈ support (execute im f t false), e = e'.charge (instructionCycles (.base ins)) 0 := by
  have ex : execute im (f + 1) s false =
      execute im f t false >>= fun e => pure (e.charge (instructionCycles (.base ins)) 0) := by
    simp only [execute, hf]
    cases ins with
    | ECALL => exact absurd rfl hne
    | _ => simp only [hstep]
  rw [ex]
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff]

theorem supp_halt {im : Image} {f : Nat} {s : MachineState}
    (hf : fetch im s = some (.base .ECALL)) (ht0 : s.getReg .x5 = 1)
    {e : Execution} :
    e ∈ support (execute im (f + 1) s false) ↔
      e = { exit := if s.getReg .x10 = 0 then .success else .failure,
            state := s, cycles := 1, oracleCalls := 0 } := by
  have ne0 : (1 : Word) ≠ 0 := by decide
  simp only [execute, hf, ht0, ne0, ↓reduceIte, support_pure, Set.mem_singleton_iff]

theorem supp_oracle {im : Image} {f : Nat} {s : MachineState}
    (hf : fetch im s = some (.base .ECALL)) (ht0 : s.getReg .x5 = 0)
    {q : PublicSpec.Domain} (hq : oracleInput s = some q)
    {e : Execution} :
    e ∈ support (execute im (f + 1) s false) ↔
      ∃ ans : PublicSpec.Range q, ∃ e' ∈ support (execute im f (writeOracleAnswer s (s.getReg .x12) q ans) false),
        e = e'.charge (oracleCycles q) 1 := by
  simp only [execute, hf, ht0, ↓reduceIte, hq, mem_support_bind_iff, support_pure, Set.mem_singleton_iff]
  exact ⟨fun ⟨ans, _, e', he', h⟩ => ⟨ans, e', he', h⟩,
    fun ⟨ans, e', he', h⟩ => ⟨ans, mem_support_query _ _, e', he', h⟩⟩

private theorem checkEval_record_charge (o : Oracle) (prog : OracleComp World Execution) (cyc calls : Nat) :
    checkEvaluation o (recordRows (prog >>= fun e => pure (e.charge cyc calls))) =
      let r := checkEvaluation o (recordRows prog)
      ((r.1.1.charge cyc calls, r.1.2), r.2) := by
  rw [record_rows_bind, check_evaluation_bind]
  simp only [record_rows_pure, pure_bind, check_evaluation_pure, Nat.add_zero, List.append_nil]

theorem traceExec_ord (o : Oracle) (im : Image) (f : Nat) {s t : MachineState} {ins : Instr}
    (hf : fetch im s = some (.base ins)) (hne : ins ≠ .ECALL)
    (hstep : ordinaryStep s (.base ins) = some t) :
    traceExec o im (f + 1) s =
      let r := traceExec o im f t
      ((r.1.1.charge (instructionCycles (.base ins)) 0, r.1.2), r.2) := by
  unfold traceExec
  have ex : execute im (f + 1) s false =
      execute im f t false >>= fun e => pure (e.charge (instructionCycles (.base ins)) 0) := by
    simp only [execute, hf]
    cases ins with
    | ECALL => exact absurd rfl hne
    | _ => simp only [hstep]
  rw [ex, checkEval_record_charge]

theorem traceExec_halt (o : Oracle) (im : Image) (f : Nat) {s : MachineState}
    (hf : fetch im s = some (.base .ECALL)) (ht0 : s.getReg .x5 = 1) :
    traceExec o im (f + 1) s =
      (({ exit := if s.getReg .x10 = 0 then .success else .failure,
          state := s, cycles := 1, oracleCalls := 0 }, []), 0) := by
  have ne0 : (1 : Word) ≠ 0 := by decide
  unfold traceExec
  simp only [execute, hf, ht0, ne0, ↓reduceIte]
  rw [record_rows_pure, check_evaluation_pure]

theorem traceExec_oracle (o : Oracle) (im : Image) (f : Nat) {s : MachineState}
    (hf : fetch im s = some (.base .ECALL)) (ht0 : s.getReg .x5 = 0)
    {q : PublicSpec.Domain} (hq : oracleInput s = some q) :
    traceExec o im (f + 1) s =
      let ans := o.answer (m := Id) q
      let r := traceExec o im f (writeOracleAnswer s (s.getReg .x12) q ans)
      ((r.1.1.charge (oracleCycles q) 1, queryRows (.inr q) ans ++ r.1.2), 1 + r.2) := by
  unfold traceExec
  have ex : execute im (f + 1) s false =
      ((liftM (World.query (.inr q)) : OracleComp World (PublicSpec.Range q)) >>= fun ans =>
        execute im f (writeOracleAnswer s (s.getReg .x12) q ans) false >>= fun e =>
          pure (e.charge (oracleCycles q) 1)) := by
    simp only [execute, hf, ht0, ↓reduceIte, hq]
    rfl
  rw [ex, record_rows_query, check_evaluation_public_bind, check_evaluation_map]
  simp only [checkEval_record_charge]

/-! ### Oracle input and cycle bounds -/

theorem oracleInput_comp (s : MachineState)
    (hk : s.getReg .x13 = 0) (hlen : s.getReg .x11 = 64)
    (ha0 : (s.getReg .x10).toNat % 8 = 0) (ha2 : (s.getReg .x12).toNat % 8 = 0)
    (hb0 : (s.getReg .x10).toNat + 64 ≤ 68719476736)
    (hb2 : (s.getReg .x12).toNat + 32 ≤ 68719476736) :
    oracleInput s = some (.inl (rd (view s) (s.getReg .x10).toNat 512)) := by
  have hk0 : (s.getReg .x13).toNat = 0 := by rw [hk]; rfl
  have hl64 : (s.getReg .x11).toNat = 64 := by rw [hlen]; rfl
  have h512 : ((if (0 : Nat) = 0 then COMPRESSION_INPUT_LENGTH else PERMUTATION_WIDTH) + 7) / 8 = 64 := rfl
  have h256 : ((if (0 : Nat) = 0 then COMPRESSION_OUTPUT_LENGTH else PERMUTATION_WIDTH) + 7) / 8 = 32 := rfl
  have hr0 : rangeValid (s.getReg .x10) 64 = true := by
    simp only [rangeValid, MEMORY_BYTES]; exact decide_eq_true hb0
  have hr2 : rangeValid (s.getReg .x12) 32 = true := by
    simp only [rangeValid, MEMORY_BYTES]; exact decide_eq_true hb2
  unfold oracleInput
  dsimp only
  rw [hk0, hl64, h512, h256]
  simp only [(by decide : 0 ≤ 2), ha0, ha2, hr0, hr2, ↓reduceIte, and_self]
  rw [read_view s _ _ hb0]
  change some (Sum.inl (BitVec.ofNat COMPRESSION_INPUT_LENGTH (rd (view s) (s.getReg .x10).toNat 512).toNat)) = _
  have e : BitVec.ofNat COMPRESSION_INPUT_LENGTH (rd (view s) (s.getReg .x10).toNat 512).toNat =
      rd (view s) (s.getReg .x10).toNat 512 := by
    change BitVec.ofNat 512 _ = _
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [e]

theorem oracleInput_perm (s : MachineState)
    (hk : s.getReg .x13 = 1) (hlen : s.getReg .x11 = 200)
    (ha0 : (s.getReg .x10).toNat % 8 = 0) (ha2 : (s.getReg .x12).toNat % 8 = 0)
    (hb0 : (s.getReg .x10).toNat + 200 ≤ 68719476736)
    (hb2 : (s.getReg .x12).toNat + 200 ≤ 68719476736) :
    oracleInput s = some (.inr (.inl (rd (view s) (s.getReg .x10).toNat 1600))) := by
  have hk1 : (s.getReg .x13).toNat = 1 := by rw [hk]; rfl
  have hl200 : (s.getReg .x11).toNat = 200 := by rw [hlen]; rfl
  have h1600i : ((if (1 : Nat) = 0 then COMPRESSION_INPUT_LENGTH else PERMUTATION_WIDTH) + 7) / 8 = 200 := rfl
  have h1600o : ((if (1 : Nat) = 0 then COMPRESSION_OUTPUT_LENGTH else PERMUTATION_WIDTH) + 7) / 8 = 200 := rfl
  have hr0 : rangeValid (s.getReg .x10) 200 = true := by
    simp only [rangeValid, MEMORY_BYTES]; exact decide_eq_true hb0
  have hr2 : rangeValid (s.getReg .x12) 200 = true := by
    simp only [rangeValid, MEMORY_BYTES]; exact decide_eq_true hb2
  unfold oracleInput
  dsimp only
  rw [hk1, hl200, h1600i, h1600o]
  simp only [(by decide : 1 ≤ 2), ha0, ha2, hr0, hr2, ↓reduceIte, and_self]
  rw [read_view s _ _ hb0]
  change some (Sum.inr (Sum.inl (BitVec.ofNat PERMUTATION_WIDTH (rd (view s) (s.getReg .x10).toNat 1600).toNat))) = _
  have e : BitVec.ofNat PERMUTATION_WIDTH (rd (view s) (s.getReg .x10).toNat 1600).toNat =
      rd (view s) (s.getReg .x10).toNat 1600 := by
    change BitVec.ofNat 1600 _ = _
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [e]

theorem oracleInput_invPerm (s : MachineState)
    (hk : s.getReg .x13 = 2) (hlen : s.getReg .x11 = 200)
    (ha0 : (s.getReg .x10).toNat % 8 = 0) (ha2 : (s.getReg .x12).toNat % 8 = 0)
    (hb0 : (s.getReg .x10).toNat + 200 ≤ 68719476736)
    (hb2 : (s.getReg .x12).toNat + 200 ≤ 68719476736) :
    oracleInput s = some (.inr (.inr (rd (view s) (s.getReg .x10).toNat 1600))) := by
  have hk2 : (s.getReg .x13).toNat = 2 := by rw [hk]; rfl
  have hl200 : (s.getReg .x11).toNat = 200 := by rw [hlen]; rfl
  have h1600i : ((if (2 : Nat) = 0 then COMPRESSION_INPUT_LENGTH else PERMUTATION_WIDTH) + 7) / 8 = 200 := rfl
  have h1600o : ((if (2 : Nat) = 0 then COMPRESSION_OUTPUT_LENGTH else PERMUTATION_WIDTH) + 7) / 8 = 200 := rfl
  have hr0 : rangeValid (s.getReg .x10) 200 = true := by
    simp only [rangeValid, MEMORY_BYTES]; exact decide_eq_true hb0
  have hr2 : rangeValid (s.getReg .x12) 200 = true := by
    simp only [rangeValid, MEMORY_BYTES]; exact decide_eq_true hb2
  unfold oracleInput
  dsimp only
  rw [hk2, hl200, h1600i, h1600o]
  simp only [(by decide : 2 ≤ 2), ha0, ha2, hr0, hr2, ↓reduceIte, and_self]
  rw [read_view s _ _ hb0]
  change some (Sum.inr (Sum.inr (BitVec.ofNat PERMUTATION_WIDTH (rd (view s) (s.getReg .x10).toNat 1600).toNat))) = _
  have e : BitVec.ofNat PERMUTATION_WIDTH (rd (view s) (s.getReg .x10).toNat 1600).toNat =
      rd (view s) (s.getReg .x10).toNat 1600 := by
    change BitVec.ofNat 1600 _ = _
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [e]

theorem oracleCycles_comp (x : BitVec COMPRESSION_INPUT_LENGTH) :
    oracleCycles (.inl x) = 8 := rfl

theorem oracleCycles_perm_le (q : Sum (BitVec PERMUTATION_WIDTH) (BitVec PERMUTATION_WIDTH)) :
    oracleCycles (.inr q) ≤ 30 := by
  simp only [oracleCycles]
  decide

/-! ### Instruction stepping & memory view helpers -/

theorem accessValid_ok (addr : Word) (width : Nat)
    (hw : width = 2 ∨ width = 4 ∨ width = 8)
    (hal : addr.toNat % width = 0) (hhi : addr.toNat + width ≤ 68719476736) :
    accessValid addr width = true := by
  unfold accessValid rangeValid MEMORY_BYTES
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rcases hw with rfl | rfl | rfl <;> exact ⟨by omega, hal⟩

def isPlain : Instr → Bool
  | .ECALL | .EBREAK | .CSRS _ _ | .LI _ _ | .MV _ _ | .NOP => false
  | _ => true

theorem step_nonMem (s : MachineState) (ins : Instr) (hp : isPlain ins = true)
    (hm : memAccess s ins = none) :
    ordinaryStep s (.base ins) = some (execInstrBr s ins) := by
  cases ins <;> simp [isPlain, ordinaryStep, memoryArgumentsValid, hm] at *

theorem step_LD (s : MachineState) (d r : Reg) (u : BitVec 12)
    (hal : (s.getReg r + signExtend12 u).toNat % 8 = 0)
    (hhi : (s.getReg r + signExtend12 u).toNat + 8 ≤ 68719476736) :
    ordinaryStep s (.base (.LD d r u)) = some (execInstrBr s (.LD d r u)) := by
  simp [ordinaryStep, memoryArgumentsValid, memAccess, accessValid_ok _ 8 (Or.inr (Or.inr rfl)) hal hhi]

theorem step_SD (s : MachineState) (base val : Reg) (u : BitVec 12)
    (hal : (s.getReg base + signExtend12 u).toNat % 8 = 0)
    (hhi : (s.getReg base + signExtend12 u).toNat + 8 ≤ 68719476736) :
    ordinaryStep s (.base (.SD base val u)) = some (execInstrBr s (.SD base val u)) := by
  simp [ordinaryStep, memoryArgumentsValid, memAccess, accessValid_ok _ 8 (Or.inr (Or.inr rfl)) hal hhi]

theorem step_SH (s : MachineState) (base val : Reg) (u : BitVec 12)
    (hal : (s.getReg base + signExtend12 u).toNat % 2 = 0)
    (hhi : (s.getReg base + signExtend12 u).toNat + 2 ≤ 68719476736) :
    ordinaryStep s (.base (.SH base val u)) = some (execInstrBr s (.SH base val u)) := by
  simp [ordinaryStep, memoryArgumentsValid, memAccess, accessValid_ok _ 2 (Or.inl rfl) hal hhi]

theorem put_restore {w : Nat} (m : Mem) (a : Nat) (x : BitVec w) :
    put (put m a x) a (rd m a w) = m := by
  funext k
  unfold put
  by_cases hit : 8 * a ≤ k ∧ k < 8 * a + w
  · rw [ite_eq_left hit, bit_rd m a (by omega), show 8 * a + (k - 8 * a) = k by omega]
  · rw [ite_eq_right hit, ite_eq_right hit]

theorem put_eq_self {w : Nat} (m : Mem) (a : Nat) :
    put m a (rd m a w) = m := by
  funext k
  unfold put
  split
  · rename_i hit; rw [bit_rd m a (by omega), show 8 * a + (k - 8 * a) = k by omega]
  · rfl

theorem put_comm {w₁ w₂ : Nat} (m : Mem) (a₁ a₂ : Nat) (v₁ : BitVec w₁) (v₂ : BitVec w₂)
    (dis : 8 * a₁ + w₁ ≤ 8 * a₂ ∨ 8 * a₂ + w₂ ≤ 8 * a₁) :
    put (put m a₁ v₁) a₂ v₂ = put (put m a₂ v₂) a₁ v₁ := by
  funext k
  unfold put
  by_cases h₂ : 8 * a₂ ≤ k ∧ k < 8 * a₂ + w₂
  · have h₁ : ¬ (8 * a₁ ≤ k ∧ k < 8 * a₁ + w₁) := by omega
    simp only [h₂, h₁, ite_false]
  · simp only [h₂, ite_false]

/-! ### Proof byte extraction helpers -/

def bytesSlice (s : MachineState) (base count : Nat) : Proof :=
  (List.range count).map fun j => s.getByte (BitVec.ofNat 64 (base + j))

theorem bytesSlice_length (s : MachineState) (base count : Nat) :
    (bytesSlice s base count).length = count := by
  simp [bytesSlice]

theorem bytesSlice_append (s : MachineState) (base a b : Nat) :
    bytesSlice s base (a + b) = bytesSlice s base a ++ bytesSlice s (base + a) b := by
  simp only [bytesSlice, List.range_add, List.map_append, List.map_map, Function.comp_def, Nat.add_assoc]

theorem bytesSlice_16_eq_saltBytes (s : MachineState) (base : Nat)
    (hi : base + 16 ≤ 68719476736) :
    bytesSlice s base 16 = GradedTwoPermutation.Sampling.Wave1B.saltBytes (rd (view s) base 128) := by
  apply List.ext_getElem
  · simp [bytesSlice, GradedTwoPermutation.Sampling.Wave1B.saltBytes]
  · intro j hj₁ hj₂
    simp only [bytesSlice, List.getElem_map, List.getElem_range]
    have hj : j < 16 := by simpa [bytesSlice] using hj₁
    have h1 := GradedParent.read_buffer_byte s base 16 j hj
    rw [read_view s base 16 (by omega)] at h1
    change _ = (GradedTwoPermutation.Sampling.Wave1B.saltBytes (rd (view s) base 128))[j]
    simp only [GradedTwoPermutation.Sampling.Wave1B.saltBytes, List.getElem_ofFn]
    exact h1.symm

theorem bytesSlice_32_eq_digestBytes (s : MachineState) (base : Nat)
    (hi : base + 32 ≤ 68719476736) :
    bytesSlice s base 32 = digestBytes (rd (view s) base 256) := by
  apply List.ext_getElem
  · simp [bytesSlice, digestBytes]
  · intro j hj₁ hj₂
    simp only [bytesSlice, List.getElem_map, List.getElem_range]
    have hj : j < 32 := by simpa [bytesSlice] using hj₁
    have h1 := GradedParent.read_buffer_byte s base 32 j hj
    rw [read_view s base 32 (by omega)] at h1
    change _ = (digestBytes (rd (view s) base 256))[j]
    simp only [digestBytes, List.getElem_ofFn]
    exact h1.symm

theorem readProof_eq_bytesSlice (cand : CommitGolf.Submission) (r : Execution) :
    cand.readProof r =
      if cand.openingSucceeded r then
        bytesSlice r.state cand.layout.proof (r.state.getReg .x11).toNat
      else [] := rfl

theorem writeOracleAnswer_pc (s : MachineState) (a : Word) (u : PublicSpec.Domain)
    (v : PublicSpec.Range u) : (writeOracleAnswer s a u v).pc = s.pc + 4 :=
  (C19B.Prover.after_reply s a u v).1

theorem writeOracleAnswer_getReg (s : MachineState) (a : Word) (u : PublicSpec.Domain)
    (v : PublicSpec.Range u) (r : Reg) : (writeOracleAnswer s a u v).getReg r = s.getReg r :=
  (C19B.Prover.after_reply s a u v).2 r

theorem view_writeOracleAnswer_comp (s : MachineState) (a : Word) (inp : BitVec 512)
    (ans : BitVec 256) (hi : a.toNat + 32 ≤ 68719476736) :
    view (writeOracleAnswer s a (.inl inp) ans) = put (view s) a.toNat ans := by
  change view (writeBits s a ans) = put (view s) a.toNat ans
  exact write_view s a ans (by decide) (by omega)

theorem view_writeOracleAnswer_perm (s : MachineState) (a : Word) (inp : BitVec 1600)
    (ans : BitVec 1600) (hi : a.toNat + 200 ≤ 68719476736) :
    view (writeOracleAnswer s a (.inr (.inl inp)) ans) = put (view s) a.toNat ans := by
  change view (writeBits s a ans) = put (view s) a.toNat ans
  exact write_view s a ans (by decide) (by omega)

theorem view_writeOracleAnswer_inv (s : MachineState) (a : Word) (inp : BitVec 1600)
    (ans : BitVec 1600) (hi : a.toNat + 200 ≤ 68719476736) :
    view (writeOracleAnswer s a (.inr (.inr inp)) ans) = put (view s) a.toNat ans := by
  change view (writeBits s a ans) = put (view s) a.toNat ans
  exact write_view s a ans (by decide) (by omega)

theorem exec_LD_pc (s : MachineState) (d r : Reg) (u : BitVec 12) :
    (execInstrBr s (.LD d r u)).pc = s.pc + 4 := rfl

theorem exec_LD_view (s : MachineState) (d r : Reg) (u : BitVec 12) :
    view (execInstrBr s (.LD d r u)) = view s := by
  cases d <;> rfl

theorem exec_LD_getReg_self (s : MachineState) (d r : Reg) (u : BitVec 12) (hd : d ≠ .x0)
    (hal : (s.getReg r + signExtend12 u).toNat % 8 = 0)
    (hhi : (s.getReg r + signExtend12 u).toNat + 8 ≤ 68719476736) :
    (execInstrBr s (.LD d r u)).getReg d = rd (view s) (s.getReg r + signExtend12 u).toNat 64 := by
  simp only [execInstrBr, MachineState.getReg_setPC]
  rw [MachineState.getReg_setReg_eq hd]
  exact load64 s _ hal hhi

theorem exec_LD_getReg_ne (s : MachineState) (d r r' : Reg) (u : BitVec 12) (hne : r' ≠ d) :
    (execInstrBr s (.LD d r u)).getReg r' = s.getReg r' := by
  simp only [execInstrBr, MachineState.getReg_setPC]
  exact MachineState.getReg_setReg_ne s d r' _ hne.symm

theorem exec_SD_pc (s : MachineState) (base val : Reg) (u : BitVec 12) :
    (execInstrBr s (.SD base val u)).pc = s.pc + 4 := rfl

theorem exec_SD_getReg (s : MachineState) (base val : Reg) (u : BitVec 12) (q : Reg) :
    (execInstrBr s (.SD base val u)).getReg q = s.getReg q := by
  simp only [execInstrBr, MachineState.getReg_setPC]
  rfl

theorem exec_SD_view (s : MachineState) (base val : Reg) (u : BitVec 12)
    (hal : (s.getReg base + signExtend12 u).toNat % 8 = 0)
    (hhi : (s.getReg base + signExtend12 u).toNat + 8 ≤ 68719476736) :
    view (execInstrBr s (.SD base val u)) =
      put (view s) (s.getReg base + signExtend12 u).toNat (s.getReg val) := by
  change view ((s.setMem (s.getReg base + signExtend12 u) (s.getReg val)).setPC (s.pc + 4)) = _
  exact store64 s _ _ hal hhi

theorem exec_SH_pc (s : MachineState) (base val : Reg) (u : BitVec 12) :
    (execInstrBr s (.SH base val u)).pc = s.pc + 4 := rfl

theorem exec_SH_getReg (s : MachineState) (base val : Reg) (u : BitVec 12) (q : Reg) :
    (execInstrBr s (.SH base val u)).getReg q = s.getReg q := by
  simp only [execInstrBr, MachineState.getReg_setPC]
  rfl

theorem exec_SH_view (s : MachineState) (base val : Reg) (u : BitVec 12)
    (hal : (s.getReg base + signExtend12 u).toNat % 2 = 0)
    (hhi : (s.getReg base + signExtend12 u).toNat + 2 ≤ 68719476736) :
    view (execInstrBr s (.SH base val u)) =
      put (view s) (s.getReg base + signExtend12 u).toNat ((s.getReg val).truncate 16) := by
  change view ((s.setHalfword (s.getReg base + signExtend12 u) ((s.getReg val).truncate 16)).setPC (s.pc + 4)) = _
  exact store16 s _ _ hal hhi

/-! ### Initial state readouts for Artifact.submission -/

theorem positions_card_le (p : Positions) : p.card ≤ 16777216 := by
  have h := Finset.card_le_univ p
  rw [Fintype.card_fin] at h
  exact h

theorem attach_sort_map_val (p : Positions) :
    (p.attach.sort (fun i j => i.val ≤ j.val)).map Subtype.val = p.sort (· ≤ ·) := by
  have perm : ((p.attach.sort (fun i j => i.val ≤ j.val)).map Subtype.val).Perm (p.sort (· ≤ ·)) := by
    have h1 := (Finset.sort_perm_toList p.attach (fun i j => i.val ≤ j.val)).map Subtype.val
    have h2 := Finset.sort_perm_toList p (· ≤ ·)
    have h3 : (p.attach.toList.map Subtype.val).Perm p.toList := by
      rw [← Multiset.coe_eq_coe, Finset.coe_toList]
      exact (Multiset.map_coe Subtype.val p.attach.toList).symm.trans (by
        rw [Finset.coe_toList]
        exact congrArg Finset.val p.attach_map_val)
    exact (h1.trans h3).trans h2.symm
  exact perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => le_antisymm h₁ h₂)
    ((Finset.pairwise_sort p.attach (fun i j => i.val ≤ j.val)).map _ (fun _ _ h => h))
    (Finset.pairwise_sort p (· ≤ ·))

private theorem index_bytes_pack (idx : Index) :
    BitVec.ofNat 64 (∑ j ∈ Finset.range 8,
      (BitVec.ofNat 8 (idx.val / 2 ^ (8 * j))).toNat * 2 ^ (8 * j)) =
        BitVec.ofNat 64 idx.val := by
  congr 1
  have lim : idx.val < 16777216 := idx.isLt
  norm_num [Finset.sum_range_succ, BitVec.toNat_ofNat]
  omega

private theorem layout_val : Artifact.submission.layout =
    ⟨4096, 4294971392, 8589934592, 17179869184, 17314086912, 34359738368⟩ := rfl

private theorem sizes_val : Artifact.submission.sizes = ⟨4026531840, 17179869184⟩ := rfl

theorem opening_init_trapdoor (d : BitVec (8 * Artifact.submission.sizes.trapdoor)) (p : Positions)
    (off len : Nat) (hlen : off + len ≤ Artifact.submission.sizes.trapdoor) :
    rd (view (Artifact.submission.initialState .opening (d, p)))
        (Artifact.submission.layout.trapdoor + off) (8 * len) =
      d.extractLsb' (8 * off) (8 * len) := by
  have sz : Artifact.submission.sizes.trapdoor = 4026531840 := rfl
  have lt8 : Artifact.submission.layout.trapdoor = 8589934592 := rfl
  have hlt : Artifact.submission.layout.trapdoor + off + len ≤ 68719476736 := by
    rw [lt8]; rw [sz] at hlen; omega
  rw [← read_view _ _ _ hlt]
  apply GradedParent.read_serialized_slice
  intro j hj
  rw [GradedParent.initial_input_byte Artifact.submission .opening ((d, p) : Input Artifact.submission.sizes .opening) _
    (by rw [lt8]; rw [sz] at hlen; omega)]
  have sel : Artifact.submission.layout.trapdoor ≤ Artifact.submission.layout.trapdoor + off + j ∧
      Artifact.submission.layout.trapdoor + off + j <
        Artifact.submission.layout.trapdoor + (8 * Artifact.submission.sizes.trapdoor + 7) / 8 := by
    rw [sz, lt8]; omega
  simp only [GradedParent.inputByte, Submission.inputBuffers, List.find?_cons, fixedBuffer,
    sel, and_self, decide_true]
  rw [show Artifact.submission.layout.trapdoor + off + j - Artifact.submission.layout.trapdoor = off + j by omega]

theorem opening_init_index (d : BitVec (8 * Artifact.submission.sizes.trapdoor)) (p : Positions)
    (k : Nat) (hk : k < p.card) :
    rd (view (Artifact.submission.initialState .opening (d, p)))
        (Artifact.submission.layout.indices + 8 * k) 64 =
      BitVec.ofNat 64 ((p.sort (· ≤ ·))[k]'(by simpa using hk)).val := by
  have pc := positions_card_le p
  have lti : Artifact.submission.layout.indices = 17179869184 := rfl
  have ltt : Artifact.submission.layout.trapdoor = 8589934592 := rfl
  have szt : Artifact.submission.sizes.trapdoor = 4026531840 := rfl
  have hlt : Artifact.submission.layout.indices + 8 * k + 8 ≤ 68719476736 := by
    rw [lti]; omega
  rw [← read_view _ _ _ hlt]
  unfold readBuffer
  rw [← index_bytes_pack ((p.sort (· ≤ ·))[k]'(by simpa using hk))]
  apply congrArg (BitVec.ofNat 64)
  apply Finset.sum_congr rfl
  intro j hj
  have hj8 : j < 8 := Finset.mem_range.mp hj
  rw [GradedParent.initial_input_byte Artifact.submission .opening ((d, p) : Input Artifact.submission.sizes .opening) _
    (by rw [lti]; omega)]
  have outTrap : ¬ (Artifact.submission.layout.trapdoor ≤ Artifact.submission.layout.indices + 8 * k + j ∧
      Artifact.submission.layout.indices + 8 * k + j <
        Artifact.submission.layout.trapdoor + (8 * Artifact.submission.sizes.trapdoor + 7) / 8) := by
    rw [ltt, lti, szt]; omega
  have inIdx : Artifact.submission.layout.indices ≤ Artifact.submission.layout.indices + 8 * k + j ∧
      Artifact.submission.layout.indices + 8 * k + j <
        Artifact.submission.layout.indices + 8 * (p.sort (· ≤ ·)).length := by
    rw [Finset.length_sort, lti]; omega
  simp only [GradedParent.inputByte, Submission.inputBuffers, List.find?_cons, fixedBuffer,
    outTrap, decide_false, positionsBuffer, inIdx, and_self, decide_true]
  have divEq : (Artifact.submission.layout.indices + 8 * k + j - Artifact.submission.layout.indices) / 8 = k := by
    rw [lti]; omega
  have modEq : (Artifact.submission.layout.indices + 8 * k + j - Artifact.submission.layout.indices) % 8 = j := by
    rw [lti]; omega
  rw [divEq, modEq, List.getElem?_eq_getElem (by simpa using hk)]

theorem check_init_commitment (x : CheckInput) :
    rd (view (Artifact.submission.initialState .check x)) Artifact.submission.layout.commitment 256 =
      x.commitment := by
  have hlt : Artifact.submission.layout.commitment + 32 ≤ 68719476736 := by decide
  have ltc : Artifact.submission.layout.commitment = 4294971392 := rfl
  rw [← read_view _ _ _ hlt]
  have dec := GradedParent.read_serialized_slice (Artifact.submission.initialState .check x) x.commitment
    Artifact.submission.layout.commitment 0 32 (by
      intro j hj
      rw [GradedParent.initial_input_byte Artifact.submission .check (x : Input Artifact.submission.sizes .check) _
        (by rw [ltc]; omega)]
      have sel : Artifact.submission.layout.commitment ≤ Artifact.submission.layout.commitment + j ∧
          Artifact.submission.layout.commitment + j <
            Artifact.submission.layout.commitment + (DIGEST_BITS + 7) / 8 := by
        rw [ltc]; change _ ≤ _ ∧ _ < 4294971392 + 32; omega
      simp only [GradedParent.inputByte, Submission.inputBuffers, List.find?_cons, fixedBuffer,
        sel, and_self, decide_true, Nat.add_sub_cancel_left, Nat.zero_add])
  exact dec.trans BitVec.extractLsb'_eq_self

theorem check_init_index (x : CheckInput) (k : Nat) (hk : k < x.positions.card) :
    rd (view (Artifact.submission.initialState .check x)) (Artifact.submission.layout.indices + 8 * k) 64 =
      BitVec.ofNat 64 ((x.positions.sort (· ≤ ·))[k]'(by simpa using hk)).val := by
  have pc := positions_card_le x.positions
  have ltc : Artifact.submission.layout.commitment = 4294971392 := rfl
  have lti : Artifact.submission.layout.indices = 17179869184 := rfl
  have hlt : Artifact.submission.layout.indices + 8 * k + 8 ≤ 68719476736 := by
    rw [lti]; omega
  rw [← read_view _ _ _ hlt]
  unfold readBuffer
  rw [← index_bytes_pack ((x.positions.sort (· ≤ ·))[k]'(by simpa using hk))]
  apply congrArg (BitVec.ofNat 64)
  apply Finset.sum_congr rfl
  intro j hj
  have hj8 : j < 8 := Finset.mem_range.mp hj
  rw [GradedParent.initial_input_byte Artifact.submission .check (x : Input Artifact.submission.sizes .check) _
    (by rw [lti]; omega)]
  have outCom : ¬ (Artifact.submission.layout.commitment ≤ Artifact.submission.layout.indices + 8 * k + j ∧
      Artifact.submission.layout.indices + 8 * k + j <
        Artifact.submission.layout.commitment + (DIGEST_BITS + 7) / 8) := by
    rw [ltc, lti]; change ¬ (_ ≤ _ ∧ _ < 4294971392 + 32); omega
  have inIdx : Artifact.submission.layout.indices ≤ Artifact.submission.layout.indices + 8 * k + j ∧
      Artifact.submission.layout.indices + 8 * k + j <
        Artifact.submission.layout.indices + 8 * (x.positions.sort (· ≤ ·)).length := by
    rw [Finset.length_sort, lti]; omega
  simp only [GradedParent.inputByte, Submission.inputBuffers, List.find?_cons, fixedBuffer,
    outCom, decide_false, positionsBuffer, inIdx, and_self, decide_true]
  have divEq : (Artifact.submission.layout.indices + 8 * k + j - Artifact.submission.layout.indices) / 8 = k := by
    rw [lti]; omega
  have modEq : (Artifact.submission.layout.indices + 8 * k + j - Artifact.submission.layout.indices) % 8 = j := by
    rw [lti]; omega
  rw [divEq, modEq, List.getElem?_eq_getElem (by simpa using hk)]

theorem check_init_value (x : CheckInput) (k : Nat) (hk : k < x.positions.card) :
    rd (view (Artifact.submission.initialState .check x)) (Artifact.submission.layout.values + 256 * k) 2048 =
      x.values ((x.positions.attach.sort (fun i j => i.val ≤ j.val))[k]'(by simpa using hk)) := by
  have pc := positions_card_le x.positions
  have ltc : Artifact.submission.layout.commitment = 4294971392 := rfl
  have lti : Artifact.submission.layout.indices = 17179869184 := rfl
  have ltv : Artifact.submission.layout.values = 17314086912 := rfl
  have hlt : Artifact.submission.layout.values + 256 * k + 256 ≤ 68719476736 := by
    rw [ltv]; omega
  rw [← read_view _ _ _ hlt]
  have dec := GradedParent.read_serialized_slice (Artifact.submission.initialState .check x)
    (x.values ((x.positions.attach.sort (fun i j => i.val ≤ j.val))[k]'(by simpa using hk)))
    (Artifact.submission.layout.values + 256 * k) 0 256 (by
      intro j hj
      rw [GradedParent.initial_input_byte Artifact.submission .check (x : Input Artifact.submission.sizes .check) _
        (by rw [ltv]; omega)]
      have outCom : ¬ (Artifact.submission.layout.commitment ≤ Artifact.submission.layout.values + 256 * k + j ∧
          Artifact.submission.layout.values + 256 * k + j <
            Artifact.submission.layout.commitment + (DIGEST_BITS + 7) / 8) := by
        rw [ltc, ltv]; change ¬ (_ ≤ _ ∧ _ < 4294971392 + 32); omega
      have outIdx : ¬ (Artifact.submission.layout.indices ≤ Artifact.submission.layout.values + 256 * k + j ∧
          Artifact.submission.layout.values + 256 * k + j <
            Artifact.submission.layout.indices + 8 * (x.positions.sort (· ≤ ·)).length) := by
        rw [Finset.length_sort, lti, ltv]; omega
      have sel : Artifact.submission.layout.values ≤ Artifact.submission.layout.values + 256 * k + j ∧
          Artifact.submission.layout.values + 256 * k + j <
            Artifact.submission.layout.values +
              (LEAF_SIZE / 8) * (x.positions.attach.sort (fun i j => i.val ≤ j.val)).length := by
        rw [Finset.length_sort, Finset.card_attach, ltv]; change _ ≤ _ ∧ _ < 17314086912 + 256 * _; omega
      simp only [GradedParent.inputByte, Submission.inputBuffers, List.find?_cons, fixedBuffer,
        positionsBuffer, outCom, outIdx, decide_false, valuesBuffer, sel, and_self, decide_true]
      have divEq : (Artifact.submission.layout.values + 256 * k + j - Artifact.submission.layout.values) / (LEAF_SIZE / 8) = k := by
        rw [ltv]; change (_ - 17314086912) / 256 = _; omega
      have modEq : (Artifact.submission.layout.values + 256 * k + j - Artifact.submission.layout.values) % (LEAF_SIZE / 8) = j := by
        rw [ltv]; change (_ - 17314086912) % 256 = _; omega
      rw [divEq, modEq, List.getElem?_eq_getElem (by simpa using hk), Nat.zero_add])
  exact dec.trans BitVec.extractLsb'_eq_self

theorem check_init_proof_byte (x : CheckInput) (hlen : x.proof.length ≤ Artifact.submission.sizes.proof)
    (off : Nat) (hoff : off < x.proof.length) :
    (Artifact.submission.initialState .check x).getByte
        (BitVec.ofNat 64 (Artifact.submission.layout.proof + off)) =
      x.proof[off] := by
  have pc := positions_card_le x.positions
  have sz : Artifact.submission.sizes.proof = 17179869184 := rfl
  have ltc : Artifact.submission.layout.commitment = 4294971392 := rfl
  have lti : Artifact.submission.layout.indices = 17179869184 := rfl
  have ltv : Artifact.submission.layout.values = 17314086912 := rfl
  have ltp : Artifact.submission.layout.proof = 34359738368 := rfl
  rw [GradedParent.initial_input_byte Artifact.submission .check (x : Input Artifact.submission.sizes .check) _
    (by rw [ltp]; rw [sz] at hlen; omega)]
  have outCom : ¬ (Artifact.submission.layout.commitment ≤ Artifact.submission.layout.proof + off ∧
      Artifact.submission.layout.proof + off <
        Artifact.submission.layout.commitment + (DIGEST_BITS + 7) / 8) := by
    rw [ltc, ltp]; change ¬ (_ ≤ _ ∧ _ < 4294971392 + 32); omega
  have outIdx : ¬ (Artifact.submission.layout.indices ≤ Artifact.submission.layout.proof + off ∧
      Artifact.submission.layout.proof + off <
        Artifact.submission.layout.indices + 8 * (x.positions.sort (· ≤ ·)).length) := by
    rw [Finset.length_sort, lti, ltp]; omega
  have outVal : ¬ (Artifact.submission.layout.values ≤ Artifact.submission.layout.proof + off ∧
      Artifact.submission.layout.proof + off <
        Artifact.submission.layout.values +
          (LEAF_SIZE / 8) * (x.positions.attach.sort (fun i j => i.val ≤ j.val)).length) := by
    rw [Finset.length_sort, Finset.card_attach, ltv, ltp]; change ¬ (_ ≤ _ ∧ _ < 17314086912 + 256 * _); omega
  have sel : Artifact.submission.layout.proof ≤ Artifact.submission.layout.proof + off ∧
      Artifact.submission.layout.proof + off < Artifact.submission.layout.proof + x.proof.length := by
    rw [ltp]; omega
  simp only [GradedParent.inputByte, Submission.inputBuffers, List.find?_cons, fixedBuffer,
    positionsBuffer, valuesBuffer, outCom, outIdx, outVal, decide_false, sel, and_self, decide_true,
    Nat.add_sub_cancel_left, List.getElem?_eq_getElem hoff, Option.getD_some]

theorem check_init_proof_bytes (x : CheckInput) (off len : Nat)
    (hoff : off + len ≤ x.proof.length) (hlen : x.proof.length ≤ Artifact.submission.sizes.proof) :
    rd (view (Artifact.submission.initialState .check x)) (Artifact.submission.layout.proof + off) (8 * len) =
      BitVec.ofNat (8 * len) (∑ j ∈ Finset.range len, (x.proof[off + j]?.getD 0).toNat * 2 ^ (8 * j)) := by
  have sz : Artifact.submission.sizes.proof = 17179869184 := rfl
  have ltp : Artifact.submission.layout.proof = 34359738368 := rfl
  have hlt : Artifact.submission.layout.proof + off + len ≤ 68719476736 := by
    rw [ltp]; rw [sz] at hlen; omega
  rw [← read_view _ _ _ hlt]
  unfold readBuffer
  apply congrArg (BitVec.ofNat (8 * len))
  apply Finset.sum_congr rfl
  intro j hj
  have hjlen : off + j < x.proof.length := by have := Finset.mem_range.mp hj; omega
  rw [Nat.add_assoc, check_init_proof_byte x hlen (off + j) hjlen,
    List.getElem?_eq_getElem hjlen, Option.getD_some]

end Wave1B
